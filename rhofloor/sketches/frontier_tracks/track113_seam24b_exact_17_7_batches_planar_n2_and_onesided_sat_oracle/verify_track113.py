#!/usr/bin/env python3
"""Closed byte inventory, independent finite checks and live Lean audit controls."""
import itertools as it
import math
import os
import re
import resource
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[3]
TRACK = "sketches/frontier_tracks/track113_seam24b_exact_17_7_batches_planar_n2_and_onesided_sat_oracle/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_24b_unrestricted_nonneg_volume_amplification_and_sat/"
ORDER = ("Cycle Tables Ranks Slices Arms Batch Width Five Moments Thinning Laws Adaptive "
         "Fidelity Mixtures Planar Boxes Rational Differences Census Paths Oracle Suppression").split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "831f1cd84058770543db212804b0b6c9c80a8f1fd1fb8841131d01f490f49158",
    PAPER + "probe_seam24b.py": "23787b582fe455431ecf70c7e912a393d341344cd7ee222957ddb4dff91a2dc5",
}
PINS = {
    LIB + "Track113.lean": "701bc67c0a70f969950cce7f53fb65e44a10e65622c291edf7f827505d6abd5e",
    LIB + "Track113Adaptive.lean": "d5415a8add7a00483d4d5b0287be835e6f8d54bc3dcfe787e6628a659c8e631b",
    LIB + "Track113Arms.lean": "e85b4c6dfad3561f046f460f8c250d2b98acb39661d62a54e31c1df9afbcba61",
    LIB + "Track113Batch.lean": "70ea8a478b0ce01728e7aba8c2f9b2d26839a79631d37a3feecab0e588a490d2",
    LIB + "Track113Boxes.lean": "4ee527ca82390628f2ec904fc8dca8d9f08cb65e068ad1df34de9117a5a2b3b0",
    LIB + "Track113Census.lean": "cdeb9e082490404bf17b633e3dd99bff876e99c6a536f326245b6d598404c2c8",
    LIB + "Track113Cycle.lean": "4b02e70db9500291d2ac4b1071c8c0773fd27e0f25d6341168599f435e56bf05",
    LIB + "Track113Differences.lean": "b8a060b8cc6cfc214e6996d62b9afe86a116c87ab19ae008b0809b02961237ec",
    LIB + "Track113Fidelity.lean": "650eb15ff0bad57e8049231499cd0c62f3d53ea403768f6cfc0d1527918b8dc4",
    LIB + "Track113Five.lean": "ba5ee86f9f1f991754883293356ee9accfbd20664b7e31641515a81f9a734e36",
    LIB + "Track113Laws.lean": "c96a9fd45565bcaba48d074d70b7ff16584b762f339f5a7bc9d8b4a5c34b01f1",
    LIB + "Track113Mixtures.lean": "583e76bd9cd26f5c066645a8b3dddfce4c9355181101a7d5ab27aec81a3c31d2",
    LIB + "Track113Moments.lean": "e3293c030f5924a7ece162dcd1532426bc0d9a8fe8ecb96b9a101d0992e48225",
    LIB + "Track113Oracle.lean": "ea84efbb2ad08377ba14f387e016f703aa176c771dcb257f482145aece310cd1",
    LIB + "Track113Paths.lean": "f3c5c19a14863ccec65204c66f44347b9014f5a743bbb7bee004faafb8342566",
    LIB + "Track113Planar.lean": "7bab3b9952b6c98db3bde5a0d15c509b9986df7d006d8f48f1d4e336110ecb1a",
    LIB + "Track113Ranks.lean": "e756fa7f4446d1ea4a41489f0177b85f068fc5c564271daa84f2b4151d02f9a8",
    LIB + "Track113Rational.lean": "83d85936af562ac325689839305e193eda185f77eda192eb9919ed8368a0a796",
    LIB + "Track113Slices.lean": "5db4e8cd553a684945edf979308d617caa583e836e13926cc30748da8d1e48ba",
    LIB + "Track113Suppression.lean": "6e18ea3c4a5f7dcf6917593488c5217bd5f339fdbb6610afd672220456cb188a",
    LIB + "Track113Tables.lean": "b1736a5a414c383cd45d71e61bfe00bb4c622ada9a5c634fd0b45f259f18f739",
    LIB + "Track113Thinning.lean": "d40f4542321a162ca1a3fe02353e3b780d38f40dabf62a393ede8a5cffbe4389",
    LIB + "Track113Width.lean": "63ecf6ae48d0b3a49e38daa667416663d81d2c3d7ffc0846ba0885331fb13874",
    TRACK + "Audit.lean": "2eb6133d0c025689f75a56e744d2a32996e8e49eb6d0cd29f8a3dd6b1c566f25",
    TRACK + "TRACK113_BRIEF.md": "5331651135322434ecd72c9b1cd2c8e36469b8c6332170ba0b02e4175b8cea29",
    TRACK + "TRACK113_LEAN_STATUS.md": "1ef0d7beda8b26547f4861774362a4511880642c7d69ff79a4ca82a47ac5a0ef",
    TRACK + "TRACK113_PROOF_DRAFT.md": "65d5f7a46aabc0abcae7a985f92d28ff00d9901a63797e6bca2d5eb84a13b253",
}
SELF = "edf9caa9ccbfef5bbbaaae4b8d172379f6c2ee219668a41fc56834cabf9a4300"
VERIFIER = TRACK + "verify_track113.py"
MASTER = LIB + "Track113.lean"
AUDIT = TRACK + "Audit.lean"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
TRANSCRIPT = b"""PASS 23 modules, 872 declarations (311 private)
PASS 230 ordered signatures, kernel types, body hashes and direct proofs
Closure 39917 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 39806 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""


def digest(data):
    return sha256(data).hexdigest()


def clean_lean(data):
    return not any(word in data.decode().lower() for word in FORBIDDEN) and b"#exit" not in data


def sealed_source(data):
    return digest(data) == PINS[AUDIT] and clean_lean(data)


def audit_pass(data, proc):
    return (sealed_source(data) and proc.returncode == 0 and proc.stdout == TRANSCRIPT
            and proc.stderr == b"")


def process(cmd, **kwargs):
    return subprocess.run(cmd, cwd=BASE, capture_output=True, timeout=300, **kwargs)


def strict():
    build = process(["lake", "build", "RhoFloor.Frontier.Track113"])
    assert build.returncode == 0 and b"warning:" not in build.stdout + build.stderr, build
    for stem in [*ORDER, ""]:
        p = process([*LEAN, LIB + "Track113" + stem + ".lean"])
        assert p.returncode == 0 and not p.stderr and not p.stdout, p
    a = (BASE / AUDIT).read_bytes()
    p = process([*LEAN, AUDIT])
    assert audit_pass(a, p), p
    print("Lean | targeted build, 23 strict modules and strict audit")
    print(TRANSCRIPT.decode(), end="")


def audit_controls():
    src = (BASE / AUDIT).read_text()
    row = next(s for s in src.splitlines(True) if s.startswith("  (`RhoFloor.Track113.full_bit,"))
    main = "def main : IO Unit"
    guard = "run_cmd do\n  let some pos :="
    first = src.index("run_cmd do\n")
    assert src.count(row) == src.count(main) == src.count(guard) == 1
    stop = "set_option warningAsError false\n#exit\n"
    before = "axiom stray : False\n" + stop
    fake = "def main : IO Unit := pure ()\n" + before
    mutations = {
        "pre-guard": (src[:first] + before + src[first:], None),
        "pre-guard-main": (src[:first] + fake + src[first:], None),
        "before-main": (src.replace(main, stop + main), "Unexpected early exit"),
        "before-guard": (src.replace(guard, stop + guard), "Unexpected early exit"),
        "interposed": (src.replace(guard, "#check Nat\n" + guard), "Interposed command"),
        "extra": (src.replace(guard, "theorem extra : True := trivial\n" + guard), "Interposed command"),
        "tail": (src + "theorem extra : True := trivial\n", "Final body"),
        "tail-command": (src + "#check Nat\n", "Final body"),
        "tail-assumption": (src + "axiom stray : False\n", "Final body"),
        "outside": (src.replace(main, "def RhoFloor.Track113.extra := 0\n" + main), "Outside inventory"),
        "private-import": ("import Stray113\n" + src, "Outside inventory"),
        "missing": (src.replace(row, ""), "Signature inventory"),
        "signature": (src.replace(row, row.replace("11111692837482804666", "13")), "Signature mismatch"),
        "type": (src.replace(row, row.replace("2461002030678191325", "7")), "Kernel type or proof"),
        "proof": (src.replace(row, row.replace("2012239096", "23")), "Kernel type or proof"),
        "master": (src.replace("4200431044", "5"), "Master changed"),
        "inventory": (src.replace("7959250372363323378", "5"), "Module inventory"),
        "seal": (src.replace(main, "-- insert\n" + main), "Audit preamble changed"),
    }
    with TemporaryDirectory(prefix="controls113-") as temp:
        directory = Path(temp)
        path = directory / "Audit.lean"
        stranger = directory / "Stray113.lean"
        stranger.write_text("namespace RhoFloor.Track113\nprivate def foreign := 7\nend RhoFloor.Track113\n")
        p = process([*LEAN, "--root=" + temp, "-o", str(stranger.with_suffix(".olean")), str(stranger)])
        assert p.returncode == 0 and not p.stdout and not p.stderr, p
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        refresh = directory / "Seal.lean"
        refresh.write_text('''import Lean
def main (args : List String) : IO Unit := do
  for file in args do
    IO.println (hash (← IO.FS.readFile file))
''')
        seal = src.split("hash (String.Pos.Raw.extract source 0 pos) == ")[1].split()[0]
        for tag, declaration in (("local-assumption", "axiom stray : False"),
                                 ("local-opaque", "opaque stray : Nat := 0")):
            data = src.replace(main, declaration + "\n" + main)
            path.write_text(data.split(guard)[0])
            p = process([*LEAN, "--run", str(refresh), str(path)])
            assert p.returncode == 0 and not p.stderr and p.stdout.strip().isdigit(), p
            new = p.stdout.decode().strip()
            assert seal != new
            mutations[tag] = (data.replace(seal, new), "Unexpected local declaration stray")
        assert len(mutations) == 20 and len({d for d, _ in mutations.values()}) == 20
        for mode in ([], ["--run"]):
            cmd = [*LEAN, *mode, str(path)]
            path.write_text(src)
            good = process(cmd, env=env)
            assert audit_pass(src.encode(), good), good
            for key, (text, expected) in mutations.items():
                raw = text.encode()
                path.write_bytes(raw)
                test = process(cmd, env=env)
                assert not sealed_source(raw), key
                assert not audit_pass(raw, test) and not audit_pass(raw, good), key
                assert not audit_pass(src.encode(), test), (key, test)
                if expected is None:
                    line = text[:text.index("#exit")].count("\n") + 1
                    msg = f"{path}:{line}:0: warning: using 'exit' to interrupt Lean\n".encode()
                    assert test.stdout in (b"", msg), (key, test)
                    if mode and key == "pre-guard":
                        assert test.returncode and b"unknown declaration 'main'" in test.stderr, test
                    else:
                        assert test.returncode == 0 and not test.stderr, test
                else:
                    assert test.returncode != 0 and expected.encode() in test.stdout + test.stderr, (key, test)
            for edited in (TRANSCRIPT[:-1], TRANSCRIPT + b"\n", TRANSCRIPT.replace(b"\n", b"\r\n"),
                           TRANSCRIPT * 2, b""):
                assert not audit_pass(src.encode(), subprocess.CompletedProcess(cmd, 0, edited, b""))
    print("Controls | 20 mutation families, 2 clean audits, 40 live rejects, 10 transcript rejects")


def walk(root):
    # Report directory entries as well. A forbidden directory cannot disappear
    # because it is empty, hidden, unreadable or a symlink to a tree.
    assert root.is_dir() and not root.is_symlink(), root
    for item in root.iterdir():
        assert not item.is_symlink(), item
        yield item
        if item.is_dir():
            yield from walk(item)
        else:
            assert item.is_file(), item


def expected_header():
    return ("module\n" + "".join("public import RhoFloor.Frontier.Track113" + name + "\n"
                                  for name in ORDER) + "\n").encode()


def valid_header(data):
    return data.startswith(expected_header() + b"@[expose] public section\n")


def inventory():
    docs = {TRACK + name for name in ("Audit.lean", "verify_track113.py", "TRACK113_BRIEF.md",
                                      "TRACK113_PROOF_DRAFT.md", "TRACK113_LEAN_STATUS.md")}
    modules = {LIB + "Track113" + s + ".lean" for s in [*ORDER, ""]}
    allowed = docs | modules
    assert len(allowed) == 28 and allowed == set(PINS) | {VERIFIER}
    assert Path(__file__).absolute() == BASE / VERIFIER
    for rel in [*allowed, *FROZEN]:
        path = BASE / rel
        assert path.is_file() and not path.is_symlink(), rel
        assert all(not p.is_symlink() for p in path.parents if BASE in p.parents)
    manifest = [p.relative_to(BASE).as_posix() for p in walk(BASE / TRACK)]
    assert len(manifest) == len(docs) and set(manifest) == docs, manifest
    sealed = {Path(rel).name for rel in allowed}
    prior, found = [], set()
    for item in walk(BASE / LIB):
        rel = item.relative_to(BASE).as_posix()
        if rel in modules:
            assert item.is_file() and rel not in found
            found.add(rel)
            continue
        assert item.name not in sealed and not item.name.startswith("Track113."), rel
        if item.is_dir():
            assert rel in {LIB + "Track" + n for n in ("28", "38", "43", "51")}, rel
            continue
        extra = re.fullmatch(r"RhoFloor/Frontier/Track([1-9][0-9]*)([A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
        if extra and int(extra[1]) > 105 and int(extra[1]) != 113:
            assert (BASE / LIB / ("Track" + extra[1] + ".lean")).is_file(), rel
        else:
            prior.append(rel)
    assert found == modules
    assert digest("".join(r + "\n" for r in sorted(prior)).encode()) == (
        "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c")
    for rel, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():
        data = (BASE / rel).read_bytes()
        if rel == VERIFIER:
            line = ('SELF = "' + SELF + '"').encode()
            assert data.count(line) == 1
            data = data.replace(line, b'SELF = "' + b'0'*64 + b'"')
        assert digest(data) == pin, rel
        assert len(data.splitlines()) < 1500 and data.endswith(b"\n"), rel
        assert b"file" + b"://" not in data and b"/ho" + b"me/" not in data
        if rel.endswith(".lean"):
            assert clean_lean(data), rel
    head = (BASE / MASTER).read_bytes()
    assert valid_header(head)
    assert not valid_header(head.replace(b"Track113Cycle", b"Track113Tables", 1))
    assert not valid_header(head.replace(b"module\n", b"module\n-- extra\n", 1))
    print("Inventory | 28 sealed additions, canonical header, 2 frozen inputs, CPU 1, 8 GiB, no swap")


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


def probe_counts(out):
    checks = [
        (rb"^0x17a9 (\d+) signed and unit contractions, (\d+) ordered triples, (\d+) sliced tests$", (16, 12, 576)),
        (rb"^0x1ee7 (\d+) signed and unit contractions, (\d+) ordered triples, (\d+) sliced tests$", (16, 12, 576)),
        (rb"^cycles: (\d+) halves, (\d+) orders/fillings, (\d+) preimages$", (8776, 24, 2896)),
        (rb"^local: (\d+) arm permutations, (\d+) colorings, (\d+) relay tests, 8-cover$", (12, 3125, 2772)),
        (rb"^five-cycle: (\d+) cut sizes, (\d+) covering maps, no compatible law$", (32, 2624)),
        (rb"^census: (\d+) answer/postprocessor pairs, (\d+) finite differences$", (2122, 2048)),
        (rb"^hidden addresses: (\d+) computations, (\d+) conditional fibers, (\d+) with exceptions, (\d+) affected$",
         (288, 20, 88, 88)),
    ]
    return all(len(matches := re.findall(pat, out, re.M)) == 1 and tuple(map(int, matches[0])) == want
               for pat, want in checks)


def frozen():
    p = process(["python3", "-W", "error", "-B", PAPER + "probe_seam24b.py"], preexec_fn=limits)
    assert p.returncode == 0 and not p.stderr, p
    assert probe_counts(p.stdout)
    assert digest(p.stdout) == "6b48d07eeb814b2648124a6f382ca3ac55d95ee130f284d1ee3e6023aad94855"
    for n in [b"8776", b"2624", b"2772", b"2122", b"288"]:
        assert not probe_counts(p.stdout.replace(n, b"1" + n))
    print("Frozen probe | exact stdout SHA-256 and 7 anchored records")


B = range(2)
P = list(it.product(B, repeat=2))
F, G = 0x17A9, 0x1EE7


def matrix(m):
    return tuple(m >> i & 1 for i in range(4))


def mul(a, b):
    return tuple(a[2*i]*b[j] + a[2*i+1]*b[2+j] for i, j in P)


def dot(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def halves(config):
    u, v, w, z = map(matrix, config)
    return [mul(a, b) for a, b in it.product([u, v], [w, z])]


def permute(i, order):
    return sum(((i >> (3-j)) & 1) << (3-k) for j, k in enumerate(order))


def flat(m, order):
    def value(j):
        w = permute(j, order)
        return None if m == G and w == 15 else m >> w & 1
    return [value(j) for j in range(16)]


def rank4(t):
    rows = [list(map(Q, t[k:k+4])) for k in range(0, 16, 4)]
    rank = 0
    for j in range(4):
        if pivot := next((r for r in rows if r[j]), None):
            rows.remove(pivot)
            rows = [[v - r[j]*u/pivot[j] for v, u in zip(r, pivot)] for r in rows]
            rank += 1
    return rank


def clique(table, k):
    cells = [(i, j) for i, row in enumerate(table) for j, x in enumerate(row) if x == 1]
    links = [sum(1 << h for h, (r, c) in enumerate(cells)
                 if table[i][c] == 0 or table[r][j] == 0) for i, j in cells]

    def search(pool, need):
        if need == 0:
            return ()
        while pool.bit_count() >= need:
            v = pool.bit_length()-1
            pool ^= 1 << v
            found = search(pool & links[v], need-1)
            if found is not None:
                return (cells[v],) + found
        return None
    picked = search((1 << len(cells))-1, k)
    assert picked is not None and len(set(picked)) == k
    assert all(0 in (table[x][b], table[a][y]) for (x, y), (a, b) in it.combinations(picked, 2))


def product_value(a, b):
    return None if a is None or b is None else a*b


def gadgets():
    signed = [[matrix(9), (0, -1, 1, -1)], [matrix(9), (-1, -1, -1, 0)],
              [matrix(1), (0, 1, Q(1, 2), -1)], [(1, -1, 0, Q(-1, 2)), (0, -1, Q(1, 2), -1)]]
    tree = [[(1, 1), (1, 0), (1, 0), (0, 1)], [(0, 1), (1, 0), (1, 0), (1, -1)]]
    configs = {F: [(9, 4, 9, 2), (12, 1, 2, 9), (3, 9, 6, 8)],
               G: [(2, 9, 9, 4), (2, 4, 9, 4), (9, 2, 13, 11)]}
    sliced = 0
    for m, settings in configs.items():
        l, mid, r = map(halves, settings)
        for i, (a, b, c, d) in enumerate(it.product(B, repeat=4)):
            if m == F:
                A, M, C, D = [t[x] for t, x in zip(signed, (a, b, c, d))]
                z = dot(mul(A, M), mul(C, D))
            else:
                z = dot(tree[0][2*a+b], tree[1][2*c+d])
            unit = dot(l[2*a+b], [dot(row, r[2*(d if m == F else c)+(c if m == F else d)]) for row in mid])
            assert unit == m >> i & 1 and z == (-1 if m == G and i == 15 else unit)
        views = []
        for x, y in it.permutations(range(4), 2):
            view = flat(m, [x, y] + sorted(set(range(4)) - {x, y}))
            assert {(0, 1), (1, 0)} <= set(zip(view[:8], view[8:]))
            clique([view[r:r+4] for r in range(0, 16, 4)], 3)
            views.append(view)
        if m == F:
            assert [rank4(v) for v in views[:3]] == [4, 4, 3]
        for u, v, phi in it.product(views, views, P):
            t = [[product_value(u[8*a+4*c+i], v[8*phi[a]+4*d+j])
                  for i, j in it.product(range(4), repeat=2)] for a, c, d in it.product(B, repeat=3)]
            clique(t, 5)
            sliced += 1
    assert sliced == 1152 and product_value(0, None) is None
    print("Gadgets | 32 signed and 32 positive entries, ranks 4/4/3, 24 triples, 1152 promised slices")


def cycles():
    # The two middle-wire values contribute independent rectangles.
    rectangles = {tuple(sum((1 << (2*i+j)) for i, j in P if a >> (2*x+i) & b >> (2*y+j) & 1)
                        for x, y in P) for a, b in it.product(range(16), repeat=2)}
    parts = {tuple(a | b for a, b in zip(u, v)) for u, v in it.product(rectangles, repeat=2)}
    targets = set()
    for mask, order in it.product((F, G, G | (1 << 15)), it.permutations(range(4))):
        target = flat(mask, order)
        targets.add(tuple(sum((target[4*i+j] or 0) << i for i in range(4)) for j in range(4)))
    tries = 0
    for half in parts:
        pre = [[] for _ in range(16)]
        for m in range(16):
            pre[sum(1 << i for i, a in enumerate(half) if a & m)].append(m)
        for pattern in targets:
            for other in it.product(*(pre[x] for x in pattern)):
                assert other not in parts
                tries += 1
    assert (len(rectangles), len(parts), len(targets), tries) == (226, 8776, 24, 2896)
    print("Cycles | 8776 halves, 24 targets including both fillings, 2896 rejected preimages")


def arms():
    for x, z in P:
        assert sum((x == i == j)*(i == j == z) for i, j in P) == (x == z)
    feasible = 0
    for p in it.permutations(range(4)):
        cells = {(2*(p[r]//2) + r//2, 2*(r%2) + p[r]%2) for r in range(4)}
        rect = set()
        for mask in range(16):
            rows = {i for i in range(4) if mask >> i & 1}
            cols = {j for j in range(4) if all((i, j) in cells for i in rows)}
            rect.add(frozenset(it.product(rows, cols)))
        if any(a | b == cells for a, b in it.product(rect, repeat=2)):
            feasible += 1
            for a, z in P:
                assert len([b for b in B if p[2*a+b]%2 == z]) == 1
    assert feasible == 12
    count = relay = split = 0
    for m0, m1 in it.product(range(16), repeat=2):
        count += 1
        mats = [{(c, w) for c, w in P if m >> (2*c+w) & 1} for m in (m0, m1)]
        if any(len({w for c, w in m}) < 2 for m in mats):
            for m in mats:
                cols = {w for c, w in m}
                if len(cols) < 2:
                    assert set(it.product({c for c, w in m}, cols)) == m
            split += 1
            continue
        for outside, active in it.product(range(4), repeat=2):
            reachable = [sum(1 << c for c in B if any((c, w) in m and outside >> w & 1 for w in B))
                         for m in mats]
            if active & reachable[1]:
                continue
            if outside:
                assert active.bit_count() <= 1
            for prefix in range(4):
                eligible = prefix & active
                assert bool(eligible & reachable[0]) == (bool(eligible) and bool(active & reachable[0]))
                relay += 1
    assert (count, split, relay) == (256, 175, 2772)
    def legal(a, b, c, e):
        return b == c == e or a == b and c == e
    colorings = 0
    for a, b, c, d, e in it.product(range(5), repeat=5):
        if legal(a, b, c, e) and legal(c, d, a, e):
            assert a == b == c == d == e
        colorings += 1
    assert colorings == 3125
    print("Centers | I2 return, 256 relay pairs, 2772 active tests, 12/24 feasible arms, 3125 colorings")


def five_cycle():
    # Each local truth table becomes a 32-bit set of strings. A word's fiber
    # is obtained by intersections, with no pruning of the outer 14^5 loop.
    target = [w for w in range(32) if w.bit_count() in {0, 3, 5}]
    assert len(target) == 12 and min((a ^ b).bit_count() for a, b in it.combinations(target, 2)) >= 2
    all32 = (1 << 32)-1
    planes = []
    for i in range(5):
        masks = []
        for gate in range(1, 15):
            m = sum(1 << z for z in range(32)
                    if gate >> (2*((z >> i) & 1) + ((z >> ((i+1)%5)) & 1)) & 1)
            masks.append((all32 ^ m, m))
        planes.append(masks)
    labels = [tuple(w >> i & 1 for i in range(5)) for w in target]
    possible = [(1 << i, (1 << ((i-1)%5)) | (1 << ((i+1)%5))) for i in range(5)]
    total = covering = 0
    for a, b, c, d, e in it.product(*planes):
        total += 1
        forced = []
        valid = 0
        for i, j, k, l, h in labels:
            fiber = a[i] & b[j] & c[k] & d[l] & e[h]
            if not fiber:
                break
            valid |= fiber
            if not fiber & (fiber-1):
                forced.append(fiber.bit_length()-1)
        else:
            covering += 1
            assert any((x ^ y) & bit and not (x ^ y) & adj and not valid >> (x ^ bit) & 1
                       for x, y in it.permutations(forced, 2) for bit, adj in possible)
    assert total == 537824 and covering == 2624
    print("Joint CI | 537824 maps, 2624 covering, 0 surviving the forced flip")


def planar():
    for a, b, u, v in it.product(B, repeat=4):
        count = sum((p == a)*(q == a ^ b)*(r == p ^ q)*(s == q)*(u == r)*(v == r ^ s)
                    for p, q, r, s in it.product(B, repeat=4))
        assert count == (u == b and v == a)
    for k in range(2, 513):
        assert 5*(k//2)-4+5*((k+1)//2)-4+4 == 5*k-4
    assert Q(1, 100)**2 + Q(2, 1000) + Q(1, 10**6) <= Q(1, 100)
    assert (Q(8, 5)-Q(4, 50)-1)**2 > Q(9, 50)
    assert Q(5*3*3, 100) < 1
    for level in range(100):
        assert sum((j+1)**2 << (level-j) for j in range(level+1)) < 12 << level
    for u, v, w, z in it.product(range(10), repeat=4):
        a, b, c, d = u*w, u*z, v*w, v*z
        assert 2*a+b+c-5*(abs(b-a)+abs(c-a)) <= 4*min(a, d)
    print("Planar | 16 swap entries, 511 zig-zag steps, 100 tree budgets, 10000 pivot squares")


def golden():
    # Work in Q[t]/(t^2+t-1), using the exact independently assigned row
    # and column factors. The two labels of each overlap are recorded.
    def prod(x, y):
        a, b = x
        u, v = y
        return (a*u+b*v, a*v+b*u-b*v)
    one, t, ct = (1, 0), (0, 1), (1, -1)
    assert prod(t, t) == ct and math.isqrt(5)**2 != 5
    entries = defaultdict(list)
    boxes = [([0, 1], [0, 1], [one, t], [one, t]),
             ([0, 2], [1, 2, 3], [ct, one], [one]*3),
             ([0, 1], [2, 4], [one]*2, [t, one]),
             ([1, 3], [2, 0], [ct, one], [one]*2),
             ([0, 4], [3, 5], [t, one], [one]*2),
             ([0, 1], [5, 6], [one]*2, [ct, one]),
             ([1, 5], [5, 1], [t, one], [one]*2)]
    for label, (rows, cols, left, right) in enumerate(boxes):
        for (i, x), (j, y) in it.product(zip(rows, left, strict=True), zip(cols, right, strict=True)):
            entries[i, j].append((label, prod(x, y)))
    assert len(entries) == 22
    assert {p for p, vs in entries.items() if len(vs) == 2} == {
        (0, 1), (0, 2), (1, 2), (1, 0), (0, 3), (0, 5), (1, 5), (1, 1)}
    for p in it.product(range(8), repeat=2):
        block = entries.get(p, [])
        assert len(block) <= 2
        assert (sum(a for _, (a, b) in block), sum(b for _, (a, b) in block)) == (int(bool(block)), 0)
        assert sum(a+Q(b, 2) for _, (a, b) in block) == int(bool(block))
    assert Q(1, 2)**2 + Q(1, 2) != 1
    print("Scalars | 7 rank-one boxes, 64 cells, 22 private-or-shared ones, 8 overlaps")


def ladders():
    # Variables are formal t_i and complements. Each occurrence uses its
    # own coordinate, also where two occurrences share an original row.
    for k in range(1, 13):
        for pin in (0, k):
            cells = defaultdict(list)
            boxes = 0
            one, half = "unit", "half"
            def token(j, sign=1):
                return half if j == pin else sign*(j+1)
            def panel(rows, cols, data):
                nonlocal boxes
                boxes += 1
                for index, val in zip(it.product(rows, cols), data, strict=True):
                    cells[index].append(val)
            def link(a, b, value):
                if a[0] == b[0]:
                    panel([a[0], ("r", boxes)], [a[1], b[1]], [value, value, one, one])
                else:
                    assert a[1] == b[1]
                    panel([a[0], b[0]], [a[1], ("c", boxes)], [value, one, value, one])
            occ = defaultdict(list)
            for j in range(k):
                a, b = 2*j, 2*j+1
                panel([a, b], [a, b], [one, token(j), token(j), token(j+1)])
                occ[j].extend([(a, b), (b, a)])
                occ[j+1].append((b, b))
            for j in range(k+1):
                row = ("active", j)
                cols = [(j, t) for t in range(len(occ[j])+2*(j == pin))]
                panel([row, ("anchor", j)], cols, [token(j, -1)]*len(cols)+[one]*len(cols))
                for pos, col in zip(occ[j], cols):
                    corner = (pos[0], col)
                    link(pos, corner, token(j, -1))
                    link(corner, (row, col), token(j))
                if j == pin:
                    for col in cols[-2:]:
                        link((row, col), ("pin", col), half)
                        link(("pin", col), ("pin", "final"), half)
            assert boxes == 8*k+5
            assert sum(len(e) == 2 for e in cells.values()) == 9*k+5
            assert all(e == [one] or e == [half, half] or (len(e) == 2 and sum(e) == 0)
                       for e in cells.values())
        t = Q(1, 2)
        for _ in range(k):
            t *= t
        assert t.denominator == 1 << (1 << k)
    print("Ladders | 24 disjoint layouts, degree and denominator checks through k=12")


def census_checks():
    cases = 0
    for q in range(4):
        for vector in it.product(B, repeat=q):
            yes = frozenset(i for i, bit in enumerate(vector) if bit)
            c = len(yes)
            for truth in range(1 << (1 << q)):
                def accepts(subset):
                    return truth >> sum(1 << i for i in subset) & 1
                flags = [j < c for j in range(q)]
                flags.extend(j < c or any(accepts(t) for t in it.combinations(yes, j)) for j in range(q+1))
                assert len(flags) == 2*q+1 and sum(flags) == 2*c+accepts(yes)
                D = 10*len(flags)
                for drift in (-1, 1):
                    tickets = sum((D+drift)*int(f) for f in flags)
                    assert abs(Q(tickets, D)-sum(flags)) <= Q(1, 10) < Q(1, 2)
                    assert round(Q(tickets, D))%2 == accepts(yes)
                cases += 1
    differences = 0
    for values in it.product(B, repeat=8):
        row, coeff = values, []
        while row:
            coeff.append(row[0])
            row = [b-a for a, b in zip(row, row[1:])]
        for i, expected in enumerate(values):
            assert sum(math.comb(i, j)*v for j, v in enumerate(coeff)) == expected
            assert abs(coeff[i]) <= 2**i
            differences += 1
    assert (cases, differences) == (2122, 2048)
    print("Census | 2122 postprocessors and answer sets, 2048 finite differences")


def oracle_checks():
    # Actual table first. For fixed probes the entire vector of unused
    # addresses must still run over one uniform Boolean cube.
    fibers = defaultdict(list)
    checked = matched = aborted = 0
    for free, raw, probe in it.product((None, 0, 1), it.product(B, repeat=3), B):
        c = raw[0] if free is not None else None
        d = raw[1] if c != probe else None
        e = raw[2] if d is not None and c != 1-probe else None
        rows = (c, d, e)
        fibers[free, probe, rows].append(tuple(a for a, v in zip(raw, rows) if v is None))

        def proof(i, addr):
            if rows[i] != addr:
                return {i} if addr == raw[i] else set()
            if i == 0:
                return set()
            if i == 1:
                return proof(0, probe)
            return proof(1, d) | proof(0, 1-probe)

        def simulate(i, a, listed):
            if i in listed or a != raw[i]:
                return False
            if i == 0:
                works = free in B
            elif i == 1:
                works = simulate(0, probe, listed) is False
            else:
                works = (any(simulate(1, j, listed) is True for j in B)
                         and simulate(0, 1-probe, listed) is False)
            return True if works else None

        for i, a in it.product(range(3), B):
            listed = proof(i, a)
            assert all(rows[j] is None for j in listed)
            assert simulate(i, a, listed) == (a == rows[i])
            matched += bool(listed)
            aborted += simulate(i, a, set()) is None
            checked += 1
    for (_, _, state), offsets in fibers.items():
        assert sorted(offsets) == list(it.product(B, repeat=state.count(None)))
    assert (checked, len(fibers), matched, aborted) == (288, 20, 88, 88)

    # Select the other k-1 rows without replacement. Check suppression
    # probabilities by direct counting, including the exact hypergeometric law.
    tests = 0
    for M in range(4, 13):
        for k in range(1, M+1):
            samples = list(it.combinations(range(1, M), k-1))
            for q in range(M):
                failed = sum(any(j <= q for j in selected) for selected in samples)
                assert len(samples)-failed == math.comb(M-1-q, k-1)
                assert Q(failed, len(samples)) <= Q(q*(k-1), M-1)
                if 3*q <= M:
                    assert Q(M-q, 2*M) >= Q(1, 3)
                tests += 1
    for k in range(1, 65):
        moment = sum(math.comb(k, j)*Q(1, 3)**j*Q(2, 3)**(k-j)*Q(1, 2)**j for j in range(k+1))
        assert moment == Q(5, 6)**k and 2**k*moment**8 < 1
    print("Oracle | 288 paths, 20 fibers, 88 aborts, %d suppression samples, 64 moments" % tests)


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Enable assertions, fatal warnings and disabled bytecode")
    assert sys.argv[1:] in ([], ["--audit-controls"])
    assert os.sched_getaffinity(0) == {1} and os.environ.get("LEAN_NUM_THREADS") == "1"
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::/")[1]
    assert int((group / "memory.max").read_text()) == 8 << 30
    assert int((group / "memory.swap.max").read_text()) == 0
    inventory()
    if sys.argv[1:]:
        audit_controls()
        return
    frozen()
    gadgets()
    cycles()
    arms()
    five_cycle()
    planar()
    golden()
    ladders()
    census_checks()
    oracle_checks()
    strict()
    print("PASS Track 113")


if __name__ == "__main__":
    main()
