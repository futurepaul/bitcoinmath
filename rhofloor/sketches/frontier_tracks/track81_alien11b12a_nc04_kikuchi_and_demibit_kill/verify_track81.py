#!/usr/bin/env python3
"""Independent exact-integer replay of the local certificates and source inventory."""
import ast
import collections
from hashlib import sha256
from itertools import combinations, permutations
import os
from pathlib import Path
import random
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/alien_hunter_11b"
HASHES = {
    "ALIEN_HUNT_11B.md": "56b60662f01a4b6a8565fe3539f91e5df9c6983f9cf992675a756ba3187e9463",
    "DOOR2_PROOFS_11B.md": "8d8dce6a473c487432c8306c82d050f7caec5f57b4f95037da0b9fb6ac8f2d56",
    "probe_alien11b.py": "1f8f2da5fab8eeacf15dd8dedce17a05fdb1627777af56bc12910af1cebf2aa5",
}
FORBIDDEN = "sorry admit axiom native_decide unsafe implemented_by extern maxHeartbeats maxRecDepth linter.".lower().split()
URI = "file:" + "//"
POINTS = range(16)
MASK = 65535
CARDS = [1, 4, 6, 4, 1]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def provenance(data):
    check({name: sha256(src).hexdigest() for name, src in data.items()} == HASHES, "Stage 1 hash")


def clean(text):
    # Strip strings, line comments and arbitrarily nested Lean comments.
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\n')
    depth = last = 0
    out = []
    for match in tokens.finditer(text):
        token = match.group()
        if not depth:
            out.append(text[last:match.start()])
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        if token == "\n":
            out.append(token)
        last = match.end()
    check(depth == 0, "comment nesting")
    return "".join(out) + text[last:]


def inventory(files):
    names, code, defs = [], [], []
    for filename, raw in files.items():
        check(len(raw.splitlines()) < 1500 and URI not in raw.lower(), filename)
        check(not any(s in raw.lower() for s in FORBIDDEN), filename)
        text = clean(raw)
        code.append(text)
        prefix = []
        for line in text.splitlines():
            line = re.sub(r"^\s*(?:@\[[^\]]+\]\s*)*", "", line)
            if line.startswith("namespace "):
                prefix.append(line.split()[1])
            if line.startswith("end ") and prefix:
                prefix.pop()
            match = re.match(r"(?:(private|public|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([\w.']+)", line)
            if not match:
                continue
            vis, kind, name = match.groups()
            if kind in ("def", "abbrev"):
                if not (filename == "Audit.lean" and name == "main"):
                    defs.append(name.split(".")[-1])
            elif vis != "private":
                check(prefix and prefix[0] == "RhoFloor.Track81", "unexpected namespace")
                names.append(".".join(prefix[1:] + [name]))
    # Declarations and recursive self-references are not clients.
    clients = set()
    for text in code:
        for chunk in re.split(r"(?m)(?=^(?:(?:private|noncomputable|protected|public)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance)\b)", text):
            body = set(re.findall(r"[\w']+", chunk))
            decl = re.match(r"(?:(?:private|noncomputable|protected|public)\s+)*(?:def|abbrev)\s+([\w.']+)", chunk)
            if decl:
                body.discard(decl.group(1).split(".")[-1])
            clients.update(body)
    unused = [d for d in defs if d not in clients]
    check(not unused, f"unused declarations {unused}")
    check(names.count("track81_master_capstone") == 1, "capstone declaration")
    names.remove("track81_master_capstone")
    cap = clean(files["Track81.lean"])
    modules = re.findall(r"public import RhoFloor.Frontier.(Track81\w+)", cap)
    check(sorted(m + ".lean" for m in modules) == sorted(set(files) - {"Track81.lean", "Audit.lean"}), "import coverage")
    check(len(names) == len(set(names)), "duplicate theorem")
    lhs, rhs = cap.split("theorem track81_master_capstone")[1].split(":=")
    claims = re.findall(r"\(type_of%\s+@([\w.']+)\)", lhs)
    refs = re.findall(r"@([\w.']+)", rhs)
    check(sorted(names) == sorted(claims) and refs == claims, "public proof coverage")
    audit = clean(files["Audit.lean"])
    for marker in ["declRangeExt.find?", "isDefEq", "getProjectionFnInfo?", "getUsedConstantsAsSet",
                   "importAll := true", "level := .private", "todo.erase", "isPrivateName", "readDir"]:
        check(marker in audit, f"audit missing {marker}")
    return len(names), len(defs)


def bit(t, x):
    return t >> x & 1


def column(mask):
    return sum(((mask & x).bit_count() % 2) << x for x in POINTS)


def translate(t, r):
    return sum(bit(t, x ^ r) << x for x in POINTS)


def degree(t):
    for stride in [1, 2, 4, 8]:
        for i in POINTS:
            if stride & i:
                t ^= bit(t, i ^ stride) << i
    return max([i.bit_count() for i in POINTS if bit(t, i)] or [0])


def faces_possible(t):
    for a, b in combinations(range(4), 2):
        mask = 2**a + 2**b
        cuts = []
        for n in POINTS:
            if n & mask:
                continue
            f = sum(bit(t, n + j) << i for i, j in enumerate([0, 2**a, 2**b, mask]))
            cuts.extend([f, 15 ^ f])
        if any(f != g and (f & g) == f for f in cuts for g in cuts):
            return False
    return True


def signed(t, x):
    return 1 - 2 * bit(t, x)


def controls(t):
    return [sum(signed(t, x) for x in POINTS if x.bit_count() == k) * (12 // c)
            for k, c in enumerate(CARDS)]


def bernstein(t, r, wide=False):
    masks = [x for x in POINTS if x.bit_count() <= 2] if wide else [0, 1, 2, 4, 8]
    polys = [controls(translate(t, r) ^ column(c)) for c in masks]
    if not wide and t in [0x1be4, 0x1ee1]:
        signs = [(6, 1)] if t == 0x1be4 else [(1, -1), (2, -1), (3, -1)]
        offset = [12] * 5
        for c, sign in signs:
            offset = [x + sign * y for x, y in zip(offset, controls(translate(column(c), r)))]
        polys.append(offset)

    def split(ps, n, depth):
        if any(min(row) * 294 >= n for row in ps) or any(max(row) * 294 <= -n for row in ps[:len(masks)]):
            return 1
        check(depth < (4 if wide else 5), f"Bernstein {t:x}/{r}")
        left, right = [], []
        for row in ps:
            triangle = [row]
            for _ in range(4):
                v = triangle[-1]
                triangle.append([x + y for x, y in zip(v, v[1:])])
            left.append([v[0] << (4-i) for i, v in enumerate(triangle)])
            right.append([v[-1] << (4-i) for i, v in enumerate(triangle)][::-1])
        return split(left, 16*n, depth+1) + split(right, 16*n, depth+1)
    return split(polys, 12, 0)


def entries(src):
    return [ast.literal_eval(line.split("⟨")[1].split("⟩")[0]) for line in src.splitlines()
            if line.startswith("  ⟨0x")]


def atlas():
    tables = entries((FRONT / "Track73Tables.lean").read_text())
    check(len(tables) == 222, "atlas size")
    maps = [[sum(bit(x, j) << i for i, j in enumerate(p)) for x in POINTS]
            for p in permutations(range(4))]
    affine = [column(i) ^ b for i in range(1, 16) for b in [0, MASK]]
    low = [column(i) for i in [0, 1, 2, 4, 8, 3, 5, 9, 6, 10, 12]]
    high = [column(i) for i in POINTS if i.bit_count() == 3]
    seen, hard, ai, resilient, exceptional, possible, nonquad = set(), {}, [], [], [], [], []

    def cut(t, a):
        return any((outside := a & ~h) and t & outside in (0, outside) for h in affine)

    forms = [0]
    for monomial in [i for i in POINTS if i.bit_count() <= 2]:
        truth = sum(1 << x for x in POINTS if x & monomial == monomial)
        forms += [a ^ truth for a in forms]
    check(len(set(forms)) == 2048, "ANF basis")
    for t, size, den, q, mu in tables:
        orbit = set()
        for lut in maps:
            p = sum(bit(t, j) << i for i, j in enumerate(lut))
            for r in POINTS:
                v = translate(p, r)
                orbit.update((v, v ^ MASK))
        check(len(orbit) == size and min(orbit) == t and not seen.intersection(orbit), "NPN")
        seen.update(orbit)
        if faces_possible(t):
            possible.append(t)
        if cut(t, MASK):
            ai.append(t)
        if t.bit_count() == 8 and degree(t) > 1:
            k = min(i.bit_count() for i in POINTS if (column(i) ^ t).bit_count() != 8)
            check(degree(t) + k <= 4, "Siegenthaler")
            if k > 1:
                resilient.append(t)
        if mu:
            nonquad.append(t)
            check(len(mu) == 16 and min(mu) >= 0 and sum(mu) > 0 and
                  all(sum(mu[x]*signed(t ^ c, x) for x in POINTS) == 0 for c in low), "quadratic dual")
        else:
            check(len(q) == 11 and den > 0 and all(sum(a*signed(t ^ c, x) for a, c in zip(q, low))
                  >= den for x in POINTS), "quadratic primal")
        if not mu or all(cut(t, a) for a in [MASK] + affine):
            continue
        hard[t] = size
        counts = [sum((a & mask) == 0 for a in forms) for mask in [t ^ MASK, t]]
        check(counts[0] in (1, 2, 4, 8) and counts[1] in (8, 16, 32, 64), "quadratic counts")
        check(all((t & a) not in (0, a) for a in affine), "fiber span")
        check(len(q) == 15 and den > 0 and sum(map(abs, q)) <= 7*den and
              sum(map(abs, q[11:])) <= 3*den and all(sum(a*signed(t ^ c, x) for a, c in zip(q, low + high))
              >= den for x in POINTS), "cubic certificate")
        if not any(degree(t & h) <= 2 for h in [MASK]+affine):
            exceptional.append(t)
    check(len(seen) == 65536 and len(hard) == 29 and sum(hard.values()) == 6592, "partition")
    check(sum(hard[t] for t in exceptional) == 512, "AL16 sizes")
    check(sum(sz for t, sz, *_ in tables if t in ai) == 10584, "affine coverage")
    check(len(ai) == 65 and not set(ai).intersection(hard), "AI")
    check(exceptional == [0x1681, 0x168b, 0x19e1], "AL16")
    check(resilient == [0x17e8, 0x1bd8, 0x1be4, 0x1ee1], "resilience")
    check(possible == [0x1ee1, 0x3cc3, 0x6996], "product zeros")
    return hard, nonquad, low


def replay(src, hard, nonquad, low):
    rows = entries(src)
    check([row[0] for row in rows] == nonquad, "all 41 dual records")
    tiers, pins, costs, base = (collections.Counter() for _ in range(4))
    for t, b, d, q, a, mu in rows:
        check(mu and all(x in POINTS for x in mu) and d > 0, "sample")
        check(all(sum(signed(t ^ c, x) for x in mu) == 0 for c in low), "dual moments")
        peak = max(abs(sum(signed(column(1 << i), x) for x in mu)) for i in range(4))
        check(peak * b == len(mu) if b else peak == 0, "dual optimum")
        if t in [0x3cc3, 0x6996]:
            continue
        check(all(c in low for c, _ in q) and all(c in low[1:] for c, _ in a), "support")
        check(sum(abs(v) for _, v in q) <= 14*d, "cost")
        for x in POINTS:
            check(sum(v*signed(t ^ c, x) for c, v in q) + sum(v*signed(c, x) for c, v in a) >= d, "margin")
        cost = sum(abs(v) for _, v in a)
        if b:
            check(cost == b*d and all(c in low[1:5] for c, _ in a), "linear optimum")
        if t in hard:
            tiers[b] += hard[t]
            base[b] += 1
            if b and len(a) == 1:
                c, v = a[0]
                check(v == b*d and all(bit(t, x) == bit(t, 0) ^ (x.bit_count() % 2)
                      for x in POINTS if not bit(c, x)), "pinned parity")
            costs[cost // d] += hard[t]
            if b:
                pins[len(a) == 1] += hard[t]
    check(base == {0:18, 1:6, 3:5}, "beta tiers")
    check(tiers == {0:4064, 1:1376, 3:1152} and pins == {True:1504, False:1024}, "tiers")
    check(costs == {1:3440, 3:3120, 5:32}, "offset census")


def sample(src):
    gates = ast.literal_eval(src.split("def gates")[1].split(":=")[1].split("def outside")[0])
    y = ast.literal_eval(src.split("def outside")[1].split(":=")[1].split("def liveMux")[0].title())
    rng = random.Random(20261108)
    check(gates == [tuple(rng.sample(range(8), 4)) for _ in range(60)] and len(y) == 60, "instance")
    check(all(any(bit(0x1be4, sum(bit(x, j) << i for i, j in enumerate(g))) != b
                  for g, b in zip(gates, y)) for x in range(256)), "sample hit")


def controls_rejected(files, data, facts):
    tests = []
    for suffix in FORBIDDEN + [URI, "lemma lost : True := trivial", "@[simp] theorem lost : True := trivial",
                               "def neverUsed : Nat := 12", "def loop : Nat := loop", "\n"*1500]:
        tests.append((inventory, (dict(files, **{"Track81.lean": files["Track81.lean"] + suffix}),)))
    cap = files["Track81.lean"]
    first = re.search(r"type_of% @([\w.]+)", cap).group(1)
    for altered in [cap.replace("@" + first, "@wrong", 1), cap.replace("public import", "--", 1),
                    cap.replace("@" + first, "@bogus")]:
        tests.append((inventory, (dict(files, **{"Track81.lean": altered}),)))
    tests.append((inventory, (dict(files, **{"Audit.lean": files["Audit.lean"].replace("isDefEq", "broken")}),)))
    tests.append((provenance, ({k:v+b"x" for k,v in data.items()},)))
    tests.append((replay, (files["Track81Records.lean"].replace("0x0369, 1,", "0x0369, 3,"), *facts)))
    tests.append((sample, (files["Track81Instance.lean"]
                           .split("def outside")[0] + "def outside := [" + ",".join(["False"]*60) + "]\ndef liveMux",)))
    tests.append((inventory, (dict(files, **{"Track81.lean": cap.replace("@" + first + ",", "@wrong,", 1)}),)))
    for test, args in tests:
        try:
            test(*args)
        except ValueError:
            continue
        raise AssertionError(f"mutation survived in {test.__name__}")
    return len(tests)


def main():
    os.sched_setaffinity(0, {0})
    data = {n:(STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    files = {p.name:p.read_text() for p in [*FRONT.glob("Track81*.lean"), HERE / "Audit.lean"]}
    for file in HERE.iterdir():
        if file.suffix in {".md", ".py", ".lean"}:
            check(URI not in file.read_text().lower(), file.name)
    tree = ast.parse(Path(__file__).read_text())
    used = {n.id for block in tree.body for n in ast.walk(block)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load) and n.id != getattr(block, "name", None)}
    check(all(f.name in used for f in tree.body if isinstance(f, ast.FunctionDef)), "unused Python function")
    n, d = inventory(files)
    print(f"PASS Core 0, Stage 1 hashes 3/3, {len(files)-1} modules plus Audit, banned raw text 0")
    print(f"PASS {n} public theorem/lemma components plus capstone, {d} definitions and abbreviations, unused 0")
    facts = atlas()
    replay(files["Track81Records.lean"], *facts)
    print("PASS NPN 222/65536, covered 193/58944, survivors 29/6592, AL16 3/512, AI-one 65")
    print("PASS 41 dual records, split 18/7/4, finite survivor optima 6/5, offsets 13/15/1")
    leaves = [bernstein(t,r) for t in facts[0] for r in POINTS]
    check(len(leaves) == 464 and max(leaves) == 7, "Bernstein leaves")
    sample(files["Track81Instance.lean"])
    print(f"PASS 464 Bernstein certificates, {sum(leaves)} leaves, max 7, unique nonlinear 0x1ee1, sample hits 0/256")
    tables = entries((FRONT / "Track73Tables.lean").read_text())
    extra = [bernstein(t, r, True) for t, *_ in tables if t not in (0x3cc3, 0x6996) for r in POINTS]
    check(len(extra) == 3520, "eleven-channel coverage")
    print(f"PASS 3520 eleven-channel certificates, {sum(extra)} leaves, max {max(extra)}")
    print(f"PASS {controls_rejected(files, data, facts)} negative controls rejected")


if __name__ == "__main__":
    main()
