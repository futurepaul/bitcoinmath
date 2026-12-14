#!/usr/bin/env python3
"""Independent Track 49 arithmetic and source checks. Add --lean after building the umbrella."""

from collections import Counter
from fractions import Fraction
from hashlib import sha1, sha256
from itertools import combinations, product
from math import comb, perm
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
MODULES = ("Track49SimplicialCeiling", "Track49DistinctnessMC", "Track49SymmetricJetsWall",
           "Track49")
SOURCES = [FRONT / (name + ".lean") for name in MODULES]
STATUS = FRONT / "TRACK49_LEAN_STATUS.md"
DOCS = [STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md"]
NS = "RhoFloor.Frontier.Track49."
ORIGINALS = {
    "SKETCH.md": "b41774ff3808a7921251b1d4c497b2213c100860",
    "WISH_PROOFS.md": "760453ffd4415f53968371398dc33085fee2e8bf",
    "probe_track49.py": "3305830b5c41f3d09f826b891729eaba97791cb2",
}
DECL = re.compile(r"^(private )?(theorem|lemma|def|abbrev) ([\w.]+)", re.M)
WRAPPER = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p",
           "MemorySwapMax=0", "taskset", "-c", "5", "env", "LEAN_NUM_THREADS=1"]
MASTER = "track49_master_capstone"


def declarations():
    for path in SOURCES:
        text = path.read_text()
        for m in DECL.finditer(text):
            yield path, text.count("\n", 0, m.start()) + 1, *m.groups()


def headlines():
    return [name for path, _, private, kind, name in declarations()
            if not private and kind == "theorem" and name != MASTER]


def lean(source):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Audit.lean"
        path.write_text(source)
        result = subprocess.run(WRAPPER + ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                              cwd=ROOT, stdout=subprocess.PIPE, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout)
        return result.stdout


def audit():
    # Read the actual imported environment, including generated names. Inspect each
    # right-associated conjunct, stopping before the final component's own body.
    names = ",\n    ".join("`" + NS + name for name in headlines())
    check = """module
public import RhoFloor.Frontier.Track49
public meta import Lean
open Lean Meta Elab Command
run_meta do
  let names := [NAMES]
  let mut ty := (← getConstInfo `RhoFloor.Frontier.Track49.track49_master_capstone).type
  for i in [:names.length] do
    let n := names[i]!
    let goal := (← getConstInfo n).type
    if i+1 < names.length then
      unless ty.isAppOfArity ``And 2 do throwError "missing conjunction"
      unless ← isDefEq (ty.getArg! 0) goal do throwError "wrong conjunct {n}"
      ty := ty.getArg! 1
    else
      unless ← isDefEq ty goal do throwError "wrong last conjunct {n}"

run_cmd do
  let env ← getEnv
  let ns := env.constants.toList.map Prod.fst |>.filter ((`RhoFloor.Frontier.Track49).isPrefixOf ·)
  for n in ns.mergeSort (fun a b => a.toString < b.toString) do
    elabCommand (← `(#print axioms $(mkIdent n)))
"""
    return lean(check.replace("NAMES", names))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def simplicial():
    # Reconstruct vertex paths, then read off triangle multiplicities from their edges.
    edges = [tuple(sorted((i, (i+1) % 16))) for i in range(16)] + [(i, i+8) for i in range(8)]
    walks = {}
    for i, j in product(range(16), repeat=2):
        path = [i]
        if 4 < (j-i) % 16 < 12:
            path.append(i ^ 8)
        while path[-1] != j:
            step = 1 if (j-path[-1]) % 16 <= 4 else -1
            path.append((path[-1]+step) % 16)
        walks[i, j] = [edges.index(tuple(sorted(e))) for e in zip(path, path[1:])]
    raw, binary = Counter(), Counter()
    for i, j, k in product(range(16), repeat=3):
        chain = Counter(walks[i, j] + walks[j, k] + walks[k, i])
        raw.update(chain)
        odd = [e for e, m in chain.items() if m % 2]
        binary.update(odd)
        assert all(m % 2 == 0 for m in Counter(v for e in odd for v in edges[e]).values())
    assert [raw[i] for i in range(24)] == [1536]*16 + [672]*8
    assert [binary[i] for i in range(24)] == [936]*16 + [588]*8
    assert sum((e+1) * raw[e] for e in raw) == sum(
        48 * (e+1) for walk in walks.values() for e in walk)
    report("All 4096 cone cycles close. Rim/chord counts are 1536/672 raw and 936/588 reduced.")

    vertices = range(6)
    pairs = list(combinations(vertices, 2))
    faces = list(combinations(vertices, 3))
    rp = [(0, 1+i, 1+(i+1) % 5) for i in range(5)]
    rp += [(1+i, 1+(i+1) % 5, 1+(i+3) % 5) for i in range(5)]

    def boundary(t):
        return sum(1 << pairs.index(e) for e in combinations(sorted(t), 2))

    cuts = {sum(1 << i for i, (a, b) in enumerate(pairs) if ((x >> a) ^ (x >> b)) & 1)
            for x in range(32)}
    # Gauge-fix the five edges from vertex zero. Each of 1024 representatives
    # accounts for 32 cochains and has the same coboundary as all its translates.
    assert len(cuts) == 32 and len({c & 31 for c in cuts}) == 32
    for complex_, expected in [(faces, (Fraction(3, 2), 0, 0)), (rp, (Fraction(0), 32, 10))]:
        columns = list(map(boundary, complex_))
        bad = sum(rank(columns + [boundary(t)]) > rank(columns) for t in faces)
        ratios = []
        for x in range(32, 1 << 15, 32):
            size = sum((x & t).bit_count() % 2 for t in columns)
            dist = min((x ^ c).bit_count() for c in cuts)
            ratios.append(Fraction(size*15, dist*len(columns)))
        assert (min(ratios), 32*ratios.count(0), bad) == expected
    report("Cut reduction covers 32768 cochains per complex. h1(K6)=3/2, h1(RP2)=0 with 10 unfillable triangles.")


def matchings(vertices):
    if not vertices:
        yield ()
        return
    i, *others = vertices
    yield from matchings(others)
    for j in others:
        for rest in matchings([k for k in others if k != j]):
            yield ((i, j),) + rest


def degree(table):
    table = table.copy()
    for b in range(len(table).bit_length()-1):
        for i in range(len(table)):
            if i >> b & 1:
                table[i] ^= table[i ^ (1 << b)]
    return max((i.bit_count() for i, val in enumerate(table) if val), default=0)


def valuation(z):
    assert z > 0
    return (z & -z).bit_length() - 1


def floor(m, w):
    return (m-1)*(w-1) + (m-1).bit_count() - 1


def distinctness():
    checked = 0
    for m, w in product(range(7), range(5)):
        if m*w > 12:
            continue
        choices = list(matchings(range(m)))
        values = []
        for x in product(range(1 << w), repeat=m):
            truth = int(len(set(x)) == m)
            values.append(truth)
            assert sum(all(x[i] == x[j] for i, j in s) for s in choices) % 2 == truth
            if m == 2 and w in (2, 3):
                assert truth == 1 - int(all((x[0] ^ x[1]) >> j & 1 == 0 for j in range(w)))
            if w == 2 and m in (3, 4):
                a, b = x[0] ^ x[1], x[1] ^ x[2]
                det = ((a & 1) * (b >> 1)) ^ ((a >> 1) * (b & 1))
                assert truth == det * (m == 3 or x[0] ^ x[1] ^ x[2] ^ x[3] == 0)
        assert sum(values) == perm(1 << w, m)
        assert degree(values) <= m//2*w <= m*w//2
        checked += len(values)
    cases = 0
    for w in range(1, 13):
        count = 1 << w
        for m in range(2, (1 << w) + 1):
            count *= (1 << w) - m + 1
            assert valuation(count) == w + m - 1 - (m-1).bit_count()
            assert floor(m, w) == m*w - valuation(2*count)
            dc = (1 << (m*w)) - 2*count
            if dc:
                assert valuation(abs(dc)) == valuation(2*count)
            else:
                assert (m, w) == (2, 1)
            cases += 1
    assert [floor(*p) for p in [(2, 2), (2, 3), (3, 2), (4, 2), (64, 12)]] == [1, 2, 2, 4, 698]
    report(f"Matching and ANF checks cover {checked} inputs. {cases} valuations pass, with floors 1/2/2/4/698.")


def jets():
    for n in range(4, 33):
        assert rank(sum(1 << i for i in t) for t in combinations(range(n), 3)) == n
        assert rank(((1 << n)-1) ^ (1 << i) for i in range(n)) == 2*(n//2)
        if n % 4 in (2, 3):
            assert n - n.bit_count() + (n-2).bit_count() - 1 == n-2
    for n in range(13):
        for x in range(1 << n):
            bits = [(x >> i) & 1 for i in range(n)]
            digits, cost = [], 0
            while bits:
                carries = []
                low = bits.pop() if len(bits) % 2 else 0
                while bits:
                    u, v = bits.pop(), bits.pop()
                    carries.append(((u ^ low) & (v ^ low)) ^ low)
                    cost += 1
                    low ^= u ^ v
                bits = carries
                digits.append(low)
            assert cost == n - n.bit_count()
            assert sum(v << i for i, v in enumerate(digits)) == x.bit_count()
            for k in range(n+1):
                z = all(bit for j, bit in enumerate(digits) if k >> j & 1)
                assert z == comb(x.bit_count(), k) % 2
    for n in range(1, 7):
        for values in product((0, 1), repeat=n+1):
            table = [values[x.bit_count()] for x in range(1 << n)]
            for x, i, j in product(range(1 << n), range(n), range(n)):
                if (x >> i ^ x >> j) & 1 == 0:
                    assert table[x ^ (1 << i)] == table[x ^ (1 << j)]
    report("Checked all symmetric tables through n=6, 8191 adder inputs through n=12 and ranks n=4..32.")


def quartics():
    # Each 64-bit integer is a truth table. Column reduction of the dual
    # alternating matrix supplies six independent linear forms.
    pairs = list(combinations(range(6), 2))
    linear = [sum(((x & mask).bit_count() % 2) << x for x in range(64)) for mask in range(64)]
    masks = [linear[1 << b] for b in range(6)]
    high = sum(1 << i for i in range(64) if i.bit_count() >= 4)
    ranks = Counter()
    for code in range(1 << 15):
        matrix, target = [0]*6, 0
        for bit, (i, j) in enumerate(pairs):
            if code >> bit & 1:
                matrix[i] |= 1 << j
                matrix[j] |= 1 << i
                target |= 1 << (63 ^ (1 << i) ^ (1 << j))
        # Store each vector together with its row in the original coordinates.
        work = [(1 << i, row) for i, row in enumerate(matrix)]
        basis = []
        while work:
            pivot = next(((u, v) for u, v in combinations(work, 2)
                          if (u[1] & v[0]).bit_count() % 2), None)
            if pivot is None:
                break
            u, v = pivot
            basis.extend((u[0], v[0]))
            work.remove(u)
            work.remove(v)
            for k, (s, t) in enumerate(work):
                for p, q in ((u, v), (v, u)):
                    if (t & p[0]).bit_count() % 2:
                        s ^= q[0]
                        t ^= q[1]
                work[k] = (s, t)
        r = len(basis)
        ranks[r] += 1
        basis.extend(u[0] for u in work)
        assert rank(basis) == 6 and rank(matrix) == r
        p, q, s = (linear[basis[i]] & linear[basis[i+1]] for i in (0, 2, 4))
        circuit = {0: 0, 2: q & s, 4: (p ^ q) & s, 6: (p ^ q) & (p ^ s)}[r]
        for i, mask in enumerate(masks):
            circuit ^= (circuit << (1 << i)) & mask
        assert (circuit & high) == target
    assert ranks == {0: 1, 2: 651, 4: 18228, 6: 13888}
    report("All 32768 quartic classes agree modulo degree 3. Rank counts are 1/651/18228/13888.")


def walsh(v):
    v = list(v)
    step = 1
    while step < len(v):
        for j in range(len(v)):
            if not j & step:
                v[j], v[j+step] = v[j]+v[j+step], v[j]-v[j+step]
        step *= 2
    return v


def duality():
    for table in product((-1, 1), repeat=8):
        w = walsh(table)
        mu = walsh(1 if x >= 0 else -1 for x in w)
        nu = [a*b for a, b in zip(table, mu)]
        assert max(map(abs, walsh(mu))) == 8
        assert abs(sum(nu)) == sum(map(abs, w))
        assert sum(nu)**2 <= 8**3
    # Two-copy test with disjoint quadratic pairs. Fix exactly k left operands
    # equal. All remaining coordinates are free in the affine parametrization.
    for m in range(1, 4):
        for k in range(m+1):
            n = 2*m
            size = 1 << (2*n-k)
            signs = []
            for z in range(size):
                x = z & ((1 << n)-1)
                y = ((z >> n) << k) | (x & ((1 << k)-1))
                signs.append((-1)**(((x & (x >> m)) ^ (y & (y >> m))).bit_count()))
            norm = Fraction(sum(map(abs, walsh(signs))), size)
            assert norm == 1 << (2*m-k) and norm**2 <= size
    # A constant two-copy function has L1=1, even when the dimension cap is large.
    assert sum(map(abs, walsh([1]*64))) == 64
    report("Walsh checks cover 256 saturated signed duals, 9 paired circuits and a constant control.")


def check_sources():
    for name, blob in ORIGINALS.items():
        data = (HERE / name).read_bytes()
        assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == blob, name
    assert set(FRONT.glob("Track49*.lean")) == set(SOURCES)
    files = SOURCES + [STATUS] + [p for p in HERE.rglob("*") if p.is_file()]
    for path in files:
        assert b"file:" + b"//" not in path.read_bytes().lower(), path
    blocked = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
               "extern ", "maxheartbeats", "maxrecdepth", "linter.")
    allowed = {"RhoFloor.Cat0TrivalentTransfers", "RhoFloor.Frontier.Track45WalshUpgrade",
               "Mathlib.Data.Fintype.CardEmbedding", "Mathlib.NumberTheory.Padics.PadicVal.Basic",
               "Mathlib.Data.Nat.Choose.Lucas", "Mathlib.Analysis.SpecialFunctions.Log.Base"}
    allowed.update("RhoFloor.Frontier." + name for name in MODULES[:-1])
    for path in SOURCES:
        text = path.read_text()
        assert len(text.splitlines()) < 4000 and text.startswith("module\n")
        assert all(s not in text.lower() for s in blocked)
        assert "@[expose] public section" in text
        assert re.findall(r"^set_option (.*)", text, re.M) == [
            "autoImplicit false", "relaxedAutoImplicit false"]
        imports = re.findall(r"^(.*?\bimport) (.*)", text, re.M)
        assert imports and all(k == "public import" and v in allowed for k, v in imports)
    cap = SOURCES[-1].read_text()
    assert f"theorem {MASTER} :\n" in cap
    assert len(headlines()) == 35 and re.findall(r"@(\w+)", cap) == headlines()
    assert cap.count("\n    (") == len(headlines())
    # Pin the audited statement as well as checking the ordered proof references.
    assert sha256(cap.encode()).hexdigest() == (
        "2d8f63f61b753a7f9b8b0ee26833ce9374b5df1a86a88803f5b0b56b66cd7664")
    report("Verified 3 original blobs, 4 clean modules and 35 capstone components.")


def check_docs():
    expected = {(p, n): name for p, n, _, _, name in declarations()}
    seen = set()
    total = 0
    for path in DOCS:
        text = path.read_text()
        anchors = re.findall(r"\[`?([\w.]+)`?\]\(([^()]+\.lean)#L(\d+)\)", text)
        assert anchors and len(anchors) == text.count("#L"), path
        for label, link, number in anchors:
            key = ((path.parent / link).resolve(), int(number))
            assert expected.get(key) == label, (path.name, label, key)
            if path == STATUS:
                seen.add(key)
            total += 1
    assert seen == set(expected)
    assert len(expected) == 167
    status = STATUS.read_text()
    for path in SOURCES:
        public = [k for p, _, pr, k, _ in declarations() if p == path and not pr]
        private = [k for p, _, pr, k, _ in declarations() if p == path and pr]
        counts = [len(path.read_text().splitlines()), public.count("theorem"), public.count("lemma"),
                  public.count("def"), public.count("abbrev"), len(public), len(private),
                  len(public) + len(private)]
        row = "| " + path.stem + " | " + " | ".join(map(str, counts)) + " |"
        assert row in status, row
    report(f"Verified {total} exact links and indexed {len(expected)} source declarations.")


def block_in_status(heading):
    return STATUS.read_text().split("## " + heading + "\n\n```text\n")[1].split("```")[0]


def check_axioms(recheck):
    transcript = block_in_status("Lean dependency transcript")
    if recheck:
        assert audit() == transcript, "fresh Lean transcript differs"
    public = {NS + name for _, _, pr, _, name in declarations() if not pr}
    assert len(public) == 67
    names, counts = [], Counter()
    for line in transcript.replace("\n ", " ").splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        assert m, line
        names.append(m[1])
        deps = tuple(m[2].split(", ")) if m[2] else ()
        assert set(deps) <= {"propext", "Classical.choice", "Quot.sound"}
        counts[deps] += 1
    assert names == sorted(set(names)) and public <= set(names)
    extra = set(names) - public
    assert len(extra) == 28
    assert all(name.rsplit(".", 1)[0] in public and name.endswith((".eq_1", "._proof_1"))
               for name in extra)
    assert sorted(counts.values()) == [2, 5, 9, 79]
    report("All 95 dependency sets pass across 67 explicit exports and 28 generated names.")


LOG = []


def report(line):
    LOG.append(line)
    print(line)


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--lean"]):
        raise SystemExit("Run without optimization flags, optionally with --lean")
    check_sources()
    simplicial()
    distinctness()
    jets()
    quartics()
    duality()
    check_docs()
    check_axioms("--lean" in sys.argv)
    assert block_in_status("Verifier transcript") == "".join(line + "\n" for line in LOG)


if __name__ == "__main__":
    main()
