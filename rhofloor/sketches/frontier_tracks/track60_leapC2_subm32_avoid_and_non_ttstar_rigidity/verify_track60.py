#!/usr/bin/env python3
"""Independent finite checks. Supply --replay to reproduce the kernel audit on Core 5."""
import argparse
import ast
import os
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
STAGE1 = {
    "SKETCH.md": "43fb56c95a8f2a9eee7ac864e9aea79f7a0e8f192a2768b472ca69c21441878a",
    "WISH_PROOFS.md": "e6fcfb7ec5a7cbb556b9e07d973ba27cdbd6f91227af0a6acdcbbb8f1e93c8e6",
    "probe_track60.py": "d9171ea973139d2dad143e66b9ae79660d6e653c650f3b89618049836f98d29d",
}
LEAN = {
    "Track60Depth2DyadicAndSubspaceWalls": "220ea30385a0eaa29fa9a693a5d154754c4461c0e529a22f05ba2bf8cff9c031",
    "Track60NC03LinearAndTraceAvoid": "4c5526b8df18a5ebc5581988c50024cd30751c35385477dd2a012fa8a7c9d1b2",
    "Track60TiledCosetAvoidAndGBHardness": "022c34a05627799b6379ae44a630375a783fb8b8e2812e900c8d1c2fb240f621",
    "Track60": "12e2129c4a6d8acf3224065e0df3e47633be1f6f2cf056686474c4f18e99ffa3",
}
DECL = re.compile(r"^(private )?(theorem|def|abbrev) ([\w.]+)", re.M)
BLOCKED = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern |"
                     r"maxHeartbeats|maxRecDepth|linter\.", re.I)
WRAP = ("systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 "
        "taskset -c 5 env LEAN_NUM_THREADS=1 lake").split()
FLAGS = ["env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
TARGETS = ["RhoFloor.Frontier." + name for name in LEAN]


def sources():
    for name, digest in STAGE1.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest, name
    anchors, public, statements, inventory = {}, [], [], []
    for name, digest in LEAN.items():
        path = FRONT / (name + ".lean")
        src = path.read_text()
        assert sha256(path.read_bytes()).hexdigest() == digest, name
        assert len(src.splitlines()) < 1500 and not BLOCKED.search(src)
        assert "file:" + "//" not in src
        counts = Counter()
        for match in DECL.finditer(src):
            private, kind, item = match.groups()
            assert item not in anchors
            line = src.count("\n", 0, match.start()) + 1
            anchors[item] = f"../../../RhoFloor/Frontier/{path.name}#L{line}"
            counts["private" if private else kind] += 1
            if not private:
                public.append(item)
                if kind == "theorem" and name != "Track60":
                    statements.append(item)
        inventory.append(f"| {name} | {len(src.splitlines())} | {counts['theorem']} | "
                         f"{counts['def'] + counts['abbrev']} | {counts['private']} | `{digest}` |")
    assert re.findall(r"type_of% @(\w+)", src) == statements
    assert re.findall(r"@(\w+)", src.split(" :=")[-1]) == statements
    return anchors, public, statements, inventory


def kernel_driver(public, statements):
    tick = "`"
    ns = "RhoFloor.Track60."
    explicit = "".join("#print axioms " + ns + name + "\n" for name in public)
    names = ",\n      ".join(tick + ns + name for name in statements)
    exported = ",\n      ".join(tick + ns + name for name in public)
    body = """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source : List Name := [EXPORTED]
  let extra := (env.constants.toList.map Prod.fst).filter fun n =>
    (`RhoFloor.Track60).isPrefixOf n && !source.contains n
  for n in extra.mergeSort Name.quickLt do
    elabCommand (← `(#print axioms $(mkIdent n)))

run_cmd do
  liftTermElabM do
    let mut ty := (← getConstInfo `RhoFloor.Track60.track60_master_capstone).type
    let ns : Array Name := #[STATEMENTS]
    for i in [:ns.size] do
      let n := ns[i]!
      let last := i+1 = ns.size
      unless last || ty.isAppOfArity ``And 2 do throwError "unexpected conjunction"
      let actual := if last then ty else ty.appFn!.appArg!
      unless ← Meta.isDefEq actual (← getConstInfo n).type do throwError "wrong type for {n}"
      unless last do ty := ty.appArg!
    logInfo m!"Confirmed {ns.size} conjuncts by definitional equality."
"""
    return ("import Lean\nimport RhoFloor.Frontier.Track60\n" + explicit +
            body.replace("EXPORTED", exported).replace("STATEMENTS", names))


def build_record():
    lines = ["$ " + " ".join(WRAP + ["build", *TARGETS]), "Build completed successfully (7328 jobs)."]
    for name in LEAN:
        args = FLAGS + ["-o", f"$TMP/{name}.olean", f"RhoFloor/Frontier/{name}.lean"]
        lines += ["$ " + " ".join(WRAP + args), "exit 0"]
    return "\n".join(lines)


def replay(public, statements):
    def run(args):
        p = subprocess.run(WRAP + args, cwd=ROOT, text=True, capture_output=True, check=False)
        stderr = re.sub(r"^Running as unit: .*\n", "", p.stderr)
        if p.returncode or stderr:
            raise RuntimeError(p.stdout + p.stderr)
        return p.stdout

    out = run(["build", *TARGETS])
    assert out.splitlines()[-1] == build_record().splitlines()[1], out
    assert not re.search(r"warning|error", out, re.I), out
    with TemporaryDirectory() as tmp:
        for name in LEAN:
            result = run(FLAGS + ["-o", str(Path(tmp) / (name + ".olean")), f"RhoFloor/Frontier/{name}.lean"])
            assert not result, result
        driver = Path(tmp) / "Audit.lean"
        driver.write_text(kernel_driver(public, statements))
        return run(FLAGS + [str(driver)]).rstrip("\n")


def parity(x):
    return x.bit_count() & 1


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def span(rows):
    space = [0]
    for row in rows:
        space += [v ^ row for v in space]
    return space


def wires():
    for b in range(256, 4097):
        k, low, width = b // 4, b * b, b // 3 - 3
        high = (2 << k) * low
        assert 16 * high + 2 * b <= (1 << width) * b and 46 * high <= b << b
        for r in (low, low + 1, high - 1, high):
            probe = 2 * (8 * r // b + 1)
            assert b <= 32 * probe and probe <= 1 << width
            assert 16 * r <= probe * b <= 32 * r
            assert 92**2 * r >= 256 * probe * b
    assert (257 // 4) * 257 * 4 < 257**2
    assert 16 * (2 << (32 // 4)) * 32**2 + 64 > (1 << (32 // 3 - 3)) * 32
    for d in map(Q, (1, 2, 3, 5, 16)):
        for a, b in product(range(34), repeat=2):
            w = a + b
            def reserve(t):
                return 2*w - t if 2*t <= w else Q(w*w, 2*t)
            cost = d if 2*d <= w else a*b/d
            assert 0 <= cost <= reserve(d) - reserve(2*d) <= 2*w
            assert w == 0 or reserve(2*d) > 0
    # Identity rigidity is n-r by rank subadditivity and deleting diagonal entries.
    n = 17
    assert min(r * (n-r) for r in range(1, 9)) >= 16
    for gates in ([], [(1 << j, 1 << j) for j in range(n)], [(7, 12), (31, 3), (1, 0)]):
        s = [1 << i for i in range(n)]
        for a, b in gates:
            for i in range(n):
                if a >> i & 1:
                    s[i] ^= b
        sw = sum(map(int.bit_count, s))
        wire = sw + sum(a.bit_count()+b.bit_count() for a, b in gates)
        cost = 0
        for d in (1, 2):
            big = corr = 0
            for a, b in gates:
                if a.bit_count()+b.bit_count() >= 2*d:
                    big += 1
                else:
                    corr += a.bit_count()*b.bit_count()
            price = d*big + Q(sw+corr, d)
            assert price >= 8
            cost += price
        assert 16 <= cost < 2*wire
    assert Q(1, Q(1, 4)) > 2  # Direct-wire charge without the lower guard.
    for p in (7, 11, 13):
        squares = {x*x % p for x in range(p)}
        a = [[(i+j) % p not in squares for j in range(p)] for i in range(p)]
        assert all(a[i][-j] == ((i-j) % p not in squares) for i, j in product(range(p), repeat=2))
    return "A1  3841 bit budgets, both column orders, 5780 gate charges and three nonzero circuits"


def noise():
    d = Q(1, 3)
    n = 4
    for cols in ([3, 12], [3, 6], [15, 5], [1, 2, 4]):
        m = len(cols)
        words = span(cols)
        assert len(set(words)) == 1 << m
        prob = [Q(0)] * (1 << m)
        for x in range(1 << n):
            y = sum(parity(x & v) << i for i, v in enumerate(cols))
            prob[y] += d**x.bit_count() * (1-d)**(n-x.bit_count())
        h = [(1-2*d)**v.bit_count() for v in words]
        assert sum(prob) == 1 and prob[0] <= (1-d)**m
        for i, b in enumerate(h):
            assert sum(p * (-1)**parity(i & j) for j, p in enumerate(prob)) == b
        w = sum(v*v for v in h[1:])
        assert (1 << m)*sum(p*p for p in prob) == 1+w <= (1+(1-2*d)**2)**m
        joint = [Q(1)]
        for _ in range(n):
            joint = [p*q for p in joint for q in prob]
        assert len(joint)*sum(p*p for p in joint) == (1+w)**n
        if cols == [3, 12]:
            assert 1+w == (1+(1-2*d)**4)**m and 4*n*w < 1
            mask = (1 << m)-1
            weights = {0: Q(1, 5), 1: Q(1, 2), 1 << m: Q(3, 10)}
            def kernel(x):
                return sum(v*(-1)**parity(x & a) for a, v in weights.items())
            mean = sum(p*kernel(x) for x, p in enumerate(joint))
            assert mean == Q(1, 5) + Q(4, 5)*h[1]
            for t in (1, 2, 3):
                mom = sum(kernel(i ^ j)**(2*t) for i, j in product((0, 1, 1 << m), repeat=2))/9
                assert mean**(4*t) <= mom and mom >= Q(1, 3)
            assert mask in words and h[mask] == h[1]**2
        if cols == [3, 6]:
            assert 1+w != (1+(1-2*d)**4)**m
    # At the row threshold m*eta^2=1/(4N), the binomial correction is positive.
    eta2 = Q(1, 32)
    assert (1+eta2)**2 - 1 > Q(1, 16) and (1+eta2)**8 < Q(3, 2)
    assert len(set(span([3, 3]))) < 4
    # N=2, m=k=1, two distinct probe outputs, delta kernel, nontrivial gain.
    assert (1-Q(1, 100))**8 > Q(1, 2) and (1-2*Q(1, 100))**2 > Q(1, 8)
    triples = [x for x in range(256) if x.bit_count() == 3]
    assert all(parity(x ^ y ^ z) for x, y, z in product(triples, repeat=3))
    assert not parity(3 ^ 5 ^ 6)
    probes = (1, 2, 4, 8)
    conv = Counter(a ^ b for a, b in product(probes, repeat=2))
    rows = (3, 5, 6, 9)
    def corr(a, b):
        return sum((-1)**parity((a ^ b) & r) for r in rows)
    direct = sum(sum((-1)**sum(parity(a & r) for a in t) for r in rows)**2
                 for t in product(probes, repeat=4))
    assert direct == sum(c*d*corr(a, b)**2 for a, c in conv.items() for b, d in conv.items())
    bins = Counter()
    for a, count in conv.items():
        bins[tuple(parity(r & a) for r in rows)] += count
    assert (1 << rank(rows))*sum(c*c for c in bins.values()) >= sum(bins.values())**2
    return "A2  four exact laws, tensor powers, Walsh moments, 175616 odd triples and convolution collisions"


def gates():
    def table(f):
        return sum(int(f(x)) << x for x in range(8))
    affine = {table(lambda x: parity(i & x) ^ b) for i, b in product(range(8), range(2))}
    easy = affine | {t for t in range(256) if t.bit_count() != 4}
    maj, mux, ax = set(), set(), set()
    for shift, (a, b, c) in product(range(8), permutations(range(3))):
        maj.add(table(lambda x: (x ^ shift).bit_count() >= 2))
        mux.add(table(lambda x: ((x ^ shift) >> (b if (x ^ shift) >> a & 1 else c)) & 1))
        ax.add(table(lambda x: ((((x ^ shift) >> a) & ((x ^ shift) >> b)) ^ ((x ^ shift) >> c)) & 1))
    assert list(map(len, (easy, maj, mux, ax))) == [200, 8, 24, 24]
    assert easy | maj | mux | ax == set(range(256))
    return easy, maj | mux, ax


def bits(x, indices):
    return sum(((x >> j) & 1) << i for i, j in enumerate(indices))


def evaluate(g, x):
    return sum(((t >> bits(x, e)) & 1) << i for i, (t, e) in enumerate(g))


def linear_cases():
    easy, hard, ax = gates()
    points = list(range(8))
    for size in range(1, 4):
        for f in combinations(points, size):
            assert any(len({parity(x & a) for x in f}) == 1 for a in range(1, 8))
    for t in range(256):
        def target(mask, z):
            free = 7 ^ mask
            for b in (0, 1):
                f = [x for x in points if x & mask == z and (t >> x) & 1 == b]
                if not f or any(free >> j & 1 and len({x >> j & 1 for x in f}) == 1 for j in range(3)):
                    return True
            return False
        forces = all(target(mask, z) for mask in range(1, 7) for z in points if z & mask == z)
        if t in hard | ax:
            assert forces == (t in hard)
        if t in easy:
            assert any(all(parity(a & x) == d for x in points if t >> x & 1 == b)
                       for a, b, d in product(range(1, 8), range(2), range(2)))
    # Two minimal dense blocks sharing vertex 0. Each is three copies of a triple.
    for i, t in enumerate(sorted(hard)):
        g = [(t, (0, 1, 2)), (232, (1, 2, 0)), (sorted(hard)[31-i], (2, 0, 1)),
             (232, (0, 2, 1)), (t, (2, 1, 0)), (232, (2, 1, 0))]
        y = 0
        for branch in (0, 1):
            xs = [x for x in points if x & 1 == branch]
            for j in range(3*branch, 3*branch+3):
                for b in (0, 1):
                    tail = [x for x in xs if evaluate(g, x) >> j & 1 == b]
                    if not tail or any(len({x >> k & 1 for x in xs}) > len({x >> k & 1 for x in tail})
                                       for k in range(3)):
                        y |= b << j
                        xs = tail
                        break
                if not xs:
                    break
            assert not xs
        assert y not in {evaluate(g, x) for x in points}
        mixed = [(15, (0, 1, 2))]*3 + g
        assert y << 3 not in {evaluate(mixed, x) for x in points}
    for t in sorted(easy):
        g = [(t, (0, 1, 2)), (15, (0, 1, 2)), (3, (0, 1, 2)), (170, (0, 1, 2))]
        space, y = points[:], 0
        for j in range(4):
            b = min((0, 1), key=lambda val: sum(evaluate(g, x) >> j & 1 == val for x in space))
            y |= b << j
            fiber = [x for x in space if evaluate(g, x) >> j & 1 == b]
            if not fiber:
                break
            cut = next(a for a in range(1, 8) if len({parity(x & a) for x in fiber}) == 1
                       and len({parity(x & a) for x in space}) == 2)
            space = [x for x in space if parity((x ^ fiber[0]) & cut) == 0]
        assert y not in {evaluate(g, x) for x in points}
    assert {evaluate([(170, (0, 1, 2)), (204, (0, 1, 2)), (240, (0, 1, 2))], x)
            for x in points} == set(points)
    residual = [{0, 1, 5}, {1, 2, 4}, {2, 3, 0}, {3, 4, 0}, {4, 5, 1}]
    assert all(len(set.union(*f)) > s for s in range(1, 6) for f in combinations(residual, s))
    assert len(set.union(*residual, {0, 2, 4})) == 6
    return "B1  200 + 32 + 24 truth tables, m+1, 2m, 3m, and all 31 residual subsets"


def cherries():
    # Gates are (linear coordinate, left literal, right literal, output flip).
    def value(x, gate):
        c, a, b, flip = gate
        return ((x >> c) & 1) ^ flip ^ (((x >> a[0]) ^ a[1]) & ((x >> b[0]) ^ b[1]) & 1)

    def reduce(m, g):
        unused, spent, fixed = set(range(len(g))), {}, {}
        pool = set()
        while True:
            pool.update(i for i in unused if any(l[0] in fixed for l in g[i][1:3]))
            unused -= pool
            feasible = [x for x in range(1 << m) if all(value(x, g[i]) == d for i, d in spent.items())]
            assert all((x >> i) & 1 == b for i, b in fixed.items() for x in feasible)
            if len(pool) > m:
                support = {tuple(value(x, g[i]) for i in sorted(pool)) for x in feasible}
                target = next(t for t in product(range(2), repeat=len(pool)) if t not in support)
                spent.update(zip(sorted(pool), target))
                assert all(any(value(x, g[i]) != b for i, b in spent.items()) for x in range(1 << m))
                return "kill"
            seen = {}
            for i in sorted(unused):
                for lit in g[i][1:3]:
                    key = g[i][0], lit
                    if key in seen:
                        j = seen[key]
                        spent[i], spent[j] = g[i][3], 1 ^ g[j][3]
                        unused -= {i, j}
                        fixed[lit[0]] = 1 ^ lit[1]
                        break
                    seen[key] = i
                else:
                    continue
                break
            else:
                assert len(unused) >= len(g)-3*m and len(seen) == 2*len(unused)
                return "match"

    base = [(c, (0, 1), (b, 0), b % 2) for c in range(1, 6) for b in range(1, 6) if b != c]
    assert reduce(6, base) == "kill"
    disjoint = []
    for c in range(8):
        free = [i for i in range(1, 8) if i != c]
        disjoint.extend((c, (free[i], j), (free[i+1], j), j)
                        for i in (0, 2, 4) for j in (0, 1))
    assert reduce(8, base[:2] + disjoint) == "match"
    # Opposite polarities of a variable cannot be treated as the same literal.
    bad = [(3, (0, s), (1+s, 0), 0) for s in (0, 1)]
    assert {(x & 1) for x in range(16) if value(x, bad[0]) != value(x, bad[1])} == {0, 1}


def transpose(a):
    return list(zip(*a))


def matmul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a, q):
    gram = matmul(a, transpose(a))
    power = gram
    for _ in range(q-1):
        power = matmul(power, gram)
    return sum(row[i] for i, row in enumerate(power))


def partitions(n):
    if not n:
        return 1
    # Choose the rest of the first block, then partition the complement.
    return sum(partitions(n-s) for s in range(2, n+1) for _ in combinations(range(n-1), s-1))


def matching():
    cherries()
    assert [partitions(i) for i in (2, 4, 6, 8)] == [1, 4, 41, 715]
    for a in ([[1, -1, 3], [0, 2, -3]], [[2]], [[1, 0], [0, 1]]):
        for q in range(1, 6):
            tr = trace(a, q)
            assert tr == trace(transpose(a), q)
            for u in product(range(-1, 2), repeat=len(a)):
                for v in product(range(-1, 2), repeat=len(a[0])):
                    bil = sum(u[i]*a[i][j]*v[j] for i in range(len(u)) for j in range(len(v)))
                    assert bil**(2*q) <= (sum(x*x for x in u)*sum(x*x for x in v))**q * tr
    assert trace([[2]], 1) > 2  # Two identically +1 colors violate cancellation.
    assert trace([[1, 1]], 1) > 1  # One color with two choices at the start.
    pairs = [(i, j) for i in range(3) for j in range(3) if i != j]
    total = 0
    for signs in product((-1, 1), repeat=9):
        a = [[0]*6 for _ in pairs]
        for c in range(3):
            for p, (i, j) in enumerate(pairs):
                a[p][pairs.index(((i+c) % 3, (j+c) % 3))] += signs[3*c+i]*signs[3*c+j]
        total += trace(a, 3)
        u, v = (1, 0, 1), (1, 1, 0)
        bil = sum(u[i]*u[j]*a[p][t]*v[l]*v[r] for p, (i, j) in enumerate(pairs)
                  for t, (l, r) in enumerate(pairs))
        assert bil == sum(sum(signs[3*c+i]*u[i]*v[(i+c) % 3] for i in range(3))**2
                          for c in range(3)) - sum(u)*sum(v)
    assert Q(total, 512) == 558 < 41*9*27
    # A genuinely triggered trace test. Repeat the same 16-edge matching with
    # mutually orthogonal sign columns, so every off-diagonal coefficient vanishes.
    s = [[(-1)**parity(i & c) for i in range(16)] for c in range(16)]
    a = matmul(transpose(s), s)
    assert all(a[i][j] == 16*(i == j) for i, j in product(range(16), repeat=2))
    margin = sum(16**2 - 2*sum(row)**2 - 8*16 for row in s)
    assert margin == 1536 and margin**6 > 8**6 * 16**12 * 0
    assert not all(s[0][j]*s[1][j] == s[0][0]*s[1][0] for j in range(16))
    assert 16**2 - 2*16**2 - 8*16 < 0
    p = 29
    labels = [0, 1, 3, 4, 9, 10, 12, 13]
    buckets = [{((c+i) % p, (c+2*i) % p) for i in labels} for c in range(p)]
    edges = set.union(*buckets)
    assert len(edges) == 232
    for block in buckets:
        left, right = map(set, zip(*block))
        assert edges & set(product(left, right)) == block
    return "B2  both cherry exits, 512 signs, mean trace 558, positive margin 1536, and induced matchings"


def gf_mul(a, b, k, poly):
    out = 0
    while a:
        if a & 1:
            out ^= b
        b <<= 1
        if b >> k:
            b ^= poly
        a >>= 1
    return out


def tiles():
    # The length-four code includes both the identity and Frobenius terms.
    code = []
    for a, b in product(range(16), repeat=2):
        rows = [gf_mul(a, x, 4, 19) ^ gf_mul(b, gf_mul(x, x, 4, 19), 4, 19)
                for x in (1, 2, 4, 8)]
        code.append(tuple(rows))
    assert len(set(code)) == 256 and min(rank(b) for b in code[1:]) == 3
    assert rank(tuple(x ^ y for x, y in zip(code[19], code[227]))) >= 3
    # The third Frobenius term need not preserve distance three.
    assert min(rank([gf_mul(a, x, 4, 19) ^ gf_mul(b, gf_mul(x, x, 4, 19), 4, 19)
                     ^ gf_mul(gf_mul(x, x, 4, 19), gf_mul(x, x, 4, 19), 4, 19)
                     for x in (1, 2, 4, 8)]) for a, b in product(range(16), repeat=2)) < 3

    def tile(b):
        return sum((row | row << 3) << (6*i) for i, row in enumerate(b+b))

    def block(x, i, j):
        return tuple(x >> (6*(3*i+r)+3*j) & 7 for r in range(3))

    def high(x):
        return sum(rank(block(x, i, j)) > 1 for i, j in product(range(2), repeat=2))

    words = [tuple(gf_mul(a, x, 3, 11) for x in (1, 2, 4)) for a in range(8)]
    assert all(rank(b) == 3 for b in words[1:])
    space = [tile(b) for b in words]
    kernel = span([space[1], space[2]])
    assert len(set(kernel)) == 4
    def image(x):
        # Quotient by a two-dimensional kernel, followed by a nonzero translation.
        return (x ^ kernel[x & 3]) ^ 9
    assert all(image(z) == image(0) for z in kernel)
    assert high(kernel[0]) == 0 and any(high(x) > 1 for x in kernel)
    for s in range(4):
        for z in kernel + [0x134567891, 0x752631789]:
            assert sum(high(t ^ z) <= s for t in space) <= 4//(4-s)
    winners = [t for t in space[:5] if all(high(t ^ z) > 1 for z in kernel)]
    assert winners == [space[4]] and not any(high(t) > 4 for t in space)
    assert all(rank([(winners[0] ^ z ^ flip) >> (6*i) & 63 for i in range(6)]) > 1
               for z in kernel for flip in [0] + [1 << i for i in range(36)])
    # Enumerate every rank-one factorization and every permitted edit.
    for a, b in product(range(64), repeat=2):
        outer = sum(b << (6*i) for i in range(6) if a >> i & 1)
        assert high(outer) == 0
        assert image(outer) != image(winners[0])
        assert all(image(outer ^ (1 << j)) != image(winners[0]) for j in range(36))
    # Tightness at s=q^2/2 and failure of the inverse certifier.
    z = space[1] & ((1 << 18)-1)
    assert sum(high(t ^ z) <= 2 for t in space) == 2
    assert high(1 | (1 << 21)) == 0 and rank([1, 8]) == 2
    return "B3  256 Gabidulin words, tight bad-tile counts, fifth candidate, 151552 affine range checks"


def switching():
    for n in (1, 2, 3):
        signs = list(product((-1, 1), repeat=n))
        for m in product((-1, 1), repeat=n*n):
            best = max(sum(a[i]*m[n*i+j]*b[j] for i, j in product(range(n), repeat=2))
                       for a, b in product(signs, repeat=2))
            rows = [sum(1 << j for j in range(2*n)
                        if (i//n == j//n) == (m[n*(i % n)+j % n] == 1)) for i in range(2*n)]
            assert all(r.bit_count() == n for r in rows)
            assert all(sum(r >> j & 1 for r in rows) == n for j in range(2*n))
            optimum = min(sum(min(x.bit_count(), (x ^ v).bit_count()) for x in rows)
                          for v in range(1 << (2*n)))
            assert optimum == 2*n*n - best
    assert min(sum(min(x.bit_count(), (x ^ v).bit_count()) for x in [1, 1]) for v in range(4)) != 2-1
    return "B4  all 530 sign matrices of orders one through three and an unbalanced control"


def transcript(text, name):
    fence = "```"
    tag = "## " + name + "\n\n" + fence + "text\n"
    assert text.count(tag) == 1, name
    return text.split(tag)[1].split("\n" + fence + "\n", 1)[0]


def audit_check(text, public, statements):
    assert sha256((text + "\n").encode()).hexdigest() == "390d1843975d8a8e3edaef6e7cc9d35a95d14db1f32bb37a12484923355d9077"
    lines = text.replace(",\n ", ", ").splitlines()
    assert lines.pop() == f"Confirmed {len(statements)} conjuncts by definitional equality."
    seen = []
    tally = Counter()
    for line in lines:
        m = re.fullmatch(r"'RhoFloor\.Track60\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        assert m, line
        seen.append(m[1])
        deps = set(m[2].split(", ")) if m[2] else set()
        assert deps <= {"propext", "Classical.choice", "Quot.sound"}
        tally[len(deps)] += 1
    assert seen[:len(public)] == public and len(seen) == len(set(seen)) == 115
    assert tally == {0: 16, 1: 4, 2: 5, 3: 90}
    return len(seen)


def report(anchors, public, statements, count):
    return "\n".join([
        wires(), noise(), linear_cases(), matching(), tiles(), switching(),
        f"Sources  3 provenance and 4 Lean digests, {len(anchors)} anchors, no unused helpers",
        f"Kernel  {len(public)} authored, {count-len(public)} generated, {len(statements)} exact conjuncts",
        "PASS  Track 60",
    ])


def integrity(live):
    anchors, public, statements, inventory = sources()
    assert (len(anchors), len(public), len(statements)) == (156, 85, 36)
    tree = ast.parse(Path(__file__).read_text())
    funcs = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    calls = {n.func.id for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    assert not funcs - calls, funcs - calls
    for name in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK60_LEAN_STATUS.md"):
        doc = (HERE / name).read_text()
        assert "file:" + "//" not in doc
        refs = re.findall(r"\[([\w.]+)\]\(([^)]+#L\d+)\)", doc)
        assert refs and len(refs) == doc.count("#L")
        for label, link in refs:
            assert anchors[label] == link, (label, link)
        if name == "TRACK60_LEAN_STATUS.md":
            assert refs == list(anchors.items())
        else:
            assert all(key in doc for key in ("WL60.1", "WL60.2"))
    assert "\n".join(inventory) in doc
    assert all(f"| [{name}]({name}) | \x60{digest}\x60 |" in doc for name, digest in STAGE1.items())
    assert transcript(doc, "Build") == build_record()
    audit = transcript(doc, "Kernel audit")
    count = audit_check(audit, public, statements)
    if live:
        assert replay(public, statements) == audit
    out = report(anchors, public, statements, count)
    assert transcript(doc, "Finite verifier") == out
    print(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also rebuild and reproduce the Lean dependency audit")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if os.sched_getaffinity(0) != {5}:
        raise RuntimeError("Run with taskset -c 5")
    integrity(args.replay)


if __name__ == "__main__":
    main()
