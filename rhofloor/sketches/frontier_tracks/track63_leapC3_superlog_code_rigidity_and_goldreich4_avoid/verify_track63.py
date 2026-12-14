#!/usr/bin/env python3
"""Independent Track 63 witnesses, source checks and optional Lean replay."""
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
STATUS = HERE / "TRACK63_LEAN_STATUS.md"
PREFIX = "RhoFloor.Track63."
CAP = "systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1".split()
FLAGS = "lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true".split()
SOURCE = {
    "SKETCH.md": "d5f609e7c3c0cda0506b3260641a33b71ac70e91840335b1ae42dc51d44c2e42",
    "WISH_PROOFS.md": "5b158a9d1c7cb37c1ef84684bc4afdda0755ac89b4f7edceee8d69bce22b358c",
    "probe_track63.py": "99d8b37f9f1dadd56cbae48411075c292c182cd6b7c019ab6d4fb2d200400f1b",
}
MODULES = {
    "Track63SwappedSumAndMacWilliamsRigidity": "b549e4c57234b404e508e035d747da0dae08765534e47de24340501e2e36093f",
    "Track63FourierTruncAndNormTraceAvoid": "5cb925566cc6d30c00541cd2f7d2a92fa527d59cf16ac026711f0753e850c753",
    "Track63SuperlogCosetQuotientAvoid": "3b125e8819161efa30ee9ba6c58e9f0a90a50fcfe8712432369688453a2efda8",
    "Track63": "cdd1007a012fb2f3c890ed6f6e3c4515b94e1ef93d7045f0261a089f0d9f89ae",
}
PINS = {
    "Audit": "8d024184d92bd250a08de4330bab04c6b64d8b8f965964a7a451fc5915763c42",
    "Full audit": "8a23c5eddf9772156f467677811e04f820d94282f1cf8472351af5be7126755a",
    "Verifier": "abe196058413a689e747d93675bb8502bf2f340580af091bd18158e878f563a9",
}
DECL = re.compile(r"^(private )?(?:noncomputable )?(theorem|def|abbrev|structure) ([\w.]+)")
BAN = re.compile(r"sorry|admit|axiom |native_decide|unsafe|implemented_by|extern |maxHeartbeats|maxRecDepth|linter\.", re.I)


def digest(data):
    return sha256(data).hexdigest()


def inventory():
    rows = []
    assert {p.stem for p in FRONT.glob("Track63*.lean")} == MODULES.keys()
    for mod, pin in MODULES.items():
        data = (FRONT / (mod + ".lean")).read_bytes()
        assert digest(data) == pin and data.endswith(b"\n"), mod
        src = data.decode()
        assert not BAN.search(src) and "Track60" not in src and src.count("\n") < 1500
        for line, text in enumerate(src.splitlines(), 1):
            if m := DECL.match(text):
                private, kind, name = m.groups()
                rows.append((mod, line, "private" if private else "public", kind, name))
    thms = [n for mod, _, vis, k, n in rows if vis == "public" and k == "theorem" and mod != "Track63"]
    assert re.findall(r"type_of% @([\w.]+)", src) == thms
    assert re.findall(r"@([\w.]+)", src.split(":=")[-1]) == thms
    assert len({r[-1] for r in rows}) == len(rows)
    return rows, thms


def lean_driver(rows, thms):
    names = [n for _, _, vis, _, n in rows if vis == "public"]
    ns = lambda xs: ",\n    ".join("`" + PREFIX + x for x in xs)
    return """import Lean
import RhoFloor.Frontier.Track63
open Lean Elab Command
run_cmd do
  let listed : Array Name := #[""" + ns(names) + """]
  let extras := (← getEnv).constants.toList.map Prod.fst |>.filter fun n =>
    (`RhoFloor.Track63).isPrefixOf n && !listed.contains n
  for n in listed.toList ++ extras.mergeSort Name.quickLt do
    elabCommand (← `(#print axioms $(mkIdent n)))
run_cmd do
  liftTermElabM do
    let names : Array Name := #[""" + ns(thms) + """]
    let mut t := (← getConstInfo `RhoFloor.Track63.track63_master_capstone).type
    for i in [:names.size] do
      let last := i+1 == names.size
      unless last || t.isAppOfArity ``And 2 do throwError "missing conjunct {i}"
      let entry := if last then t else t.appFn!.appArg!
      let n := names[i]!
      unless ← Meta.isDefEq entry (← getConstInfo n).type do throwError "mismatch at {n}"
      if !last then t := t.appArg!
    IO.println s!"isDefEq passed for {names.size} complete component theorem types."
"""


def replay(rows, thms):
    def run(args):
        p = subprocess.run(CAP + args, cwd=ROOT, text=True, capture_output=True, check=False)
        if p.returncode or "warning:" in p.stdout + p.stderr:
            raise RuntimeError(p.stdout + p.stderr)
        return p.stdout

    mods = ["RhoFloor.Frontier." + m for m in MODULES]
    assert "Build completed successfully" in run(["lake", "build", *mods])
    with tempfile.TemporaryDirectory() as tmp:
        for mod in MODULES:
            assert run(FLAGS + ["-o", str(Path(tmp) / (mod + ".olean")),
                                "RhoFloor/Frontier/" + mod + ".lean"]) == ""
        driver = Path(tmp) / "Check63.lean"
        driver.write_text(lean_driver(rows, thms))
        audit = run(FLAGS + [str(driver)])
    full = run(["lake", "env", "lean", "--run", "scripts/Axioms.lean", *mods])
    return audit, full


def character(x):
    return 1 - 2 * (x.bit_count() % 2)


def xor_all(values):
    result = 0
    for value in values:
        result ^= value
    return result


def span(basis):
    return {xor_all(v for i, v in enumerate(basis) if mask >> i & 1)
            for mask in range(1 << len(basis))}


def walsh_and_balls():
    code = span([0b11010, 0b00111, 0b10101])
    dual = {x for x in range(32) if all(character(x & y) == 1 for y in code)}
    assert len(code) == 8 and len(dual) == 4
    for w in range(6):
        sphere = [i for i in range(32) if i.bit_count() == w]
        freq = {v: Q(sum(character(v & x) for x in sphere), len(sphere)) for v in code}
        total = sum(f * f for f in freq.values())
        collisions = sum((x ^ y) in dual for x in sphere for y in sphere)
        assert total == Q(len(code) * collisions, len(sphere)**2) >= Q(8, comb(5, w))
        if w == 1:
            assert total != Q(collisions, len(sphere)**2)
    for w in product(range(4), repeat=4):
        if not sum(w):
            continue
        a, *rest = (Q(i, sum(w)) for i in w)
        c = (Q(1, 2), -Q(2, 3), Q(1, 7))
        gamma = max(map(abs, c))
        b = a + sum(x*y for x, y in zip(rest, c, strict=True))
        for cp in (Q(1, 64), Q(3, 4)):
            denom = max(cp, a*a + sum(x*x for x in rest))
            assert b**4 / denom <= 8 + 8 * min(gamma**4/cp, gamma**2*sum(x*x for x in c))
    # Two basis directions and zero as row labels, both directions used.
    probes = [p for p in product(range(3), repeat=4) if 1 in p and 2 in p]

    def syndromes(rows):
        balls = []
        for p in probes:
            center = sum(xor_all(t for j, t in enumerate(p) if row >> j & 1) << (2*i)
                         for i, row in enumerate(rows))
            balls.append({center ^ (v << (2*i)) for i in range(4) for v in (0, 1, 2)})
        assert all(len(b) == 9 for b in balls)
        return balls, Q(len(balls)**2, sum(len(b & c) for b in balls for c in balls))

    balls, ratio = syndromes([1, 2, 4, 8])
    assert ratio > 1 and not all(0 in b for b in balls)
    sparse, weak = syndromes([0, 2, 0, 0])
    assert weak <= 1 and all(0 in b for b in sparse)
    assert (Q(7, 8)**64)**4 * 2**64 > 1 and Q(1, 8)*64 == 8
    assert Q(1, 2)**(64*4)*2**64 < 1
    return f"A1  6 spheres, 510 ceiling tests, ball ratios {ratio} and {weak}, fake rank on I8"


def swapped():
    n = 16
    # Fifteen nonzero Walsh rows and one bent function.
    rows = [sum(((i & j).bit_count() & 1) << j for j in range(n)) for i in range(1, n)]
    rows.append(sum(((j & 3 == 3) ^ (j & 12 == 12)) << j for j in range(n)))
    bias = lambda row: 1 - Q(2*row.bit_count(), n)
    eps = max(abs(bias(xor_all(S))) for size in (1, 2) for S in combinations(rows, size))
    assert eps == Q(1, 4) < abs(bias(0))
    probes = Counter(sum(((row >> a ^ row >> b) & 1) << i for i, row in enumerate(rows))
                     for a, b in product(range(n), repeat=2))
    for m in (1, 2):
        left = sum(u*v*bias(a ^ b)**(2*m) for a, u in probes.items()
                   for b, v in probes.items()) / n**4
        right = sum(bias(xor_all(t))**4 for t in product(rows, repeat=2*m)) / n**(2*m)
        assert left == right
        if m == 1:
            assert right <= Q(2, n) + eps**4 and eps**4 <= Q(2, n)
        else:
            assert any(xor_all(t) == 0 for t in combinations(rows, 4))  # distance guard matters
    delta = Q(1, 32)
    assert 2**2 * Q(2, n) < (1 - 2*delta)**8
    assert 2**2 * Q(2, n) >= (1 - 2*Q(1, 8))**8
    exact = min(sum(min(row.bit_count(), (row ^ v).bit_count()) for row in rows)
                for v in range(2**n))
    assert delta*n*n < exact
    weights = [16, 12] + [0]*14
    avg = [1 - Q(2*w, n) for w in weights]
    assert sum(x*x for x in avg)/n >= (sum(avg)/n)**2
    assert sum(x**3 for x in (-1, 0)) * Q(1, 2) < (-Q(1, 2))**3
    # Doubled binary words and a complete regular walk (P=J).
    for word in range(1, 8):
        s = [(-1)**(word >> i & 1) for i in range(3)] + [1]*3
        b = Q(sum(s), 6)
        assert 0 <= b <= Q(2, 3)
        walk = Q(sum(x*y*z for x, y, z in product(s, repeat=3)), 6**3)
        assert walk == b**3 <= Q(2, 3)
    for h in (4, 8, 16, 32):
        b, g, a = 20, 4, 5
        length, cap = 2**(b*h), 2**((b-g)*h)
        for r in (2**(b*h//2) + 1, cap-1, cap):
            t = r//(h*h)+1
            m = t*h
            assert length < r*r and r <= m*h <= 2*r
            assert 2*m*2**(4*h) <= length <= 2**(4*a*h)
            assert Q(8*a*t*2, 32*a*t) == Q(1, 2)  # Bernoulli cost
            assert Q(r, 32*a*t) >= Q((b*h)**2, 64*a*b*b)
    return f"A2  exact swapped moments 2,4, epsilon {eps}, R(1)={exact}, 12 rank budgets"


def norm_trace(edges, signs, q):
    left, right = (Counter(e[i] for e in edges) for i in range(2))
    weights = Counter()
    for edge, s in zip(edges, signs, strict=True):
        weights[edge] += s
    base = [[sum(Q(weights[i, j]*weights[k, j], left[i]*right[j]) for j in right)
             for k in left] for i in left]
    mat = base
    for _ in range(1, q):
        mat = [[sum(x*y for x, y in zip(row, col, strict=True))
                for col in zip(*base, strict=True)] for row in mat]
    return sum(row[i] for i, row in enumerate(mat))


def trace_checks():
    def count(n, a=0, b=0):
        if n == 0:
            return int(a == 0)
        return (count(n-1, a+1, b) + (a and a*count(n-1, a-1, b+1))
                + (b and b*count(n-1, a+1, b-1)))

    assert [count(2*q) for q in range(1, 5)] == [1, 4, 31, 379]
    edges = [(0, 0), (0, 0), (0, 1), (1, 1), (1, 2), (1, 2), (0, 2)]
    for q in (1, 2, 3):
        total = 0
        for s in product((1, -1), repeat=len(edges)):
            tr = norm_trace(edges, s, q)
            assert tr == norm_trace([(j, i) for i, j in edges], s, q)
            total += tr
            for z in product((1, -1), repeat=5):
                val = sum(t*z[i]*z[2+j] for (i, j), t in zip(edges, s, strict=True))
                assert val**(2*q) <= len(edges)**(2*q)*tr
        assert total / 2**len(edges) <= Q(2*count(2*q), 2**q)
    # Correlated signs violate the expectation bound, even for q = 1.
    duplicate = [(0, 0)]*8
    assert norm_trace(duplicate, [1]*8, 1) > Q(1, 8)
    return "B1  384 signed rectangular traces, 12288 form tests, biased sampler rejected"


def gate_checks():
    for a, b, c, d, u, v, g in product((0, 1), repeat=7):
        x, y = a ^ u, b ^ v
        for linear in (c, c ^ d):
            lhs = character((x & y) ^ linear ^ g)
            rhs = Q(character(g)*character(linear), 2)*(1 + character(x) + character(y)
                                                        - character(x)*character(y))
            assert lhs == rhs
    # The hard orbit consists of exactly 24 distinct truth tables.
    inputs = list(product((0, 1), repeat=3))
    orbit = {sum(((x[c] ^ g) ^ ((x[(c+1)%3] ^ u) & (x[(c+2)%3] ^ v))) << i
                 for i, x in enumerate(inputs)) for c in range(3)
             for u, v, g in product((0, 1), repeat=3)}
    assert len(orbit) == 24 and all(t.bit_count() == 4 for t in orbit)
    # Audit the signed Walsh coefficients of every truth table directly.
    for table in range(256):
        coeff = [sum(character((table >> j & 1) ^ (j & i)) for j in range(8)) for i in range(8)]
        assert sum(x*x for x in coeff) == 64
        assert all(sum(c*character(i & j) for i, c in enumerate(coeff)) ==
                   8*character(table >> j & 1) for j in range(8))
        # Each pattern is realized by some ordered triple of the two input bits.
        # Probe the genuine hit x=(0,1). Precisely the two parity tables escape.
        hit = [character(table >> j & 1) for j in range(8)]
        scores = [32**4*norm_trace([(x[i], x[j]) for x in inputs], hit, 2)
                  for i, j in combinations(range(3), 2)]
        parity = all(hit[j]*character(j) == hit[0] for j in range(8))
        assert (max(scores) < 1) == parity == (table in (105, 150))
        # A large repeated-table core, represented by its row multiplicities.
        # Three cyclic triples with 98304 copies each. Flip one sign of an
        # alternating mask. Each pair matrix has exactly one nonzero entry.
        copies = 98304
        assert 32**4*4*9 < 8192**2 and 3*copies == 12*3*8192
        if not parity:
            signed_totals = (2, 0, 0)
            assert 0 < 32**4*sum(Q(z, copies)**4 for z in signed_totals) < 1
            for j in range(8):
                rotations = (j, j >> 1 | (j & 1) << 2, j >> 2 | (j & 3) << 1)
                assert tuple(copies*hit[r] for r in rotations) != signed_totals
        else:
            # Cyclic rotations have equal parity products on every input.
            assert all((hit[j]*hit[0]) == (hit[(j >> 1) | ((j & 1) << 2)]*hit[0])
                       for j in range(8))
            assert hit[0]*hit[0] != -hit[0]*hit[0]
    # BCH check vectors (1,x,x³) over F_2[X]/(X^4+X+1).
    def multiply(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            a <<= 1
            if a & 16:
                a ^= 19
            b >>= 1
        return z

    cols = [256 | x << 4 | multiply(multiply(x, x), x) for x in range(1, 16)]
    assert all(xor_all(t) for k in range(1, 5) for t in combinations(cols, k))
    assert not xor_all((cols[0], cols[0]))
    # q=2, m=4, d=64. Each role except one extra vertex is already in the core.
    gates = [(i, (i+1)%3, (i+2)%3, (i+1)%3, j&1, j>>1&1, j>>2&1)
             for i in range(3) for j in range(1024)]
    noisy = gates + [(3, 1, 2, 0, 0, 0, 0)]*63
    active = noisy[:]
    while True:
        degrees = [Counter(row[i] for row in active) for i in range(3)]
        reduced = [row for row in active if min(degrees[i][row[i]] for i in range(3)) >= 64]
        if len(reduced) == len(active):
            break
        active = reduced
    assert active == gates and len(noisy) - len(active) <= 3*4*63
    assert 81*4*(3*4) < 64**2 and len(active) == 12*4*64

    def tests(sigma, four):
        first, second, third, sa, sb = [], [], [], [], []
        for (c, a, b, d, u, v, _), sign in zip(gates, sigma, strict=True):
            p = (c, d) if four else c
            first.append((c, d if four else 0))
            second.append((p, a))
            third.append((p, b))
            sa.append(sign*character(u))
            sb.append(sign*character(v))
        return [81*norm_trace(graph, signs, 2) for graph, signs in
                ((first, sigma), (second, sa), (third, sb))]

    for four in (False, True):
        def output(x):
            bit = lambda i: x >> i & 1
            return tuple(((bit(a) ^ u) & (bit(b) ^ v)) ^ bit(c) ^ (bit(d) if four else 0) ^ g
                         for c, a, b, d, u, v, g in gates)

        sigma = [character(u)*character(v) for _, _, _, _, u, v, _ in gates]
        sigma[0] *= -1
        assert all(0 < score < 1 for score in tests(sigma, four))
        target = tuple(int(s == -1) ^ row[6] for s, row in zip(sigma, gates, strict=True))
        assert all(target != output(x) for x in range(16))
        hit = [character(y ^ row[6]) for y, row in zip(output(0), gates, strict=True)]
        assert any(score >= 1 for score in tests(hit, four))
    return "B1/B2  256 Walsh tables, 254 trace rejections, 2 parity checks, orbit 24, 1940 BCH checks, 63 peeled, two 3072-edge certificates"


def matching_checks():
    triples = [(i, j, (i+j)%5) for i, j in product(range(5), repeat=2)]*2
    triples += [(0, 1, k) for k in range(5)]*2
    groups = []
    remaining = list(enumerate(triples))
    while remaining:
        freq = Counter((a, t[a], b, t[b]) for _, t in remaining for a, b in combinations(range(3), 2))
        pair, size = freq.most_common(1)[0]
        if size < 4:
            break
        a, x, b, y = pair
        group = [(i, t) for i, t in remaining if (t[a], t[b]) == (x, y)]
        groups.append(group)
        remaining = [e for e in remaining if e not in group]
    assert remaining and groups and sum(map(len, groups)) + len(remaining) == len(triples)
    buckets = {}
    for i, (u, a, b) in remaining:
        used = {k for (v, k), values in buckets.items() if u == v
                and any(c == a or d == b for _, c, d in values)}
        color = next(k for k in range(5) if k not in used)
        buckets.setdefault((u, color), []).append((i, a, b))
    assert len(buckets) < len(remaining)
    for bucket in buckets.values():
        assert all(len({row[j] for row in bucket}) == len(bucket) for j in (1, 2))
    for seed in range(16):
        s = lambda i: character(seed & i)
        val = sum(s(u)*s(i) for i, (u, _, _) in remaining)
        off = sum(s(i)*s(j) for bucket in buckets.values() for i, _, _ in bucket
                  for j, _, _ in bucket if i != j)
        assert val**2 <= len(buckets)*(len(remaining)+off)
    assert sum(Q(comb(8, k), 16) for k in range(4, 9)) == Q(163, 16) > 1
    return f"B2  {len(groups)} heavy buckets, {len(buckets)} matchings, C4 high-degree mass 163/16"


def pivots(values):
    basis = {}
    for x in values:
        while x:
            p = (x & -x).bit_length()-1
            if p not in basis:
                basis[p] = x
                break
            x ^= basis[p]
    return basis


def quotient_checks():
    for n, r, d in [(18, 1, 5), (64, 1, 20)]:
        w, h = r+1, (d+1)*(r+1)
        kernel = [[int.from_bytes(sha256(f"{n},{z},{i}".encode()).digest()) % 2**n
                   for i in range(n)] for z in range(d)]
        assert len(pivots(sum(x << (i*n) for i, x in enumerate(z)) for z in kernel)) == d
        used = set()
        blocks = 0
        for top in range(0, n-h+1, h):
            for left in range(0, n-w+1, w):
                projection = [tuple(sum((z[top+i] >> j & 1) << i for i in range(h))
                                    for j in range(left, left+w)) for z in kernel]
                U = pivots(x for cols in projection for x in cols)
                free = [1 << i for i in range(h) if i not in U][:w]
                assert len(free) == w and len(pivots([*U.values(), *free])) == len(U)+w
                assert len(pivots([free[0], free[0]])) < w  # corrupt complement
                if d == 5:
                    for mask in range(1 << d):
                        assert len(pivots(free[j] ^ xor_all(z[j] for t, z in enumerate(projection)
                                                           if mask >> t & 1) for j in range(w))) == w
                cells = set(product(range(top, top+h), range(left, left+w)))
                assert used.isdisjoint(cells)
                used.update(cells)
                blocks += 1
        assert blocks == (9 if d == 5 else 32)
    return "B3a  9 blocks x 32 shifts, 32 joint-span certificates at d=20, corrupt column rejected"


def reduced_checks():
    h, w, d = 9, 3, 5
    kernel = [int.from_bytes(sha256(bytes([i])).digest()) % (1 << (h*w)) for i in range(d)]
    assert len(pivots(kernel)) == d

    def apply(M, x):
        return xor_all((M >> (h*j)) % (1 << h) for j in range(w) if x >> j & 1)

    spaces = {x: list(pivots(apply(M, x) for M in kernel).values()) for x in range(1, 1 << w)}

    def bad(M, fixed):
        total = Q(0)
        for x, basis in spaces.items():
            free = basis + [apply(1 << j, x) for j in range(fixed, h*w)]
            rank = len(pivots(free))
            if len(pivots(free + [apply(M, x)])) == rank:
                total += Q(1, 2**(rank-len(basis)))
        return total

    M = 0
    assert bad(0, 0) < Q(1, 2) and bad(0, h*w) == 7
    for i in range(h*w):
        a, b = bad(M, i+1), bad(M | 1 << i, i+1)
        assert a+b == 2*bad(M, i)
        if b < a:
            M |= 1 << i
    assert bad(M, h*w) == 0
    assert all(apply(M ^ z, x) for z in span(kernel) for x in spaces)
    # Two unaligned 18-coordinate blocks in a 6 by 6 matrix.
    sparse = [1 << i | 1 << (i+18) for i in range(17)]
    candidate = 1 << 17 | 1 << 35
    assert min((candidate ^ z).bit_count() for z in span(sparse)) == 2
    assert (candidate ^ (1 << 17)).bit_count() < 2
    # Retain coordinates 0..4, with a full two-by-two minor visible.
    K = span([32, 64, 128, 256])
    rank_one = {sum((v if u >> j & 1 else 0) << (3*j) for j in range(3))
                for u, v in product(range(8), repeat=2)}
    image = {m & 31 for m in rank_one}
    hits = 0
    for m in range(512):
        avoided = all(len(pivots(((m ^ z) >> (3*j)) & 7 for j in range(3))) > 1 for z in K)
        assert avoided == ((m & 31) not in image)
        hits += avoided
    assert 0 < hits < 512
    return f"B3b-d  27 conditional bits, 224 evaluations, sparse distance 2, {hits}/512 avoid bilinear image"

def transcript(rows, thms):
    public = sum(r[2] == "public" for r in rows)
    tests = (walsh_and_balls(), swapped(), trace_checks(), gate_checks(), matching_checks(),
             quotient_checks(), reduced_checks())
    lines = [f"Track 63  {len(rows)} source declarations, {public} public, {len(thms)} conjuncts"]
    lines.extend(tests)
    lines.append("PASS  provenance, Lean hashes, declaration anchors, audit pins and independent controls")
    return "\n".join(lines) + "\n"


def anchor(row):
    mod, line, _, _, name = row
    return f"[{name}](../../../RhoFloor/Frontier/{mod}.lean#L{line})"


def documents(rows, thms):
    status = STATUS.read_bytes().decode()
    lookup = {x[-1]: anchor(x) for x in rows}
    for path in (STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md"):
        text = path.read_text()
        assert "WL63.1" in text and "WL63.2" in text
        for match in re.finditer(r"\[([^\]]+)\]\(([^)]+)\)", text):
            name, target = match.groups()
            if ".lean#L" in target:
                assert lookup[name] == match.group(), match.group()
            else:
                assert (HERE / target).is_file(), target
    for row in rows:
        assert status.count(anchor(row)) == 1, row
    for mod, pin in MODULES.items():
        assert status.count(pin) == 1, mod
    for name, pin in SOURCE.items():
        assert digest((HERE / name).read_bytes()) == pin and status.count(pin) == 1
    for path in [*HERE.glob("*"), *FRONT.glob("Track63*.lean")]:
        if path.is_file():
            assert ("file:" + "//") not in path.read_text()
    for name in ("verify_track63.py", "BRIEF.md", "PROOF_DRAFT.md"):
        assert digest((HERE / name).read_bytes()) in status
    blocks = dict(re.findall(r"^## (Audit|Full audit|Verifier)\n\n```text\n(.*?)^```$",
                             status, re.M | re.S))
    assert PINS.keys() == blocks.keys() == {"Audit", "Full audit", "Verifier"}
    for name, value in blocks.items():
        assert digest(value.encode()) == PINS[name] and status.count(PINS[name]) == 1, name
    audit = blocks["Audit"].splitlines()
    assert audit.pop() == f"isDefEq passed for {len(thms)} complete component theorem types."
    checked = set()
    for line in audit:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        assert m and m[1].startswith(PREFIX) and m[1] not in checked, line
        checked.add(m[1])
        if m[2]:
            assert set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
    assert {PREFIX + r[-1] for r in rows if r[2] == "public"} <= checked
    assert "306 declarations checked, bad=0, banned_token_hits=0" in blocks["Full audit"]
    return blocks


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to check the certificates")
    if sys.argv[1:] not in ([], ["--replay"]):
        raise SystemExit("usage: verify_track63.py [--replay]")
    tree = ast.parse(Path(__file__).read_text())
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)} - used
    assert not unused, unused
    rows, thms = inventory()
    blocks = documents(rows, thms)
    output = transcript(rows, thms)
    assert output == blocks["Verifier"]
    if sys.argv[1:]:
        assert replay(rows, thms) == (blocks["Audit"], blocks["Full audit"])
    sys.stdout.write(output)


if __name__ == "__main__":
    main()
