#!/usr/bin/env python3
"""Track 57. Exact finite tests and integrity checks, independent of the Stage 1 probe."""
import ast
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from math import comb
from operator import xor
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE1 = {
    "SKETCH.md": "55878f2890ab3212a5319e3a72e321b65c486c2af4a4a3720093f49fa5a64087",
    "WISH_PROOFS.md": "7d9681e350407fca2c5b78f673f7a5dc1423230d0fd20252cfbaa2341c51fb65",
    "probe_track57.py": "746a89fdbf26c010e5a61e678836d0c6101a3a66aacc55e96d8dfd77925bc216",
}
LEAN = {
    "Track57PolyRankWeilAndKernelWalls": "9273cc801ec3833ebd430a90cbce9d7fc47d5d34d6a9013784ff3cc02fd57d87",
    "Track57SubquadWhiteBoxAvoid": "dee44cf0b2a0c6563406e8c455934bc9b9b6dbb64866bf12bbde5376f41a4cd2",
    "Track57RigidSubspacesAndMixedAvoid": "219cf6150f67fc52317fc315912d1e9b196eb5c70c9f006ec4112629815d902c",
    "Track57": "a126713a06262c7d3f4673e45636f628d0c77031281e9b91af44e7f410868376",
}
WRAP = "systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1".split()
BUILD = "4b1f68b9f6b8c543707afd16dc9cca3f16e977afb2211070eb25d3dca3138a23"
AUDIT = "4ce5fa48931959cea1928bb796011125cd20ad9e4eabcb65349c599bdf887925"
BLOCKED = r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern |maxHeartbeats|maxRecDepth|linter\."
DECL = re.compile(r"^(private )?(theorem|def|abbrev) (\w+)", re.M)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def parity(x):
    return x.bit_count() % 2


def combine(rows, mask):
    return reduce(xor, (v for i, v in enumerate(rows) if mask >> i & 1), 0)


def walls():
    # Orthogonal phases, unequal weights and positive mass outside the chosen ball.
    mu = [Q(i, 36) for i in range(1, 9)]
    rho = Q(4, 5)
    b = mu[0] * rho**5 + (1-mu[0]) * rho
    den = sum(q*q for q in mu)
    assert 1 < b**4 / den <= 4*sum(comb(8, j) for j in range(5))
    assert den >= Q(1, 8) and b**4 > den and rho**5 <= b/2 <= sum(mu[1:])
    assert 2*rho**5 <= 1 and 5*(1-rho) == 1
    # The weighted orthogonal example is realized by the eight binary Walsh rows.
    probes = [31]+[1 << i for i in range(7)]
    assert [v.bit_count() for v in probes] == [5]+[1]*7
    gram = [[Q(sum((-1)**parity((i ^ j) & x) for x in range(8)), 8)
             for i in range(8)] for j in range(8)]
    assert sum(u*v*gram[i][j]**2 for i, u in enumerate(mu) for j, v in enumerate(mu)) == den
    # At hard budget floor(delta*4) = 0, signal 1 exceeds the iid envelope.
    delta = Q(1, 8)
    assert int(delta*4) == 0 and 1 > 1-2*delta
    assert abs(Q(-1, 3)) + 2*abs(Q(2, 3)) == Q(5, 3) > 1
    eta = Q(1, 4)
    for weights in ([1]+list(range(1, 16)), [50]+[2]*15, [1]+[0]*15):
        w = [Q(x, sum(weights)) for x in weights]
        f = [sum(q*(-1)**parity(i & z) for i, q in enumerate(w)) for z in range(16)]
        assert [sum(y*(-1)**parity(i & z) for z, y in enumerate(f))/16
                for i in range(16)] == w
        sig = sum(q*eta**i.bit_count() for i, q in enumerate(w))
        assert sig == sum(y*((1-eta)/2)**z.bit_count()*((1+eta)/2)**(4-z.bit_count())
                          for z, y in enumerate(f))
        for t in (1, 2, 4):
            moment = sum(u*v*f[i ^ j]**(2*t) for i, u in enumerate(mu) for j, v in enumerate(mu))
            assert sig**(4*t) <= sum(q*q for q in w)**t <= moment
    # The delta kernel at eta=1 has signal 1 and collision below 1.
    assert den < 1
    return "A1 A2 | weighted win, hard-budget exception, Walsh inversion, both cases, DFT 5/3"


def dyadic():
    p = 2**521-1
    z = 4
    for _ in range(519):
        z = (z*z-2) % p
    assert z == 0  # Lucas-Lehmer, exponent 521 prime
    tested = 0
    for M in (2, 3, 4, 5, 10):
        for B in (*range(64*M, 64*M+65), 256*M):
            K = B*(M-1)//(2*M-1)-3
            E = 2*(B//(32*M)+1)
            assert 2*K+E < B and B-K+2*(K+1)*M <= B*M
            low = (B*B + 256*M-1)//(256*M)
            for d in (1, 3, 2**(B//4)):
                high = ((2**K)*B//d-2*B)//16
                assert low < high
                for r in (low, low+1, (low+high)//2, high):
                    k = 2*(8*r//B+1)
                    assert B <= 16*M*k and d*k <= 2**K and 16*r <= k*B <= 32*r
                    e = k*B//16
                    assert e+1+4*M*k*(1+E) <= (B-K)*k
                    assert 128*k*B < 2100*e and 128*k*B <= 4096*r
                    tested += 1
    M, B, k = 2, 520, 18
    delta = Q(B, 128*M*k)
    for d in (1, 3):
        s = 2*M*k
        sig = (1-2*delta)**k
        assert 2**B <= p-d and k*(k-1) < (p-d)*sig
        assert 2**(k*B//16)*(Q(1, comb(p-d, k)) + Q((2*d*k)**2, p)**(s//2)) <= (sig/2)**(2*s)
    assert (6*129)//16 < 50 < (8*129)//16  # skipped integer rank
    for j in range(6, 60):
        D = 2**(24*j+25)
        assert D*(4*j) <= 2**(32*j-3) and Q(96*j, 256*4*j) == Q(3, 32)
        assert 4*j*(96*j)//16 == 24*j*j
    return f"A3 | {tested} dyadic endpoint/interior checks, exact master inequality at 2^521-1"


def peel(table, local):
    # A small independent truth-table model of the two recursive elimination rules.
    m, n = (len(table)-1).bit_length(), len(table[0])
    assert n > m
    rows = [sum(bit << x for x, bit in enumerate(col)) for col in zip(*table)]
    if local:
        for i, row in enumerate(rows):
            if m >= 2 and row.bit_count() in (2**(m-2), 3*2**(m-2)):
                target = int(row.bit_count() < 2**(m-1))
                sub = [v[:i]+v[i+1:] for v in table if v[i] == target]
                y = peel(sub, True)
                return y[:i]+(target,)+y[i:]
    # Solve the homogeneous polar equations, then restrict to a linear hyperplane.
    pairs = list(combinations(range(m), 2))
    polar = [sum((v[0] ^ v[1 << i] ^ v[1 << j] ^ v[(1 << i)+(1 << j)]) << h
                 for h, (i, j) in enumerate(pairs)) for v in zip(*table)]
    mask = next(u for u in range(1, 1 << n) if not combine(polar, u))
    row = combine(rows, mask)
    i = mask.bit_length()-1
    c = row & 1
    if row in (0, 2**len(table)-1):
        return tuple((1-c)*int(i == j) for j in range(n))
    sub = [v[:i]+v[i+1:] for x, v in enumerate(table) if (row >> x & 1) == c]
    assert len(sub)*2 == len(table)
    y = peel(sub, local)
    bit = c ^ parity((mask ^ (1 << i)) & sum(b << j for j, b in enumerate(y)))
    return y[:i]+(bit,)+y[i:]


def peeling():
    for gates in product(range(16), repeat=3):
        table = [tuple(g >> x & 1 for g in gates) for x in range(4)]
        assert peel(table, True) not in table
    for m in (3, 4, 5):
        pairs = list(combinations(range(m), 2))
        base = [tuple((x >> a) & (x >> b) & 1 for a, b in pairs) for x in range(1 << m)]
        if m == 4:
            pair_inputs = [(1 << i)+(1 << j) for i, j in pairs]
            assert len(pairs) == 6 and rank([sum(v << i for i, v in enumerate(base[x]))
                                             for x in pair_inputs]) == 6
            assert rank([1 + sum(v << (i+1) for i, v in enumerate(row)) for row in base]) == 7
            assert all(tuple(int(i == j) for i in range(6)) in base for j in range(6))
        for shift in range(4):
            table = [tuple(v ^ parity(x & (j*7+shift)) ^ (j & 1) for j, v in enumerate(row))
                     + (parity(x & (2**m-1)),) for x, row in enumerate(base)]
            assert peel(table, False) not in table
    identity = [(x & 1, x >> 1) for x in range(4)]
    assert comb(2, 2)+1 == 2 and set(identity) == set(product(range(2), repeat=2))
    return "B1 | 4096 two-local tables, 12 dense tables, sharp six-pin and two-bit controls"


def conditional():
    counts = Counter()
    for g in range(256):
        weight = g.bit_count()
        if weight in (0, 8) or all(parity(g & mask) == 0 for mask in (15, 51, 85, 240, 204, 170, 255)):
            counts["affine"] += 1
        elif weight != 4:
            counts["minority"] += 1
        elif any(parity(g & mask) == parity(g & (255-mask)) == 0 for mask in (15, 51, 85)):
            counts["linearizable"] += 1
        else:
            counts["majority"] += 1
            assert any(all((g >> x & 1) == int((x ^ s).bit_count() >= 2) for x in range(8))
                       for s in range(8))
    assert counts == dict(affine=16, minority=184, linearizable=48, majority=8)
    m, t, N = 10, 4, 16
    assert N*t*(2*m-t-1) > m*m*(m-1) == (N-1)*t*(2*m-t-1)
    edges = list(combinations(range(m), 2))
    for mode in range(3):
        pins = []
        for i in range(N):
            a, b = edges[13*i % len(edges)]
            rest = [j for j in range(m) if j not in (a, b)]
            mask = (1 << rest[0]) | (1 << rest[1])
            if mode == 1:
                mask = 1023 ^ (1 << (i % m))
            if mode == 2:
                a, b, mask = 5+i%2, 7+i%3, 1 << (i%5)
            pins.append((a, b, mask, (i % 2) if mode != 2 else 0))
        missed, fixed = set(range(N)), []
        for _ in range(t):
            gain = lambda v: {i for i in missed if v in pins[i][:2]}
            u = max((v for v in range(m) if v not in fixed), key=lambda v: len(gain(v)))
            missed -= gain(u)
            fixed.append(u)
        active = sorted(set(range(N))-missed)
        free = sorted(set(range(m))-set(fixed))
        e = len(active)
        assert e*m*(m-1) >= N*t*(2*m-t-1) and e > m
        def evaluate(x):
            return sum((((x >> a) & (x >> b) & 1) ^ parity(x & mask) ^ c) << j
                       for j, (a, b, mask, c) in enumerate(pins[i] for i in active))
        images = []
        for alpha in range(1 << t):
            x = combine([1 << j for j in fixed], alpha)
            offset = evaluate(x)
            cols = [offset ^ evaluate(x ^ (1 << j)) for j in free]
            image = {offset ^ combine(cols, z) for z in range(1 << len(free))}
            assert len(image) == 1 << rank(cols)
            images.append((cols, image, offset))
        target = 0
        for j in range(e):
            mask = (1 << (j+1))-1
            costs = [0, 0]
            for bit, (cols, image, offset) in product(range(2), images):
                prefix = target+(bit << j)
                projected = [v & mask for v in cols]
                r = rank(projected)
                consistent = rank(projected+[prefix ^ (offset & mask)]) == r
                size = (1 << (rank(cols)-r)) if consistent else 0
                assert size == sum((y & mask) == prefix for y in image)
                costs[bit] += size
            assert sum(costs) < 1 << (e-j)
            target |= int(costs[0] >= 1 << (e-j-1)) << j
        actual = {evaluate(x) for x in range(1 << m)}
        assert actual == set.union(*(a for _, a, _ in images)) and target not in actual
        if mode == 2:
            assert {0, (1 << e)-1} <= actual
    return "B2 | all 256 gates, three greedy covers with exact prefix ranks and avoided targets"


def weil():
    p = 157
    residues = {i*i % p for i in range(p)}
    def column(h):
        return sum(int(h(x) % p not in residues) << x for x in range(p))
    def test(cols, k, d):
        assert (2*k*d)**2 < p
        vecs = [reduce(xor, group) for group in combinations(cols, k)]
        worst = max(abs(p-2*(a ^ b).bit_count()) for a, b in combinations(vecs, 2))
        assert 0 < worst**2 <= p*(2*k*d)**2
    hankel = [column(lambda x: x+y) for y in range(p)]
    assert hankel == [column(lambda x: x-(-y % p)) for y in range(p)]
    test(hankel[:12], 2, 1)
    constants = sorted(set(range(p))-{x**3 % p for x in range(p)})
    test([column(lambda x: x**3-c) for c in constants[:12]], 2, 3)
    basis = []
    for mask in range(1, 8):
        C = [a for a in range(3) if mask >> a & 1]
        cols = [reduce(xor, (hankel[y+a] for a in C)) for y in range(p-3)]
        basis.append(cols[0])
        test(cols, 1, 3)
        test(cols[:12], 2, 3)
        for T in combinations(range(p-3), 2):
            sums = Counter((a+y) % p for a in C for y in T)
            assert sums[max(C)+max(T)] == 1
    assert len(set(basis)) == 7 and 0 not in basis
    # A shift collision need not be a root of even multiplicity at the extreme end.
    assert Counter(a+y for a in range(2) for y in range(2)) == {0: 1, 1: 2, 2: 1}
    # Removing non-wrap and allowing all cyclic shifts twice makes a square.
    assert set(Counter((a+y) % 5 for a in range(5) for y in range(2)).values()) == {2}
    return "B3a | p=157, linear and irreducible cubic signs, seven shift sums, strict overlap tests"


def gf(a, b, poly=19):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == poly.bit_length():
            a ^= poly
    return z


def field_code():
    code = [sum(parity(i & x) << (x-1) for x in range(1, 16)) for i in (1, 2, 4, 8)]
    spaces = []
    for a in range(16):
        mat = [sum((gf(a, 1 << j) >> i & 1) << j for j in range(4)) for i in range(4)]
        rows = [combine(code, u) for u in mat]
        spaces.append(sum(u << (15*j) for j, u in enumerate(rows)))
        if a:
            assert rank(mat) == 4
            assert {combine(rows, i).bit_count() for i in range(1, 16)} == {8}
            # Exact best rank-one approximation, selecting each row independently.
            assert min(3*sum(min(row.bit_count(), (row ^ v).bit_count()) for row in rows)
                       for v in range(1 << 15)) > 11
    assert rank(spaces) == 4 and len(set(spaces)) == 16 and 2*11 < 3*8
    # Negative control on sparse projective incidence.
    points = [(1, i, j) for i, j in product(range(4), repeat=2)] + [(0, 1, i) for i in range(4)] + [(0, 0, 1)]
    incidence = [sum(int(not reduce(xor, (gf(x, y, 7) for x, y in zip(u, v)))) << j
                     for j, v in enumerate(points)) for u in points]
    assert rank(incidence) == 10 and sum(x.bit_count() for x in incidence) == 105
    return "B3b | GF(16) simplex orbit, 15 stacked rank-one distances, PG(2,4) control"


def mixed():
    def rk(x):
        return rank((x >> j) & 15 for j in range(0, 16, 4))
    ranks = [rk(x) for x in range(65536)]
    low = {x for x, r in enumerate(ranks) if r <= 1}
    assert len(low) == 226
    W = [sum((gf(a, x) ^ gf(b, gf(x, x))) << (4*j) for j, x in enumerate((1, 2, 4, 8)))
         for a, b in product(range(16), repeat=2)]
    assert len(set(W)) == 256 and rank(W) == 8 and min(ranks[x] for x in W[1:]) == 3
    for d in range(8):
        for generators in ([W[1 << i] for i in range(d)],
                           [1 << i for i in range(d)], [W[1 << i] ^ (1 << i) for i in range(d)]):
            K = {combine(generators, i) for i in range(1 << d)}
            if len(K) != 1 << d:
                continue
            forbidden = {z ^ l for z in K for l in low}
            assert all(sum(x ^ z in low for x in W) <= 1 for z in K)
            assert len(set(W)-forbidden) >= 256-len(K)
            win = next(i for i, x in enumerate(W) if x not in forbidden)
            assert win <= len(K) and all(ranks[W[win] ^ z] > 1 for z in K)
    # Cancellation also works with nonzero error budget.
    eye = 0x8421
    sparse = [0]+[1 << j for j in range(16)]
    bad = {x ^ s for x in low for s in sparse}
    assert len(bad) == 2618 and all(eye ^ z not in bad for z in low)
    assert all(sum((x ^ z) in sparse for x in (0, eye)) <= 1 for z in range(65536))
    # A linear quotient with one-dimensional kernel spanned by the fixed target.
    quotient = lambda x: x ^ (eye if x & 1 else 0)
    assert {x for x in range(65536) if not quotient(x)} == {0, eye}
    assert quotient(eye) == quotient(0) and 0 in bad
    # Append a dependent parity row, flip it, and test the separating functional.
    deficient = lambda x: (x << 1) | parity(x)
    b = 73
    assert b ^ 1 not in {b ^ deficient(x) for x in range(65536)}
    return "B3c B3d | 256 Gabidulin words, d=0..7, 2618 corruptions, pullback and fixed-target kill"


def projection():
    m = 5
    pairs = list(combinations(range(m), 2))
    masks = [(67*i+19, 7*i+1, i % 2) for i in range(8)]
    A = [sum(((q >> j) & 1) << (6*v+u) for j, (u, v) in enumerate(pairs))
         + ((l & 31) << 30) for q, l, _ in masks]
    assert rank(A) == 8 and 36-rank([0]*8) != 36-8
    for x in range(32):
        u = x+32
        outer = sum(u << (6*i) for i in range(6) if u >> i & 1)
        assert rank((outer >> (6*i)) & 63 for i in range(6)) == 1
        for row, (q, l, c) in zip(A, masks):
            quad = sum((q >> j) & (x >> a) & (x >> b) & 1 for j, (a, b) in enumerate(pairs))
            assert parity(row & outer) ^ c == (quad + parity(x & l)+c) % 2
    return "B4 | 32 projected outer products, rank-one and deficient-projection checks"


def check_sources():
    for name, digest in STAGE1.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == digest, name
    public, thms, anchors, inventory = [], [], {}, []
    for module, digest in LEAN.items():
        file = FRONT / (module+".lean")
        src = file.read_text()
        assert sha256(file.read_bytes()).hexdigest() == digest, module
        assert not re.search(BLOCKED, src, re.I) and len(src.splitlines()) < 1500
        counts = Counter()
        for match in DECL.finditer(src):
            private, kind, name = match.groups()
            line = src.count("\n", 0, match.start())+1
            assert name not in anchors
            anchors[name] = f"../../../RhoFloor/Frontier/{file.name}#L{line}"
            if private:
                counts["private"] += 1
            else:
                public.append(name)
                counts[kind] += 1
                if kind == "theorem" and module != "Track57":
                    thms.append(name)
        inventory.append(f"| {module} | {len(src.splitlines())} | {counts['theorem']} | "
                         f"{counts['def']+counts['abbrev']} | {counts['private']} | `{digest}` |")
    cap = (FRONT / "Track57.lean").read_text()
    assert re.findall(r"type_of% @(\w+)", cap) == thms
    assert re.findall(r"@(\w+)", cap.split(" :=")[-1]) == thms
    assert (len(anchors), len(public), len(thms)) == (153, 139, 89)
    return public, thms, anchors, inventory


def replay(public, thms, audit):
    # Optional live check. Each process gets the same CPU and memory limits.
    def run(*args):
        proc = subprocess.run(WRAP + ["lake", *args], cwd=ROOT, text=True, capture_output=True)
        if proc.returncode:
            raise RuntimeError(proc.stdout+proc.stderr)
        return proc.stdout
    run("build", *("RhoFloor.Frontier."+name for name in LEAN))
    with tempfile.TemporaryDirectory() as temp:
        flags = ("env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false")
        for name in LEAN:
            run(*flags, "-o", str(Path(temp)/(name+".olean")), f"RhoFloor/Frontier/{name}.lean")
        driver = Path(temp)/"Audit.lean"
        header = "import Lean\nimport RhoFloor.Frontier.Track57\n"
        driver.write_text(header+"".join(f"#print axioms RhoFloor.Track57.{n}\n" for n in public)+"""
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ds := (env.constants.toList.map Prod.fst).filter fun n =>
    (`RhoFloor.Track57).isPrefixOf n && n.getPrefix != `RhoFloor.Track57
  for n in ds.mergeSort Name.quickLt do
    elabCommand (← `(#print axioms $(mkIdent n)))
""")
        assert run(*flags, str(driver)) == audit
        driver.write_text(header+"""
open Lean Elab Command
run_cmd do
  liftTermElabM do
    let mut ty := (← getConstInfo `RhoFloor.Track57.track57_master_capstone).type
    let ns : Array Name := #["""+",\n      ".join(f"`RhoFloor.Track57.{n}" for n in thms)+"""]
    for i in [:ns.size] do
      let n := ns[i]!
      let last := i+1 = ns.size
      unless last || ty.isAppOfArity ``And 2 do throwError "unexpected conjunction"
      let head := if last then ty else ty.appFn!.appArg!
      let goal := (← getConstInfo n).type
      unless ← Meta.isDefEq head goal do throwError "wrong type for {n}"
      unless last do ty := ty.appArg!
    IO.println s!"Confirmed {ns.size} conjuncts by definitional equality."
""")
        assert run(*flags, str(driver)) == f"Confirmed {len(thms)} conjuncts by definitional equality.\n"


def transcript(text, label):
    marker = f"## {label}\n\n```text\n"
    assert text.count(marker) == 1
    content, end, _ = text.split(marker)[1].partition("```\n")
    assert end and content.endswith("\n")
    return content


def integrity(live):
    public, thms, anchors, inventory = check_sources()
    status = (HERE/"TRACK57_LEAN_STATUS.md").read_text()
    assert "\n".join(inventory) in status
    docs = [status, (HERE/"BRIEF.md").read_text(), (HERE/"PROOF_DRAFT.md").read_text()]
    for text in docs:
        assert "file"+"://" not in text.lower()
        links = re.findall(r"\[(\w+)\]\(([^)]+#L\d+)\)", text)
        assert len(links) == text.count("#L") > 0
        assert all(anchors[name] == target for name, target in links)
        if text == status:
            assert links == list(anchors.items())
        else:
            assert all(wish in text for wish in ("WL57.1", "WL57.2"))
    build = transcript(status, "Build transcript")
    audit = transcript(status, "Dependency transcript")
    assert sha256(build.encode()).hexdigest() == BUILD
    assert sha256(audit.encode()).hexdigest() == AUDIT
    assert build.count("exit 0\n") == 6 and build.count("-DwarningAsError=true") == 4
    entries = audit.replace("\n ", " ").splitlines()
    checked = {}
    for line in entries:
        match = re.fullmatch(r"'RhoFloor\.Track57\.([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        assert match, line
        name, deps = match.groups()
        assert name not in checked
        checked[name] = set(deps.split(", ")) if deps else set()
        assert checked[name] <= {"propext", "Classical.choice", "Quot.sound"}
    assert list(checked)[:len(public)] == public and len(checked) == 194
    assert all("." in name for name in list(checked)[len(public):])
    assert Counter(map(len, checked.values())) == {0: 10, 1: 10, 2: 1, 3: 173}
    tree = ast.parse(Path(__file__).read_text())
    helpers = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    used = {node.id for node in ast.walk(tree) if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)}
    assert not helpers-used, helpers-used
    assert "file"+"://" not in Path(__file__).read_text().lower()
    if live:
        replay(public, thms, audit)
    return transcript(status, "Verifier transcript")


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--replay"]):
        raise SystemExit("Run with assertions enabled and optionally --replay")
    expected = integrity("--replay" in sys.argv)
    results = [walls(), dyadic(), peeling(), conditional(), weil(), field_code(), mixed(), projection(),
               "Integrity | 3 originals, 4 modules, 153 anchors, 89 conjuncts, 194 dependency checks",
               "PASS | Track 57"]
    actual = "\n".join(results)+"\n"
    assert expected == actual
    sys.stdout.write(actual)


if __name__ == "__main__":
    main()
