#!/usr/bin/env python3
"""Independent finite checks and reproducible Lean audit for Track 59."""
import ast
import hashlib
import itertools as it
import math
import random
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
FILES = ("Track59SlpVsLogAreaF2xF2", "Track59Depth2LinearViaWeil",
         "Track59TopologyCnotAndToffoli", "Track59")
DOCS = ("BRIEF.md", "PROOF_DRAFT.md", "TRACK59_LEAN_STATUS.md")
WRAP = "systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1".split()
STRICT = "lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true".split()
SOURCE = {
    "SKETCH.md": "f71c266a562db758eed1bf490a95d5e0790035d4284c0cbedabd7f7e374380e6",
    "WISH_PROOFS.md": "9dab9c24a2641dc9022ce8f6026dcce92a33a8f910fcc75aba8f3a6eb1d80e8b",
    "probe_track59.py": "de852575dc5d81f179eb18aa7c5518ddcd0d243bbf61ed415558908f93607b1f",
}
LEAN = {
    "Track59SlpVsLogAreaF2xF2.lean": "021caaa829e1eaffcf2f6d400e12c121136dbdc05a1bfa3cb25196cc3c8c3334",
    "Track59Depth2LinearViaWeil.lean": "0fa98e8d05dc3d682c75a23456c4ad6f1b0bd38dae2fac4a6a37f378f0e2164d",
    "Track59TopologyCnotAndToffoli.lean": "ad12e69205a0a644e207aa955bb2a9dda128db5b97b137f13a4a16f764083715",
    "Track59.lean": "5c8caf9d1c84a402120411622256bd4dad5b35a04e5eda7127c84c7f35207a76",
}
RECORDS = {
    "Build": "3aa76cd4c091d7ad3993a6cde2b8badc790a2b6939a74d98d953fdc27da4f466",
    "Audit": "3748e28ab87ab98f682a3911cf487531114e5b5d7c76ee1b50ecdaa1d3e93bbb",
    "Alignment": "19b8f16aaacbb4546356f4a9240350115d5c17421a083f0fbf3be792bb457567",
    "Verifier": "74264776ab213d016e58683789f7797cdfb2a9edee9aae78d667259a6d98c55b",
}
BAN = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern |maxHeartbeats|maxRecDepth|linter\.", re.I)
DECL = re.compile(r"^(?:@\[[^]]+\] )?(private )?(theorem|def|abbrev|structure|inductive|instance) ([\w.]+)")
NS = "RhoFloor.Track59."


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory():
    rows = []
    for name in FILES:
        src = (FRONT / (name + ".lean")).read_text()
        assert src.endswith("\n") and len(src.splitlines()) < 1500 and not BAN.search(src)
        prefix = ""
        for i, line in enumerate(src.splitlines(), 1):
            if line in ("namespace Travel", "namespace Depth2LinearCircuit"):
                prefix = line.split()[-1] + "."
            if line.startswith("end "):
                prefix = ""
            if m := DECL.match(line):
                rows.append((name, i, prefix + m[3], m[2], bool(m[1])))
    assert len(set(r[2] for r in rows)) == len(rows)
    return rows


def drivers(rows):
    names = [r[2] for r in rows if not r[4]]
    thms = [r[2] for r in rows if not r[4] and r[3] == "theorem" and r[0] != FILES[-1]]
    header = "import Lean\nimport RhoFloor.Frontier.Track59\n"
    audit = header + "".join("#print axioms " + NS + n + "\n" for n in names)
    audit += """
open Lean Elab Command
run_cmd do
  let names : Array Name := #[""" + ",\n    ".join("\x60"+NS+n for n in names) + """]
  let rest := ((← getEnv).constants.toList.map Prod.fst).filter fun n =>
    (\x60RhoFloor.Track59).isPrefixOf n && !names.contains n
  for n in rest.mergeSort Name.quickLt do
    elabCommand (← \x60(#print axioms $(mkIdent n)))
"""
    types = header + """
open Lean Elab Command
run_cmd do
  liftTermElabM do
    let mut ty := (← getConstInfo \x60RhoFloor.Track59.track59_master_capstone).type
    let names : Array Name := #[""" + ",\n      ".join("\x60"+NS+n for n in thms) + """]
    for i in [:names.size] do
      let n := names[i]!
      let last := i + 1 == names.size
      unless last || ty.isAppOfArity \x60\x60And 2 do throwError "expected And at {i}"
      let head := if last then ty else ty.appFn!.appArg!
      unless ← Meta.isDefEq head (← getConstInfo n).type do throwError "type mismatch for {n}"
      unless last do ty := ty.appArg!
    IO.println s!"isDefEq checked all {names.size} theorem types in order."
"""
    return audit, types


def replay(rows, expected):
    def run(args):
        p = subprocess.run(WRAP + args, cwd=ROOT, capture_output=True, text=True, check=False)
        if p.returncode or "warning:" in p.stdout + p.stderr:
            raise RuntimeError(p.stdout + p.stderr)
        return p.stdout

    assert "Build completed successfully" in run(["lake", "build"] +
                                                  ["RhoFloor.Frontier."+n for n in FILES])
    with tempfile.TemporaryDirectory() as tmp:
        for n in FILES:
            assert run(STRICT + ["-o", str(Path(tmp) / (n+".olean")),
                                 "RhoFloor/Frontier/"+n+".lean"]) == ""
        for key, code in zip(("Audit", "Alignment"), drivers(rows), strict=True):
            path = Path(tmp) / (key+".lean")
            path.write_text(code)
            assert run(STRICT + [str(path)]) == expected[key]



def inv(w):
    return tuple(-i for i in reversed(w))


def red(w):
    s = []
    for x in w:
        if s and x == -s[-1]:
            s.pop()
        else:
            s.append(x)
    return tuple(s)


def blocks(w, k):
    return {w[i:i+k] for i in range(len(w)-k+1)}


def both(w, k):
    return blocks(w, k) | blocks(inv(w), k)


def check_words():
    rel = (1, 2, -1, -2)
    words = {red(w) for w in it.product((1, -1, 2, -2), repeat=4)}
    best = 0
    for x, y in it.product(words, repeat=2):
        w = red(x+y)
        old = both(x, 3) | both(y, 3)
        best = max(best, len(both(w, 3)-old))
        assert len(both(red(x+y+inv(x)), 3)-old) <= 8
    assert best == 4
    # Negative control for dropping the short-leaf condition.
    assert both(rel, 4) and not both(rel, 5)
    for m in range(5, 15):
        # Append bits in traversal order, then reverse the completed path.
        seq = [2]*(m-1)
        used = set()
        while True:
            pre = tuple(seq[1-m:])
            available = [k for k in (1, 2) if pre+(k,) not in used]
            if not available:
                break
            seq.append(available[0])
            used.add(pre+(seq[-1],))
        u = tuple(reversed(seq))
        assert len(u) == 2**m+m-1 and len(blocks(u, m)) == 2**m
        w = u + inv((2,)*u.count(2)+(1,)*u.count(1))
        assert len(w) == 2*len(u) and red(w) == w
        assert all(w.count(i) == w.count(-i) for i in (1, 2))
        area = x = 0
        for i in u:
            x += i == 1
            if i == 2:
                area += x
        assert 0 < area <= u.count(1)*u.count(2) <= 2**(2*m)
        assert red(u+inv(u)) == () and not blocks(red(u+inv(u)), m)
    assert 2**m > 4*(m-1)*(2*m+1)
    return f"Windows   {len(words)**2} products, sharp increment {best}, orders 5..14, length {len(w)}"


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]) if x)


def check_cube():
    hs = [max(abs(det(list(rows))) for rows in it.product(list(it.product((0, 1), repeat=k)),
                                                          repeat=k)) for k in (1, 2, 3)]
    assert hs == [1, 1, 2]
    rng = random.Random(5959)
    for _ in range(64):
        pool, cube = [{(0, 0): 1}], {0}
        for _ in range(12):
            p, q = rng.choices(pool, k=2)
            op = rng.randrange(3)
            if not op:
                dx, dy = rng.randrange(-7, 8), rng.randrange(-7, 8)
                t = {(x+dx, y+dy): v for (x, y), v in p.items()}
                cube |= {x+dx for x in cube}
            elif op == 1:
                t = {k: -v for k, v in p.items()}
            else:
                t = {k: p.get(k, 0)+q.get(k, 0) for k in p.keys() | q.keys()}
            pool.append({k: v for k, v in t.items() if v})
            assert all(x in cube for x, y in pool[-1])
    for shifts in it.product(range(-5, 11), repeat=3):
        s = {sum(d for d, b in zip(shifts, v) if b) for v in it.product((0, 1), repeat=3)}
        assert not {1, 4, 16, 64} <= s
    # Strict gap is essential already in dimension two.
    assert {1, 2, 3} <= {0, 1, 2, 1+2} and 3 == hs[1]*(1+2)
    for n in range(2, 65):
        r = 1 << (n*(n-1).bit_length())
        assert r-1 > math.factorial(n-1)
    # Signed translation counterexamples, including a permuted-bit parity diagram.
    stair, had, ramp, parity = {(0, 0)}, {(0, 0): 1}, [0], [{0}, set()]
    for j, bit in enumerate((4, 1, 3, 0, 5, 2)):
        d = 1 << j
        stair |= {(x+d, y+d) for x, y in stair}
        had = {(x+d*i, y+d*k): v*(-1)**(i*k) for (x, y), v in had.items()
               for i, k in it.product(range(2), repeat=2)}
        ramp += [v+d for v in ramp]
        parity = [parity[i] | {k+(1 << bit) for k in parity[1-i]} for i in range(2)]
    assert stair == {(j, j) for j in range(64)} and ramp == list(range(64))
    assert all(v == (-1)**(x & y).bit_count() for (x, y), v in had.items())
    assert parity[1] == {k for k in ramp if k.bit_count() % 2}
    starts = [1]
    for j in range(5):
        starts += [x*4**(2**j) for x in starts]
    for x in range(32):
        for t, sign in ((4**x, 1), (2*4**x, -1)):
            assert sum((s <= t < 2*s)-(s <= t-1 < 2*s) for s in starts) == sign
    return "Cube      64 signed programs, H(1..3) = 1,1,2, strict-gap control, five collapses"


def brooks(z, w):
    def count(v):
        return sum(v[i:i+len(z)] == z for i in range(len(v)-len(z)+1))
    return count(w)-count(inv(w))


def integral(g0, h0, g, h, word):
    total = 0
    for i in word:
        if i == -1:
            g = red(g+(i,))
        if abs(i) == 1 and g == g0 and red(inv(h0)+h)[:1] == (3,):
            total += i
        if i in (1, 2, -2):
            g = red(g+(i,))
        elif abs(i) > 2:
            h = red(h+(i,))
    return total


def check_product():
    rng = random.Random(5903)
    zs = [(2, 2)+sum(((1,)*(v+1)+(2,) for v in bits), ())+ (1,)*3
          for bits in it.product(range(2), repeat=4)]
    for i, z in enumerate(zs):
        assert all(z[:k] != z[-k:] for k in range(1, len(z)))
        for j, t in enumerate(zs):
            assert brooks(z, t*3) == 3*(i == j)
    assert brooks((1,)*4, (1,)*6) == 3  # Overlapping 3+3 is a defect-three control.
    z = zs[7]
    chunks = [z, inv(z), z[:4], z[4:], inv(z[:4]), inv(z[4:]), (1,), (2,), (-1,), (-2,)]
    defects = set()
    for _ in range(1800):
        x, y = (red(sum(rng.choices(chunks, k=4), ())) for _ in range(2))
        defects.add(brooks(z, red(x+y))-brooks(z, x)-brooks(z, y))
    assert defects == {-1, 0, 1}
    for i, j, k in it.product((-1, 1), repeat=3):
        def opts(u, v):
            return (0, u) if u == v else (0,)
        assert max(abs(a-b-c) for a, b, c in it.product(opts(i, k), opts(i, j), opts(-j, k))) <= 1
    for g0, h0, g, h, a, c in it.product(((), (1,), (-2,)), ((), (-3,), (4,)),
                                          ((), (1,), (-2,)), ((), (-3,), (4,)), (1, 2), (3, 4)):
        assert integral(g0, h0, g, h, (a, c, -a, -c)) == -int((g, h, a, c) == (g0, h0, 1, 3))
    places = [t*4 for t in zs[:3]]
    w = red(sum((g+(1, 3, -1, -3)+inv(g) for g in places), ()))
    # Three positive cells give a concrete chain program and proof DAG.
    # The sole seed is the relator. Each shift acts on that seed and two sums join them.
    chain = {(g, ()): 1 for g in places}
    assert len(chain) == sum(abs(c) for c in chain.values()) == 3
    assert all(-integral(g, h, (), (), w) == val for (g, h), val in chain.items())
    assert red(w+inv(w)) == () and integral(places[0], (), (), (), red(w+inv(w))) == 0
    assert [integral(g, (), (), (), w) for g in places+[()]] == [-1]*3+[0]
    assert integral(places[1], (3,), (), (), w) == 0
    # An ordered product with cancellation. Reordering its factors changes its support.
    x, y = (1, 2), (-2, 1)
    assert red(x+y) != red(y+x)
    shifts, support, active = [], {()}, {(): 1}
    for u in (x, y, inv(x), inv(y), z):
        shifts.insert(0, u)
        support |= {red(u+g) for g in support}
        moved = {red(u+g): c for g, c in active.items()}
        active = {g: active.get(g, 0)-moved.get(g, 0) for g in active.keys() | moved.keys()}
        assert {g for g in active if active[g]} <= support
        assert support == {red(sum((t for b, t in zip(bits, shifts) if b), ()))
                           for bits in it.product((0, 1), repeat=len(shifts))}
    defs = {1: (1,), 2: (2,)}
    for k in range(3, 13):
        rhs = defs[k-1]+inv(defs[k-2])
        defs[k] = red(rhs)
        assert red(defs[k]+inv(rhs)) == ()
        assert red(defs[k]+rhs) or not defs[k]
    for n in range(2, 201):
        assert (n-1)**2 > n*(n-2)
        if n >= 4:
            M = math.isqrt(16*n**3-1)+1
            s = 2*n//5
            assert n*M*M-n*n*s*s > 2*s*M*M
            assert (M-1)**2 < 16*n**3 <= M*M
    # At M = n(n-2), a singular matrix lies within the permitted entry error.
    assert det([[8*(i == j)-2 for i in range(4)] for j in range(4)]) == 0
    return "Product   16 codes, 8 sign cases, 1800 pairs, translated squares, rank tests through n=200"



def rank(rows):
    pivots = {}
    for v in rows:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def combine(mask, rows):
    z = 0
    while mask:
        b = mask & -mask
        z ^= rows[b.bit_length()-1]
        mask ^= b
    return z


def check_weil():
    for p in (3, 7, 11, 19, 43, 59, 67, 83):
        squares = {j*j % p for j in range(p)}
        ident = [1 << j for j in range(p)]
        L, T = [[sum(1 << j for j in range(p) if (i+sign*j) % p not in squares)
                 for i in range(p)] for sign in (1, -1)]
        assert ([combine(row, L) for row in L] == ident) == (p != 7)
        assert rank(L) == rank(T) and (rank(L) == p) == (p != 7)
        if p == 3:
            assert [combine(row, T) for row in T] != ident
    rng = random.Random(5922)
    for _ in range(80):
        n, m = 17, rng.randint(1, 45)
        A = [rng.getrandbits(m) for _ in range(n)]
        B = [rng.getrandbits(n) for _ in range(m)]
        D = [rng.getrandbits(n) for _ in range(n)]
        out = [sum((row >> i) & 1 for row in A) for i in range(m)]
        ins = [b.bit_count() for b in B]
        deg = [a+b for a, b in zip(out, ins)]
        wires = sum(v.bit_count() for v in A+B+D)
        assert wires == sum(deg)+sum(v.bit_count() for v in D)
        value = [combine(a, B)^d for a, d in zip(A, D)]
        total = 0
        for j in range(1, 10):
            t = 1 << j
            H = sum(1 << i for i in range(m) if deg[i] >= t)
            R = [combine(a & H, B) for a in A]
            s = sum(v.bit_count() for v in D)+sum(out[i]*ins[i] for i in range(m) if deg[i] < t)
            assert rank(R) <= H.bit_count()
            assert sum((v^r).bit_count() for v, r in zip(value, R)) <= s
            total += t*H.bit_count()+Fraction(s, t)
        assert 2*total <= 5*wires
    # Below the positive-scale guard the direct-wire series exceeds its unit allocation.
    assert sum(Fraction(2)**(-j) for j in range(3)) > 1
    for b in range(128, 4097):
        width = b//3-3
        lo, hi = b-width, b-b//16
        assert 1 <= lo <= hi and 6*b < 25*(hi-lo+1)
        assert b <= 1 << (b//16)
        for j in {lo, hi, (lo+hi)//2}:
            t = 1 << j
            for p in ((1 << b)+1, (1 << (b+1))-1):
                k = 2*(p//(8*t)+1)
                assert b <= 32*k and k <= 1 << width and p < 4*k*t and 3*k*t <= p
                assert Fraction(t*(k*b//16+1)) > Fraction(b*p, 90)
                assert Fraction(b*p*p, 256*k*t) > Fraction(b*p, 90)
    assert Fraction(6, 25*90) > Fraction(5, 2000)
    assert 3*(2*((1 << 128)//(8*(1 << 128))+1))*(1 << 128) > (1 << 128)
    return "Depth 2   Paley and controls, 80 actual factorizations, integer guards B=128..4096"


def potential(rows, cuts):
    full = (1 << len(rows))-1
    return sum(w*rank(rows[i] & (full ^ mask) for i in range(len(rows)) if mask >> i & 1)
               for s, w in cuts for mask in (s, full ^ s))


def load(cuts, i, j):
    return sum(w for s, w in cuts if (s >> i ^ s >> j) & 1)


def check_graphs():
    rng = random.Random(5921)
    for L, d, want in ((12, 1, 72), (4, 2, 64), (3, 3, 108), (5, 1, 12)):
        vs = list(it.product(range(L), repeat=d))
        n = len(vs)
        edges = [(i, j) for i, j in it.combinations(range(n), 2)
                 if sum(abs(a-b) for a, b in zip(vs[i], vs[j])) == 1]
        cuts = [(sum(1 << i for i, v in enumerate(vs) if v[q] < k), 1)
                for q in range(d) for k in range(1, L)]
        rev = [1 << (n-i-1) for i in range(n)]
        assert potential(rev, cuts) == want == 2*d*L**(d-1)*(L*L//4)
        assert {load(cuts, *e) for e in edges} == {1}
        cuts += [(rng.getrandbits(n), Fraction(i, 3)) for i in range(6)]
        cap = max(load(cuts, *e) for e in edges)
        rows = [1 << i for i in range(n)]
        old = potential(rows, cuts)
        for step in range(1, 41):
            i, j = rng.choice(edges)
            if rng.getrandbits(1):
                i, j = j, i
            rows[i] ^= rows[j]
            new = potential(rows, cuts)
            assert new <= old + load(cuts, i, j) and new <= step*cap
            old = new
        distances = sum(sum(abs(a-b) for a, b in zip(x, y)) for x in vs for y in vs)
        assert n*potential(rev, cuts) <= 4*cap*distances
    # Congestion normalization cannot be omitted for repeated cuts.
    assert potential([3, 2], [(1, 1)]*2) == 2
    tree = [(i, i//2) for i in range(2, 16)]
    sub = {i: 1 << (i-1) for i in range(1, 16)}
    for i, j in reversed(tree):
        sub[j] |= sub[i]
    cuts = [(sub[i], 1) for i, _ in tree]
    mirror = [1 << (3*(1 << (i.bit_length()-1))-2-i) for i in range(1, 16)]
    assert potential(mirror, cuts) == 68 == 2*sum(s.bit_count() for s, _ in cuts)
    assert all(load(cuts, i-1, j-1) == 1 for i, j in tree)
    edges = [(i, (i+1)%8) for i in range(8)]+[(i, 8+i) for i in range(8)]
    edges += [(8+i, 8+(i+3)%8) for i in range(8)]
    phi = min(Fraction(sum((s >> i ^ s >> j) & 1 for i, j in edges), s.bit_count())
              for s in range(1, 1 << 16) if s.bit_count() <= 8)
    assert phi == Fraction(3, 4) and 2*len(edges)/phi == 64
    assert 16*15//8 == 30
    # A path cannot be assigned the expansion of a complete graph.
    half_path_boundary = sum((i < 8) != (i+1 < 8) for i in range(15))
    assert half_path_boundary < 8*8
    # Distance zero for distinct vertices would contradict even this single-cut load.
    assert load([(1, 1)], 0, 1) > 0
    return "Cuts      4 grids, 160 weighted gate steps, tree 68, GP(8,3) expansion 3/4, K16 cap 30"


def degree(tt):
    v = tt[:]
    for j in range(len(v).bit_length()-1):
        for i in range(len(v)):
            if i & (1 << j):
                v[i] ^= v[i ^ (1 << j)]
    return max((i.bit_count() for i, bit in enumerate(v) if bit), default=0)


def check_logic():
    rng = random.Random(5923)
    inputs = list(range(64))
    for t in range(5):
        table = inputs[:]
        for g in range(t):
            a = g+5 if g else 0
            table = [x ^ (((x >> a) & (x >> (g+1)) & 1) << (g+6)) for x in table]
        assert degree([(x >> (5+t if t else 0)) & 1 for x in table]) == t+1
        for _ in range(15):
            table = inputs[:]
            for gate in range(5*t+4):
                target, a, b = rng.sample(range(9), 3)
                mask = 0 if gate % 5 == 0 else 1 << a
                if gate % 5 == 4:
                    mask |= 1 << b
                table = [x ^ ((x & mask == mask) << target) for x in table]
            assert max(degree([(x >> i) & 1 for x in table]) for i in range(9)) <= t+1
    cascade = None
    for r in range(1, 5):
        gate = [x ^ (((x >> (2*r-1)) & (x >> (2*r)) & 1) << (r-1)) for x in range(512)]
        cascade = gate if cascade is None else [cascade[gate[cascade[gate[x]]]] for x in range(512)]
        mask = (2**(r+1)-1) << r
        assert cascade == [x ^ (x & mask == mask) for x in range(512)]
        assert degree([x & 1 for x in cascade]) == r+1
    for n in range(2, 8):
        p = list(range(1 << n))
        rng.shuffle(p)
        for i in range(n):
            bits = [(x >> i) & 1 for x in p]
            assert sum(bits) == 1 << (n-1) and degree(bits) <= n-1
        assert degree([0]*(len(p)-1)+[1]) == n
    assert degree([0, 1]) == 1
    return "Logic     75 circuits, 5 tight chains, 4 commutators, reversible and unbalanced controls"



def section(status, key):
    sep = "## " + key + "\n\n" + chr(96)*3 + "text\n"
    assert status.count(sep) == 1
    data, end, _ = status.split(sep)[1].partition(chr(96)*3 + "\n")
    assert end and data.endswith("\n")
    return data


def records(rows):
    for folder, pins in ((HERE, SOURCE), (FRONT, LEAN)):
        for name, sha in pins.items():
            assert digest((folder / name).read_bytes()) == sha, name
    assert set(LEAN) == {x+".lean" for x in FILES}
    cap = (FRONT / "Track59.lean").read_text()
    names = [r[2] for r in rows if not r[4]]
    thms = [r[2] for r in rows if not r[4] and r[3] == "theorem"][:-1]
    assert re.findall(r"type_of% @([\w.]+)", cap) == thms
    assert re.findall(r"@([\w.]+)", cap.split(" :=")[1]) == thms
    assert (len(rows), len(names), len(thms)) == (246, 203, 82)
    anchors = {r[2]: (r[0], r[1]) for r in rows}
    for name in DOCS:
        md = (HERE / name).read_text()
        assert "file"+"://" not in md
        refs = re.findall(r"\[([\w.]+)\]\(\.\./\.\./\.\./RhoFloor/Frontier/(\w+)\.lean#L(\d+)\)", md)
        assert len(refs) == md.count("#L") and refs
        for sym, file, line in refs:
            assert anchors[sym] == (file, int(line)), (sym, file, line)
        if name == DOCS[-1]:
            assert [r[0] for r in refs] == [r[2] for r in rows]
            status = md
            for file in FILES:
                code = (FRONT / (file+".lean")).read_bytes()
                data = [x for x in rows if x[0] == file]
                public = [x for x in data if not x[-1]]
                count = sum(x[3] == "theorem" for x in public)
                line = (f"| {file} | {len(code.splitlines())} | {len(public)} | {count} | "
                        f"{len(data)-len(public)} | {digest(code)} |")
                assert line in status, line
            assert all(sha in status for sha in SOURCE.values())
    blocks = {key: section(status, key) for key in ("Build", "Audit", "Alignment", "Verifier")}
    assert {k: digest(v.encode()) for k, v in blocks.items()} == RECORDS
    assert "Build completed successfully" in blocks["Build"]
    assert blocks["Build"].count("-DwarningAsError=true") == 6
    assert blocks["Build"].count(" ".join(WRAP)) == 7
    assert "error:" not in blocks["Build"].lower() and "warning:" not in blocks["Build"].lower()
    assert blocks["Alignment"] == f"isDefEq checked all {len(thms)} theorem types in order.\n"
    audit = re.sub(r"\n ", " ", blocks["Audit"])
    found, deps = [], set()
    for line in audit.splitlines():
        m = re.fullmatch(r"'RhoFloor\.Track59\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        assert m, line
        found.append(m[1])
        if m[2]:
            deps.update(m[2].split(", "))
    assert found[:len(names)] == names and len(set(found)) == len(found) == 561
    assert deps == {"propext", "Classical.choice", "Quot.sound"}
    return blocks


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert sys.argv[1:] in ([], ["--replay"])
    tree = ast.parse(Path(__file__).read_text())
    defs = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    calls = {n.func.id for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    assert not defs-calls, defs-calls
    rows = inventory()
    blocks = records(rows)
    if sys.argv[1:]:
        replay(rows, blocks)
    output = "\n".join([check_words(), check_cube(), check_product(), check_weil(),
                        check_graphs(), check_logic(),
                        "Record    7 hashes, 246 anchors, 203 public declarations, 561 dependency results, 82 conjuncts",
                        "Track 59 checks passed."]) + "\n"
    assert output == blocks["Verifier"]
    print(output, end="")


if __name__ == "__main__":
    main()
