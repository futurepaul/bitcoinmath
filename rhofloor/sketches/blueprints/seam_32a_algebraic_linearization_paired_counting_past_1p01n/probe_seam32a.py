"""Finite audits for Seam 32A. Only integers and exact rational arithmetic."""
if not __debug__:
    raise RuntimeError("Seam 32A needs enabled assertions")

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import os
from random import Random
import resource
import sys


def bit(i):
    return 1 << i


def bits(a):
    while a:
        u = a & -a
        yield u
        a ^= u


def xor(xs):
    a = 0
    for x in xs:
        a ^= x
    return a


def par(a):
    return a.bit_count() & 1


def chi(a):
    return 1 - 2 * a


def basis(xs):
    piv = {}
    for a in xs:
        while a:
            i = a.bit_length()
            if i not in piv:
                piv[i] = a
                break
            a ^= piv[i]
    return tuple(piv.values())


def rank(xs):
    return len(basis(xs))


def span(rows):
    a = [0]
    for v in rows:
        a += [x ^ v for x in a]
    return a


def walsh(a):
    a = list(a)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            for j in range(i, i+h):
                a[j], a[j+h] = a[j]+a[j+h], a[j]-a[j+h]
        h *= 2
    return a


# Affine forms use bit zero for one. Squarefree monomials omit that bit.
def ev(a, x):
    return par(a & (2*x+1))


def poly(a):
    return {i & ~1 for i in bits(a)}


def mul(a, b):
    c = set()
    for x in a:
        for y in b:
            c ^= {x | y}
    return c


def peval(p, x):
    return sum((2*x & m) == m for m in p) & 1


def deg(p):
    return max((a.bit_count() for a in p), default=-1)


def anf(table):
    a = list(table)
    for i in bits(len(a)-1):
        for j in range(len(a)):
            if j & i:
                a[j] ^= a[j ^ i]
    return {2*i for i, v in enumerate(a) if v}


def linear(a, wires):
    return xor(wires[u.bit_length()-1] for u in bits(a))


def constraint(free, a):
    """One equation a=0. Return remaining axes and pivot replacement."""
    if a == 1:
        return None
    p = (a & ~1) & -(a & ~1)
    assert not p or free & p
    return free ^ p, p, a


def affine_sub(a, p, eq):
    return a ^ eq if a & p else a


def poly_sub(q, p, eq):
    out = set()
    for m in q:
        out ^= mul({m ^ p}, poly(eq ^ p)) if m & p else {m}
    return out


def gaussian(free, q):
    """Signed sum. Sum one variable in x L + Q, then solve L=0."""
    assert deg(q) <= 2
    mult = 1
    while free:
        x = free & -free
        free ^= x
        l = xor((m ^ x) or 1 for m in q if m & x)
        step = constraint(free, l)
        if step is None:
            return 0
        free, p, eq = step
        q = poly_sub({m for m in q if not m & x}, p, eq)
        mult *= 2
    return mult * chi(int(0 in q))


class Program:
    def __init__(self, n):
        self.n = n
        self.g = []
        self.out = 0

    def gate(self, a, b):
        j = self.n + 1 + len(self.g)
        assert 0 <= a < bit(j) and 0 <= b < bit(j)
        self.g.append((a, b))
        return bit(j)

    def run(self, x):
        v = 2*x+1
        for i, (a, b) in enumerate(self.g, self.n+1):
            v |= (par(a & v) & par(b & v)) << i
        return par(self.out & v), v >> (self.n+1)

    def truth(self):
        return [self.run(x)[0] for x in range(bit(self.n))]


def exact(p):
    return sum(map(chi, p.truth()))


def translated(p, delta):
    # Independent columns in the section plus the first column delta.
    assert delta
    pivot = delta & -delta
    cols = list(bits((bit(p.n)-1) ^ pivot))
    assert rank([delta]+cols) == p.n
    return [sum(bit(i+1) for i, col in enumerate(cols) if col & row)
            for row in bits(bit(p.n)-1)], delta


def section_sum(p, delta):
    return sum(chi(p.run(x)[0] ^ p.run(x ^ delta)[0])
               for x in range(bit(p.n)) if not x & (delta & -delta))


def build(p, chart, flip, both=True):
    """Compile one or both copies. Intern each homogeneous two-plane once."""
    n = max([0]+[a.bit_length()-1 for a in chart])
    out = Program(n)
    cache = {}

    def gate(a, b):
        u, v = a & ~1, b & ~1
        c = (a & b & 1) ^ (v if a & 1 else 0) ^ (u if b & 1 else 0)
        if not u or not v:
            return c
        if u == v:
            return c ^ u
        x, y, _ = sorted((u, v, u ^ v))
        if (x, y) not in cache:
            cache[x, y] = out.gate(x, y)
        return c ^ cache[x, y] ^ (x if x in (u, v) and y not in (u, v) else
                                 y if y in (u, v) and x not in (u, v) else 0)

    for side in range(1 + int(both)):
        w = [1]+[a ^ (side & (flip >> i)) for i, a in enumerate(chart)]
        for a, b in p.g:
            w.append(gate(linear(a, w), linear(b, w)))
        out.out ^= linear(p.out, w)

    live = out.out >> (n+1)
    for i in reversed(range(len(out.g))):
        if live & bit(i):
            a, b = out.g[i]
            live |= (a | b) >> (n+1)
    ans = Program(n)
    w = [bit(i) for i in range(n+1)]
    for i, (a, b) in enumerate(out.g):
        w.append(ans.gate(linear(a, w), linear(b, w)) if live & bit(i) else 0)
    ans.out = linear(out.out, w)
    return ans


def differences(p, chart, delta, cap):
    # Keep value and exact difference on the section, with a degree cutoff.
    base = [poly(a) for a in [1]+chart]
    diff = [set()]+[poly((delta >> i) & 1) for i in range(p.n)]

    def read(a, xs):
        c = set()
        for u in bits(a):
            c ^= xs[u.bit_length()-1]
        return c

    for a, b in p.g:
        u, v = read(a, base), read(b, base)
        da, db = read(a, diff), read(b, diff)
        d = mul(da, v) ^ mul(u, db) ^ mul(da, db)
        z = mul(u, v)
        if max(deg(z), deg(d)) > cap:
            return None
        diff.append(d)
        base.append(z)
    return read(p.out, diff), diff[p.n+1:]


def powers(n):
    return [bit(i+1) for i in range(n)]


def restrict(chart, row, value):
    a = linear(row, [1]+chart) ^ value
    if not a & ~1:
        return None if a else chart
    x = max(bits(a))
    reduced = [affine_sub(f, x, a) for f in chart]
    return [(f & (x-1)) ^ ((f >> 1) & -x) for f in reduced]


def band(rows, chart):
    cells = [chart]
    for row in rows:
        cells = [s for c in cells for h in (0, 1)
                 if (s := restrict(c, row, h)) is not None]
    return cells


def five(ys):
    # Linear y_i, including offsets. Return coefficients, phase, tests, unary.
    v = ys + [xor(ys)]
    q = set()
    for a, b in combinations(v, 2):
        q ^= mul(poly(a), poly(b))
    return [(5, set(), [], 1 ^ v[-1]), (-3, q, [], 1 ^ v[-1]),
            (15, poly(v[0]), [a ^ v[0] for a in ys[1:]], v[0])]


def dual(p, stats):
    """Force the Fourier solver independently of the raw rank dispatch."""
    s, n = len(p.g), p.n
    free = bit(2*s+1)-2
    q = set()
    masks = [p.out >> i & 1 for i in range(n+1+s)]
    for i, g in enumerate(p.g):
        a, b = bit(2*i+1), bit(2*i+2)
        q ^= {a | b}
        for f, y in zip(g, (a, b)):
            for x in bits(f):
                masks[x.bit_length()-1] ^= y
    q ^= poly(masks[0])
    triples = [(masks[n+1+i], bit(2*i+1), bit(2*i+2)) for i in range(s)]

    def rec(free, q, gates, ys, tests):
        while tests:
            step = constraint(free, tests.pop())
            if step is None:
                return 0
            free, x, eq = step
            if x:
                def sub(a):
                    return affine_sub(a, x, eq)
                q = poly_sub(q, x, eq)
                gates = [tuple(map(sub, g)) for g in gates]
                ys, tests = list(map(sub, ys)), list(map(sub, tests))
        if gates:
            (l, a, b), *gs = gates
            if l < 2:
                return rec(free, q, gs, ys, []) if l else 2*rec(free, q, gs, ys, [a, b])
            if rank([i & ~1 for i in (l, a, b)]) == 1:
                if all(i in (0, l) for i in (a, b)):
                    return rec(free, q, gs, ys+[l], [])
                return rec(free, q, gs, ys, [l ^ 1])
            stats["dual_split"] += 1
            return (2*rec(free, q, gs, ys, [l, a, b])
                    + rec(free, q, gs, ys, [l ^ 1]))
        if ys and 5*free.bit_count() <= 2*len(ys):
            stats["unary_enum"] += 1
            return sum(chi(peval(q, x >> 1)) * bit(sum(not par((x | 1) & v) for v in ys))
                       for x in span(list(bits(free))))
        if len(ys) >= 5:
            stats["five"] += 1
            return sum(c*rec(free, q ^ phase, [], ys[5:]+[u], eqs)
                       for c, phase, eqs, u in five(ys[:5]))
        if ys:
            return sum(rec(free, q, [], [], [a for a, j in zip(ys, sel) if j])
                       for sel in product(range(2), repeat=len(ys)))
        stats["gauss"] += 1
        return gaussian(free, q)

    t = F(bit(n) * rec(free, q, triples, [], masks[1:n+1]), bit(s))
    assert t.denominator == 1
    return t.numerator


def adaptive(p, delta, stats, try_dual=True):
    chart, _ = translated(p, delta)

    def solve(c):
        n = max([0]+[a.bit_length()-1 for a in c])
        d = differences(p, c, delta, 3)
        if d is not None and deg(d[0]) <= 2:
            stats["leaf"] += 1
            return gaussian(bit(n+1)-2, d[0])
        pr = build(p, c, delta)
        if try_dual and 17*len(pr.g) < 20*n:
            stats["early_dual"] += 1
            return dual(pr, stats)
        # At the first unresolved pair with affine operands, expose d_i
        # if possible, otherwise an operand. Constants and squares are free.
        w = [1]+c
        changes = [0]+[delta >> i & 1 for i in range(p.n)]
        for a, b in p.g:
            u, v = linear(a, w), linear(b, w)
            da, db = linear(a, changes), linear(b, changes)
            d = (v if da else 0) ^ (u if db else 0) ^ (da & db)
            uv = mul(poly(u), poly(v))
            if d > 1 or deg(uv) > 1:
                row = d if d > 1 else u
                stats["active" if d > 1 else "invariant"] += 1
                x = max(bits(row))
                def child(h):
                    tmp = [affine_sub(a, x, row ^ h) for a in c]
                    return [(f & (x-1)) ^ ((f >> 1) & -x) for f in tmp]
                return solve(child(0))+solve(child(1))
            w.append(xor(a or 1 for a in uv))
            changes.append(d)
        raise AssertionError("all wires affine but missed terminal test")
    return solve(chart)


def seam31(m, ell):
    # t,x,y,b,k. Projection for T. Compile the actual mod-three algorithm.
    p = Program(2*m+3)
    t, *raw = powers(p.n)
    x, y, b, k = raw[:m], raw[m:2*m], raw[-2], raw[-1]
    z = [p.gate(a ^ t, v) for a, v in zip(x, y)]
    g = p.gate(p.gate(b, k), xor(z))
    pz = [0]+[xor(z[i] for i in range(j+1) if i == j or (i ^ j) & 1)
              for j in range(m-1)]
    w = [p.gate(x[i] ^ pz[i] ^ g, y[i-1] ^ t) for i in range(m)]
    u, v = xor(y[:m-1:2]), xor(y[1:m-1:2])
    h = u ^ v ^ p.gate(u, v)
    data = list(y[:ell])
    goal = 0
    while len(data) > 2:
        a, d, e = data[:3]
        data = data[3:]+[a ^ d ^ e, 1 ^ e ^ p.gate(a ^ e, d ^ e)]
        goal = (goal+1) % 3
    a, d = data
    test = a ^ d if goal == 1 else p.gate(a ^ int(goal == 0), d ^ int(goal == 0))
    p.out = xor(w) ^ p.gate(t, xor(x) ^ xor(pz) ^ h ^ p.gate(1 ^ b, test))
    return p


def right_rows(p):
    return basis((b & ~3) for a, b in p.g if b < bit(p.n+1))


def old_example():
    for m, ell in [(4, 4), (6, 5), (6, 6)]:
        p = seam31(m, ell)
        assert len(p.g) == 2*m+ell+4-int(ell % 3 == 0)
        rows = right_rows(p)
        chart, _ = translated(p, 1)
        assert len(rows) <= m+2
        total = 0
        for c in band(rows, chart):
            q, _ = differences(p, c, 1, 3)
            assert deg(q) <= 1
            total += gaussian(bit(p.n-len(rows))-2, q)
        prob = F(sum(comb(ell, i) for i in range(0, ell+1, 3)), bit(ell))
        assert total == section_sum(p, 1) == bit(p.n-1)*(F(3, 4)-prob)
    p = seam31(198, 4)
    assert len(right_rows(p)) <= 200
    print("31A    right-slot restrictions match the formula; large rank", len(right_rows(p)))


def solver_tests(rng):
    counts = Counter()
    for v in product((0, 1), repeat=5):
        val = sum(c * chi(int(0 in q)) * (2-u)
                  for c, q, eqs, u in five(list(v)) if not any(eqs))
        assert val == bit(v.count(0))
    for i in range(240):
        n = 3 + i % 6
        p = Program(n)
        for j in range(2 + i % 8):
            p.gate(rng.getrandbits(n+1+j), rng.getrandbits(n+1+j))
        p.out = rng.getrandbits(n+len(p.g)) | bit(n+len(p.g))
        delta = rng.randrange(1, bit(n))
        c, _ = translated(p, delta)
        pair = build(p, c, delta)
        d, tr = differences(p, c, delta, n)
        assert anf(pair.truth()) == d
        target = section_sum(p, delta)
        assert exact(pair) == target == adaptive(p, delta, counts, False)
        assert target == adaptive(p, delta, counts)
        counts["vary"] += int(abs(target) < bit(n-1))
        counts["high"] += int(deg(d) > 2)
        counts["shared"] += int(len(pair.g) < len(p.g)*2)
        if i % 8 < 6:
            assert dual(p, counts) == exact(p)
            assert dual(pair, counts) == target
        for t in range(4):
            x = rng.randrange(bit(n-1))
            a = sum(ev(f, x) << j for j, f in enumerate(c))
            z, w = p.run(a)[1], p.run(a ^ delta)[1]
            assert z ^ w == sum(peval(q, x) << j for j, q in enumerate(tr))
    # A genuinely active top gate with an affine (toggle) operand.
    p = Program(5)
    t, a, b, c, d = powers(5)
    p.out = p.gate(t, p.gate(a, p.gate(b, p.gate(c, d))))
    q, dz = differences(p, translated(p, 1)[0], 1, 5)
    assert deg(q) == 4 and not any(dz[:-1])
    for n in range(11):
        free = bit(n+1)-2
        for _ in range(32):
            q = poly(rng.getrandbits(n+1))
            for _ in range(n):
                q ^= mul(poly(rng.getrandbits(n+1)), poly(rng.getrandbits(n+1)))
            assert gaussian(free, q) == sum(chi(peval(q, x)) for x in range(bit(n)))
    p = Program(11)
    v = powers(11)
    for j in range(5):
        p.out ^= p.gate(v[2*j], v[2*j+1])
    p.out = p.gate(v[-1], p.out)
    assert adaptive(p, bit(10), counts) == 32
    p = Program(15)
    for i in range(5):
        u, v, w = powers(15)[3*i:3*i+3]
        p.out ^= p.gate(u ^ p.gate(u, v), w)
    assert dual(p, counts) == exact(p) == 6**5 and counts["five"] > 0
    # Interspersed raw controls and first-bank sharing, then force the dual.
    for trial in range(18):
        p = Program(7)
        t, a, b, c, d, e, f = powers(p.n)
        z = p.gate(t ^ a, b)
        u = p.gate(t ^ c, z ^ a)
        v = p.gate(d, e ^ t)
        w = p.gate(f, u ^ z ^ v ^ d)
        p.out = p.gate(w ^ v ^ t ^ rng.getrandbits(8), u ^ b ^ z)
        charts = band([c, f], translated(p, 1)[0])
        compiled = [build(p, ch, 1) for ch in charts]
        assert max(len(b.g) for b in compiled) <= 4
        assert sum(dual(b, counts) for b in compiled) == section_sum(p, 1)
    # A fully quadratic graph lift. Each graph frequency is a Dickson call.
    for n in range(2, 7):
        for s in range(1, 7):
            p = Program(n)
            for j in range(s):
                p.gate(rng.getrandbits(n+j+1), rng.getrandbits(n+j+1))
            p.out = bit(n+s)
            raw = powers(n)
            D = build(p, raw, 1)
            signed = 0
            k = len(D.g)
            for mask in range(bit(k)):
                q = poly(D.out)
                for j, (a, b) in enumerate(D.g):
                    if mask & bit(j):
                        q ^= mul(poly(a), poly(b)) ^ {bit(n+j+1)}
                signed += gaussian(bit(n+k+1)-2, q)
            assert signed == bit(k)*exact(D)
    assert min(counts[k] for k in ("vary", "high", "invariant", "active", "early_dual")) > 0
    assert F(66, 100)**5 > F(1, 8) and (F(66, 100)+F(66, 100)**2)**25 < 16
    assert 3**5 < 2**8
    print("solver", dict(counts))


# A polynomial-basis finite field, built deterministically.
def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def modulus(r):
    for f in range(bit(r)+1, bit(r+1), 2):
        if all(remainder(f, g) for g in range(2, bit(r//2+1))):
            return f
    raise AssertionError("irreducible missing")


def times(x, y, f):
    return remainder(xor(x << (k.bit_length()-1) for k in bits(y)), f)


def sampler(k, r):
    f = modulus(r)
    hist = Counter()
    for a in range(bit(r)):
        t, word = 1, []
        for i in range(k):
            word.append(t)
            t = times(t, a, f)
        for b in range(bit(r)):
            hist[sum(par(b & u) << j for j, u in enumerate(word))] += 1
    return hist


def distro(k, hist):
    return [F(hist[v], hist.total()) for v in range(bit(k))]


def bads(answers, clauses):
    return sum(bit(j) for j, clause in enumerate(clauses)
               if all(answers[i] == val for i, val in clause))


def whole(viol, m, rows, d, source=None):
    n = len(viol).bit_length()-1
    total = 0
    for a, mult in rows.items():
        vals = [par(a & w) for w in viol]
        q = anf(vals)
        assert a < bit(m) and deg(q) <= d
        if d <= 2:
            bias = F(gaussian(bit(n+1)-2, q), bit(n))
        else:
            bias = sum(u*chi(y) for y, u in zip(vals, source))
        total += mult*(1-bias)
    return total / rows.total()


def root_spectrum(n, r):
    vals = [F(1)]
    for a in range(1, bit(n)):
        x = 2
        for _ in range(r):
            x = times(x, x, a)
        f, g = a, x ^ 2
        while g:
            f, g = g, remainder(f, g)
        vals.append(F(f.bit_length()-1, bit(r)))
    return vals


def score_tests():
    # Use a nonuniform distribution and deterministic convolution.
    n, r, d = 7, 4, 3
    w = distro(n, sampler(n, r))
    hat = walsh(w)
    assert 0 < max(hat[1:]) <= F(n-1, bit(r))
    conv = [x / bit(n) for x in walsh([u**d for u in hat])]
    assert sum(conv) == 1 and min(conv) >= 0
    clauses = [[(0, 0), (1, 1), (2, 0)], [(0, 1), (3, 1), (4, 0)],
               [(1, 1), (4, 1), (6, 1)], [(3, 0), (2, 1), (5, 0)]]
    tests = sampler(len(clauses), 5)
    assert max(walsh(distro(len(clauses), tests))[1:]) <= F(3, 32)
    # One common word at projected addresses. The word is parity of 3 inputs.
    proj = [1, 2, 4, 8, 16, 32, 64]
    viol = [bads([par(a & x) for a in proj], clauses) for x in range(bit(n))]
    true = F(sum(bool(v) for v in viol), bit(n))
    assert 0 < true < 1 and max(v.bit_count() for v in viol) >= 2
    calc = whole(viol, 4, tests, 3, conv)
    assert calc != true and abs(calc-true) < F(1, 6)
    assert any(deg(anf([v >> j & 1 for v in viol])) == 3 for j in range(4))
    # The OR can have degree above two while every tested sum is quadratic.
    v2 = [sum(((x >> (2*i) & 3) == 3) << i for i in range(3)) for x in range(64)]
    assert deg(anf(map_bool(v2))) == 6
    q2 = whole(v2, 3, sampler(3, 4), 2)
    assert 0 < abs(q2 - F(37, 64)) <= F(1, 8)
    # Binary polynomials of degree < n count the frequencies exactly.
    assert root_spectrum(n, r) == hat
    rbig = 35
    spectrum = root_spectrum(n, rbig)
    assert 0 < max(spectrum[1:]) <= F(1, bit(32))
    dist = [x / bit(n) for x in walsh([u**d for u in spectrum])]
    assert min(dist) >= 0 and sum(dist) == 1
    certified = whole(viol, 4, sampler(4, 6), d, dist)
    assert certified != true and abs(certified-true) < F(1, 6)
    # Use the actual word queries for parity data.
    projword = Program(3)
    projword.out = xor(powers(3))
    assert all(v == bads([projword.run((x >> i) & 1)[0] for i in range(n)], clauses)
               for x, v in enumerate(viol))
    for m in range(1, 8):
        assert root_spectrum(m, 4) == walsh(distro(m, sampler(m, 4)))
    for r in (5, 8, 13, 17):
        f = modulus(r)
        assert times(3, 7, f) == 9
        assert times(3, bit(r-1), f) == (bit(r-1) ^ bit(r) ^ f)
    for u, v, z, w in product((0, 1), repeat=4):
        cost = u*v - 2*u*z - 2*v*z + 3*z + z*w
        assert cost >= u*v*w and (z != u*v or cost == u*v*w)
        assert 2*u*v == u+v-(u ^ v)
    # Translates hitting sparse violations. Shift set generated above.
    rare = {1, 4, 5, 7}
    p = F(len(rare), 128)
    shift = sampler(7, 7)
    mass = [sum(wt for a, wt in shift.items() if (x ^ a) in rare)
            for x in range(128)]
    var = sum((F(u, shift.total())-p)**2 for u in mass) / 128
    assert 0 < var <= F(6, 128)**2*p*(1-p)
    assert mass.count(0) * p*p <= 128*var
    assert (F(1, 16)+F(1, 16)) < F(1, 6)
    print("whole  cubic true/estimate", true, calc, "quadratic", F(37, 64), q2,
          "shift variance", var)


def map_bool(xs):
    return [int(bool(x)) for x in xs]


def projected_tests():
    # Two projected reads of the very same circuit give an equality clause pair.
    n = 6
    p = Program(n+1)
    t, a, b, c, d, u, v = powers(p.n)
    p.out = p.gate(a, u) ^ p.gate(t, p.gate(a ^ v, p.gate(b, c ^ d)))
    mismatch = [(p.run(2*x)[0] ^ p.run(2*x+1)[0]) for x in range(bit(n))]
    assert deg(anf(mismatch)) == 3 and sum(mismatch) == 8
    clauses = [[(0, 0), (1, 1)], [(0, 1), (1, 0)]]
    shifts = sampler(n, 7)
    v = [bads([p.run(2*x+i)[0] for i in range(2)], clauses) for x in range(64)]
    assert all(par(b) == w for b, w in zip(v, mismatch))
    assert all(any(mismatch[x ^ a] for a in shifts) for x in range(64))
    tests = sampler(2, 5)
    miss = sum(weight for a, weight in tests.items()
               if deg(anf([par(a & b) for b in v])) > 2)
    assert F(miss, tests.total()) >= F(15, 32)
    # The same word is visible through projections with negations and constants.
    for a in shifts:
        assert deg(anf([mismatch[x ^ a] for x in range(64)])) == 3
    # All 64 patterns of the independent six-bit experiment, and a fixed toggle.
    for marker in range(2):
        D = [marker ^ int(x & 7 == 7) ^ int(x >> 3 == 7) for x in range(64)]
        rho = F(7 if not marker else 25, 32)
        assert F(sum(D), 64) == rho
        for numerator in range(17):
            pred = F(numerator, 16)
            err = sum(abs(x-pred) for x in D)/64
            assert err == rho + (1-2*rho)*pred and err >= F(7, 32)
    # Nonconstant bounded predictors with short quadratic expansions.
    rho = [F(7+18*(x & 1), 32) for x in range(64)]
    for l in range(1, 64):
        q = [par(x & l) ^ int(x & 3 == 3) for x in range(64)]
        pred = [F(1, 2)+F(chi(b), 4) for b in q]
        error = sum(abs(y-v) for y, v in zip(mismatch, pred))
        proxy = sum(y+(1-2*y)*v for y, v in zip(rho, pred))
        assert proxy >= 64*F(7, 32)
        assert error-proxy == -sum((y-r)*chi(b) for y, r, b in zip(mismatch, rho, q))/2
    print("routed translated equalities reject every seed; high-degree mask mass",
          F(miss, tests.total()))


def dense(rng, N, length, q, M, J, K):
    # t is first. Enforce full rank at both banks by rejection on their raw rows.
    m, n = N//2, N-1
    t = 2
    p = Program(N)
    assert 0 <= q <= length-m-1 and 2*(length-m-1) >= N
    for tries in range(256):
        rows = [rng.getrandbits(N+1) & ~2 for _ in range(2*m)]
        if (rank([(a >> 1) | (1-i % 2) for i, a in enumerate(rows)]) == N
                and rank([a >> 2 for a in rows[1::2]]) == m):
            break
    else:
        raise AssertionError('first rank')
    z = [p.gate(u ^ t, v) for u, v in zip(rows[::2], rows[1::2])]
    g = p.gate((rng.getrandbits(N+1) | t), (rng.getrandbits(N+1) & ~t) ^ xor(z))
    l = length-m-1
    for tries in range(256):
        wrows = [rng.getrandbits(N+1) for _ in range(2*l)]
        for j in range(q, l):
            wrows[2*j] |= t
        if rank(a >> 1 for a in wrows) == N:
            break
    else:
        raise AssertionError('second rank')
    w = []
    for i in range(l):
        prev = m+1+i
        a, b = wrows[2*i:2*i+2]
        if i < q:
            a ^= rng.getrandbits(prev) << (N+1)
        b ^= (rng.getrandbits(prev) << (N+1)) | g
        w.append(p.gate(a, b))
    assert len(p.g) == length
    common = xor(z) ^ p.gate(t, xor(rows[1::2]))

    def mask():
        return (rng.getrandbits(length) << (N+1)) | rng.getrandbits(1)

    flags = []
    for _ in range(3):
        flags.append(xor(p.gate(mask(), p.gate(mask(), mask())) for _ in range(M)))
    core = p.gate(flags[0], p.gate(flags[1], flags[2]))
    sparse = 0
    for _ in range(J):
        a = mask()
        for _ in range(K):
            a = p.gate(a, mask())
        sparse ^= a
    p.out = common ^ core ^ p.gate(t, sparse)
    assert len(p.g) == length+6*M+4+J*K
    return p, common, flags, sparse


def banks(p, length, q):
    N = p.n
    m = N//2
    z, w = p.g[:m], p.g[m+1:length]
    raw = bit(N+1)-2
    for bank in (z, w):
        assert rank((a & raw) for pair in bank for a in pair) == N
        assert rank((a & raw) >> 2 for pair in bank for a in pair) == N-1
        if N <= 12:
            # No readout coordinate or appended identity in either test.
            assert len({sum(ev(a, x) << j for j, a in enumerate(sum(bank, ())))
                        for x in range(bit(N))}) == bit(N)
    assert p.g[m][1] >> (N+1) == bit(m)-1
    assert all(b & bit(N+m+1) for a, b in w)
    return basis((a & ~3) for a, _ in w[q:])


def flats(n, d):
    # RREF bases and unique coset representatives.
    for piv in combinations(range(n), d):
        outside = sorted(set(range(n))-set(piv))
        positions = [(i, j) for i, u in enumerate(piv) for j in outside if j > u]
        for opt in range(bit(len(positions))):
            v = [bit(x) for x in piv]
            for j, (k, u) in enumerate(positions):
                if opt & bit(j):
                    v[k] |= bit(u)
            a = span(v)
            for offset in span([bit(x) for x in outside]):
                yield [x ^ offset for x in a]


def corr4(q):
    return sum(a**4 for a in walsh(map(chi, q)))


def toy(rng):
    stats = Counter()
    # Polynomial size finite analogues. Measure failure as well as success.
    for q in (1, 3):
        for trial in range(12):
            N, length = 8, 11
            p, common, flags, sparse = dense(rng, N, length, q, 2, 1, 3)
            selectors = banks(p, length, q)
            chart, _ = translated(p, 1)
            truth, deltas = [], []
            for x in range(bit(N-1)):
                z, u = p.run(2*x)
                w, v = p.run(2*x+1)
                a, b = (u << (N+1)) | (4*x+1), (v << (N+1)) | (4*x+3)
                assert par(a & common) == par(b & common)
                def core(r):
                    return int(all(par(r & f) for f in flags))
                assert z ^ w == core(a) ^ core(b) ^ par(b & sparse)
                truth.append(z ^ w)
                deltas.append((u ^ v) & (bit(length)-1))
            assert abs(sum(map(chi, truth))) < len(truth)
            stats["trials"] += 1
            stats["diff_rank"] += rank(deltas)
            stats["support"] += len(set(deltas))
            stats["degree"] += deg(anf(truth))
            cells = band(selectors, chart)
            traced = [build(p, c, 1) for c in cells]
            assert sum(map(exact, traced)) == sum(map(chi, truth))
            assert all(len(b.g) <= N//2 + 2*(len(p.g)-N//2-len(selectors)) for b in traced)
            for j in (0, 1):
                full = p.truth()[j::2]
                stats["fourth"] += corr4(full)
            if trial == 0:
                for cell in flats(N-1, 5):
                    vals = [truth[i] for i in cell]
                    k = deg(anf(vals))
                    stats["flats"] += 1
                    stats["quadratic"] += int(k <= 2)
                    # Compute the actual side-zero rank modulo affine on the cell.
                    affine = [bit(32)-1]+[sum((x >> j & 1) << x for x in range(32))
                                          for j in range(5)]
                    wires = [p.run(x << 1)[1] for x in cell]
                    a = rank(affine+[sum((v >> i & 1) << j for j, v in enumerate(wires))
                                     for i in range(length)])-len(affine)
                    stats["lift_ge_5"] += int(a >= 5)
    assert stats["flats"] == 2*4*2667
    assert stats["lift_ge_5"] == stats["flats"] and stats["degree"] > 100
    print("dense ", dict(stats))


def large(rng):
    N = 1600
    length = 1603
    q = 35
    p, common, flags, sparse = dense(rng, N, length, q, 1, 1, 3)
    assert len(p.g) == 101*N//100
    pins = banks(p, length, q)
    assert len(pins) >= len(p.g)-N//2-60
    r = bit(N+1)-2
    assert all((a & r) > 0 for pair in p.g[:length] for a in pair)
    seen, values, markers = set(), set(), set()
    for x in [rng.getrandbits(N-1) for _ in range(256)]:
        a, u = p.run(x << 1)
        b, v = p.run((x << 1)+1)
        da = (u ^ v) & (bit(length)-1)
        seen.add(da)
        values.add(a ^ b)
        markers.add(par(sparse & ((v << (N+1)) | (4*x+3))))
    assert len(seen) == 256 and values == markers == {0, 1}
    # A second realization with two old masks at nearly all later gates.
    hard, _, _, _ = dense(rng, N, length, 800, 1, 1, 3)
    assert len(banks(hard, length, 800)) == 2
    sample_rows = []
    for j in range(4000):
        x = rng.getrandbits(N-1)
        a = hard.run(2*x)[1] & (bit(length)-1)
        b = hard.run(2*x+1)[1] & (bit(length)-1)
        sample_rows.append((a << (length+N)) ^ (b << N) ^ (2*x+1))
    assert rank(row & (bit(N)-1) for row in sample_rows) == N
    observed = rank(sample_rows) - N
    assert observed >= 20*(N-1)//17+1
    assert sum(((row ^ (row >> length)) >> N & (bit(length)-1)).bit_count()
               for row in sample_rows) > 1000*length
    assert (F(3, 2)-F(20, 17)*F(92, 100))*F(42, 100) > F(92, 100)*F(8, 100)
    print("joint  sample rank modulo affine", observed)
    # Larger exact ratio including nonempty sparse correction, tested symbolically.
    N = 1000000
    K = 4*(N-1).bit_length()
    J, M = N//(5000*K), N//50000
    L = 101*N//100-6*M-4-J*K
    q = 22*N//1000
    R = L-1-N//2-q
    assert min(M, J) > 0 and L > 1009*N//1000
    assert R + F(17, 20)*(N//2+2*(101*N//100-R-N//2)) < F(96, 100)*N
    assert 5**3 < 2*4**3 and q < 3*(L-N-1)
    assert F(3, 5)**4 < F(1, 4)
    assert F(51, 100)**4 < F(1, 8)
    assert J * F(51, 100)**K < F(1, bit(2*(N-1).bit_length()))
    assert 4**(K+1) < 2**(N//1000)
    print("large  1600/1616 pins", len(pins), "unique differences", len(seen),
          "symbolic L,J,K,M", L, J, K, M)


def moment_tests():
    # Exact quadratic outer-product ranks and cubic-mask moments.
    cols = [1, 3, 5, 7, 3, 2]
    h = 3
    def outer_rank(ys):
        return rank(xor(y for y in ys if bit(j) & y) for j in range(h))
    for S in range(1 << len(cols)):
        sub = [x for i, x in enumerate(cols) if S & bit(i)]
        bias = F(sum(chi(sum(par(a & y)*par(b & y)*par(c & y) for y in sub) & 1)
                     for a, b, c in product(range(8), repeat=3)), 512)
        assert bias == sum(F(1, bit(outer_rank([x for x in sub if par(u & x)])))
                           for u in range(8))/8
    # Sparse mask times a final linear mask. Nonzero outputs have small support.
    support = [x for x in range(32) if (x & 3) == 3]
    A = {sum(par(b & (2*x+1)) << x for x in support) for b in range(64)}
    assert len(A) == bit(rank(2*x+1 for x in support)) and len(A) > 4
    assert all(deg(anf([(u >> x) & 1 for x in range(32)])) >= 2 for u in A if u)
    # Overlapping sparse supports, with private parts certifying a rank sum.
    prev = set()
    total = []
    required = 0
    for sel in (7, 11, 19):
        keep = {x for x in range(128) if x & sel == sel}
        private = keep - prev
        assert private
        required += rank(2*x+1 for x in private)
        total.extend(sum(par(b & (2*x+1)) << x for x in keep) for b in powers(7)+[1])
        prev |= keep
        assert rank(total) >= required
    assert len(prev) < 64
    # Over the entire slope space check both growth and non-growth.
    failures = Counter()
    for h in (3, 4):
        r = list(range(bit(h)))
        aff = [bit(len(r))-1]+[sum(par(x & bit(j)) << x for x in r) for j in range(h)]
        for k in range(h):
            past = aff+[aff[j+1] & aff[j+2] for j in range(k)]
            old = set(span(past))
            for a, b in product(range(bit(h)), repeat=2):
                ab = sum((par(a & x) & par(b & x)) << x for x in r)
                failures[ab in old] += 1
    assert 0 < failures[True] < sum(failures.values())
    print("moment 64 trilinear identities, sparse image", len(A), "wedge", dict(failures))


def spectral():
    # Verify the mixed fourth-moment identity by averaging over every affine map.
    d, n = 4, 2
    f = [chi((x & 1) & par(x >> 1) ^ int(x == 11)) for x in range(bit(d))]
    hat = [F(v, bit(d)) for v in walsh(f)]
    small = [a if abs(a) <= F(1, 4) else 0 for a in hat]
    g = walsh(small)
    assert 0 < sum(a*a for a in small) < 1
    agg = 0
    for a, b, c in product(range(16), repeat=3):
        points = [c, c ^ a, c ^ b, c ^ a ^ b]
        f1, g1 = walsh(f[x] for x in points), walsh(g[x] for x in points)
        agg += sum(u*u*v*v for u, v in zip(f1, g1))
    agg /= 16**3 * bit(4*n)
    diag = sum(u*u*v*v for u, v in zip(hat, small))
    pair = sum(u*u for u in small)+2*sum(u*v for u, v in zip(hat, small))**2-3*diag
    others = sum(u*u for u in small)-diag-pair
    assert agg == diag+pair/bit(n)+others/bit(2*n)
    assert diag > 0 and pair > 0 and others != 0
    # On independent slots each path is unique, even with dense prior masks.
    for s in range(1, 6):
        p = Program(2*s)
        for i in range(s):
            past = (bit(i)-1) << (2*s+1)
            p.gate(bit(2*i+1) ^ past, bit(2*i+2) ^ (past & -past))
        squares = Counter()
        for read in range(bit(s)):
            p.out = read << (2*s+1)
            for h in walsh(map(chi, p.truth())):
                if h:
                    assert bit(s) <= abs(h) <= bit(2*s)
                    assert abs(h) & (abs(h)-1) == 0
                    squares[2*s-abs(h).bit_length()+1] += h*h
        assert all(squares[k] == comb(s, k)*bit(4*s) for k in range(s+1))
    print("mixed  affine maps", 16**3, "moment", agg, "diagonal", diag)


def main():
    assert sys.dont_write_bytecode and sys.warnoptions == ["error"]
    assert os.sched_getaffinity(0) == {6} and os.nice(0) >= 10
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == bit(30)
    solver_tests(Random(32))
    old_example()
    score_tests()
    projected_tests()
    moment_tests()
    spectral()
    toy(Random(3200))
    large(Random(3210))
    print("Seam 32A checks passed")


if __name__ == "__main__":
    main()
