#!/usr/bin/env python3
"""Independent exact checks for Track 55. Run with python3 -W error -B."""

import ast
import hashlib
import re
from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
from operator import xor
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
FRONT = HERE.parents[2] / "RhoFloor" / "Frontier"
SOURCE = {p.name: p.read_text() for p in FRONT.glob("Track55*.lean")}
GCT = SOURCE["Track55GCTMultiplicityGaps.lean"]
KOSZUL = SOURCE["Track55CommutatorKoszulAndAbsF.lean"]
REPORT = []


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def parity(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


def det(a):
    return sum(parity(p) * prod(row[i] for row, i in zip(a, p))
               for p in permutations(range(len(a))))


def rank(rows):
    """Fraction-free row elimination over Q, with primitive pivot rows."""
    basis = {}
    for row in rows:
        v = list(row)
        for j in sorted(basis):
            if v[j]:
                b = basis[j]
                v = [b[j]*x - v[j]*y for x, y in zip(v, b)]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            div = gcd(*v)
            basis[j] = [x // div for x in v]
    return len(basis)


def basis2(rows):
    basis = {}
    for a in rows:
        b = reduce2(basis, a)
        if b:
            basis[b.bit_length()] = b
    return basis


def reduce2(basis, a):
    for i in sorted(basis, reverse=True):
        if a >> (i - 1) & 1:
            a ^= basis[i]
    return a


def mean(values):
    xs = list(values)
    return Q(sum(xs), len(xs))


def deriv(f, h, x=0):
    return sum(f[reduce(xor, s, x)] for i in range(len(h)+1)
               for s in combinations(h, i)) % 2


def bias(f, d):
    return mean((-1)**deriv(f, h) for h in product(range(len(f)), repeat=d))


def analytic():
    fs = list(product(range(2), repeat=4))
    for f in fs:
        gs = [mean((-1)**deriv(f, h, x) for h in product(range(4), repeat=d)
                   for x in range(4)) for d in range(4)]
        check(all(a*a <= b for a, b in zip(gs, gs[1:])), "Gowers step")
        check(gs[2] == bias(f, 2) and gs[3] == 1, "top difference")
    for u, v in product(fs, repeat=2):
        pieces = [tuple(x*y ^ a*x ^ b*y ^ a*b for x, y in zip(u, v)) for a, b in product(range(2), repeat=2)]
        check(sum(mean((-1)**x for x in z) for z in pieces) == 2, "four signs")
        check(max(bias(z, 2) for z in pieces) >= Q(1, 16), "gate")
    b = [mean((-1)**((x & (m & 3)).bit_count() * (y & 1) +
                     (x & (m >> 2)).bit_count() * (y >> 1))
              for x, y in product(range(4), repeat=2)) for m in range(16)]
    check(min(b) == Q(1, 4) and bias((0, 1), 1) == 0, "order guard")
    check(all(b[i]*b[j] <= b[i ^ j] for i, j in product(range(16), repeat=2)), "Fourier")
    # Without additivity, two nonlinear sign functions violate multiplicativity;
    # without multilinearity, restriction can drop order-2 bias (43/64 -> 1/4).
    g1 = [int(x == 3) for x in range(4)]
    g2 = [int(x == 2) for x in range(4)]
    m1 = mean((-1)**v for v in g1)
    m2 = mean((-1)**v for v in g2)
    m12 = mean((-1)**(a ^ b) for a, b in zip(g1, g2))
    check(m1 == Q(1, 2) and m2 == Q(1, 2) and m12 == 0 and m1*m2 > m12, "nonlinear control")
    ind1100 = [int(x == 3) for x in range(16)]
    rest1100 = [ind1100[x] for x in range(4)]
    check(bias(ind1100, 2) == Q(43, 64) and bias(rest1100, 2) == Q(1, 4) < bias(ind1100, 2),
          "non-multilinear restriction control")
    for d in (2, 3, 4):
        full = sum(len(basis2(y)) == d for y in product(range(2**d), repeat=d))
        beta = 1 - Q(2*full, 2**(d*d))
        check(beta == 1-prod(1-Q(1, 2**i) for i in range(2, d+1))
              <= Q(1, 2)-Q(1, 2**d) < Q(1, 2), "determinant bias")
        f = [0]*(2**d-1)+[1]
        for y in product(range(2**d), repeat=d):
            check(deriv(f, y) == (len(basis2(y)) == d), "cube determinant")
    # Two quadratic gates on four bits. The second output uses both gates.
    vals = list(product(range(2), repeat=4))
    u = [a*b for a, b, c, d in vals]
    v = [a*b ^ c*d for a, b, c, d in vals]
    combos = [u, v, [x ^ y for x, y in zip(u, v)]]
    check([bias(z, 2) for z in combos] == [Q(1, 4), Q(1, 16), Q(1, 4)], "disjoint sum")
    check(bias([x ^ y for x, y in zip(v, v)], 2) == 1, "dependent outputs")
    check(2+(2+3)//4-1 == 2 and 2+(5+3)//4-1 > 2, "prefix rounding")
    # At depth two the last two gates share their nonlinear input u.
    cu = [x*c for x, (_, _, c, _) in zip(u, vals)]
    du = [x*d for x, (_, _, _, d) in zip(u, vals)]
    check(all(bias(f, 3) == Q(11, 32) for f in (cu, du, [x ^ y for x, y in zip(cu, du)])),
          "nonlinear prefix")
    check(bias(u, 3) == 1 and deriv(cu, (2, 4), 0) != deriv(cu, (2, 4), 8), "degree guard")
    # A [9,2,6] binary code and a repeated 100-output construction.
    masks = [1, 2, 3]*3
    check(min(sum((a & x).bit_count() % 2 for x in masks) for a in (1, 2, 3)) == 6, "code")
    check(2+(6+3)//4-1 == 3 and len(basis2([1, 1])) < 2, "bad code")
    patterns = list(product(range(10), repeat=2))
    cube2 = list(product(range(2), repeat=2))
    mon2 = [y0 * y1 for y0, y1 in cube2]
    for p in patterns:
        # Build actual isolate(p)(y) vectors in (Fin 2 -> F_2^10) and evaluate every pattern q.
        iso_vecs = [([y0 if j == p[0] else 0 for j in range(10)],
                     [y1 if j == p[1] else 0 for j in range(10)]) for y0, y1 in cube2]
        evals = {q: [x0[q[0]] * x1[q[1]] for x0, x1 in iso_vecs] for q in patterns}
        surviving = [q for q, vals in evals.items() if any(vals)]
        check(surviving == [p] and evals[p] == mon2, "additive coordinate pullback")
    # Negative control: non-injective pattern pair (p, p) cancels mod 2 on isolate(p).
    p0 = patterns[0]
    iso0 = [([y0 if j == p0[0] else 0 for j in range(10)],
             [y1 if j == p0[1] else 0 for j in range(10)]) for y0, y1 in cube2]
    dup = [(x0[p0[0]] * x1[p0[1]]) ^ (x0[p0[0]] * x1[p0[1]]) for x0, x1 in iso0]
    check(dup != mon2 and all(v == 0 for v in dup), "duplicate pattern cancellation control")
    check(len(patterns) == 5*2*10 and 100+(5+3)//4-1 == 101, "strict floor")
    check(100+(4+3)//4-1 == 100, "repetition threshold")
    # d=2, s=8, a=5 gives 160 inputs and 10 packets of 64 coordinates.
    # Injectivity on any five packets rules out every low-weight message.
    rng = Random(5501)
    code = [[rng.getrandbits(160) for _ in range(64)] for _ in range(10)]
    check(all(len(basis2(sum(rows, []))) == 160 for rows in combinations(code, 5)), "packet distance")
    check(len(basis2(code[0]*5)) < 160 and 160+(5+3)//4-1 == 161, "packet control")
    check(mean(prod(1+4*(y == 0) for y in t) for t in product(range(4), repeat=3)) == 8, "cost")
    REPORT.append("A1 | 256 gates, 256 bias pairs, d=2..4, [9,2,6], 101 > 100, 161 > 160")


def walls():
    for n in range(4, 8):
        f = [comb(x.bit_count(), 4) % 2 for x in range(1 << n)]
        for t in product(range(n), repeat=4):
            a, b, c, d = t
            m = 1 + sum(x == y for x, y in combinations(t, 2))
            m += (a == b and c == d) + (a == c and b == d) + (a == d and b == c)
            check(m % 2 == (len(set(t)) == 4) == deriv(f, [1 << i for i in t]), "Mobius")
    check((1+6+2) % 2 != 0, "missing pairing at coincident indices")
    q = [((x & 3) & (x >> 2)).bit_count() % 2 for x in range(16)]
    f = [q[x & 15] * q[x >> 4] for x in range(256)]
    for mask in range(256):
        def pair(m):
            xs = [i for i in range(16) if (m & i).bit_count() % 2 == 0]
            return next((i, j) for i, j in combinations(xs, 2) if deriv(q, (i, j)))
        x, y = pair(mask & 15)
        z, w = pair(mask >> 4)
        check(deriv(f, (x, y, z << 4, w << 4)) == 1, "quartic survives")
    check(all(f[x] == 0 for x in range(256) if x & 3 == 0), "codimension two")
    REPORT.append("A2 | e4 arrays n=4..7, k=2 survives every hyperplane, d=1 control")


def absorb(w, f):
    one = (1 << 64)-1
    check(len(basis2([one]+w)) == 1+len(w), "dependent W")
    ww = basis2([one]+w+[a & b for a, b in combinations(w, 2)])
    wf = basis2([one, f]+w)
    shifts = [0]
    for a in w:
        shifts += [a ^ t for t in shifts]
    # Modding out the constant is legitimate since 1 is always absorbed.
    best = max(len(w)-len(basis2(reduce2(wf, (f ^ t) & a) for a in w)) for t in shifts)
    return (reduce2(ww, f) == 0, best)


def circuits():
    def anf(mons):
        return sum((sum(all(x >> (i-1) & 1 for i in m) for m in mons) % 2) << x for x in range(64))

    bits = [anf([(i,)]) for i in range(1, 7)]
    w = bits + [anf([s]) for s in [(1, 2), (1, 3), (2, 3), (1, 2, 3)]]
    fs = [anf([(1, 5), (3, 6), (3, 4, 5), (2, 4), (1, 2, 6), (1, 2, 3, 4, 5, 6)]),
          anf([(4, 5), (3, 4, 5), (2, 5), (2, 4), (2, 4, 6), (1, 5, 6), (1, 4), (1, 3),
               (1, 2, 4, 5), (1, 2, 3, 6)]),
          sum(1 << (x+8*y) for x in range(1, 8) for y in (0, x))]
    check(all(absorb(w, f) == (False, 1) for f in fs), "inflation")
    for prefix in [bits, w]:
        gate = (prefix[-1] & bits[4]) ^ bits[3]
        ok, a = absorb(prefix, gate)
        check(ok and a >= 2 and reduce2(basis2(prefix+[(1 << 64)-1]), gate), "final AND")
    broken = False
    for h, a, b, c, d, x, y, z in product((-1, 0, 2), repeat=8):
        lhs = h**3*z-a*b*c*d
        rhs = h*h*(h*z-y*d)+h*d*(h*y-x*c)+c*d*(h*x-a*b)
        check(lhs == rhs, "ideal identity")
        broken |= lhs != rhs-c*d*(h*x-a*b)
    check(broken, "dropped generator")
    check([(2*s+1)*n+(s+1)**2 for n, s in [(6, 5), (8, 7)]] == [102, 184], "parameters")
    REPORT.append("A3/A4 | 6561 ideal tests, 102/184, two final gates, three B3 kills")



# All combinatorics below are generated from partitions. Only the input matrices
# and slot permutations are read from Lean, never evaluated values.
SHAPES = {
    5: ((3, 1, 1), (3, 1, 1), (2, 2, 1)),
    6: ((3, 2, 1), (3, 1, 1, 1), (3, 1, 1, 1)),
    7: ((3, 2, 1, 1),)*3,
}


def matrices(src, label):
    block = src.split("def "+label+" ", 1)[1].split("\n\n", 1)[0].split("\ndef ", 1)[0]
    return [[[int(x) for x in row.split(",")] for row in a.split(";")]
            for a in re.findall(r"!!\[([^]]+)\]", block)]


def slots(e, j):
    ans = [tuple(range(e))]
    for letter in "pq":
        s = re.search(rf"def {letter}{e}{j} .*?!\[([\d,]+)\]", GCT)[1]
        p = tuple(map(int, s.split(",")))
        check(sorted(p) == list(range(e)), "invalid slots")
        ans.append(tuple(p.index(i) for i in range(e)))
    return ans


def heights(shape):
    return [sum(r > i for r in shape) for i in range(shape[0])]


@cache
def words(shape):
    return [(sum(t, ()), prod(parity(c) for c in t))
            for t in product(*(permutations(range(h)) for h in heights(shape)))]


def canonical(shape, cols):
    key, sign, i = [], 1, 0
    for h in heights(shape):
        piece = cols[i:i+h]
        if len(set(piece)) != h:
            return (), 0
        sign *= parity(piece)
        key.append(tuple(sorted(piece)))
        i += h
    return tuple(sorted(key)), sign


def symbolic(e, n):
    a, b, c = SHAPES[e]
    polynomials = []
    for j in range(2):
        _, p, q = slots(e, j)
        terms = Counter()
        for z in product(range(n), repeat=e):
            kb, sb = canonical(b, [z[i] for i in p])
            kc, sc = canonical(c, [z[i] for i in q])
            if not sb*sc:
                continue
            if e == 5:
                ka, sa = canonical(a, z)
                terms[ka, kb, kc] += sa*sb*sc
            else:
                for w, sa in words(a):
                    terms[tuple(sorted(zip(z, w))), kb, kc] += sa*sb*sc
        polynomials.append({k: v for k, v in terms.items() if v})
    left, right = polynomials
    check(left and left == {k: -v for k, v in right.items()} and left != right, "symbolic cancellation")
    if e == 5:
        check(len(left) == 3, "minor groups")
    else:
        check(len({(kb, kc) for _, kb, kc in left}) == 6, "Cramer groups")


def evaluate(e, g, edges):
    a, b, c = SHAPES[e]
    n = len(g[0])
    t = {(i, j, k): sum(g[0][i][x]*g[1][j][y]*g[2][k][z] for x, y, z in edges)
         for i, j, k in product(range(n), repeat=3)}
    result = []
    for j in range(4 if e == 7 else 2):
        _, p, q = slots(e, j)
        total = 0
        for (u, su), (v, sv), (w, sw) in product(words(a), words(b), words(c)):
            indices = [[0, 0, 0] for _ in range(e)]
            for i in range(e):
                indices[i][0], indices[p[i]][1], indices[q[i]][2] = u[i], v[i], w[i]
            total += su*sv*sw*prod(t[tuple(idx)] for idx in indices)
        result.append(total)
    return result


def hwv():
    mm = [(2*i+j, 2*j+k, 2*i+k) for i, j, k in product(range(2), repeat=3)]
    hard = [(i, (i+j) % 3, j) for i, j in product(range(3), repeat=2)] + [(0, 0, 1), (1, 2, 2)]
    symbolic(5, 3)
    symbolic(6, 4)
    for e, ids, unit_id, vals, easy, delta in [
        (5, (30, 31), 32, [[-24, -104], [0, -24]], [-16, 16], 576),
        (6, (40, 42), 45, [[0, 16], [4, 0]], [-6, 6], -64),
        (7, (40, 42, 43, 44), 40, [[480, -400, 24, 40], [-128, 60, 0, 20],
                                    [40, 0, 0, -40], [320, 288, 0, -224]],
         [0, -4, 0, -4], -35389440),
    ]:
        g = {i: matrices(GCT, f"g{i}") for i in ids+(unit_id,)}
        check(all(len(t) == 3 and all(map(det, t)) for t in g.values()), "singular change")
        n = unit_id // 10
        out = [evaluate(e, g[i], hard if n == 3 else mm) for i in ids]
        unit = evaluate(e, g[unit_id], [(i,)*3 for i in range(n)])
        check(out == vals and det(out) == delta and unit == easy and any(unit), "GCT minors")
        check(det(out[:-1]+out[:1]) == 0, "duplicate row control")
        if e < 7:
            check(sum(unit) == 0 and sum(out[0]) != 0, "secant equation")
        lower = [[2+i if i == j else int(i > j) for j in range(n)] for i in range(n)]
        transformed = [mul(lower, m) for m in g[unit_id]]
        scale = prod(prod((i+2)**v for i, v in enumerate(lam)) for lam in SHAPES[e])
        check(evaluate(e, transformed, [(i,)*3 for i in range(n)]) == [scale*x for x in unit],
              "lower triangular weights")
    REPORT.append("B1 | symbolic G1/G2, unit -16/-6, minors 576/-64/-35389440, weights")



def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]



def partitions(n, bound):
    if n == 0:
        yield ()
    for i in range(min(n, bound), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,)+rest


def centralizer(rho):
    return prod(k**v*factorial(v) for k, v in Counter(rho).items())


@cache
def character(shape, rho):
    # Coefficient of x^(shape+delta) in Vandermonde times p_rho.
    n = len(shape)
    coeff = Counter({(0,)*n: 1})
    for m in rho:
        nxt = Counter()
        for t, val in coeff.items():
            for i in range(n):
                nxt[t[:i]+(t[i]+m,)+t[i+1:]] += val
        coeff = nxt
    return sum(parity(p)*coeff[tuple(shape[i]-i+p[i] for i in range(n))]
               for p in permutations(range(n)))


@cache
def kron(a, b, c):
    e = sum(a)
    return sum(Q(prod(character(t, rho) for t in (a, b, c)), centralizer(rho))
               for rho in partitions(e, e))


@cache
def schur(shape, rho):
    # Jacobi-Trudi on a monomial matrix. One variable is the product along each cycle.
    @cache
    def complete(d, cycles):
        if not cycles:
            return [()] if d == 0 else []
        return [(i,)+v for i in range(d//cycles[0]+1)
                for v in complete(d-i*cycles[0], cycles[1:])]

    ans = Counter()
    for p in permutations(range(len(shape))):
        for vs in product(*(complete(h-i+p[i], rho) for i, h in enumerate(shape))):
            ans[tuple(map(sum, zip(*vs)))] += parity(p)
    return ans


def ceilings():
    for r, shapes, expected in [
        (3, SHAPES[5], (1, 2, None)),
        (4, SHAPES[6], (1, 2, 2)),
        (4, SHAPES[7], (1, 8, 4)),
        (4, ((3, 1, 1), (2, 1, 1, 1), (2, 1, 1, 1)), (0, 1, 1)),
    ]:
        e = sum(shapes[0])
        stabilizer = 0
        for rho in partitions(r, r):
            a, b, c = [schur(lam, rho) for lam in shapes]
            stabilizer += Q(sum(v*b[t]*c[t] for t, v in a.items()), centralizer(rho))
        orb = None
        if r == 4:
            twos = [t for t in partitions(e, e) if len(t) <= 2]
            orb = sum(kron(shapes[0], x, y)*kron(shapes[1], y, z)*kron(shapes[2], z, x)
                      for x, y, z in product(twos, repeat=3))
        check((stabilizer, kron(*shapes), orb) == expected, "multiplicity ceilings")
    REPORT.append("B1 | (unit,ambient,MM2) ceilings (1,2,-) (1,2,2) (1,8,4), control (0,1,1)")


def jacobian(s, m, pencil):
    # Differentiate each Leibniz monomial once per factor. Rows index coefficients
    # of monomials in m variables, columns the m*s*s independent parameters.
    a = [[[d[i][j] for d in pencil] for j in range(s)] for i in range(s)]
    rows = {}
    for p in permutations(range(s)):
        sign = parity(p)
        for ind in product(range(m), repeat=s):
            row = rows.setdefault(tuple(sorted(ind)), [0]*(m*s*s))
            for j, col in enumerate(p):
                row[(j*s+col)*m+ind[j]] += sign*prod(a[i][p[i]][ind[i]] for i in range(s) if i != j)
    return rows


def columns():
    for e in range(2, 5):
        for r in (e, e+1):
            vals = [tuple(int(j == i % e) for j in range(r)) for i in range(r)]
            check(det(vals) == int(r == e), "column alternation")
    for s, m in [(3, 2), (3, 3), (3, 4), (4, 2), (4, 3)]:
        tag = f"{s}{m}"
        pencil = matrices(GCT, "pencil"+tag)
        pts, = matrices(GCT, "inputs"+tag)
        inv, = matrices(GCT, "inv"+tag)
        cols = GCT.split("def directions"+tag)[1].split("def jac"+tag)[0]
        ids = [m*(s*int(i)+int(j))+int(t) for t, i, j in re.findall(r"\((\d),(\d),(\d)\)", cols)]
        coeff = jacobian(s, m, pencil)
        rows = list(coeff.values())
        sample = [[sum(prod(x[k] for k in power)*v[j] for power, v in coeff.items())
                   for j in ids] for x in pts]
        cert = mul(sample, inv)
        check(cert[0][0] and cert == ident(len(pts), cert[0][0]), "sampled differential")
        target = comb(m+s-1, s)
        check(len(rows) == rank(rows) == target, "dominance")
        check(rank(rows[:-1]+rows[:1]) < target, "Jacobian negative")
    REPORT.append("B2 | symmetric column test, exact Jacobian ranks 4,10,20,5,15")



def ident(n, c=1):
    return [[c*int(i == j) for j in range(n)] for i in range(n)]


def linear(*args):
    return [[sum(k*m[i][j] for k, m in args) for j in range(len(row))]
            for i, row in enumerate(args[0][1])]


def tr(a):
    return sum(r[i] for i, r in enumerate(a))


def adj(a, b):
    ab = mul(a, b)
    return linear((1, ab), (1, mul(b, a)), (-tr(a), b), (-tr(b), a),
                  (tr(a)*tr(b)-tr(ab), ident(len(a))))


def commutators():
    rng = Random(553)
    for n in (3, 4, 5, 6):
        a, b = [[[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)] for _ in range(2)]
        c = linear((1, mul(a, b)), (-1, mul(b, a)))
        u = linear((n-2, c))
        p, q = [linear((tr(x), c), (-1, mul(x, c)), (-1, mul(c, x))) for x in (a, b)]
        check(tr(c) == 0 and rank(c) > 0 and adj(a, u) == adj(ident(n), p)
              and adj(b, u) == adj(ident(n), q) and adj(a, q) == adj(b, p), "kernel")
        p[0][0] += 1
        check(adj(a, u) != adj(ident(n), p), "broken partner")
    REPORT.append("B3a | trace and commutator identities s=3..6, changed partner rejected")


def sym_matrix(proj, permanent):
    # Polarize by assigning the three row and column indices independently.
    k = [[0]*27 for _ in range(27)]
    for r, c, t in product(permutations(range(3)), repeat=3):
        i, j = 9*t[0]+3*r[0]+c[0], 9*t[1]+3*r[1]+c[1]
        coeff = 1 if permanent else parity(r)*parity(c)
        k[i][j] += parity(t)*coeff*proj[t[2]][r[2]][c[2]]
    check(k == linear((-1, list(zip(*k)))), "skew symmetry")
    return k


def sym_koszul():
    proj = matrices(KOSZUL, "P_wit")
    check(sum(bool(x) for a in proj for r in a for x in r) == 11, "P_wit support")
    p = sym_matrix(proj, True)
    d = sym_matrix(proj, False)
    check(rank(p) == 26 and rank(d) <= 24 and rank(d) % 2 == 0, "Sym-K1")
    small = [r[1:] for r in p[1:]]
    inv, = matrices(KOSZUL, "inverse26")
    check(mul(small, inv) == ident(26, 2), "inverse26")
    inv[0][0] += 1
    check(mul(small, inv) != ident(26, 2) and rank(sym_matrix([proj[0]]*3, True)) < 26, "K1 controls")
    generic = [ident(3), [[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]]]
    check(rank(sym_matrix(generic, False)) <= 24, "nonempty open set")
    REPORT.append("B3b | 11 entries, determinant <= 24, permanent 26, inverse26 verified")


def wedge(v):
    return [[sum((-1)**i*v[t] for i, t in enumerate(abc) if abc[:i]+abc[i+1:] == pair)
             for pair in combinations(range(5), 2)] for abc in combinations(range(5), 3)]


def mm3():
    p, = matrices(KOSZUL, "P5")
    check(sum(bool(x) for r in p for x in r) == 16, "P5 support")
    w = [wedge(v) for v in zip(*p)]
    check(all(rank(mat) == 6 for mat in w) and rank(wedge([0]*5)) == 0, "wedge")
    coords = list(product(range(10), range(3)))
    core = [[w[3*i+j][a][b] for b, j in coords] for a, i in coords]
    inv, = matrices(KOSZUL, "inverse30")
    check(mul(core, inv) == ident(30, 2), "inverse30")
    # Accumulate all 27 simple summands of MM3 in the full 90 by 90 matrix.
    full = [[0]*90 for _ in range(90)]
    for i, j, t, a, b in product(range(3), range(3), range(3), range(10), range(10)):
        full[9*a+3*i+t][9*b+3*j+t] += w[3*i+j][a][b]
    check(rank(full) == 90 and 14*6 < 90 == 15*6, "K2")
    check(all(full[i][j] == (core[i//3][j//3] if i % 3 == j % 3 else 0)
              for i, j in product(range(90), repeat=2)), "Kronecker")
    b = [1, 0, 1, -1, 0, 1, 2, 1, 0]
    c = b[::-1]
    check(rank([[w[0][i//9][j//9]*c[i % 9]*b[j % 9] for j in range(90)]
                for i in range(90)]) == 6, "rank one cost")
    bad = [wedge((*v[:-1], 0)) for v in zip(*p)]
    check(rank([[bad[3*i+j][a][b] for b, j in coords] for a, i in coords]) < 30, "projection control")
    REPORT.append("B4 | 16 entries, inverse30 verified, rank 90, rank-one cost 6, border >= 15")



PINS = {
    "SKETCH.md": "577af18384b9ea7d5cee0f0a149b611eec3ddb264566e9e2604795a580105837",
    "WISH_PROOFS.md": "a1dbefdcf5c1e54a0967368944535fb13c22112fb64bc0233c5780ee46a0d23f",
    "probe_track55.py": "42bae98fb5de14b9dc1ea2b1b8e02bdd0192415dca5abcb2e9c4d4e7daaef29f",
    "Track55.lean": "c89c4e56ca79cad00496af3223acaf19c1e9e8ab8e926f553817a5f7251583f0",
    "Track55DegDAnalyticRank.lean": "fc9636fd2364aab245ba542bf1dd855f2b82d254141160557873a52b0ba72271",
    "Track55GCTMultiplicityGaps.lean": "e000f3dd086d7f412d61872bb268931482873a405b6ccb0668d7c098e17290b5",
    "Track55CommutatorKoszulAndAbsF.lean": "ef1e881b2286ca456d62f0c22feafe0af2bd340aa25d2ddf8c2626c07d2d076e",
}
LOGS = {
    "commands": "121739635cbe51ad7e3eadda3b93be91f10e01b42949816517a6304fbb076ce2",
    "build": "3f2409799238c4e615bc084f45f3458739307380f9430ebe63ec1029b4949934",
    "audit": "31b33a067a71416b169e3257eef6ff05d2d16ecf9dd9e23cd0f81acde7feeb7b",
    "alignment": "c2ee42f4effa4543747b935e0a415cf4cd51b4bab4ce8513d471afb4d1f8b85c",
}
NS = "RhoFloor.Frontier.Track55."
DECL = re.compile(r"^(?:@\[.*?\] )?(?:noncomputable )?(abbrev|def|inductive|structure|lemma|theorem) ([\w'.]+)")
BAD = re.compile(r"sorry|admit|axiom|native[_]decide|unsafe|implemented_by|extern |maxHeartbeats|maxRecDepth|linter\.", re.I)
STATUS = HERE / "TRACK55_LEAN_STATUS.md"
INVENTORY = {
    "Track55.lean": (135, 1, 0),
    "Track55CommutatorKoszulAndAbsF.lean": (961, 115, 41),
    "Track55DegDAnalyticRank.lean": (1184, 124, 90),
    "Track55GCTMultiplicityGaps.lean": (1167, 247, 111),
}


def declarations():
    table = {}
    for file, src in sorted(SOURCE.items()):
        for i, line in enumerate(src.splitlines(), 1):
            match = DECL.match(line)
            if match:
                name = match[2]
                check(name not in table, "duplicate declaration")
                table[name] = (file, i, NS+("GCT." if "GCT" in file else "")+name, match[1])
    return table


def conjuncts(table):
    ordered = re.findall(r"@(?:GCT\.)?([\w']+)", SOURCE["Track55.lean"].split("⟨", 1)[1])
    check(len(ordered) == len(set(ordered)) == 55, "conjunct count")
    check(all(n in ordered for n, v in table.items() if v[3] == "theorem" and v[0] != "Track55.lean"),
          "missing headline")
    return [table[n][2] for n in ordered]


def emit(mode, table):
    print("import Lean\nimport RhoFloor.Frontier.Track55")
    if mode == "--emit-audit":
        print("set_option format.width 300")
        for _, _, n, _ in table.values():
            print("#print axioms", n)
        print("open Lean Elab Command\nrun_cmd do\n  let source : List String := [")
        print("    "+",\n    ".join('"'+v[2]+'"' for v in table.values())+"]")
        print("""  let env ← getEnv
  let mut extra : Array String := #[]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "RhoFloor.Frontier.Track55" && !isPrivateName n &&
          !(source.contains n.toString) then
        extra := extra.push n.toString
  for n in extra.qsort (· < ·) do
    elabCommand (← `(command| #print axioms $(mkIdent n.toName):ident))""")
    else:
        check(mode == "--emit-alignment", "unknown option")
        print("open Lean Meta\nrun_cmd Lean.Elab.Command.liftTermElabM do\n  let names : List Name := [")
        print("    "+",\n    ".join("``"+n for n in conjuncts(table))+"]")
        print("""  let mut t := (← getConstInfo ``RhoFloor.Frontier.Track55.track55_master_capstone).type
  for (n,i) in names.zipIdx do
    let last := i+1 == names.length
    unless last || t.isAppOfArity ``And 2 do throwError "missing conjunction"
    let q := if last then t else t.getAppArgs[0]!
    unless ← isDefEq q (← getConstInfo n).type do throwError "mismatch {n}"
    if !last then t := t.getAppArgs[1]!
    logInfo m!"{i+1} {n}" """.rstrip())


def transcript(status, tag):
    fence = "```"
    pattern = r"<!-- "+tag+r" -->\n"+fence+r"(?:text|bash)\n(.*?)\n"+fence
    blocks = re.findall(pattern, status, re.S)
    check(len(blocks) == 1, "ambiguous log "+tag)
    return blocks[0]+"\n"


def hygiene(table):
    check(set(SOURCE) == set(INVENTORY), "module set")
    for name, digest in PINS.items():
        path = (FRONT if name.endswith(".lean") else HERE) / name
        check(hashlib.sha256(path.read_bytes()).hexdigest() == digest, "SHA-256 "+name)
    status = STATUS.read_text()
    for name in ("SKETCH.md", "WISH_PROOFS.md", "probe_track55.py"):
        check(f"| {name} | {PINS[name]} |" in status, "provenance inventory")
    for name, (lines, count, extra) in INVENTORY.items():
        src = SOURCE[name]
        check(not BAD.search(src) and "file:"+"/"*2 not in src and len(src.splitlines()) == lines < 1500, "Lean hygiene "+name)
        check(sum(v[0] == name for v in table.values()) == count, "source inventory")
        check(f"| {name} | {lines} | {count} | {extra} | {PINS[name]} |" in status, "status inventory")
    anchor = re.compile(r"\[([\w'.]+)\]\(\.\./\.\./\.\./RhoFloor/Frontier/(\w+\.lean)#L(\d+)\)")
    links = 0
    for path in (HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md", STATUS):
        doc = path.read_text()
        found = anchor.findall(doc)
        check("file:"+"/"*2 not in doc and "@{" not in doc and len(found) == doc.count("#L") > 0,
              "link hygiene "+path.name)
        for n, file, line in found:
            check(table[n][:2] == (file, int(line)), "wrong anchor "+n)
        if path == STATUS:
            check(Counter(n for n, _, _ in found) == Counter(table.keys()), "status index")
        else:
            check("WL55-A1" in doc and "WL55-A2" in doc, "open questions")
        links += len(found)
    for tag, digest in LOGS.items():
        check(hashlib.sha256(transcript(status, tag).encode()).hexdigest() == digest, "log "+tag)
    build = transcript(status, "build")
    check(build.count("exit 0") == 5 and "Build completed successfully" in build and
          not re.search(r"warning|error|failed", build, re.I), "build record")
    names = conjuncts(table)
    check(transcript(status, "alignment") == "".join(f"{i} {n}\n" for i, n in enumerate(names, 1)),
          "definitional alignment")
    log = transcript(status, "audit").replace("\n ", " ")
    audited = []
    for line in log.splitlines():
        hit = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        check(hit and (not hit[2] or set(hit[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}),
              "dependency "+line)
        audited.append(hit[1])
    check(audited[:len(table)] == [v[2] for v in table.values()], "audit order")
    check(len(audited) == len(set(audited)) == sum(n+e for _, n, e in INVENTORY.values()), "coverage")
    code = Path(__file__).read_text()
    tree = ast.parse(code)
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            check(any(isinstance(t, ast.Name) and t.id == fn.name and isinstance(t.ctx, ast.Load)
                      for other in tree.body if other is not fn for t in ast.walk(other)), "unused "+fn.name)
    REPORT.append(f"Integrity | 7 pins, {links} anchors, {len(table)} source, {len(audited)} audited, "
                  f"{len(names)} conjuncts, 0 unused helpers")
    REPORT.append("PASS Track 55")
    check(transcript(status, "verifier") == "\n".join(REPORT)+"\n", "verifier transcript")


def main():
    import sys
    table = declarations()
    if len(sys.argv) > 1:
        emit(sys.argv[1], table)
        return
    analytic()
    walls()
    circuits()
    hwv()
    ceilings()
    columns()
    commutators()
    sym_koszul()
    mm3()
    hygiene(table)
    print(*REPORT, sep="\n")


if __name__ == "__main__":
    main()
