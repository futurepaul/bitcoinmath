#!/usr/bin/env python3
"""Independent exact finite checks for Track 66. No project or solver dependencies."""

import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
from random import Random


def parity(x):
    return (-1) ** x.bit_count()


def truth_tables():
    cube = list(product(range(2), repeat=3))
    classes = [set() for _ in range(4)]
    for p in permutations(range(3)):
        for flips in cube:
            rows = [[x[j] ^ b for j, b in zip(p, flips)] for x in cube]
            classes[1].add(tuple(int(a + b + c >= 2) for a, b, c in rows))
            classes[2].add(tuple(b if a else c for a, b, c in rows))
            classes[3].add(tuple((a & b) ^ c for a, b, c in rows))
            for u, (a, b, c) in zip(cube, rows):
                za, zb, zc = (parity(u[j]) * parity(b) for j, b in zip(p, flips))
                assert 2 * parity((a & b) ^ c) == zc * (1 + za + zb - za * zb)
    for mask in range(1, 8):
        for b in range(2):
            classes[0].add(tuple((mask & i).bit_count() % 2 ^ b for i in range(8)))
    assert list(map(len, classes)) == [14, 8, 24, 24]
    balanced = set().union(*classes)
    assert balanced == {t for t in product(range(2), repeat=8) if sum(t) == 4}
    print("NC03  186 unbalanced + 14 affine + 8 majority + 24 mux + 24 AND-XOR = 256")


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def plus(a, b, t=1):
    return [[x + t*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mm(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, s) if x and y) for s in cols] for r in a]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def outer(a, b):
    return [[x*y for y in b] for x in a]


def form(a, m, b):
    return sum(x*y*m[i][j] for i, x in enumerate(a) if x for j, y in enumerate(b) if y)


def positive_inverse(a):
    """Symmetric Gaussian elimination. All leading pivots must be positive."""
    n = len(a)
    aug = [r + s for r, s in zip(a, eye(n))]
    for i in range(n):
        d = aug[i][i]
        if d <= 0:
            return None
        p = [Q(x, d) for x in aug[i]]
        for j, row in enumerate(aug):
            if i != j and row[i]:
                aug[j] = [x - row[i]*y for x, y in zip(row, p)]
        aug[i] = p
    return [r[n:] for r in aug]


def rank_two_tests():
    # These probes include equality in the singularity test, collinear vectors,
    # both signs of gamma and indefinite updates.
    r = [[3, 1], [1, 2]]
    q = positive_inverse(r)
    outcomes = Counter()
    for a, b in product(product(range(-2, 3), repeat=2), repeat=2):
        alpha, beta, gamma = form(a, q, a), form(b, q, b), form(a, q, b)
        e = plus(outer(a, b), outer(b, a))
        for s in (-1, 1):
            t = 1-s*gamma
            det = t*t-alpha*beta
            inv = positive_inverse(plus(r, e, -s))
            assert (inv is not None) == (t > 0 and det > 0)
            outcomes[(det > 0) - (det < 0)] += 1
            if inv is not None:
                u = mm(q, q)
                update = beta*form(a, u, a) + 2*(s-gamma)*form(a, u, b) + alpha*form(b, u, b)
                assert tr(inv) == tr(q) + update/det
    assert min(outcomes[i] for i in (-1, 0, 1)) > 0
    print("Rank2  determinant signs (-,0,+)", *(outcomes[i] for i in (-1, 0, 1)))


def barrier(m, telescoping):
    d = 2*m+1
    n = d * (650 if telescoping else 400)
    steps = n//2
    p = (12 if telescoping else 13)*d
    cap = Q(1, 5)
    u = Q(d, p)
    phi = Q(p)
    # Each item describes a distinct gate. Multiplicities affect both the
    # covariance and the weighted choice among the remaining gates.
    gates = [(0, 0, 0, 1, -1), (0, m-1, 0, -1, -1),
             (m-1, 0, m-1, 1, 1), (0, 0, m-1, 1, 1)]
    counts = [n//11, n//7, n//3]
    counts.append(n-sum(counts))
    data = []
    cov = eye(d)
    signed = [[0]*d for _ in range(d)]
    for count, (i, j, c, sa, sb) in zip(counts, gates):
        a = eye(d)[c]
        b = eye(d)[m]
        b[m+1+i] += sa
        b[m+1+j] += sb
        cov = plus(cov, plus(outer(a, a), outer(b, b)), count)
        data.append((a, b, plus(outer(a, b), outer(b, a))))
    corr = Counter()
    for x in product((-1, 1), repeat=m):
        v = [3*s for s in x] + [1] + list(x)
        assert form(v, cov, v) <= 3*(6*n+4*m+1)
    for t in range(steps):
        k = n-t
        delta = Q(246*d, 5*k*(k-1)) if telescoping else Q(1, 13*steps)
        u += delta
        assert 2*p <= cap*k and p <= (1-cap**2)*delta*k*k
        r = plus([[u*z for z in row] for row in cov], signed, -1)
        q = positive_inverse(r)
        assert q is not None
        dq = mm(cov, q)
        w = mm(q, dq)
        h = tr(mm(cov, w))
        assert tr(dq) + delta*h <= phi
        options = []
        for j, (a, b, e) in enumerate(data):
            if counts[j]:
                mass = form(a, q, a) + form(b, q, b)
                cost = form(a, w, a) + form(b, w, b)
                options.append((h*mass+p*cost, j, mass, cost))
        score, j, mass, cost = min(options)
        assert k*score <= 2*p*h and mass <= cap and k*k*mass*cost <= p*h
        a, b, e = data[j]
        alpha, beta, gamma = form(a, q, a), form(b, q, b), form(a, q, b)
        wa, wb, wg = form(a, w, a), form(b, w, b), form(a, w, b)
        values = []
        for s in (-1, 1):
            det = (1-s*gamma)**2-alpha*beta
            assert 1 > s*gamma and det > 0
            val = tr(dq) + (beta*wa+2*(s-gamma)*wg+alpha*wb)/det
            if t % 31 == 0 or t+1 == steps:
                assert val == tr(mm(cov, positive_inverse(plus(r, e, -s))))
            values.append((val, s))
        quadratic = tr(mm(mm(w, e), mm(q, e)))
        assert (sum(v for v, _ in values)/2-tr(dq))*(1-cap**2) <= quadratic <= mass*cost
        prev = phi
        phi, s = min(values)
        assert phi <= prev <= p
        counts[j] -= 1
        signed = plus(signed, e, s)
        i, j, c, sa, sb = gates[j]
        for x in product((-1, 1), repeat=m):
            corr[x] += s*x[c]*(-1 if sa*x[i] == sb*x[j] == -1 else 1)
    assert u == (Q(1, 12)+Q(246*d, 5*n) if telescoping else Q(2, 13))
    assert u*(6*n+4*m+1) < n
    for s in (-1, 1):
        assert positive_inverse(plus([[u*z for z in row] for row in cov], signed, s)) is not None
    assert max(corr.values()) < steps
    print("BSS", "telescope" if telescoping else "fixed", "m", m, "N", n,
          "u", u, "max correlation", max(corr.values()), "<", steps)


def binary_basis(words):
    pivots = {}
    for x in words:
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return sorted(pivots.values(), reverse=True)


def span(words):
    result = {0}
    for v in words:
        result |= {x ^ v for x in result}
    return result


def chunks(x, width, n):
    return [(x >> (width*i)) & ((1 << width)-1) for i in range(n)]


def outside(flats, n):
    """Low-bit prefix counts, keeping the actual affine basis of each flat."""
    y = 0
    for l in range(1, n+1):
        mask = (1 << l)-1
        counts = [0, 0]
        for offset, basis in flats:
            low = binary_basis(v & mask for v in basis)
            for b in range(2):
                z = ((offset ^ y) & mask) ^ (b << (l-1))
                for v in low:
                    z = min(z, z ^ v)
                if not z:
                    counts[b] += 1 << (len(basis)-len(low))
        assert sum(counts) < 1 << (n-l+1)
        y |= int(counts[1] < counts[0]) << (l-1)
    return y


def strips():
    n, t, r, d = 6, 3, 1, 8
    assert d > n and d+r*(t-r)+2 == (t-r)*n
    for t0 in range(1, 6):
        for r0 in range(t0+1):
            gr = {frozenset(span(v)) for v in combinations(range(1, 1 << t0), r0)
                  if len(binary_basis(v)) == r0}
            assert len(gr) == prod(2**t0-2**i for i in range(r0)) // prod(
                2**r0-2**i for i in range(r0))
            assert len(gr) < 4*2**(r0*(t0-r0))
    rng = Random(661)
    k = binary_basis(rng.getrandbits(n*n) for _ in range(d))
    assert len(k) == d
    tiles = []
    for part in range(n//t):
        proj = [chunks(v, t*n, n//t)[part] for v in k]
        flats = [(0, binary_basis(proj+[u << (t*j) for j in range(n)]))
                 for u in range(1, 2**t)]
        assert sum(2**len(b) for _, b in flats) < 2**(n*t)
        tiles.append(outside(flats, n*t))
    low = n
    for z in span(k):
        for u, v in zip(tiles, chunks(z, t*n, n//t)):
            low = min(low, len(binary_basis(chunks(u ^ v, t, n))))
    assert low > r
    print("Strip  N=6 d=8 shifts", len(span(k)), "tiles", len(tiles), "min rank", low)


def gf16(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return r


def quotient():
    # Coefficients of a*x + b*x^2 over the field with modulus x^4+x+1.
    code = {sum((gf16(a, u) ^ gf16(b, gf16(u, u))) << (4*i)
                for i, u in enumerate((1, 2, 4, 8))) for a, b in product(range(16), repeat=2)}
    rank = lambda x: len(binary_basis(chunks(x, 4, 4)))
    assert len(code) == 256 and min(map(rank, code-{0})) == 3
    k0 = span(binary_basis(sorted(code))[:5])
    k1 = span([1, 1 << 5])
    assert k1 & code == {0}
    coset = lambda x: min(x ^ z for z in k0)
    blocked = set()
    for u in k1:
        close = [x for x in code if rank(x ^ u) <= 1]
        assert len(close) <= 1
        blocked.update(map(coset, close))
    classes = set(map(coset, code))
    assert len(classes) == 8 and len(blocked) <= len(k1) == 4
    best = min(classes - blocked)
    assert min(rank(best ^ u ^ v) for u in k1 for v in k0) >= 2
    print("MRD  dimension 8, intersection 5, shifts 128, blocked classes", len(blocked), "/ 8")


def quadratic():
    m, t = 8, 3
    k = comb(m-t, 2)+m+1
    rng = Random(668)
    terms = [0] + [1 << i for i in range(m)] + [
        (1 << i) | (1 << j) for i, j in combinations(range(m), 2)]
    coeff = {u: rng.randrange(1, 1 << k) for u in terms}
    def printer(x):
        val = 0
        for term, w in coeff.items():
            if term & x == term:
                val ^= w
        return val
    residual = binary_basis(v for u, v in coeff.items() if u.bit_count() == 2 and not u % (1 << t))
    assert len(residual) == comb(m-t, 2)
    flats = []
    for a in range(1 << t):
        y = printer(a)
        flat = binary_basis(residual + [printer(a | (1 << i)) ^ y for i in range(t, m)])
        flats.append((y, flat))
        image = span(flat)
        assert all(printer(a | (x << t)) ^ y in image for x in range(1 << (m-t)))
    assert sum(1 << len(b) for _, b in flats) < 2**k
    witness = outside(flats, k)
    outputs = {printer(x) for x in range(1 << m)}
    assert witness not in outputs
    print("Dense  m=8 t=3 k=19 branches", len(flats), "witness", witness, "range size", len(outputs))


def moment_tests():
    n = 7
    rows = list(range(1, 8))
    cols = [sum(((r & c).bit_count() % 2) << i for i, r in enumerate(rows)) for c in rows]
    eps = max(abs(Q(sum(parity(x & y) for y in cols), n))
              for x in range(1, 1 << n) if x.bit_count() <= 2)
    assert eps == Q(1, 7)
    checks = 0
    for m in range(1, 6):
        M = sum(comb(n, j) for j in range(m+1))
        bias = max(abs(Q(sum(parity(x & y) for y in cols), n))
                   for x in range(1, 1 << n) if x.bit_count() <= 2*m)
        for t in range(1, 6):
            D = sum(comb(n, j) for j in range(t, -1, -2))
            if D < M:
                assert Q(M-D, D*(M-1)) <= bias**(2*t)
                checks += 1
    n = 4
    cols = [3, 5, 11, 9]
    rows = [sum(((c >> j) & 1) << i for i, c in enumerate(cols)) for j in range(n)]
    def distribution(words, k):
        p = Counter({0: 1})
        for _ in range(k):
            q = Counter()
            for x, a in p.items():
                for v in words:
                    q[x ^ v] += a
            p = q
        return p
    for m, k in product(range(1, 5), repeat=2):
        mu = distribution([1 << j for j in range(n)], k)
        cp = Q(sum(x*x for x in mu.values()), n**(2*k))
        den = sum(f*g*Q(sum(parity((x ^ y) & a) for a in rows), n)**(2*m)
                  for x, f in mu.items() for y, g in mu.items()) / n**(2*k)
        dual = sum(c*Q(n-2*x.bit_count(), n)**(2*k)
                   for x, c in distribution(rows, 2*m).items()) / n**(2*m)
        assert den == dual and den >= max(Q(1, n**m), cp)
        assert cp >= max(Q(1, (n+1)**k), Q(1, 2**n))
    print("Moments  simplex bias", eps, "Welch cases", checks, "swapped dual cases 16")


def ball():
    n, m = 3, 2
    cols = [3, 5, 6]
    one = [0, 1, 2, 4]
    errors = [0] + [1 << i for i in range(9)] + [1]  # duplicate label
    matrices = [[a ^ b for a, b in zip(cols, chunks(s, n, n))] for s in errors]
    rank = lambda v: len(binary_basis(v))
    r = min(map(rank, matrices))
    samples = list(product(range(1 << n), repeat=m))
    def apply(v, x):
        y = 0
        for j, col in enumerate(v):
            if (x >> j) & 1:
                y ^= col
        return y
    def mass(ensemble):
        buckets = Counter(tuple(apply(v, x) for x in batch)
                          for batch in ensemble for v in matrices)
        return Q(sum(a*a for a in buckets.values()), len(ensemble)**2)
    direct = mass(samples)
    pair = sum(Q(1, 2**(m*rank(a+b))) for a in matrices for b in matrices)
    dual = Q(0)
    fourier = Q(0)
    for u, v in samples:
        test = lambda x: not ((x & u).bit_count() % 2 or (x & v).bit_count() % 2)
        dual += sum(all(map(test, a)) for a in matrices)**2
        factors = []
        for c in cols:
            value = Q(sum(parity(c & x)*sum(parity(e & x) for e in one)
                          for x in [0, u, v, u ^ v]), 4)
            assert value == sum(test(c ^ e) for e in one)
            factors.append(value)
        fourier += prod(factors)**2
    assert direct == pair == dual / len(samples)
    assert Q(1, 2**(m*r)) <= direct <= Q(len(errors)**2, 2**(m*r))
    structured = mass([(x, x) for x in range(8)] + [(0, 0)]*3)
    assert structured >= sum(Q(1, 2**(m*rank(a))) for a in matrices)
    assert structured != direct
    print("Ball  repeated label", direct, "nonuniform", structured, "column Walsh", fourier/len(samples))


def kikuchi():
    # A 5-cycle of disjoint pairs has a unique nonempty even cover of size five.
    # The eleventh point can pad the moving pair at level three.
    pairs = [3 << (2*i) for i in range(5)]
    edges = [pairs[i] ^ pairs[i-1] for i in range(5)]
    weights = [-2, 1, 1, 3, 1]
    assert all(x.bit_count() == 4 for x in edges)
    assert len(span(edges)) == 16
    assert all(len(span(edges[:i]+edges[i+1:])) == 16 for i in range(5))
    def traces(level, values):
        vertices = [i for i in range(1 << 11) if i.bit_count() == level]
        graph = {}
        for i in vertices:
            row = {i ^ e: w for e, w in zip(edges, values) if (i ^ e).bit_count() == level}
            degree = sum(map(abs, row.values()))
            graph[i] = {j: Q(w, degree) for j, w in row.items()}
        total = [Q(0) for _ in range(5)]
        for start in vertices:
            walk = {start: Q(1)}
            for k in range(5):
                nxt = Counter()
                for i, mass in walk.items():
                    for j, w in graph[i].items():
                        nxt[j] += mass*w
                total[k] += nxt[start]
                walk = nxt
        return total
    for level in (2, 3):
        signed = traces(level, weights)
        unsigned = traces(level, list(map(abs, weights)))
        assert signed[:4] == unsigned[:4] and min(signed[1:4:2]) >= 1
        assert signed[4] != unsigned[4]
        print("Kikuchi  level", level, "moments 2,4", signed[1], signed[3],
              "split at 5", signed[4], unsigned[4])
    plane = [p for p in product(range(3), repeat=3) if next((x for x in p if x), 0) == 1]
    lines = [sum(1 << i for i, p in enumerate(plane)
                 if sum(a*b for a, b in zip(p, q)) % 3 == 0) for q in plane]
    assert len(lines) == 13 and all(x.bit_count() == 4 for x in lines)
    for i, j in combinations(range(13), 2):
        assert sum((v >> i & 1) and (v >> j & 1) for v in lines) == 1
    active = lines[:10]
    partner = {}
    for v in active:
        for i, j in combinations([i for i in range(13) if v >> i & 1], 2):
            p = (1 << i) | (1 << j)
            assert p not in partner
            partner[p] = p ^ v
    assert len(partner) == 60 and all(partner[partner[p]] == p for p in partner)
    print("Steiner  PG(2,3) active pair vertices", len(partner))


def goldreich():
    moment = Counter()
    for a, b, c, d, e in product(range(2), repeat=5):
        g = parity((a*b) ^ c ^ d ^ e)
        if a:
            assert g == parity(b ^ c ^ d ^ e)
            for i in range(4):
                for subset in combinations((1, 2, 3, 4, 5), i):
                    moment[subset] += g * prod(parity((a, b, c, d, e)[j-1]) for j in subset)
        for s in (-1, 1):
            t = s*parity(c ^ d ^ e)
            assert s*g <= t+2*a*b and s*g <= -t+2*(1-a*b)
    assert len(moment) == 26 and all(x == 0 for x in moment.values())
    print("Goldreich5  orthogonal monomials", len(moment), "signed sandwiches 64")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    names = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    used = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    assert not names-used, names-used
    truth_tables()
    rank_two_tests()
    barrier(2, False)
    barrier(1, True)
    strips()
    quotient()
    quadratic()
    moment_tests()
    ball()
    kikuchi()
    goldreich()
    print("PASS", len(names), "top-level functions, 0 unused")


if __name__ == "__main__":
    main()
