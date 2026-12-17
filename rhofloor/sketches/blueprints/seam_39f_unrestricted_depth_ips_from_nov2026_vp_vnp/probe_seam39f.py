#!/usr/bin/env python3
"""Exact finite controls for Seam 39F. No simulation of an external asymptotic theorem."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def check(test, *context):
    if not test:
        raise AssertionError(context)


N = 10
ZERO = (0,) * N


class Poly:
    """Sparse exact multivariate polynomial, integer or rational coefficients."""
    def __init__(self, data=0):
        if isinstance(data, dict):
            self.c = {a: v for a, v in data.items() if v}
        elif isinstance(data, (int, F)):
            self.c = {ZERO: data} if data else {}
        else:
            raise TypeError(type(data))

    def __eq__(self, other):
        return self.c == poly(other).c

    def __neg__(self):
        return Poly({a: -b for a, b in self.c.items()})

    def __add__(self, other):
        out = self.c.copy()
        for a, b in poly(other).c.items():
            out[a] = out.get(a, 0) + b
        return Poly(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        rhs = poly(other)
        for a, b in self.c.items():
            for d, e in rhs.c.items():
                key = tuple(x + y for x, y in zip(a, d))
                out[key] = out.get(key, 0) + b * e
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0, "power")
        base, result = self, Poly(1)
        while n:
            if n & 1:
                result *= base
            n >>= 1
            if n:
                base *= base
        return result

    def sub(self, subst):
        terms = []
        for a, b in self.c.items():
            terms.append(b * prod(subst.get(i, X[i]) ** e for i, e in enumerate(a) if e))
        return sum(terms, Poly())

    def val(self, point):
        return sum(b * prod(point[i] ** e for i, e in enumerate(a) if e)
                   for a, b in self.c.items())

    def coeff(self, i, j):
        return Poly({a[:i] + (0,) + a[i+1:]: b for a, b in self.c.items() if a[i] == j})

    def degree(self, i):
        return max((a[i] for a in self.c), default=-1)

    def mod(self, p=2):
        return Poly({a: b % p for a, b in self.c.items()})


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


X = tuple(Poly({ZERO[:i] + (1,) + ZERO[i+1:]: 1}) for i in range(N))


def B(t):
    return t * t - t


def divide_bits(p, indices):
    """Monic division including witnesses, with no Boolean reduction of the identity."""
    rem = p
    quotients = {}
    for i in indices:
        q = Poly()
        while (d := rem.degree(i)) >= 2:
            t = rem.coeff(i, d) * X[i] ** (d - 2)
            q += t
            rem -= t * B(X[i])
        quotients[i] = q
    check(rem + sum(q * B(X[i]) for i, q in quotients.items()) == p, "division")
    return rem, quotients


def rank(rows, p=0):
    a = [[v % p if p else F(v) for v in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p) if p else F(1, a[r][j])
        row = [x * inv for x in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], row)]
                if p:
                    a[i] = [x % p for x in a[i]]
        r += 1
        if r == len(a):
            break
    return r


def jets():
    x, v, y, w, z = X[:5]
    f = x + v + x*v
    # f, 1-f cover all inputs. The extra z stands for the first Boolean equation.
    residual = (1-f)*f
    prefix = y + (1-f)*w
    check(prefix.sub({2: f, 3: 1-f}) == 1-residual, "telescoping")
    exact = y+w
    for h in range(1, 6):
        rem, _ = divide_bits(residual**h, (0, 1))
        check(rem.mod() == 0, "formal ideal", h)
        geometric = sum(residual**j for j in range(h))
        approx = prefix * geometric
        patched = approx + residual**h * exact
        check(patched.sub({2: f, 3: 1-f}) == 1 and patched.sub({2: 0, 3: 0}) == 0)
        for a, b in product(range(2), repeat=2):
            diff = (patched-approx).sub({0: x+a, 1: v+b}).mod()
            check(diff.c and min(e[0]+e[1] for e in diff.c) >= h, "all F2 jets", h)
    # Non-Boolean rational centers and an actual substitution with nonzero constants.
    centers = [(2, 3), (-1, 0), (0, 4)]
    u = [f * F(1, f.val(pt)) for pt in centers]
    e = prod(1-j for j in u)
    p0 = sum(y * F(1, f.val(pt)) * prod(1-j for j in u[:i])
             for i, pt in enumerate(centers))
    approx = p0 * (1 + e + e**2)
    patched = approx + e**3 * exact
    check(patched.sub({2: f, 3: 1-f}) == 1)
    for a, b in centers:
        delta = (patched-approx).sub({0: a+x+v, 1: b+v, 2: 2+x, 3: 1+v})
        check(delta.c and min(sum(i) for i in delta.c) >= 3, "rational jets")
    check((y+w-y*w-z).sub({2: x, 3: 1-x, 4: B(x)}) == 1, "unit clauses")
    print("prefix, residual powers 1..5, all four binary centers and three rational jets OK")


def pivots():
    a, d, t, y1, y2, z, wa, wd = X[:8]
    u, v, w = 1+B(t), 1+t*B(t), 1+(t+1)*B(t)
    f1, f2 = (1-a)*v+a*u*w, v*((1-d)*u+d*w)
    R = (1-a)*t+a*(1+(t+1)*u)
    easy = y1-z*R
    sub = {3: f1, 4: f2, 5: B(t), 6: B(a), 7: B(d)}
    check(easy.sub(sub) == 1 and f1.degree(2) == 5, "degree five")
    check((easy**2).sub(sub) == 1 and (easy**2).mod().coeff(3, 1) == 0)
    pstar = (1-a)*v + a*((1-d)*u+d*w)
    linear = ((1-a)*y1 + a*(1-d)*(-t*y1+(1+t)*y2)
              + a*d*((1-t*t)*y1+t*y2))
    lift = -z*((1-a)*t + a*((1-d)+d*(t+1)))
    gap = pstar-linear.sub(sub)
    rem, q = divide_bits(gap, [0, 1])
    check(rem == 0 and gap != 0, "nontrivial Bezout gap")
    C = linear+lift+wa*q[0]+wd*q[1]
    check(C.sub(sub) == 1 and C.sub({i: 0 for i in range(3, 8)}) == 0)
    K = 1-C.sub({3: 0, 4: 0, 5: B(t), 6: 0, 7: 0})
    check(K == pstar and K.degree(2) == 3)
    measure = lambda p: p.coeff(2, 3) + 2*p.coeff(2, 4)
    check(measure(K) == 1-a+a*d and measure(B(t)*u) == 0)
    check(measure(f1)-1+a == -2*a and measure(f1) != measure(K))
    # Real overlapping bit tests in the formal proof, with separate idempotence witnesses.
    loc_a, loc_d = X[8]*(1-X[9])+(1-X[8])*X[9], X[8]*X[9]
    for flag in (loc_a, loc_d):
        check(divide_bits(B(flag), (8, 9))[0] == 0)
    check((loc_a*loc_d).degree(8) == 2 and (loc_a*loc_d).degree(9) == 2)
    # Exhaust the *entire* degree <= 4 endpoint-normalized space for each flag.
    tested = 0
    for p in (2, 3, 5):
        for i, j in product(range(2), repeat=2):
            P = pstar.sub({0: i, 1: j})
            bound = 4-P.degree(2)
            for coefficients in product(range(p), repeat=bound+1):
                if coefficients[0] != 1 or sum(coefficients) % p != 1:
                    continue
                Q = sum(b*t**e for e, b in enumerate(coefficients))
                check((measure(P*Q)-(1-i+i*j)).mod(p) == 0, p, i, j, coefficients)
                tested += 1
    print("pivot space", tested, "quotients, degree-5 and degree-3 formal bypasses OK")


def sieve_and_hasse():
    def M(poly_in, i):
        return poly_in.sub({i: 0})*(1-X[i]) + poly_in.sub({i: 1})*X[i]

    def sieve(poly_in, r, indices):
        out = Poly()
        for size in range(r+1):
            for js in combinations(indices, size):
                term = poly_in
                for i in js:
                    term = M(term, i)-term
                out += term
        return out

    for r in range(4):
        q = sum((j+1)*prod(X[i]**(i+3 if i in s else 1) for i in range(5))
                for j, s in enumerate(combinations(range(5), r)))
        ml, _ = divide_bits(q, range(5))
        check(sieve(q, r, range(5)) == ml)
        if r:
            check(sieve(q, r-1, range(5)) != ml)
    x, y = X[:2]
    f = x+y+x*y
    for h in (2, 4, 8):
        lifted = (f**h).sub({0: x+X[2], 1: y+X[3]}).mod()
        src = f.sub({0: x+X[2], 1: y+X[3]}).mod()
        check(lifted == Poly({tuple(h*i for i in e): b for e, b in src.c.items()}))
    for k in range(1, 6):
        u = [1+X[i]*X[i+k] for i in range(k)]
        g = [1+X[i]**2*X[i+k] for i in range(k)]
        check(prod(g)-prod(u) == sum(B(X[i])*X[i+k]*prod(g[:i])*prod(u[i+1:])
                                     for i in range(k)))
        bits = list(product(range(2), repeat=k))
        for q in (prod(g), (prod(u)**2).mod()):
            mlterms = Poly({e: b for e, b in q.c.items() if max(e) < 2})
            check(mlterms.mod() == 1 and divide_bits(q, range(2*k))[0].mod() == prod(u))
            matrix = [[q.val(a+b) % 2 for b in bits] for a in bits]
            check(rank(matrix, 2) == 2**k and
                  rank([[1-x for x in row] for row in matrix], 2) == 2**k-1)
    print("repetition sieve 0..3, Hasse powers 2,4,8 and residual ranks up to 31 OK")


def cycles():
    # Independently build a one-cycle permutation oracle.
    def hc(m):
        ans = Counter()
        for pi in permutations(range(m)):
            a, seen = 0, set()
            while a not in seen:
                seen.add(a)
                a = pi[a]
            if len(seen) == m:
                ans[tuple(enumerate(pi))] += 1
        return ans

    counts = []
    for m in range(3, 8):
        terms = Counter()
        # D equates the three tables. With x=u, A's join and start fix the
        # whole table from the successive tails, still allowing repetitions.
        for rest in product(range(m), repeat=m-1):
            tails = (0,)+rest
            entries = [(i, a, tails[(i+1) % m]) for i, a in enumerate(tails)]
            if not all(sum(a == j for _, a, _ in entries) == 1 for j in range(m)):
                continue
            terms[tuple(sorted((a, b) for _, a, b in entries))] += 1
        check(terms == hc(m), m, terms)
        counts.append(len(terms))

    # Restrict m=3 to the union of both tours and enumerate ALL three copies.
    seq = [[(0, 0, a), (1, a, b), (2, b, 0)] for a, b in [(1, 2), (2, 1)]]
    edges = seq[0]+seq[1]
    def test_a(x, u, v):
        bx = [edges[i] for i in range(6) if x >> i & 1]
        bu = [edges[i] for i in range(6) if u >> i & 1]
        bv = [edges[i] for i in range(6) if v >> i & 1]
        if sorted(a for _, a, _ in bv) != [0, 1, 2]:
            return 0
        for i in range(3):
            left = [(a, b) for j, a, b in bx if j == i]
            right = [a for j, a, _ in bu if j == (i+1) % 3]
            if len(left) != 1 or right != [left[0][1]] or (i == 0 and left[0][0]):
                return 0
        return 1

    passes = {(x, u) for x, u in product(range(64), repeat=2) if test_a(x, u, 7)}
    valid_v = {v for v in range(64) if test_a(7, 7, v)}
    values = []
    for v, u, x in product(range(64), repeat=3):
        a = int((x, u) in passes and v in valid_v)
        d = int(x == u == v)
        h = 1-a+a*d
        values.append(h-1+a)
    # Integer subset Möbius inversion, including all zero and high-degree terms.
    for i in range(18):
        bit = 1 << i
        for off in range(0, len(values), 2*bit):
            for j in range(off, off+bit):
                values[j+bit] -= values[j]
    minimal = min(s.bit_count() for s, value in enumerate(values) if value)
    check(minimal == 9)
    projected = Counter()
    for s, value in enumerate(values):
        if value and s.bit_count() == minimal:
            mon = tuple(sorted((a, b) for i, (_, a, b) in enumerate(edges) if s >> i & 1))
            projected[mon] += value
    check(projected == hc(3), projected)
    print("HC counts", counts, "three-copy Mobius table", len(values), "entries OK")


def swap_cut():
    sizes = []
    for h in range(1, 7):
        m = 4*h
        eta = m**(3*m)*factorial(m-1)
        matrix = []
        for left in range(1 << h):
            row = []
            for right in range(1 << h):
                image = []
                for i in range(h):
                    a = 4*i
                    pair = [a+2, a+3]
                    other = [a+1, (a+4) % m]
                    image.extend(pair[::-1] if left >> i & 1 else pair)
                    image.extend(other[::-1] if right >> i & 1 else other)
                check(sorted(image) == list(range(m)))
                seen, v = set(), 0
                while v not in seen:
                    seen.add(v)
                    v = image[v]
                row.append(int(len(seen) == m))
            matrix.append(row)
        n = 1 << h
        check(matrix == [[int(i == j) for j in range(n)] for i in range(n)])
        # The residuals on the two escape proofs, also with nonzero eta.
        for sign, scale in [(-1, -2), (1, -1)]:
            residual = [[sign*v + scale*eta for v in row] for row in matrix]
            check(rank(residual, 2) == n and rank(residual, 101) >= n-1)
        sizes.append(n)
    print("HC swap cut and both binary residual ranks", sizes)


def lagrange(points, values, target):
    return sum(value * prod(F(target-z, x-z) for z in points if x != z)
               for x, value in zip(points, values))


def slice_tests():
    n = 3
    y = X[3]
    xs, zs = X[:3], X[4:7]
    f = 1+sum((1 << i)*x for i, x in enumerate(xs))
    fake = 1-prod(1-F(1, i)*y for i in range(1, 1+(1 << n)))
    residual = 1-fake.sub({3: f})
    rem, q = divide_bits(residual, range(n))
    check(rem == 0 and residual != 0)
    base = fake+sum(q[i]*zs[i] for i in range(n))
    # Formal extension e, once in the proof with degree 3. Its pivot degree is six.
    e = X[7]
    definition = (2+sum(xs))*(3+sum(xs))
    proof = base+(y-f)*sum(zs)*e**3
    proof_bar = proof.sub({7: definition})
    sub = {3: f, **{4+i: B(x) for i, x in enumerate(xs)}}
    check(proof_bar.sub(sub) == 1 and proof_bar.sub({i: 0 for i in sub}) == 0)
    degrees = []
    samples = 0
    for pivot in (-1, 0, 1, 2):
        if pivot < 0:
            H = proof_bar.sub({4: 0, 5: 0, 6: 0})
            T, L = 3, f
        else:
            H = proof_bar.sub({3: 0, **{4+i: B(xs[i]) if i == pivot else 0
                                        for i in range(n)}})
            T = pivot
            L = -F(1, 1 << pivot)*f.sub({pivot: 0})
        degree = H.degree(T)
        check(H.coeff(T, 0) == 0 and degree >= 2)
        degrees.append(degree)
        live = [i for i in range(n) if i != pivot]
        points = tuple(range(17, 17+degree))
        for bits in product(range(2), repeat=len(live)):
            assignment = dict(zip(live, bits))
            t0 = L.val(assignment)
            vals = [F(H.val({**assignment, T: j}), j) for j in points]
            check(len(set(vals)) > 1 and t0 not in points, "nonvacuous")
            check(lagrange(points, vals, t0) == F(1, t0) and
                  H.val({**assignment, T: t0}) == 1)
            samples += 1
    check(degrees == [8, 9, 9, 9], degrees)
    # All rectangular subcube cuts, assigning unused bits to both constants.
    cuts = 0
    for cat in product(range(4), repeat=6):
        def labels(side):
            weights = [1 << i for i, c in enumerate(cat) if c == side]
            return [sum(w*b for w, b in zip(weights, bits))
                    for bits in product(range(2), repeat=len(weights))]
        const = 1+sum(1 << i for i, c in enumerate(cat) if c == 3)
        left, right = labels(0), labels(1)
        mat = [[F(1, const+a+b) for b in right] for a in left]
        check(rank(mat) == min(len(left), len(right)))
        cuts += 1
    print("formal pivot degrees", degrees, "interpolations", samples, "Cauchy cuts", cuts)


def cut_matrix(values, order, cut):
    def entry(left, right):
        bits = [0]*len(order)
        for i, v in zip(order, left+right):
            bits[i] = v
        return values[tuple(bits)]
    return [[entry(x, y) for y in product(range(2), repeat=len(order)-cut)]
            for x in product(range(2), repeat=cut)]


def extensions_and_blocks():
    # The width-one program e1*e2 attains the compiled bound 4^2.
    bits = list(product(range(2), repeat=8))
    defs = lambda x: ((x[0]+x[4])*(x[1]+x[5]), (x[2]+x[6])*(x[3]+x[7]))
    table = {x: prod(defs(x)) for x in bits}
    check(rank(cut_matrix(table, range(8), 4), 2) == 16)
    # A rank-two extended polynomial, e-layers interleaved with the original variables.
    tests = 0
    for scalar in (0, 1, 2):
        for degree in (1, 2):
            def evaluate(x):
                e1 = (x[0]+x[2]+scalar)*(x[1]+x[3]+scalar)
                e2 = (x[0]+x[1]+1)*(x[2]+x[3]+2)
                terms = []
                for j in range(2):
                    factor = prod(1+(i+j)*b for i, b in enumerate(x))
                    terms.append(factor*(1+e1**degree)*(j+1+e2**degree))
                # Compare direct evaluation to global coefficient expansion.
                expanded = 0
                for i, l in product(range(degree+1), repeat=2):
                    coef = sum(prod(1+(h+j)*b for h, b in enumerate(x)) *
                               int(i in (0, degree)) *
                               ((j+1)*int(l == 0)+int(l == degree)) for j in range(2))
                    expanded += coef*e1**i*e2**l
                check(sum(terms) == expanded)
                return expanded

            vals = {x: evaluate(x) for x in product(range(2), repeat=4)}
            for order in permutations(range(4)):
                for cut in range(5):
                    check(rank(cut_matrix(vals, order, cut), 101) <= 2*(degree+1)**4)
                    tests += 1
    # Exact rank via the number of separated pairs for two independent orders.
    # Use the bound at the actual imbalance in *each* block, including remainders.
    orders = [tuple(range(8)), (0, 4, 2, 6, 1, 5, 3, 7)]
    tables = [{x: prod(1+x[o[j]]*x[o[j+1]] for j in range(0, 8, 2)) for x in bits}
              for o in orders]
    total = {x: sum(t[x] for t in tables) for x in bits}
    common = 0
    for red in combinations(range(8), 4):
        order = red + tuple(i for i in range(8) if i not in red)
        bounds = []
        for o, tab in zip(orders, tables):
            imbalances = [abs(sum(1 if v in red else -1 for v in o[j:j+4]))
                          for j in (0, 4)]
            # No pair crosses a block boundary, so here the boundary rank is one.
            bounds.append(1 << ((8-sum(imbalances))//2))
            check(rank(cut_matrix(tab, order, 4), 2) <= bounds[-1])
        check(rank(cut_matrix(total, order, 4), 2) <= sum(bounds))
        common += int(sum(bounds) < 16)
    check(common > 0, "common partition with nontrivial sum bound")
    for h in (4, 16, 36):
        weights = [(2*i-h, comb(h, i)) for i in range(h+1)]
        check(sum(v**2*w for v, w in weights) == h*2**h)
        check(sum(v**4*w for v, w in weights) == (3*h*h-2*h)*2**h)
        check(16*sum(w for v, w in weights if 4*v*v >= h) >= 3*2**h)
    print("extension check rank 16, specialized cuts", tests, "strict common bounds", common)


def graph(word, q):
    return {(x, sum(c*pow(x, j, q) for j, c in enumerate(word)) % q)
            for x in range(q)}


def decode(support, q, k):
    # Modular Lagrange interpolation followed by a full support check.
    zero = (0,)*k
    pts = sorted(support)[:k]
    if len({a for a, _ in pts}) != k:
        return zero
    c = [0]*k
    for a, b in pts:
        coeffs = [b]
        for x, _ in pts:
            if a == x:
                continue
            inv = pow((a-x) % q, -1, q)
            old = coeffs+[0]
            coeffs = [((old[j-1] if j else 0)-x*v)*inv % q
                      for j, v in enumerate(old)]
        c = [(u+v) % q for u, v in zip(c, coeffs)]
    word = tuple(c)
    return word if set(word) <= {0, 1} and support <= graph(word, q) else zero


def determinant3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def tags_and_codes():
    q, k = 5, 3  # independent finite design parameters, larger k for overlap tests
    words = list(product(range(2), repeat=k))
    sets = {c: graph(c, q) for c in words}
    check(max(len(sets[c] & sets[d]) for c, d in combinations(words, 2)) == k-1)
    for c in words:
        for j in range(q+1):
            for points in combinations(sorted(sets[c]), j):
                check(decode(set(points), q, k) == (c if j >= k else (0,)*k))
    check(decode({(0, 0), (0, 1), (1, 1)}, q, k) == (0,)*k)
    check(decode(sets[(1, 1, 1)] | {(0, 2)}, q, k) == (0,)*k)
    lam, y, z = X[0], X[4], X[5]
    short = 1-(1-y)*(1+z-y)
    check(short.sub({4: 0, 5: 0}) == 0)
    for val in (1, 1+B(lam)):
        check(short.sub({4: val, 5: B(lam)}) == 1)
    tags = {}
    rows = {}
    for c in words:
        weights = prod(1+X[j+1] for j, bit in enumerate(c) if bit)
        alpha = 1+B(lam)*weights
        check((y-z*weights).sub({4: alpha, 5: B(lam)}) == 1, "formal pivot proof")
        tags[c] = alpha.mod()
        short_error = (short.sub({4: alpha, 5: B(lam)})-1).mod()
        check((short_error != 0) == any(c), "two-value bypass", c)
        # Full determinant over F2[lambda,T] with arbitrarily high Frobenius label.
        high = Poly({tuple(65536*j for j in exp): 1 for exp in tags[c].c})
        rows[c] = [Poly(1), (tags[c]**2+tags[c]).mod(), high+1]
    dets = 0
    for triple in combinations(words, 3):
        d = determinant3([rows[c] for c in triple]).mod()
        ordered = sorted(max(tags[c].c) for c in triple)
        expected = tuple(2*a+65536*b for a, b in zip(ordered[1], ordered[2]))
        check(d.c and max(d.c) == expected, "tag minor", triple)
        dets += 1
    # Evaluate 1-C(alpha_c) for the actual small proof on pairs of q-bit tables.
    # Use a field with distinct specialized tags, only for the numeric matrix test.
    # Evaluate the original integer expression, with 1+T_i = 3^(2^i).
    labels = {c: (1+B(2)*prod(pow(3, 1 << i, 257) for i, b in enumerate(c) if b)) % 257
              for c in words}
    check(len(set(labels.values())) == len(words))
    limit = sum(comb(q, i) for i in range(k))
    ranks = []
    for c in words:
        coords = sorted(sets[c])
        values = []
        for mask in range(1 << q):
            support = {pt for i, pt in enumerate(coords) if mask >> i & 1}
            decoded = decode(support, q, k)
            # P(alpha_c)=actual f-alpha_c after substituting z_lambda.
            values.append((labels[decoded]-labels[c]) % 257)
        a = [[values[i ^ j] for j in range(1 << q)] for i in range(1 << q)]
        R = rank(a, 257)
        ranks.append(R)
        check(all(not v for i, v in enumerate(values) if i.bit_count() >= k))
        check(sum(row[i] != 0 for i, row in enumerate(a)) <= limit*R)
    check(ranks[0] == 0 and all(0 < r < 1 << q for r in ranks[1:]))
    # A nonvacuous column-cover inequality at rank one.
    sparse = [[int(i < 4 and j < 4) for j in range(32)] for i in range(32)]
    check(all(not sparse[i][j] for i, j in product(range(32), repeat=2)
              if (i ^ j).bit_count() >= k))
    check(sum(row[i] for i, row in enumerate(sparse)) <= limit*rank(sparse, 2) < 32)
    print("design labels", len(words), "formal binary minors", dets, "numeric ranks", ranks)


def main():
    jets()
    pivots()
    sieve_and_hasse()
    cycles()
    swap_cut()
    slice_tests()
    extensions_and_blocks()
    tags_and_codes()
    print("Seam 39F PASS")


if __name__ == "__main__":
    main()
