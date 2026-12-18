#!/usr/bin/env python3
"""Finite checks for Seam 41I. No numerical or randomized estimates."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Field:
    """F_p[T]/(1+T+T^2+T^3+T^4), base-p coefficient encoding."""

    def __init__(self, p):
        self.p = p
        self.size = p**4
        self.theta = p
        digits = [tuple((a // p**i) % p for i in range(4))
                  for a in range(self.size)]

        def encode(v):
            return sum((v[i] % p) * p**i for i in range(4))

        def multiply(u, v):
            # T^5 = 1, followed by elimination of T^4.
            tmp = [0] * 5
            for i, x in enumerate(u):
                for j, y in enumerate(v):
                    tmp[(i + j) % 5] += x * y
            return encode([x - tmp[4] for x in tmp[:4]])

        self.add = [[encode([x + y for x, y in zip(u, v)]) for v in digits]
                    for u in digits]
        self.mul = [[multiply(u, v) for v in digits] for u in digits]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]
        self.roots = tuple(a for a in range(self.size) if self.power(a, 3) == 1)
        check(self.power(self.theta, 5) == 1 and self.theta != 1, "fifth root")
        check(len(self.roots) == (3 if p == 2 else 1), "cube roots")

    def power(self, a, n):
        if n < 0:
            return self.power(self.inv[a], -n)
        out = 1
        for _ in range(n):
            out = self.mul[out][a]
        return out

    def total(self, terms):
        out = 0
        for x in terms:
            out = self.add[out][x]
        return out

    def times(self, terms):
        out = 1
        for x in terms:
            out = self.mul[out][x]
        return out

    def rank(self, rows):
        pivots = {}
        for row in rows:
            v = list(row)
            for i in range(len(v)):
                x = v[i]
                if not x:
                    continue
                if i not in pivots:
                    pivots[i] = [self.mul[self.inv[x]][a] for a in v]
                    break
                v = [self.add[a][self.mul[self.neg[x]][b]]
                     for a, b in zip(v, pivots[i])]
        return len(pivots)


def controls():
    failures = []
    for z in range(1 << 10):
        w = z.bit_count()
        first = all((3 * ((z >> i) & 1)) % 6 == 0 for i in range(10))
        second = w % 2 == 1 and w % 3 == 2
        check(not (first and second), "overlapping terms")
        if (first or second) != (w % 5 == 0):
            failures.append(w)
    check(failures == [10], "weight-form control")

    # Exact limited independence for random ternary affine equations.
    bits = list(product(range(2), repeat=3))
    values = [tuple((b + sum(x*y for x, y in zip(a, z))) % 3 for z in bits)
              for a in product(range(3), repeat=3) for b in range(3)]
    for i, j in combinations(range(len(bits)), 2):
        check(Counter((v[i], v[j]) for v in values) ==
              Counter({p: 9 for p in product(range(3), repeat=2)}),
              "affine pair independence")
    check(3 * Q(1, 10000) < Q(96, 100) * Q(1, 100), "fiber union exponent")
    check(1 - 6*Q(3, 10000) - Q(2, 100) > Q(96, 100), "fiber mass")
    check(6*Q(9, 10000) < Q(1, 100), "fiber support contradiction")
    print("controls  first failure at 10, all 28 ternary pairs uniform")


def block_lifts(f):
    add, mul = f.add, f.mul
    alphabet = (0,) + f.roots
    matrices = list(product(alphabet, repeat=4))

    def det_at(A, B, t):
        a, b, c, d = (add[x][mul[t][y]] for x, y in zip(A, B))
        return add[mul[a][d]][mul[b][c]]

    vanishing = 0
    for A, B in product(matrices, repeat=2):
        if all(det_at(A, B, t) == 0 for t in f.roots):
            check(det_at(A, B, f.theta) == 0, "pencil reversal")
            vanishing += 1
    check(vanishing > 0, "pencil test vacuous")

    # All words on a two-bit block, arbitrary nonzero cross-ratio.
    bits = list(product(range(2), repeat=2))
    grid = list(product(f.roots, repeat=2))
    word = [[f.times(u for u, b in zip(t, z) if b) for z in bits] for t in grid]
    target = [f.power(f.theta, sum(z)) for z in bits]

    def full(v, indices, scale):
        a, b, c, d = (v[i] for i in indices)
        return mul[scale][mul[a][d]] != mul[b][c]

    minimum = len(grid)
    for indices in product(range(4), repeat=4):
        for scale in range(1, f.size):
            if full(target, indices, scale):
                count = sum(full(v, indices, scale) for v in word)
                minimum = min(minimum, count)
                check(count * 3 >= len(grid)*2, "block rank rate")
    check(minimum == 6, "block rank sharpness")
    for coeff in matrices[1:]:
        k = sum(bool(x) for x in coeff)
        support = sum(bool(f.total(mul[x][y] for x, y in zip(coeff, v)))
                      for v in word)
        check(k*support >= 9, "cell uncertainty")
    # Rational points on the hyperbola D^2 - w^2 = 1.
    for j in range(1, 100):
        t = Q(j, 100)
        D, w = (1+t*t)/(1-t*t), 2*t/(1-t*t)
        check(D*D == 1+w*w and (D-1)/(1+w) < 1-1/D, "rectangle budget")
    # The width 2x rigidity comparison for 0 < x <= 1/10.
    gain = Q(99, 50)
    check(4/(2+Q(2, 100)) >= gain, "target gain")
    check((gain-Q(3, 2))/Q(6, 5) == Q(2, 5), "rank deficit")
    check((gain+Q(1, 2))/Q(6, 5) == Q(31, 15), "support deficit")
    check(4*19**5 > 25**5 and 2**31*6**15 > 25**15, "strict price comparison")
    print("lifts     65536 pencils,", vanishing, "vanishing, minimum rank-two rate 6/9")


def cycle_and_moments(f):
    add, mul = f.add, f.mul
    theta = f.theta
    for n in (1, 2, 3):
        grid = list(product(range(3), repeat=n))
        for u in (*f.roots, theta):
            rows = []
            for x in grid:
                row = []
                for y in grid:
                    delta = tuple((j-i) % 3 for i, j in zip(x, y))
                    row.append(0 if 2 in delta else f.power(u, sum(delta)))
                rows.append(row)
            check(f.rank(rows) == (3 if u == theta else 2)**n, "cycle rank")
        check(f.rank([[int(all((b-a) % 3 == 1 for a, b in zip(x, y)))
                       for y in grid] for x in grid]) == 3**n, "one edit")

    n = 4
    bits = list(product(range(2), repeat=n))
    grid = list(product(f.roots, repeat=n))
    sets = [tuple(i for i, a in enumerate(b) if a) for b in bits]
    ones = [set(s) for s in sets]
    z_powers = [[f.times(t[i] for i in s) for s in sets] for t in grid]
    target = [f.power(theta, len(s)) for s in sets]
    for t, weights in zip(grid, z_powers):
        ratios = [mul[theta][v] for v in t]
        den = f.times(add[1][x] for x in ratios)
        check(den != 0, "moment normalization")
        q = [mul[x][f.inv[add[1][x]]] for x in ratios]
        for s in sets:
            lhs = f.total(mul[v][w] for a, v, w in zip(ones, target, weights)
                          if a.issuperset(s))
            check(lhs == mul[den][f.times(q[i] for i in s)], "target moments")

    # Each word vanishes on all good low moments. Enumerate each grid point.
    for word, values in zip(grid, z_powers):
        hist = Counter()
        for t, weights in zip(grid, z_powers):
            k = sum(mul[a][b] == 1 for a, b in zip(t, word))
            hist[k] += 1
            for s in sets:
                if len(s) < k:
                    check(f.total(mul[v][w] for a, v, w in zip(ones, values, weights)
                                  if a.issuperset(s)) == 0, "word moments")
        check(all(hist[i] == comb(n, i)*2**(n-i) for i in range(n+1)),
              "binomial matches")

    pts = [mul[x][f.inv[add[1][x]]] for x in (mul[theta][u] for u in f.roots)]
    for d in range(n+1):
        low = [s for s in sets if len(s) <= d]
        rows = [[f.times(pts[(i + int(i in base)) % 3] for i in s) for s in low]
                for base in low]
        check(f.rank(rows) == len(low), "information set")
    # Check the face count and the span bound on small sums.
    def error_checks(a, b, coeff):
        k = 1 + int(bool(coeff))
        errors = [s for s, x, y, g in zip(ones, a, b, target)
                  if add[x][mul[coeff][y]] != g]
        face_size = 1 if k == 1 else 2
        check(len(errors) >= 2**(n-face_size), "face count")
        for d in range(n+1):
            low = [s for s in ones if len(s) <= d]
            bad = sum(comb(n, i)*2**(n-i) for i in range(d+1))
            if k*bad >= 3**n:
                continue
            span = f.rank([[int(s <= e) for s in low] for e in errors])
            check(3**n*span >= len(low)*(3**n-k*bad), "moment span")
            if span < len(low):
                check(k*bad >= 2**d*3**(n-d), "annihilator bound")

    for a in z_powers:
        error_checks(a, a, 0)
    for a, b in combinations(z_powers, 2):
        for coeff in (1, f.roots[1]):
            error_checks(a, b, coeff)
    check(Q(4, 3)**8 > 6, "annihilator rate")
    for n in range(8, 161):
        d = n // 8
        tail = Q(sum(comb(n, i)*2**(n-i) for i in range(d+1)), 3**n)
        check(tail <= Q(3, 4)**n*4**d, "weighted match bound")
    n, d, k = 300, 60, 64
    dim = sum(comb(n, i) for i in range(d+1))
    bad = sum(comb(n, i)*2**(n-i) for i in range(d+1))
    check(2*k*bad < 3**n and dim > 2**200, "nonvacuous moment bound")
    print("moments   cycle ranks through n=3, all 81 x 81 word pairs on the grid")


X = (0, 15, 51, 204, 240)
Y = (0, 244, 179, 206, 47)
FIVE = range(5)


def encoding():
    code = set(product(X, Y))
    check(len(code) == 25, "injectivity")
    for i, j in product(FIVE, repeat=2):
        check((X[i] & Y[j]).bit_count() == i*j % 5, "code table")

    # Exhaustively rule out length seven with both zero masks fixed.
    # Relabel bits to make X_1 an initial interval. All weights are even.
    candidates = [v for v in range(128) if v.bit_count() in (4, 6)]
    tested = 0
    for first in (15, 63):
        tail = [v for v in candidates if (v ^ first).bit_count() >= 4]
        for triple in product(tail, repeat=3):
            if any((x ^ y).bit_count() < 4 for x, y in combinations(triple, 2)):
                continue
            tested += 1
            rows = (first,) + triple
            attainable = {tuple((x & y).bit_count() % 5 for x in rows)
                          for y in range(128)}
            check(any(tuple(i*j % 5 for i in range(1, 5)) not in attainable
                      for j in range(1, 5)), "seven-position code found")
    check(tested > 0, "code length test vacuous")

    # Check the active law for every input, then the full residual mixture.
    for a, b in product(FIVE, repeat=2):
        law = Counter()
        for rho, tau in product(FIVE, repeat=2):
            x, y = X[(a+rho) % 5], Y[(b+tau) % 5]
            law[x, y] += 1
            check(((x & y).bit_count() - a*b - tau*a - rho*b - rho*tau) % 5 == 0,
                  "field shift")
        check(law == Counter(code), "masked code law")
    rate = Q(len(code), 1 << 16)
    active = rate / len(code)
    inactive = (1-rate) / ((1 << 16)-len(code))
    check(all((active if pair in code else inactive) == Q(1, 1 << 16)
              for pair in product(range(256), repeat=2)), "uniform mixture")
    # Nontrivial finite binomial example for the good-event conditioning.
    b = 1 << 16
    r = (rate*b) // 2
    check(r == 12 and 4*(1-rate)/(rate*b) < Q(1, 2), "good blocks")
    print("encoding  25 products, 625 shifts, 65536 Boolean pairs,", tested,
          "short-code row lists")


def witness():
    gamma20 = Q(3, 4)**10
    check(gamma20 < Q(1, 17), "Fourier decay")
    for a, b in ((1, 0), (0, 1), (1, 1)):
        alphabet = 2**a*3**b
        factor = (1+gamma20)**a * (1+2*gamma20)**b
        check(Q(alphabet-1, alphabet)*factor < 1, "witness base")

    # Two rows, 20 binary and 20 disjoint ternary invertible minors.
    # Nonzero contributions from the other prime are allowed on every minor.
    binary = ((1, 2), (2, 1))
    ternary = ((1, 1), (1, 2))
    hist = Counter({(0, 0): 1})
    for matrix, prime in ((binary, 2), (ternary, 3)):
        (a, b), (c, d) = matrix
        check((a*d-b*c) % prime != 0, "singular minor")
        for _ in range(20):
            for x, y in matrix:
                nxt = hist.copy()
                for (i, j), count in hist.items():
                    nxt[(i+x) % 6, (j+y) % 6] += count
                hist = nxt
    check(sum(hist.values()) == 2**80, "witness population")
    factor = (1+gamma20)*(1+2*gamma20)
    check(Q(max(hist.values()), 2**80) <= (factor/6)**2, "tuple Fourier bound")
    for a, b in product(range(6), repeat=2):
        surviving = sum(c for (i, j), c in hist.items() if i != a and j != b)
        check(Q(surviving, 2**80) <= (5*factor/6)**2, "forbidden tuple bound")
    guarded = (1-Q(1, 4)*(1-5*factor/6))**2
    count = sum(c*(3+int(i != 0))*(3+int(j != 0)) for (i, j), c in hist.items())
    check(Q(count, 16*2**80) <= guarded, "guarded witness")

    # A failed extension after subtracting a previous row, with one
    # old column, one guard, one earlier extension column and two free bits.
    for p in (2, 3):
        for old in product(range(p), repeat=4):
            for new in product(range(p), repeat=3):
                row = (1,) + old
                alpha = new[0]
                other = new + tuple((alpha*v) % p for v in row[3:])
                residual = [(x-alpha*y) % p for x, y in zip(other, row)]
                check(residual[0] == residual[3] == residual[4] == 0,
                      "residual support")
                for z in product(range(2), repeat=5):
                    known = sum(x*y for x, y in zip(row, z)) % p
                    predicted = alpha*known + residual[1]*z[1] + residual[2]*z[2]
                    check(predicted % p == sum(x*y for x, y in zip(other, z)) % p,
                          "residual substitution")
    print("witness   exact 80-bit law, all 36 forbidden pairs, guarded and low cases")


def field_checks(f):
    p, root = f.p, f.theta
    mul = f.mul
    phase = [f.power(root, j) for j in FIVE]
    vectors = list(product(FIVE, repeat=2))
    table = [[phase[(x*u + y*v) % 5] for u, v in vectors] for x, y in vectors]
    check(f.rank(table) == 25, "character table rank")

    # Arbitrary residue tables with repeated row and column classes.
    for mask in range(64):
        mat = [[(mask >> ((a+b) % 6)) & 1 for b in range(8)] for a in range(9)]
        check(f.rank(mat) <= 6, "affine rank")
    for rho, tau in product(FIVE, repeat=2):
        sigma = [[(tau*x+rho*y+rho*tau+3) % 5 for y in FIVE] for x in FIVE]
        check(f.rank([[phase[(-z) % 5] for z in row] for row in sigma]) == 1,
              "offset phase rank")
        for c in FIVE:
            check(f.rank([[int(z == c) for z in row] for row in sigma]) <= 5,
                  "offset indicator")
    for mask in range(1, 31):
        coefficient = f.total(phase[-j % 5] for j in FIVE if (mask >> j) & 1)
        check(coefficient != 0, "slice coefficient")
        for w in FIVE:
            combined = f.total(phase[-j % 5] for j in FIVE
                               if (mask >> ((w+j) % 5)) & 1)
            check(combined == mul[phase[w]][coefficient], "shift reconstruction")

    # Integer binomial coefficients, including interval lengths above p.
    for d in range(1, 13):
        for start in (0, 1, 3, 10, 111):
            check(f.rank([[comb(i, j) % p for j in range(d+1)]
                          for i in range(start, start+d+1)]) == d+1, "count decoder")
    for bits in product(range(2), repeat=8):
        coeff = [1] + [0]*8
        for bit in bits:
            for k in range(8, 0, -1):
                coeff[k] = (coeff[k] + bit*coeff[k-1]) % p
        check(coeff == [comb(sum(bits), j) % p for j in range(9)],
              "elementary symmetric counts")
    print("field    ", f.size, "elements, rank 25, all 30 proper slices and count boxes")


def marginal_checks():
    check(Q(5*36, 2**20) < Q(1, 512), "decoder failure budget")
    for masses in product(range(4), repeat=5):
        spread = max(masses) - min(masses)
        for shift in range(1, 5):
            distance = max(abs(masses[i]-masses[(i+shift) % 5]) for i in FIVE)
            check(4*distance >= spread, "translate separation")

    # All joint binary laws with denominator 6 for each conditional label,
    # retaining the same two marginal probabilities on positives and negatives.
    laws = [v for v in product(range(7), repeat=4) if sum(v) == 6]
    for size in range(1, 5):
        pi = Q(size, 5)
        errors = []
        for positive, negative in product(laws, repeat=2):
            a, b, c, d = positive
            e, g, h, i = negative
            if b+d != g+i or c+d != h+i:
                continue
            t = Q(b+c+2*d, 6)
            error = pi*Q(a, 6) + (1-pi)*Q(6-e, 6)
            check(error >= pi*max(0, 1-t) + (1-pi)*t/2, "union lower bound")
            errors.append(error)
        check(min(errors) == min(pi, (1-pi)/2), "marginal sharpness")
    for residue in range(6):
        for s in range(6):
            check(((s-residue) % 6 != 0) ==
                  ((s-residue) % 2 != 0 or (s-residue) % 3 != 0), "CRT polarity")
    print("decoder   shift separation, variance, CRT and all four sharp cutoffs")


def main():
    controls()
    binary, ternary = Field(2), Field(3)
    block_lifts(binary)
    cycle_and_moments(binary)
    encoding()
    witness()
    for field in (binary, ternary):
        field_checks(field)
    marginal_checks()
    print("Seam 41I finite checks passed")


if __name__ == "__main__":
    main()
