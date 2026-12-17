#!/usr/bin/env python3
"""Finite exact checks for Seam 39I. Run with -W error -B and assertions enabled."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Seam 39I needs assertions. Remove -O and PYTHONOPTIMIZE.")

RNG = Random(3909)
ZERO = (0, 0)
ONE = (1, 0)
ROOTS = (ONE, (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + b * d


def scale(k, x):
    return k * x[0], k * x[1]


def zsum(seq):
    out = ZERO
    for val in seq:
        out = add(out, val)
    return out


def z(t):
    return ROOTS[t % 6]


def dot(row, x):
    return sum(a * b for a, b in zip(row, x, strict=True))


def kernel(t, u, bias):
    # Six times the Fourier coefficient in Loop 1.
    return add(scale(6 * (u == 0), ONE), mul(add(z(t), (-1, 0)), z(u * bias)))


def check_characters():
    for a, b in product(range(6), repeat=2):
        assert mul(z(a), z(b)) == z(a + b)
        assert (3 * (a % 2) + 4 * (a % 3)) % 6 == a
        assert zsum(z(u * a) for u in range(6)) == (6 * (a == 0), 0)
    signed = [
        zsum(scale((-1) ** (x ^ y), z(t * (3 * x + 4 * y)))
             for x, y in product(range(2), repeat=2))
        for t in range(6)
    ]
    assert all(signed[t] == ZERO for t in (0, 2, 3, 4))
    assert add(signed[1], signed[5]) == (6, 0)
    for t, b, a in product(range(6), repeat=3):
        transformed = zsum(mul(kernel(t, u, b), z(u * a)) for u in range(6))
        assert transformed == scale(6, z(t * ((a + b) % 6 == 0)))
    for k in range(1, 6):
        factors = [kernel(3, u, 0)[0] for u in range(6)]
        mass = [1]
        for _ in range(k):
            mass = [a * b for a in mass for b in factors]
        assert Fraction(sum(map(abs, mass)), 6**k) == Fraction(7, 3)**k

    # Reverse a physical circuit once per node. Two gates share the first gate.
    gates = [(1, (3, 4)), (0, (2, 1, 5)), (4, (1, 1, 1, 0)),
             (5, (2, 0, 3, 4, 5))]
    for t in range(6):
        terms = {(0,) * 5 + (t,): ONE}
        for b, row in reversed(gates):
            out = {}
            for masks, coeff in terms.items():
                for u in range(6):
                    key = tuple((a + w * u) % 6 for a, w in zip(masks[:-1], row, strict=True))
                    val = mul(coeff, kernel(masks[-1], u, b))
                    out[key] = add(out.get(key, ZERO), val)
            terms = out
        for raw in product(range(2), repeat=2):
            bits = raw
            for b, row in gates:
                bits += (int((b + dot(row, bits)) % 6 == 0),)
            val = zsum(mul(c, z(dot(m, raw))) for m, c in terms.items())
            assert val == scale(6**len(gates), z(t * bits[-1]))

    # Disjoint CRT pivot rows. Row five can be recovered from both lists.
    rows = [(3, 0, 0), (0, 3, 0), (0, 2, 0), (0, 0, 4), (3, 5, 4)]
    images = set()
    for x in product(range(6), repeat=3):
        y = tuple(dot(row, x) % 6 for row in rows)
        assert y[4] == sum(y[:4]) % 6
        images.add(y)
    assert len(images) == 2**2 * 3**2
    tables = 0
    for bits in range(64):
        cols = {tuple((bits >> ((3 * i + 4 * j) % 6)) & 1 for i in (0, 1))
                for j in range(3)}
        tables += {(0, 1), (1, 0)} <= cols
    assert tables == 18
    print("Loop 1 passed  | mixed signed sum, shared masks, mass, CRT, 64 top tables")


class Field:
    """F_p[z]/(1+z+z^2+z^3+z^4), with elements packed as four base-p digits."""

    def __init__(self, p):
        self.p = p
        self.q = 6 // p
        self.order = p**4
        self.elems = range(self.order)
        digits = [tuple((x // p**j) % p for j in range(4)) for x in self.elems]

        def pack(d):
            return sum((a % p) * p**j for j, a in enumerate(d))

        def multiply(a, b):
            d = [0] * 5
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    d[(i + j) % 5] += u * v
            return pack(x - d[4] for x in d[:4])

        self.add = [[pack(x + y for x, y in zip(a, b, strict=True))
                     for b in digits] for a in digits]
        self.mul = [[multiply(a, b) for b in digits] for a in digits]
        self.neg = [pack(-x for x in a) for a in digits]
        assert all(1 in self.mul[x] for x in range(1, self.order))
        self.theta = p
        self.omega = next(x for x in range(2, self.order) if self.power(x, self.q) == 1)
        self.letters = [self.power(self.omega, j) for j in range(self.q)]
        assert len({self.mul[x][self.power(self.theta, j)]
                    for j in range(5) for x in self.letters}) == 5 * self.q

    def power(self, x, e):
        ans = 1
        for _ in range(e):
            ans = self.mul[ans][x]
        return ans

    def total(self, values):
        ans = 0
        for x in values:
            ans = self.add[ans][x]
        return ans

    def sub(self, a, b):
        return self.add[a][self.neg[b]]


def degree(field, values):
    v = list(values)
    for i in range((len(v) - 1).bit_length()):
        for j in range(len(v)):
            if j & (1 << i):
                v[j] = field.sub(v[j], v[j ^ (1 << i)])
    return max((j.bit_count() for j, a in enumerate(v) if a), default=-1)


def term_values(field, letters, poly):
    vals = list(poly)
    for j in range(len(vals)):
        for i, a in enumerate(letters):
            if (j >> i) & 1:
                vals[j] = field.mul[vals[j]][a]
    return vals


def evaluate(field, terms):
    columns = [term_values(field, *term) for term in terms]
    return [field.total(row) for row in zip(*columns, strict=True)]


def weight(field, terms):
    return sum(1 << degree(field, v) for _, v in terms if any(v))


def contract(field, terms, a):
    out = []
    for letters, poly in terms:
        vals = [field.sub(field.mul[letters[0]][b], field.mul[a][c])
                for b, c in zip(poly[1::2], poly[::2], strict=True)]
        assert degree(field, vals) <= max(-1, degree(field, poly) - (a == letters[0]))
        if any(vals):
            out.append((letters[1:], vals))
    return out


def heaviest(field, terms):
    choices = {letters[0] for letters, _ in terms}
    return max(choices, key=lambda a: weight(field, [t for t in terms if t[0][0] == a]))


def test_two_sides(field, terms, residue):
    vals = evaluate(field, terms)
    assert any(vals) and all(v == 0 for j, v in enumerate(vals) if j.bit_count() % 5 == residue)
    other = []
    for i in range(1, 5):
        twist = field.power(field.theta, i)
        coeff = field.neg[field.power(field.theta, (-residue * i) % 5)]
        for letters, poly in terms:
            other.append((tuple(field.mul[a][twist] for a in letters),
                          [field.mul[b][coeff] for b in poly]))
    sides = [terms, other]
    assert vals == evaluate(field, other)
    used = [0, 0]
    while len(vals) > 1:
        a = heaviest(field, sides[0])
        side = int(not any(field.sub(b, field.mul[a][c])
                           for b, c in zip(vals[1::2], vals[::2], strict=True)))
        if side:
            a = heaviest(field, sides[1])
        used[side] += 1
        prev = [weight(field, ts) for ts in sides]
        sides = [contract(field, ts, a) for ts in sides]
        curr = [weight(field, ts) for ts in sides]
        assert all(0 < new <= old for new, old in zip(curr, prev, strict=True))
        m = field.q * (4 if side else 1)
        assert 2 * m * curr[side] <= (2 * m - 1) * prev[side]
        vals = [field.sub(b, field.mul[a][c])
                for b, c in zip(vals[1::2], vals[::2], strict=True)]
        assert any(vals) and vals == evaluate(field, sides[0]) == evaluate(field, sides[1])
    return used


def check_field(field):
    p, q = field.p, field.q
    inv = field.mul[q % p].index(1)
    for table in range(64):
        for s in range(6):
            # Interpolate in the matching field, transform in the other.
            partials = []
            for t in range(q):
                coeff = field.total(
                    field.power(field.omega, (-t * b) % q)
                    for b in range(6) if b % p == s % p and ((table >> b) & 1)
                )
                partials.append(field.mul[coeff][field.power(field.omega, (t * s) % q)])
            assert field.mul[inv][field.total(partials)] == (table >> s) & 1
    for weights in product(range(6), repeat=3):
        for bits in product((0, 1), repeat=3):
            bias = 4
            s = bias + dot(weights, bits)
            total = 0
            for t in range(q):
                val = field.power(field.omega, t * bias % q)
                for a, bit in zip(weights, bits, strict=True):
                    factor = field.add[1][field.mul[bit][field.sub(field.power(field.omega, t * a % q), 1)]]
                    val = field.mul[val][factor]
                total = field.add[total][val]
            assert field.mul[field.mul[total][inv]][int(s % p == 0)] == (s % 6 == 0)

    # Free first coordinates force the right-alphabet fallback. Then come pins.
    poly = [int(i < 8) for i in range(128)]
    assert test_two_sides(field, [((1,) * 7, poly)], 4) == [4, 3]
    for _ in range(28):
        n = 6
        terms = []
        for _ in range(5):
            letters = tuple(RNG.choice(field.letters) for _ in range(n))
            poly = [RNG.randrange(field.order) if i.bit_count() % 5 != 2 else 0
                    for i in range(1 << n)]
            terms.append((letters, poly))
        test_two_sides(field, terms, 2)
    print(f"Loop 2 passed  | F_{field.order}, shifted identities, both contractions and gate products")


def check_bbr():
    seen = {}
    for n in range(1, 101):
        powers = {}
        for p in (2, 3):
            v = 1
            while v * v <= n:
                v *= p
            powers[p] = v
            assert (v - 1)**2 < 9 * n
        for w in range(n + 1):
            parts = {}
            for p in (2, 3):
                digit = 1
                prod = 1
                while digit < powers[p]:
                    elementary = comb(w, digit) % p
                    assert elementary == w // digit % p
                    prod = prod * (1 - elementary**(p - 1)) % p
                    digit *= p
                parts[p] = (1 - prod) % p
                assert parts[p] == (w % powers[p] != 0)
            result = (3 * parts[2] + 4 * parts[3]) % 6
            assert (result != 0) == (w != 0)
            seen.setdefault(n, set()).add(result)
    assert seen[8] == {0, 1, 3, 4}
    print("Loop 3 passed  | BBR digits and OR zero sets up to n=100")


def independent_indices(rows, p):
    basis = {}
    keep = []
    for idx, seq in enumerate(rows):
        row = [v % p for v in seq]
        while any(row):
            pivot = next(i for i, a in enumerate(row) if a)
            if pivot not in basis:
                inv = pow(row[pivot], -1, p)
                basis[pivot] = [(a * inv) % p for a in row]
                keep.append(idx)
                break
            c = row[pivot]
            row = [(a - c * b) % p for a, b in zip(row, basis[pivot], strict=True)]
    return keep


def rank(rows, p):
    return len(independent_indices(rows, p))


def levels(features, p, depth):
    # Evaluation bases in the filtration by degree, including degree zero.
    npoints = len(features[0])
    layers = [[(1,) * npoints]]
    for _ in range(depth):
        prev = layers[-1]
        products = set(prev)
        for f in prev:
            for g in features:
                products.add(tuple(a * b % p for a, b in zip(f, g, strict=True)))
        products = sorted(products)
        layers.append([products[i] for i in independent_indices(products, p)])
        assert len(layers[-1]) * (len(layers) - 1) <= (
            len(prev) * (len(layers) - 1 + len(features)))
    return layers


def indicators(points, q):
    return [tuple(int(x[i] == b) for x in points)
            for i in range(len(points[0])) for b in range(q)]


def restricted_rows(space, subset):
    return [tuple(f[i] for f in space) for i in subset]


def check_interpolation():
    for p in (2, 3):
        q = 6 // p
        for r in (3, 4, 5):
            grid = list(product(range(q), repeat=r))
            for size in (3, 7, min(len(grid), 27)):
                points = RNG.sample(grid, size)
                spaces = levels(indicators(points, q), p, 2)
                for h in (1, 2):
                    # N < 2^b implies ln N < b. This tests a stronger
                    # rounded inequality on these particular finite grids.
                    assert len(spaces[h]) * (2 * h)**h >= size.bit_length()**h
    print("Loop 4a passed | feature dimensions and interpolation on distinct syndromes")


def check_opposite_field_failures():
    columns = [tuple((-1) ** (u & v).bit_count() % 3 for u in range(4))
               for v in range(4)]
    assert rank(columns, 3) == 4
    assert len(levels(indicators(columns, 3), 2, 1)[1]) == 3
    cube = list(product(range(2), repeat=4))
    features = list(zip(*cube, strict=True)) + indicators([(sum(x) % 3,) for x in cube], 3)
    flipped = tuple(int((sum(x) + 1 - 2 * x[0]) % 3 == 0) for x in cube)
    space = levels(features, 2, 1)[1]
    assert rank(space + [flipped], 2) == len(space) + 1
    print("Loop 4d passed | ternary interpolation loss and broken flip invariance")


def check_restrictions():
    n = 6
    points = list(product(range(2), repeat=n))
    raw = list(zip(*points, strict=True))
    r = 3
    seen = set()
    for p, prime in product((2, 3), repeat=2):
        q = 6 // p
        for trial in range(3):
            # Pivot block is invertible but need not be in row echelon form.
            while True:
                rows = [tuple(RNG.randrange(6) for _ in range(n)) for _ in range(r)]
                if rank((row[:r] for row in rows), prime) == r:
                    break
            targets = tuple(dot(row, points[trial + 6]) % prime for row in rows)
            syndromes = [tuple(dot(row, x) % prime for row in rows) for x in points]
            subset = [i for i, y in enumerate(syndromes) if y == targets]
            feats = raw + indicators([tuple(dot(row, x) % q for row in rows)
                                      for x in points], q)
            spaces = levels(feats, p, 3)
            space = spaces[1]
            subrows = restricted_rows(space, subset)
            indep = [subset[i] for i in independent_indices(subrows, p)]
            re = len(indep)
            assert re
            comparisons = 0
            for h in (1, 2):
                groups = []
                for selected in combinations(range(r), h):
                    buckets = {}
                    for i in indep:
                        pattern = tuple(points[i][j] for j in selected)
                        buckets.setdefault(pattern, []).append(i)
                    bucket = max(buckets.values(), key=len)
                    mask = sum(1 << (n - 1 - j) for j in selected)
                    changed = [i ^ mask for i in bucket]
                    assert len(changed) * (1 << h) >= re
                    assert rank(restricted_rows(space, changed), p) == len(changed)
                    assert len({syndromes[i] for i in changed}) == 1
                    groups.append(changed)
                images = [syndromes[group[0]] for group in groups]
                assert len(set(images)) == comb(r, h)
                if p == prime:
                    selector_space = levels(list(zip(*images, strict=True)), p, h)[h]
                    assert len(selector_space) == len(images)
                elif p == 2:
                    selector_space = levels(indicators(images, 3), p, h)[h]
                else:
                    # All raw unit vectors and parity rows are generators.
                    gens = set(rows) | set(tuple(int(i == j) for i in range(n))
                                          for j in range(n))
                    masks = {sum((a % 2) << i for i, a in enumerate(row)) for row in gens}
                    ball = {0}
                    for j in range(1, 2 + h):
                        ball |= {a ^ b for a in ball for b in masks}
                        assert len(ball) == len(spaces[j])
                    assert len(ball) >= comb(r, h) * re
                    comparisons += 1
                    continue
                chosen = independent_indices(zip(*selector_space, strict=True), p)
                union = [i for j in chosen for i in groups[j]]
                assert rank(restricted_rows(spaces[1 + h], union), p) == len(union)
                assert len(spaces[1 + h]) * (1 << h) >= re * len(chosen)
                comparisons += 1
            assert comparisons == 2
            seen.add((p, prime))
            # All evaluation functionals in the closure of the joint union.
            other = [i for i, y in enumerate(syndromes) if y == syndromes[0]]
            union = sorted(set(subset + other))
            union_rows = restricted_rows(space, union)
            du = rank(union_rows, p)
            evaluations = restricted_rows(space, range(len(points)))
            closure = [i for i, row in enumerate(evaluations)
                       if rank(union_rows + [row], p) == du]
            assert set(union).issubset(closure)
            if p == 3:
                assert len(closure) * len(space) <= du * len(points)
            if du < len(space):
                assert len(closure) < len(points)
    assert len(seen) == 4
    print("Loop 4b passed | all four rank cases, signed translations and joint closures")


def check_parameters():
    # Symbolic dyadic ratios for M=n, n=2^(2^58), h2=sqrt(n), s=2^(h2/2).
    # No need to construct n. The bound B(n/2^a) <= (a+6)n/2^a follows
    # from 3eH/n=12e<64 and ln 2<1. Also ln 2 > 1/2.
    d3 = Fraction(1, 2**17)
    d2 = Fraction(1, 2**48)
    h3 = Fraction(1, 2**34)
    r = Fraction(1, 1024)
    h2_upper = Fraction(1, 2**60)
    assert 2**57 > 60 and h2_upper < h3 < r
    b3 = 23 * d3
    b2 = 54 * d2
    assert b2 < b3
    assert 30 * (h2_upper + r * 3 + b3) + 34 * h2_upper < 1
    assert 2 * h3 * (1 + 4 / d3) / r <= Fraction(1, 4)
    assert 30 * (b2 + 2 * h2_upper) <= h3 / 2
    assert 4 * (1 + 4 / d2) / Fraction(2**57 - 10, 2) <= Fraction(1, 4)
    print("Loop 4c passed | exact normalized certificate for the three finite inequalities")


def check_rank_barrier():
    for p in (2, 3):
        differences = [int(i % 6 == 0) for i in range(101)]
        coeff = []
        while differences:
            coeff.append(differences[0])
            differences = [(b - a) % p for a, b in zip(differences, differences[1:])]
        for j in range(len(coeff) - 5):
            assert any(coeff[j:j + 6])
        for k in range(1, 101):
            predicted = sum(comb(k, j) for j in range(k + 1) if coeff[j])
            assert predicted * (k + 1)**6 >= 2**k
            cumulative = 0
            for i in range(k + 1):
                cumulative += comb(k, i)
                assert 4**k * cumulative <= 4**i * 5**k
            assert sum(comb(k, j) * coeff[j] for j in range(k + 1)) % p == (k % 6 == 0)
            if k <= 7:
                matrix = [[int((i & j).bit_count() % 6 == 0) for i in range(1 << k)]
                          for j in range(1 << k)]
                assert rank(matrix, p) == predicted
    print("Loop 5 passed  | subset-matrix ranks in both characteristics and six-step windows")


def main():
    check_characters()
    for p in (2, 3):
        check_field(Field(p))
    check_bbr()
    check_interpolation()
    check_restrictions()
    check_parameters()
    check_opposite_field_failures()
    check_rank_barrier()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
