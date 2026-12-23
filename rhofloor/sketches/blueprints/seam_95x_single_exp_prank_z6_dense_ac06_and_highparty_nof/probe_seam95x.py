"""Exact finite cross-checks for the six loops. No external dependencies."""
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from math import comb, prod


def cube(q, n):
    return product(range(q), repeat=n)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def bitrank(columns):
    pivots = {}
    for v in columns:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def rank(rows, q):
    pivots = {}
    for row in rows:
        v = [a % q for a in row]
        for i in sorted(pivots):
            v = [(a - v[i] * b) % q for a, b in zip(v, pivots[i], strict=True)]
        if any(v):
            i = next(j for j, a in enumerate(v) if a)
            pivots[i] = [a * pow(v[i], -1, q) % q for a in v]
    return len(pivots)


def wave(w):
    dims = []
    for n in range(9):
        levels = [[set(t) for t in combinations(range(1, n + 1), j)]
                  for j in range(n + 1)]
        for j, level in enumerate(levels):
            basis = [s for layer in levels[:min(j, n - j) + 1] for s in layer
                     if all(a >= 2 * i for i, a in enumerate(sorted(s), 1))]
            cols = [sum(1 << i for i, t in enumerate(level) if s <= t) for s in basis]
            if len(cols) != bitrank(cols) or len(cols) != comb(n, j):
                return False
        for d in (2, 4, 8):
            u = (n - d) // 2
            count = 0
            for j in range(n - d + 1):
                count += bitrank(sum(1 << i for i, t in enumerate(levels[j + d])
                                     if s <= t) for s in levels[j])
            stripes = sum(comb(n, j) for j in range(n + 1)
                          if (j - u - 1) % (2 * d) >= d)
            if count != stripes:
                return False
            if n == 8:
                dims.append(count)
    for d in (2, 4):
        for cs in product(range(1, 2 * d, 2), repeat=4):
            table = [(dot(cs, x) // d) % 2 for x in cube(2, 4)]
            for i in range(4):
                for j in range(16):
                    if j & (1 << i):
                        table[j] ^= table[j ^ (1 << i)]
            if any(a != int(j.bit_count() == d) for j, a in enumerate(table)
                   if j.bit_count() >= d):
                return False
    return tuple(dims) == w["stripes"]


def sketches(w):
    # All Boolean decoders on three bits, including parity reconstruction.
    signs = [[(-1) ** (x & i).bit_count() for x in range(8)] for i in range(8)]
    costs = set()
    for vals in product((-1, 1), repeat=8):
        co = [dot(vals, row) for row in signs]
        if [dot(co, row) for row in signs] != [8 * x for x in vals]:
            return False
        costs.add(sum(map(abs, co)))
        if dot(co, co) != 64:
            return False
    # Reserved word after fixing an independent copy.
    mat = [(1, 2, 1), (0, 1, 2), (0, 0, 1)]
    if rank(mat, 3) != 3:
        return False
    for y in cube(2, 3):
        images = [tuple((dot(r, x) - dot(r, y)) % 3 for r in mat) for x in cube(2, 3)]
        for mask in range(8):
            n = sum(all(not a for i, a in enumerate(z) if mask & (1 << i))
                    for z in images)
            if n > 8 >> mask.bit_count():
                return False
        if sum(F(1, 2) ** sum(map(bool, z)) for z in images) > 8 * F(3, 4) ** 3:
            return False
    # Product of two sketch bits realizes degree four on anchor.
    truth = [prod(x[:2]) * prod(x[2:]) for x in cube(2, 4)]
    return (tuple(sorted(costs)), sum(truth) % 2) == w["decode"]


def ternary(w):
    # One F_27 word, lambda the constant coefficient modulo t^3-t-1.
    # The form on basis pairs is 1 on degrees 0 and 3, zero otherwise.
    words = list(cube(2, 3))
    hist = [0, 0, 0]
    for x in words:
        phases = [(x[0]*y[0] + x[1]*y[2] + x[2]*y[1]) % 3 for y in words]
        for i in phases:
            hist[i] += 1
        norms = []
        for mask in words:
            coeff = [0, 0, 0]
            for y, phase in zip(words, phases, strict=True):
                coeff[phase] += (-1)**dot(mask, y)
            a, b, c = coeff
            norms.append(a*a + b*b + c*c - a*b - a*c - b*c)
        if F(max(norms), 64) != F(3, 4)**sum(x):
            return False
    return tuple(hist) == w["word"]


def mul4(x, y):
    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return z ^ 7 if z & 4 else z


def leaf(w):
    results = []
    for field in (False, True):
        def message(z, u, v):
            if field:
                return mul4(z, mul4(u, v)) & 1
            return (z & u & v).bit_count() % 2

        values = [(x & y).bit_count() % 2 * message(y, u, v)
                  for x, y, u, v in cube(4, 4)]
        for i in range(8):
            for j in range(256):
                if j & (1 << i):
                    values[j] ^= values[j ^ (1 << i)]
        indices = [j for j in range(256) if all(((j >> s) & 3) in (1, 2)
                                               for s in range(0, 8, 2))]
        terms = [j for j in indices if values[j]]
        for x, y, u, v in cube(4, 4):
            mask = 64 * x + 16 * y + 4 * u + v
            if sum((j & mask) == j for j in terms) % 2 != message(x & y, u, v):
                return False
        zeros = sum(not any(message(x & y, u, v) for v in range(4))
                    for x, y, u in cube(4, 3))
        results.append((len(terms), zeros))
    return tuple(results) == w["leaf"] and F(zeros, 64) == 1 - (1 - F(3, 4)**2) * F(3, 4)


def pencil(w):
    # A nonsingular zero-diagonal generator, unrelated sparse residual.
    C = [[int(i != j) + int(j == (i + 1) % 8) for j in range(8)] for i in range(8)]

    def pair(x, y):
        return dot(x, [dot(row, y) for row in C]) % 3

    dirs = []
    populations = []
    for start, length in ((0, 3), (3, 5)):
        block = [(0,) * start + x + (0,) * (8 - start - length) for x in cube(3, length)]
        good = [v for v in block if not pair(v, v)
                and all(not pair(v, u) and not pair(u, v) for u in dirs)]
        populations.append(len(good))
        dirs.append(next(v for v in good if any(v)))
    if any(pair(x, y) for x, y in product(dirs, repeat=2)):
        return False
    strings = [tuple(int(any(v[i] == 2 - a for v, a in zip(dirs, bits, strict=True)))
                     for i in range(8)) for bits in cube(2, 2)]
    diag = [[int(x == y) for y in strings] for x in strings]
    for i, j in cube(8, 2):
        table = [[(pair(x, y) + x[i] * y[j]) % 3 for y in strings] for x in strings]
        mixed = [[a - row[0] - table[0][k] + table[0][0]
                  for k, a in enumerate(row)] for row in table]
        if rank(mixed, 3) > 1:
            return False
    for a, b in cube(3, 2):
        power = [1, 2, 3][(a - b) % 3]
        if 1 ^ power ^ mul4(power, power) != int(a == b):
            return False
    # Check the two numerical tests using e < 3.
    L, j, W, n = w["size"]
    B = L * (L + 2)
    # For this witness W=2^j, so 24 B^2 < jn is the exact threshold.
    threshold = 24 * B**2 // j
    tail = W * (12 * B * B)**j
    return ((rank(C, 3), tuple(populations), rank(diag, 2)) == w["block"]
            and (j * threshold)**j <= tail < (j * (threshold + 1))**j
            and 2 * B <= n and tail < (j * n)**j
            and W * 3 * (L + 2) * 3**(2 * j) < 2**L)


def rem(x, y):
    while x and x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def tower(f):
    # Work in the polynomial residue field. Choose generators of the
    # nested Artin-Schreier extensions and expand the 27 rank terms.
    def mul(a, b):
        t = 0
        for i in range(8):
            if b & (1 << i):
                t ^= a << i
        return rem(t, f)

    basis = [1]
    terms = [(1, 1)]
    for step in range(3):
        delta = basis[-1]
        t = next(x for x in range(256) if mul(x, x) ^ x == delta)
        m = len(basis)
        basis.extend([mul(x, t) for x in basis])
        terms = [(new, mul(z, weight)) for mask, z in terms
                 for new, weight in ((mask, t ^ 1), (mask << m, delta),
                                     (mask ^ (mask << m), t))]
    if bitrank(basis) != 8 or len(terms) != 27:
        return False
    for i, j in cube(8, 2):
        answer = 0
        for mask, weight in terms:
            if mask & (1 << i) and mask & (1 << j):
                answer ^= weight
        if answer != mul(basis[i], basis[j]):
            return False
    # Fix one nonzero argument. Every surviving list spans the output.
    total = 0
    for x in range(1, 256):
        surviving = [z for m, z in terms if (m & x).bit_count() % 2]
        if bitrank(surviving) != 8:
            return False
        total += len(surviving)
    return total == 128 * 27


def descent(w):
    irreducible = [x for x in range(256, 512)
                   if all(rem(x, y) for y in range(2, 32))]
    d = 4
    N = 2**d
    W = 1 + 16 * d**2 * N
    E = (2 * W**(d - 1) - 1).bit_length()
    M = d * (E - 1) + 1
    cnt = (M + 7) // 8
    cols = [sum(rem(1 << i, f) << (8 * j) for j, f in enumerate(irreducible[:cnt]))
            for i in range(M)]
    if bitrank(cols) != M or not all(tower(f) for f in irreducible[:cnt]):
        return False
    for a, b, c, e in cube(2, 4):
        h, l = a * c, b * e
        middle = (a + b) * (c + e) - h - l
        if (h ^ l) + 2 * ((l + middle) % 2) != mul4(a + 2*b, c + 2*e):
            return False
    for s in range(2, 257):
        a = s // 2
        c = s - a
        ratio = F(s * s, a * c)
        if ratio != 4 + F(s % 2, a * c) or ratio**3 > 128:
            return False
        if (s * (8 * s**2 - 1)).bit_length() > 8 * a**2:
            return False
        Q = 2 * (1 + 16 * s**2 * 2**s)**(s - 1)
        degree = (Q - 1).bit_length()
        if not 2**(degree - 1) < Q <= 2**degree:
            return False
        if degree > 8 * s**2:
            return False
    prior = 4*d*N*E**d
    new = 4*d*(N - 1)*cnt*(3**3)**2
    return (E, M, cnt, len(irreducible), prior, new) == w["descent"]


def joint(w):
    # Every pair of binary bilinear forms in dimensions two by two.
    kernels = []
    for form in cube(2, 4):
        kernels.append({(x, y) for x, y in cube(4, 2)
                        if not sum(form[2*i+j] * (x >> i & 1) * (y >> j & 1)
                                   for i, j in cube(2, 2)) % 2})
    gaps = [16 * len(a.intersection(b)) - len(a) * len(b)
            for a, b in product(kernels, repeat=2)]
    if min(gaps) < 0:
        return False
    # Ordinary and double-root evaluation matrices and tensor products.
    rows = [[x**j for j in range(4)] for x in range(4)]
    jets = rows[:2] + [[0, 1, 2*x, 3*x**2] for x in range(2)]
    dims = [rank([tuple(a*b for a in x for b in y)
                  for x, y in product(mat, repeat=2)], 5) for mat in (rows, jets)]
    return (min(gaps), max(gaps), sum(gaps), tuple(dims)) == w["joint"]


def ideal(w):
    # Bit masks denote squarefree monomials in three nilpotent parameters.
    def mul(a, b):
        z = 0
        for i, j in cube(8, 2):
            if not i & j and (a >> i) & (b >> j) & 1:
                z ^= 1 << (i | j)
        return z

    vals = range(0, 256, 2)
    hits = 0
    projected = 0
    for a, b in product(vals, repeat=2):
        ab = mul(a, b)
        # Invert g=a+ab when b^2=0 in characteristic two.
        g = a ^ ab
        if g ^ mul(g, b) != a:
            return False
        if mul(a & 22, b & 22) != ab & 104:
            return False
        hits += int(not ab)
        projected += int(ab < 128)
    if any(mul(mul(1 << i, 1 << j), 1 << k) != (128 if len({i, j, k}) == 3 else 0)
           for i, j, k in product((1, 2, 4), repeat=3)):
        return False
    return (hits, projected) == w["ideal"]


def ring(w):
    profiles = []
    zeros = []
    for p in (2, 3):
        def value(x, y, z):
            a, b = (x, y) if p == 2 else (y, x)
            return (a[0] * (b[0] * z[0] - b[1] * z[1])) % p

        unit = [(1, 0), (0, 1)]
        mat = [[value(*args) for args in product(unit, repeat=3)]]
        if rank(mat, p) != 1:
            return False
        dims = []
        for leg in range(3):
            def row(v):
                return [value(*(pair[:leg] + (v,) + pair[leg:]))
                        for pair in product(unit, repeat=2)]
            dims.append(rank([row(e) for e in unit], p))
        profiles.append(tuple(dims))
        legs = list(cube(p, 2))
        prob = F(sum(all(not value(x, y, z) for z in legs)
                     for x, y in product(legs, repeat=2)), len(legs)**2)
        if prob != F(1, p) + (1 - F(1, p)) * F(1, p**2):
            return False
        zeros.append(prob)
    combined = 0
    for x, y in product(cube(6, 2), repeat=2):
        def lift(z):
            a = x[0] * (y[0] * z[0] - y[1] * z[1])
            b = y[0] * (x[0] * z[0] - x[1] * z[1])
            t = (3*a + 4*b) % 6
            return (t, t % 2 == a % 2 and t % 3 == b % 3)

        pairs = [lift(z) for z in unit]
        if not all(ok for _, ok in pairs):
            return False
        combined += int(not any(t for t, _ in pairs))
    return ((tuple(profiles), tuple(zeros), combined) == w["ring"]
            and F(combined, 6**4) == prod(zeros) and (2 * 3) % 6 == 0)


def interpolation(w):
    points = list(cube(4, 2))
    signs = list(product((0, 2), repeat=2))

    def char(a, x):
        return pow(2, dot(a, x), 5)

    # Full power grid, the even subgrid, and a skew cyclic subgroup.
    sizes = []
    for modes in (points, signs, [(i, 3*i % 4) for i in range(4)]):
        columns = {tuple(char(a, x) for a in modes) for x in points}
        sizes.append((len(columns), rank(columns, 5)))
        for x, y in product(points, repeat=2):
            z = tuple((i - j) % 4 for i, j in zip(x, y, strict=True))
            same = all(char(a, x) == char(a, y) for a in modes)
            if sum(char(a, z) for a in modes) % 5 != int(same) * len(modes) % 5:
                return False
    hits = []
    for a in points[1:]:
        count = 0
        for x, y in product(points, signs):
            total = sum(pow(char(a, x), i, 5) * pow(char(a, y), j, 5)
                        for i in range(4) for j in range(2))
            kept = char(a, x) == char(a, y) == 1
            if total % 5 != 8 * int(kept) % 5:
                return False
            count += int(kept)
        if F(count, 64) != (F(1, 8) if any(i % 2 for i in a) else F(1, 2)):
            return False
        hits.append(count)
    # Four rank-one evaluations have constant coefficient I_4.
    tensors = [[[pow(2, ((i - j) * z) % 4, 5) for j in range(4)]
                for i in range(4)] for z in range(4)]
    mean = [[sum(t[i][j] for t in tensors) * 4 % 5 for j in range(4)] for i in range(4)]
    return ((tuple(sizes), sum(hits), rank(mean, 5)) == w["grid"]
            and all(rank(t, 5) == 1 for t in tensors))


def shift(w):
    # Multiples of the grid step, scaled by 15.
    gaps = set()
    for d in (4, 8, 16):
        for a in range(1, 5):
            for b in range(3):
                t = (d * (3*a + 5*b)) % 15
                gaps.add(min(t, 15 - t))
    # Ternary quadratic cancels to an affine function after duplication.
    def quad(x, y):
        return (sum(x)**2 + sum(y)**2 + dot(x, y)) % 3
    for x, z, y in product(cube(2, 3), repeat=3):
        if (quad(x, y) - quad(z, y) - sum(x)**2 + sum(z)**2
                - dot(x, y) + dot(z, y)) % 3:
            return False
    return tuple(sorted(gaps)) == w["shift"]


def mutation_suite():
    witness = {
        "stripes": (120, 46, 1),
        "decode": ((8, 16, 20), 1),
        "word": (28, 27, 9),
        "leaf": ((2, 49), (5, 43)),
        "size": (128, 8, 256, 2**40),
        "block": (8, (15, 9), 4),
        "descent": (38, 149, 19, 30, 533794816, 3324240),
        "joint": (0, 60, 4032, (16, 16)),
        "ideal": (2944, 8320),
        "ring": (((1, 2, 2), (2, 1, 2)), (F(5, 8), F(11, 27)), 330),
        "grid": (((16, 16), (4, 4), (4, 4)), 192, 4),
        "shift": (1, 2, 3, 4, 6, 7),
    }
    obligations = {f.__name__: f for f in
                   (wave, sketches, ternary, leaf, pencil, descent, joint, ideal, ring,
                    interpolation, shift)}
    changes = [
        ("shifted stripe", "wave", "stripes", (120, 46, 2)),
        ("omit nonlinear decoder", "sketches", "decode", ((8, 16), 0)),
        ("transpose counts", "ternary", "word", (27, 28, 9)),
        ("ignore shared bit", "leaf", "leaf", ((2, 49), (5, 42))),
        ("short block", "pencil", "block", (8, (15, 9), 3)),
        ("overloaded matching", "pencil", "size", (128, 8, 256, 2**16)),
        ("one fewer CRT factor", "descent", "descent", (38, 149, 18, 30, 533794816, 3324240)),
        ("defective jets", "joint", "joint", (0, 60, 4032, (16, 15))),
        ("ideal count", "ideal", "ideal", (2943, 8320)),
        ("identify two cuts", "ring", "ring", (((1, 2, 2), (1, 2, 2)), (F(5, 8), F(11, 27)), 330)),
        ("lost torus point", "interpolation", "grid", (((15, 15), (4, 4), (4, 4)), 192, 4)),
        ("zero frequency", "shift", "shift", (0, 1, 2, 3, 4, 6, 7)),
    ]
    mutations = {name: (test, {**witness, key: value}) for name, test, key, value in changes}
    return witness, obligations, mutations


def data_checks():
    return mutation_suite()


def main():
    w, checks, _ = data_checks()
    results = [(name, test(w)) for name, test in checks.items()]
    for name, ok in results:
        print(name, "PASS" if ok is True else "FAIL")
    return int(not all(ok is True for _, ok in results))


if __name__ == "__main__":
    raise SystemExit(main())
