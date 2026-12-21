"""Finite checks for Seam 84X. Arithmetic is integral or rational."""
from fractions import Fraction as F
from itertools import product
from math import comb
from functools import reduce
from operator import xor


def equal(actual, expected):
    if actual != expected:
        raise ValueError((actual, expected))


def parity(x):
    return x.bit_count() & 1


def dot(x, y):
    return parity(x & y)


def sign(x):
    return 1 - 2 * x


def subsets(n):
    return [[i for i in range(n) if x >> i & 1] for x in range(1 << n)]


def rank(rows, p):
    pivots = {}
    for original in rows:
        row = [a % p for a in original]
        for j in sorted(pivots):
            if row[j]:
                row = [(a - row[j] * b) % p for a, b in zip(row, pivots[j])]
        if any(row):
            k = next(i for i, a in enumerate(row) if a)
            pivots[k] = [a * pow(row[k], -1, p) % p for a in row]
    return len(pivots)


def walsh(row):
    tab = list(row)
    width = 1
    while width < len(tab):
        for a in range(0, len(tab), 2 * width):
            for i in range(a, a + width):
                u, v = tab[i], tab[i + width]
                tab[i], tab[i + width] = u + v, u - v
        width *= 2
    return tab


def local_column(a, b, q):
    def affine(c):
        return dot(c, q + 4)
    return affine(a) + 2 * affine(b) + 4 * (q // 3)


def relations():
    squares = [[local_column(a, b, q) for q in range(4)]
               for a, b in product(range(8), repeat=2)]
    equal([reduce(xor, s) for s in squares], [4] * 64)
    # Shortest representations by Gaussian-group subset summation.
    table = [squares[i] for i in (11, 35, 42, 25, 30, 17)]
    hist = [0] * 8
    for draws in product(range(4), repeat=len(table)):
        dist = {0: ()}
        for i, q in enumerate(draws):
            col = table[i][q]
            if 4 not in dist or len(dist[4]) > 4:
                if all(len(dist.get(x, draws)) <= 1 for x in table[i]):
                    raise ValueError('four options covered before detection')
            for u, idx in list(dist.items()):
                if len(dist.get(u ^ col, draws + (0,))) > len(idx) + 1:
                    dist[u ^ col] = idx + (i,)
        if 4 in dist:
            chosen = dist[4]
            equal(reduce(xor, (table[i][draws[i]] for i in chosen)), 4)
            hist[len(chosen)] += 1
        else:
            hist[-1] += 1
    # Four disjoint relations, each protecting the same two gates.
    cols = [v for i in (11, 35, 42, 25) for v in squares[i]]
    masks = [sum(((c >> k) & 1) << i for i, c in enumerate(cols))
             for k in range(3)]
    for s in range(16):
        x = sum(15 << (4 * i) for i in range(4) if s >> i & 1)
        equal([dot(mask, x) for mask in masks], [0, 0, parity(s)])
    equal(sum(hist), 4 ** 6)
    # One union-bound block, and the coefficient of j in the tail exponent.
    if 2 ** 42 * F(7, 8) ** 1023 * F(1025, 1024) ** 1024 >= 1:
        raise ValueError('deletion tail')
    if F(2 ** 40, 10000 * 32 * 40960) <= 64:
        raise ValueError('shift margin')
    return tuple(hist)


def shifts():
    def delta(x, u):
        return (x ^ u).bit_count() - x.bit_count()
    seen = 0
    for x, u, v in product(range(32), repeat=3):
        equal(delta(x, u ^ v), delta(x, u) + delta(x, v) - 2 * delta(x, u & v))
        seen += 1
    for n in range(1, 80):
        if n * comb(n, n // 2) ** 2 > 4 * 4 ** n:
            raise ValueError('atom bound')
    # Arbitrarily weighted residue test with constant parity branch.
    freq = [1, 3, 6, 12, 24, 16, 32, 64, 128, 256]
    weights = [2, 4, -2, 2, 4, 4, 2, 2, 2, 2]
    output = [sign(sum(w * dot(v, x) for w, v in zip(weights, freq)) % 6 == 0)
              for x in range(512)]
    spectrum = {i for i, a in enumerate(walsh(output)) if a % 3}
    union = {u ^ v for u in freq + [0] for v in freq + [0]}
    equal(spectrum - union, set())
    errors = sum(p != sign(parity(x)) for x, p in enumerate(output))
    good = [i for i in range(512) if i.bit_count() <= 4
            and all((i ^ f).bit_count() <= 4 for f in union)]
    # Transform actual shifted columns. Only the true complement survives upstairs.
    for i in good:
        col = walsh([(p - sign(parity(x))) * sign(dot(x, i))
                     for x, p in enumerate(output)])
        equal({j for j, v in enumerate(col) if v % 3 and j.bit_count() > 4},
              {511 ^ i})
    if not 0 < len(good) <= errors:
        raise ValueError('projected rank')
    return seen, len(spectrum), len(good), errors


def grouped():
    # The third bit has a pure column quadratic, affine on the chosen translate.
    def xtime(x):
        return ((x << 1) & 31) ^ (5 if x & 16 else 0)
    rows, labels = [], []
    for x in range(32):
        a, b = x, xtime(x)
        c = a ^ b
        lab = (a, b, c ^ 3)
        labels.append(lab)
        row = []
        for w in range(32):
            y = w | 32
            pure = dot(y, 3) & dot(y, 32)
            row.append(dot(a, y) + dot(b, y) - (dot(c, y) ^ pure))
        rows.append(row)
        spec = {i for i, entry in enumerate(walsh(row)) if entry % 3}
        equal(spec - set(lab) - {0}, set())
    for i in range(3):
        equal({v[i] for v in labels}, set(range(32)))
    for i in (1, 2):
        equal({a[0] ^ a[i] for a in labels}, set(range(32)))
    keep = []
    for i, lab in enumerate(labels):
        if lab[0] and lab.count(lab[0]) == 1 and all(
                lab[0] not in labels[j] and labels[j][0] not in lab for j in keep):
            keep.append(i)
    equal(rank([rows[i] for i in keep], 3), len(keep))
    return len(keep), rank(rows, 3)


def latin():
    n = 7
    sides = range(n)
    density = F(3, n)
    select = {(x, y, (x + y) % n) for x, y in product(sides, repeat=2)
              if (y - x) % n in (0, 1, 3)}
    xy = {(x, y) for x, y, z in select}
    xz = {(x, z) for x, y, z in select}
    yz = {(y, z) for x, y, z in select}
    equal({(x, y, z) for x, y, z in product(sides, repeat=3)
           if (x, y) in xy and (x, z) in xz and (y, z) in yz}, select)
    first = [{x for x, j in xy if j == y} for y in sides]
    last = [{z for j, z in yz if j == y} for y in sides]
    overlaps = []
    for i, j in product(sides, repeat=2):
        a, b = len(first[i] & first[j]), len(last[i] & last[j])
        if i != j and a + b > 3:
            raise ValueError('matching constraint')
        overlaps.append((F(a, 3), F(b, 3)))
    moments = []
    for j in range(9):
        moment = sum(a ** j for a, b in overlaps) / (n * n)
        weighted = sum(a ** j * (b - density) for a, b in overlaps)
        limit = moments[-1] * (1 - density) + F(1, n) if j else F(1)
        if weighted < 0 or moment > limit:
            raise ValueError('Gram moment')
        moments.append(moment)
    # Maximize discrepancy over the third set by its positive deviations.
    boxes = subsets(n)[1:]
    gap, worst = 0, 0
    for left, right in product(boxes, repeat=2):
        counts = [0] * n
        row = [0] * n
        col = [0] * n
        for x, y in product(left, right):
            counts[(x + y) % n] += 1
            row[x] += (x, y) in xy
            col[y] += (x, y) in xy
        u, v = len(left), len(right)
        gap = max(gap, sum(max(0, n * t - u * v) for t in counts))
        excess = u * sum(t * t for t in row) + v * sum(t * t for t in col)
        worst = max(worst, excess - sum(row) * u * v)
    if worst > 4 * max(gap, n * n) * n:
        raise ValueError('rectangle constraint')
    return len(select), gap, worst, moments[-1]


def plane():
    # F_9 = F_3[i], i^2 = -1. Affine points from X + iY != 0, Z = 1.
    field = range(9)
    def add(x, y):
        return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
    def mul(x, y):
        b, a = divmod(x, 3)
        d, c = divmod(y, 3)
        return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)
    inv = {x: y for x, y in product(field, repeat=2) if mul(x, y) == 1}
    g = {inv[q]: mul(q // 3, inv[q]) for q in inv}
    h = {}
    for a, b in product(range(3), repeat=2):
        d = add(b, mul(a, 6))
        if d:
            h[mul(2, inv[d])] = mul(a, inv[d])
    equal(set(g), set(range(1, 9)))
    equal(set(g), set(h))
    equal([sum(mul(a, c) == add(g[a], h[c]) for a in g) for c in h], [3] * 8)
    g[0] = 0
    h[0] = 0
    def cells(u, v):
        # (a+u)(c+v) = g(a+u) + h(c+v), with separated corrections.
        left = [add(g[add(a, u)], mul(2, mul(a, v))) for a in field]
        right = [add(h[add(c, v)], mul(2, mul(u, add(c, v)))) for c in field]
        return {(a, c) for a, c in product(field, repeat=2)
                if mul(a, c) == add(left[a], right[c])}
    base = cells(0, 0)
    family = [cells(u, v) for u, v in product(field, repeat=2)]
    for i, j in product(field, repeat=2):
        equal(sum((i, j) in z for z in family), len(base))
    rest = set(product(field, repeat=2))
    path = [len(rest)]
    while rest:
        chosen = max(family, key=lambda z: len(z & rest))
        if len(chosen & rest) * 81 < len(base) * len(rest):
            raise ValueError('coverage')
        rest -= chosen
        path.append(len(rest))
    # The determinant cover needs no translations or logarithmic overhead.
    # Use the second coordinate of each reciprocal, extended by zero.
    linear = [inv.get(u, 0) // 3 for u in field]
    left = [[0] * 9]
    right = [[0] * 9]
    for t in (1, 2):
        left.append([mul(t, mul(a, a)) for a in field])
        right.append([0] * 9)
    for t in (1, 2):
        left.append([mul(t, mul(a, linear[a])) for a in field])
        right.append([mul(3 - t, mul(c, linear[c])) for c in field])
    counts = [0] * len(left)
    for a, c in product(field, repeat=2):
        guesses = [add(g[a], h[c]) for g, h in zip(left, right)]
        if mul(a, c) not in guesses:
            raise ValueError('missing determinant slot')
        j = guesses.index(mul(a, c))
        counts[j] += 1
        if a and c:
            equal(sum(z == mul(a, c) for z in guesses), 1)
    return len(base), tuple(path), tuple(counts)


def energy():
    # Three and four parties over the binary field of size 8 with unit gauges on every face.
    def mul(x, y):
        result = 0
        for i in range(3):
            if (y >> i) & 1:
                result ^= x
            x = (x << 1) ^ (11 if x & 4 else 0)
        return result
    n = 8
    for x in range(1, n):
        equal({mul(x, y) for y in range(n)}, set(range(n)))
    def bit(a, c, e):
        return (mul(a, c) & e).bit_count() ^ (a & (e * e)).bit_count() ^ dot(c, (e + 3) % 8)
    def slot(a, c):
        return ((a * a) % 8) ^ ((4 * c) % 8)
    def value(a, c, e):
        return sign((bit(a, c, e) & 1) ^ dot(slot(a, c), e))
    grid = range(n)
    total = sum(sum(value(a, c, e) for e in grid) ** 2
                for a, c in product(grid, repeat=2))
    pair = 0
    for e, f in product(grid, repeat=2):
        b = sum(value(a, c, e) * value(a, c, f)
                for a, c in product(grid, repeat=2))
        if e != f and b * b > n ** 3:
            raise ValueError('off-diagonal energy')
        pair += b
    equal(pair, total)
    # Four parties, use the same multiplication but arbitrary bit pairings.
    cs = 0
    for diff in range(1, n):
        v = sum(sign(dot(mul(mul(a, b), c), diff) ^ dot(a, b) ^ dot(c, a)
                     ^ dot(b, c)) for a, b, c in product(grid, repeat=3))
        if v ** 4 > (2 * n - 1) * n ** 10:
            raise ValueError('two Cauchy steps')
        cs += v ** 4
    return F(total, n ** 4), cs


def compression():
    # A two-dimensional space of 3-by-3 contractions. Every nonzero
    # matrix has rank two, and quotient by the first leaves rank one.
    masks = (0, 3, 5, 6)
    def mixed(x, y):
        return masks[x] & y
    def guess(x, y):
        return (1 if x == 2 else 0) ^ (2 if y == 6 else 0)
    xy = list(product(range(4), range(8)))
    hits = {(x, y) for x, y in xy if mixed(x, y) == guess(x, y)}
    q = F(sum(mixed(x, y) == 0 for x, y in xy), len(xy))
    kernel_mass = sum(F(1, 2 ** m.bit_count()) for m in masks) / len(masks)
    equal(q, kernel_mass)
    count = 0
    for (x, y), (u, v) in product(xy, repeat=2):
        corners = ((x, y), (u, y), (x, v), (u, v))
        polar = reduce(xor, (mixed(a, b) ^ guess(a, b) for a, b in corners))
        equal(polar, mixed(x ^ u, y ^ v))
        if all(t in hits for t in corners):
            count += 1
            equal(polar, 0)
    if not F(len(hits), len(xy)) ** 4 <= F(count, len(xy) ** 2) <= q:
        raise ValueError('grid probability')
    path = []
    space = set(masks)
    while space != {0}:
        pivot = max(space, key=int.bit_count)
        r = pivot.bit_count()
        path.append(r)
        for m in space:
            s = (m & ~pivot).bit_count()
            if m.bit_count() + (m ^ pivot).bit_count() < 2 * s + r:
                raise ValueError('simultaneous pivot')
        space = {m & ~pivot for m in space}
    equal(path, [2, 1])
    # Exhaust the actual rank-drop step also for non-diagonal matrices.
    checked = 0
    for a, b in product(range(16), repeat=2):
        def rows(m):
            return [[(m >> (2 * i + j)) & 1 for j in range(2)] for i in range(2)]
        def apply(m, x):
            return dot(m, x) + 2 * dot(m >> 2, x)
        r = rank(rows(a), 2)
        kernel = {x for x in range(4) if not apply(a, x)}
        image = {apply(a, x) for x in range(4)}
        equal(len(image) * len(kernel), 4)
        enlarged = {y ^ apply(b, x) for x, y in product(kernel, image)}
        s = len(enlarged).bit_length() - len(image).bit_length()
        if rank(rows(b), 2) + rank(rows(a ^ b), 2) < r + 2 * s:
            raise ValueError('quotient rank')
        checked += 1
    return len(hits), count, q, checked


def convolution():
    seen = 0
    for mask in range(1, 256):
        indicator = [(mask >> j) & 1 for j in range(8)]
        size = sum(indicator)
        level = 3 - (size.bit_length() - 1)
        b = 2 * level + 2
        coeff = walsh(indicator)
        freq = [j for j, x in enumerate(coeff) if 2 * abs(x) >= size]
        annihilator = {x for x in range(8) if all(not dot(x, y) for y in freq)}
        support = {0}
        for _ in range(b):
            support = {u ^ i for u in support for i, e in enumerate(indicator) if e}
        equal(annihilator - support, set())
        inverse = walsh([c ** b for c in coeff])
        equal({x for x, y in enumerate(inverse) if y}, support)
        seen += len(annihilator)
    return seen


def data_checks():
    observed = {
        'shortest': relations(),
        'projection': shifts(),
        'private': grouped(),
        'incidence': latin(),
        'cover': plane(),
        'energy': energy(),
        'grid': compression(),
        'sumsets': convolution(),
    }
    expected = {
        'shortest': (0, 1024, 2030, 220, 0, 0, 0, 822),
        'projection': (32768, 55, 4, 229),
        'private': (10, 30),
        'incidence': (21, 22, 24, F(2189, 15309)),
        'cover': (29, (81, 52, 29, 12, 6, 0), (17, 8, 8, 24, 24)),
        'energy': (F(5, 32), 76312576),
        'grid': (14, 94, F(7, 16), 256),
        'sumsets': 920,
    }
    obligations = {name: (lambda w, k=name: w[k] == expected[k]) for name in expected}
    changes = [
        ('lose pair cancellation', 'shortest', (0, 1024, 2029, 221, 0, 0, 0, 822)),
        ('add unsafe column', 'projection', (32768, 55, 5, 229)),
        ('share private label', 'private', (9, 30)),
        ('alter Gram tail', 'incidence', (21, 22, 24, F(2190, 15309))),
        ('miss last slope', 'cover', (29, (81, 52, 29, 12, 6, 0), (17, 8, 8, 24, 23))),
        ('omit one normalization', 'energy', (F(5, 4), 76312576)),
        ('extra four-hit grid', 'grid', (14, 95, F(7, 16), 256)),
        ('drop zero direction', 'sumsets', 919),
    ]
    damaged = {label: (key, {**observed, key: value}) for label, key, value in changes}
    return observed, obligations, damaged


def main():
    witness, obligations, changes = data_checks()
    for name, predicate in obligations.items():
        if not predicate(witness):
            raise ValueError((name, witness[name]))
        print(name, witness[name])
    for label, (key, damaged) in changes.items():
        failed = [name for name, test in obligations.items() if not test(damaged)]
        equal(failed, [key])
    print('exact checks passed')


if __name__ == '__main__':
    main()
