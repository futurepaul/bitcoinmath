"""Exact finite checks for Seam 83F. No external dependencies."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod


def check(got, expected):
    if got != expected:
        raise ValueError((got, expected))


def bits(n):
    return range(1 << n)


def parity(x):
    return x.bit_count() % 2


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            index = row.bit_length()
            if index not in basis:
                basis[index] = row
                break
            row ^= basis[index]
    return len(basis)


def subsets(n, k):
    return tuple(x for x in bits(n) if x.bit_count() == k)


def expansion(table, n):
    row = list(table)
    for j in range(n):
        bit = 1 << j
        for i in bits(n):
            if i & bit:
                row[i] ^= row[i ^ bit]
    return tuple(row)


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for i in range(max(prefix, default=-1) + 2):
        if prefix.count(i) < 2:
            yield from partitions(n, prefix + (i,))


def trees(indices, full):
    if len(indices) == 1:
        x = indices[0]
        yield x
        yield full ^ x
        return
    for pos in range(1, len(indices)):
        for left in trees(indices[:pos], full):
            for right in trees(indices[pos:], full):
                yield left & right
                yield left | right


@lru_cache(None)
def law(n):
    ps = (F(1, 3), F(2, 5), F(3, 7), F(1, 2))[:n]
    weights = tuple(prod(p if x >> i & 1 else 1-p
                         for i, p in enumerate(ps)) for x in bits(n))
    check(sum(weights), 1)
    return ps, weights


@lru_cache(None)
def edge_data(n, mask):
    ps, weights = law(n)
    f = tuple(mask >> x & 1 for x in bits(n))
    mean = sum(weights[x]*f[x] for x in bits(n))
    edges = []
    for i, p in enumerate(ps):
        jump = tuple(f[x] ^ f[x ^ (1 << i)] for x in bits(n))
        d = p*(1-p)*sum(weights[x]*jump[x] for x in bits(n))
        for end in range(2):
            directed = sum(weights[x]*jump[x]*(1-p if x >> i & 1 else p)
                           for x in bits(n) if f[x] == end)
            check(directed, d)
        edges.append(d)
    return mean*(1-mean), tuple(edges)


@lru_cache(None)
def root_bound(d, v):
    # Round (d/v^(3/4))^(10/7) upward to one part in 2^16.
    scale = 1 << 16
    target = d**40 * scale**28 / v**30
    lo, hi = -1, scale
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**28 < target:
            lo = mid
        else:
            hi = mid
    check(lo**28 < target <= hi**28 if hi else target == 0, True)
    return F(hi, scale)


def tree_check():
    check(123 < 2**7, True)  # phi^10 + phi^-10
    total = 0
    max_cost = 0
    image = set()
    for shape in partitions(4):
        n = max(shape)+1
        full = (1 << (1 << n))-1
        inputs = tuple(sum(((x >> i) & 1) << x for x in bits(n)) for i in shape)
        counts = tuple(shape.count(i) for i in range(n))
        tables = Counter(trees(inputs, full))
        check(sum(tables.values()), 640)
        for table, multiplicity in tables.items():
            v, ds = edge_data(n, table)
            image.add((n, table, counts))
            total += multiplicity
            if not v:
                check(sum(ds), 0)
                continue
            cost = sum(root_bound(d, v) / (4 if c == 2 else 1)
                       for d, c in zip(ds, counts, strict=True))
            check(cost <= 1, True)
            max_cost = max(cost, max_cost)
    check(total, 6400)
    return total, len(image), max_cost


def hole_check():
    # Two shared bits across the hole. All possible truth tables.
    hist = Counter()
    for insert in bits(2**2):
        for outer in bits(2**3):
            for x in bits(2):
                a = insert >> x & 1
                f = outer >> (x+4*a) & 1
                for i in range(2):
                    y = x ^ (1 << i)
                    b = insert >> y & 1
                    g = outer >> (y+4*b) & 1
                    hits = (a ^ b) + sum(((outer >> (x+4*j)) ^
                                          (outer >> (y+4*j))) & 1 for j in range(2))
                    check((f ^ g) <= hits, True)
                    hist[f ^ g, hits] += 1
    check(sum(hist.values()), 32768)
    return tuple(sorted(hist.items()))


def moment_check():
    unique = set()
    for length in range(3, 9):
        for cuts in combinations(range(1, 8), length-1):
            seq = (0,) + cuts + (8,)
            hs = tuple(seq[j+1]-seq[j] for j in range(length))
            alphas = tuple(F(h, 8)+F(1, 32) for h in hs)
            largest = max(a+b for a, b in combinations(alphas, 2))
            check(largest, sum(sorted(alphas, reverse=True)[:2]))
            check(largest <= 1, True)
            theta = tuple(F(8, 7)*(a/h-F(1, 8))
                          for a, h in zip(alphas, hs, strict=True))
            check(all(0 < t < 1 for t in theta), True)
            gamma = sum(t*h for t, h in zip(theta, hs, strict=True))
            check(gamma, F(length, 28))
            unique.add(hs)
    check(len(unique), 120)
    # Rational brackets for the curvature and exponent comparisons.
    lo, hi = F(1618, 1000), F(1619, 1000)
    check((lo*lo-1-lo, hi*hi-1-hi), (F(-76, 1000000), F(2161, 1000000)))
    check(lo**16 > 2048, True)
    check(hi**7 < 32, True)
    check(hi**10 < 128, True)
    check(64 < 11*lo*(lo+2), True)
    return len(unique)


def quad_eval(q, x, pairs):
    return parity(q & sum(1 << i for i, a in enumerate(pairs) if x & a == a))


def wedge(q, z, pairs):
    result = 0
    for i, a in enumerate(pairs):
        if q >> i & 1:
            for j, b in enumerate(pairs):
                if z >> j & 1 and not a & b:
                    result ^= 1 << (a | b)
    return result


def wedge_check():
    pairs = subsets(4, 2)
    truth = [[quad_eval(q, x, pairs) ^ parity(q & x) ^ 1
              for x in bits(4)] for q in bits(6)]
    nonzero = 0
    for q, z in product(bits(6), repeat=2):
        result = expansion([a*b for a, b in zip(truth[q], truth[z], strict=True)], 4)
        check(wedge(q, z, pairs), result[-1] << 15)
        nonzero += result[-1]
    check(nonzero, 2016)
    # Test the translation-rank bound for a non-coordinate subspace.
    pairs = subsets(5, 2)
    basis = (3, 5, 11, 18, 35)
    check(rank(basis), 5)
    ranks = [rank(wedge(q, z, pairs) for z in basis) for q in bits(10)]
    for i in range(10):
        e = 1 << i
        check(min(ranks[q]+ranks[q ^ e] for q in bits(10)), ranks[e])
    check(2*sum(ranks) >= len(ranks)*max(ranks), True)
    return nonzero, tuple(sorted(Counter(ranks).items()))


def compression_check():
    # A vector quadratic map with a linear and constant tail.
    pairs = subsets(3, 2)
    values = [sum(quad_eval(q, x, pairs) << j
                  for j, q in enumerate((1, 3, 6, 7))) ^ x ^ 5 for x in bits(3)]
    polar = [[values[x ^ y] ^ values[x] ^ values[y] ^ values[0]
              for y in bits(3)] for x in bits(3)]
    for x, y, z in product(bits(3), repeat=3):
        check(polar[x ^ y][z], polar[x][z] ^ polar[y][z])
        check(polar[x][y], polar[y][x])
    light = 0
    grids = 0
    for mask in bits(4):
        table = [[polar[x][y] ^ x ^ (y << 1) ^ mask for y in bits(3)] for x in bits(3)]
        good = [[int(a.bit_count() <= 1) for a in row] for row in table]
        density = F(sum(map(sum, good)), 64)
        success = 0
        for x, y, z, w in product(bits(3), repeat=4):
            check(table[x][y] ^ table[z][y] ^ table[x][w] ^ table[z][w],
                  polar[x ^ z][y ^ w])
            success += good[x][y]*good[z][y]*good[x][w]*good[z][w]
        check(F(success, 4096) >= density**4, True)
        grids += success
        light += sum(map(sum, good))
    check(light, 320)
    # All base columns for the full determinant coefficient argument.
    invertible = Counter()
    for cols in product(bits(3), repeat=3):
        count = sum(rank(c ^ ((choice >> i & 1) << i)
                         for i, c in enumerate(cols)) == 3 for choice in bits(3))
        check(count % 2, 1)
        invertible[count] += 1
    check(sum(k*v for k, v in invertible.items()), 8*7*6*4)
    return grids, tuple(sorted(invertible.items()))


def program_check():
    # Vary one address. Other addresses provide a single complement bit.
    result = Counter()
    for other in range(4):
        tables = Counter(y ^ (15*(y >> other & 1)) for y in bits(4))
        check(set(tables.values()), {2})
        check(len(tables), 8)
        result.update(tables)
    # Unary slots on an induced AND tree.
    changes = Counter()
    for a, b, c in product(bits(2), repeat=3):
        for y in bits(3):
            def code(seed):
                return (a ^ (seed & 1), b ^ ((seed & 2) >> 1), c ^ ((seed & 4) >> 2))
            def table(triple):
                u, v, w = triple
                return tuple((w >> (((u >> i) & 1) & ((v >> j) & 1))) & 1
                             for i, j in product(range(2), repeat=2))
            for j in range(3):
                old, new = code(y), code(y ^ (1 << j))
                check(sum(x != z for x, z in zip(old, new, strict=True)), 1)
                changes[sum(x ^ z for x, z in zip(table(old), table(new), strict=True))] += 1
    check(sum(changes.values()), 1536)
    return sum(k*v for k, v in result.items()), tuple(sorted(changes.items()))


def restriction_check():
    # Two blocks of length three, supports from empty to full.
    density_sum = 0
    for a, b in product(range(4), repeat=2):
        mask = (1 << a)-1 | (((1 << b)-1) << 3)
        counts = (Counter(), Counter())
        survivors = [0]*7
        signed = [0]*7
        for i, j in product(range(3), repeat=2):
            live = (1 << i) | (8 << j)
            for fixed in bits(6):
                if fixed & live:
                    continue
                x, y = fixed & mask, (fixed | live) & mask
                counts[0][x] += 1
                counts[1][y] += 1
                for threshold in range(7):
                    delta = int(y.bit_count() >= threshold)-int(x.bit_count() >= threshold)
                    signed[threshold] += delta
                    survivors[threshold] += int(x.bit_count() < threshold <= y.bit_count())
        check(survivors, signed)
        for forced in range(2):
            check(sum(counts[forced].values()), 144)
            var = 0
            for x in bits(6):
                if x & mask != x:
                    continue
                sums = (2*(x & 7).bit_count()-a, 2*(x >> 3).bit_count()-b)
                ratio = prod(1+F((2*forced-1)*s, 3) for s in sums)
                check(ratio, F(counts[forced][x] << (a+b), 144))
                var += (ratio-1)**2
            check(var / (1 << (a+b)), (1+F(a, 9))*(1+F(b, 9))-1)
            density_sum += var
    signed = [0, 0]
    for x in bits(4):
        for j in range(2):
            ends = [parity(x & (3 if j == 0 else 15)) ^ parity(t & (1 if j == 0 else 3))
                    for t in bits(2)]
            check(ends[0], parity(x % 4) if not j else parity(x))
            check(set(ends), {0, 1})
            check(ends[0] ^ ends[3], 1-j)
            signed[j] += ends[3]-ends[0]
    check(signed, [0, 0])
    return density_sum


def split_check():
    # Variables 0 and 1 cross the split. Each half has a private variable.
    ps, weights = law(4)
    shared = [sum(weights[x] for x in bits(4) if x & 3 == z) for z in bits(2)]
    check(sum(shared), 1)

    def children(i):
        literals = tuple(sum(((x >> j) & 1) << x for x in bits(4)) for j in (0, 1, i))
        for mask in sorted(set(trees(literals, 65535))):
            means, ds = [], []
            for z in bits(2):
                a, b = (mask >> z) & 1, (mask >> (z | (1 << i))) & 1
                means.append(a*(1-ps[i])+b*ps[i])
                ds.append((a ^ b)*ps[i]*(1-ps[i]))
            yield mask, means, ds, edge_data(4, mask)[1]

    def avg(values):
        return sum(p*x for p, x in zip(shared, values, strict=True))

    def dot(a, b):
        return sum(p*x*y for p, x, y in zip(shared, a, b, strict=True))

    left = tuple(children(2))
    right = tuple(children(3))
    check((len(left), len(right)), (48, 48))
    hist = Counter()
    for (g, x, a, eg), (j, y, d, ej) in product(left, right):
        t = dot(x, y)
        v, out = edge_data(4, g & j)
        check(t*(1-t), v)
        check((avg(a), avg(d)), (eg[2], ej[3]))
        check((dot(y, a), dot(x, d)), out[2:])
        gaps = [eg[i]+ej[i]-out[i] for i in range(2)]
        check(min(gaps) >= 0, True)
        hist[sum(g > 0 for g in gaps)] += 1
    return tuple(sorted(hist.items()))


def certificate():
    return dict(trees=tree_check(), holes=hole_check(), moments=moment_check(),
                split=split_check(), exterior=wedge_check(), compression=compression_check(),
                programs=program_check(), densities=restriction_check())


EXPECTED = {
    'trees': (6400, 628, F(20101, 32768)),
    'holes': (((0, 0), 4096), ((0, 1), 6144), ((0, 2), 4096), ((0, 3), 2048),
              ((1, 1), 6144), ((1, 2), 8192), ((1, 3), 2048)),
    'moments': 120,
    'split': ((0, 16), (1, 128), (2, 2160)),
    'exterior': (2016, ((0, 2), (1, 62), (3, 240), (4, 720))),
    'compression': (2472, ((1, 200), (3, 224), (5, 72), (7, 16))),
    'programs': (360, ((0, 672), (1, 256), (2, 256), (3, 128), (4, 224))),
    'densities': F(20672, 81)
}


def data_checks():
    witness = certificate()
    obligations = {name: (lambda row, key=name: row[key] == EXPECTED[key])
                   for name in EXPECTED}
    changes = {
        'influence-rounding': ('trees', (6400, 628, F(20100, 32768))),
        'miss-hole-state': ('holes', witness['holes'][:-1]),
        'omit-composition': ('moments', 119),
        'wrong-shared-gap': ('split', ((0, 16), (1, 129), (2, 2159))),
        'lost-wedge': ('exterior', (2015, witness['exterior'][1])),
        'grid-bias': ('compression', (2473, witness['compression'][1])),
        'slot-update': ('programs', (360, ((0, 673), (1, 255), (2, 256),
                                           (3, 128), (4, 224)))),
        'wrong-variance': ('densities', F(20672, 80))
    }
    damaged = {label: (name, {**witness, name: value})
               for label, (name, value) in changes.items()}
    return witness, obligations, damaged


if __name__ == "__main__":
    record = certificate()
    check(record, EXPECTED)
    for label, value in record.items():
        print(label, value)
