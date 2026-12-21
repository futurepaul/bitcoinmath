"""Finite checks for Seam 84F. All probabilities are exact."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from math import prod, comb
from operator import xor
from functools import reduce


def equal(a, b):
    if a != b:
        raise ValueError((a, b))


def require(ok):
    if not ok:
        raise ValueError("inequality failed")


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


def flips(tab, x, i):
    return tab[x] ^ tab[x ^ (1 << i)]


def directed(tab, x, biases):
    return sum(flips(tab, x, i) * (a if bit(x, i) == 0 else 5 - a)
               for i, a in enumerate(biases))


@lru_cache(None)
def upper_power(d, v):
    # Upper grid endpoint for (d/v^(3/4))^(10/7), by 14th powers.
    # Raising the quotient to 14 introduces v^15.
    scale = 1 << 18
    goal = d ** 20 * scale ** 14
    low, high = 0, scale
    while high - low != 1:
        mid = (low + high) // 2
        if mid ** 14 * v ** 15 < goal:
            low = mid
        else:
            high = mid
    require(high ** 14 * v ** 15 >= goal)
    return Q(high, scale)


def branch(x, a, b, c, code):
    # a occurs twice, b once, c twice, with independent signs/gates.
    args = [bit(x, j) ^ bit(code, i) for i, j in enumerate((a, c, b, a, c))]
    value = args[0]
    for i, z in enumerate(args[1:], 5):
        value = value | z if bit(code, i) else value & z
    return value


def joins():
    # Shared 0,1 have child counts (2,1),(1,2). 2 and 3 are unshared doubles.
    biases = (1, 3, 2, 4)
    domain = range(16)
    mass = [prod(a if bit(x, i) else 5 - a for i, a in enumerate(biases))
            for x in domain]
    equal(sum(mass), 625)
    den = 3125

    @lru_cache(None)
    def charges(tab):
        out = tuple(Q(sum(mass[x] * biases[i] * flips(tab, x, i)
                          for x in domain if bit(x, i) == 0), den) for i in range(4))
        for e in (0, 1):
            total = sum(mass[x] * directed(tab, x, biases)
                        for x in domain if tab[x] == e)
            equal(sum(out), Q(total, den))
        return out

    def family(a, b, c):
        return sorted({tuple(branch(x, a, b, c, code) for x in domain)
                       for code in range(512)})

    left = family(0, 1, 2)
    right = family(1, 0, 3)
    equal(len(left), len(right))
    count = interior = tight = 0
    total = Q()
    for g, j in product(left, right):
        f = tuple(a & b for a, b in zip(g, j))
        dg, dj, df = map(charges, (g, j, f))
        for i in (0, 1):
            require(df[i] <= dg[i] + dj[i])
            tight += int(df[i] == dg[i] + dj[i])
        for i, child, other in ((2, g, j), (3, j, g)):
            h = 5 - i
            score = 0
            for z in range(4):
                law = prod(biases[t] if bit(z, t) else 5 - biases[t]
                           for t in (0, 1))
                mean = other[z] * (5 - biases[h]) + other[z | (1 << h)] * biases[h]
                score += law * mean * flips(child, z, i) * biases[i] * (5 - biases[i])
            equal(df[i], Q(score, den))
        mean = Q(sum(mass[x] * f[x] for x in domain), 625)
        v = mean * (1 - mean)
        if v:
            interior += 1
            test = sum(upper_power(d, v) * Q(1, 4) ** (m - 1)
                       for d, m in zip(df, (3, 3, 2, 2)))
            require(test <= 1)
            total += test
        count += 1
    return count, interior, tight, total


def fragments():
    # A changed exterior input can also occur in the substituted hole.
    rows = edits = 0
    for code in range(512):
        g = [branch(x, 0, 1, 2, code) for x in range(8)]
        a = [branch(x, 1, 0, 3, code ^ 91) for x in range(8)]
        b = [branch(x | 8, 1, 0, 3, code ^ 91) for x in range(8)]
        f = [(b if g[x] else a)[x] for x in range(8)]
        for x in range(8):
            for i in range(3):
                lhs = flips(f, x, i)
                rhs = sum(flips(t, x, i) for t in (a, b, g))
                require(lhs <= rhs)
                rows += 1
                edits += lhs
    return rows, edits


def partitions(n, lo=1):
    if n == 0:
        yield ()
        return
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def moments():
    counts = []
    for k in range(1, 7):
        r = 4 * k
        require(2 * r > 7 * k)
        count = 0
        for h in partitions(r):
            if len(h) <= k:
                continue
            alpha = [Q(i, r) + Q(1, k * r) for i in h]
            require(sum(alpha[-k:]) <= 1)
            require(all(1 <= i / a < r for i, a in zip(h, alpha)))
            count += 1
        counts.append(count)
    # Rational lower/upper endpoints for phi. Check via its minimal polynomial.
    lo, hi = Q(1618, 1000), Q(1619, 1000)
    require(lo * lo < lo + 1 < hi + 1 < hi * hi)
    require(hi ** 7 < 32)
    require(lo ** 16 > 2048)
    require(64 < 11 * lo * (lo + 2))
    return tuple(counts)


def polynomial(x):
    masks = (7, 56, 42, 19, 17, 9, 2, 48, 0)
    return reduce(xor, (j for j, m in enumerate(masks, 1) if x & m == m), 0)


def difference(f, x, *dirs):
    vals = [x]
    for d in dirs:
        vals += [z ^ d for z in vals]
    return reduce(xor, map(f, vals))


def cubic():
    # Nonhomogeneous contamination missing at least one slot.
    def grid(x, y, z):
        return polynomial(x ^ y ^ z) ^ polynomial(x ^ z) ^ bit(y, 2) ^ 3

    totals = Counter()
    for x, y, z in product(range(16), repeat=3):
        a, b, c = x ^ 25, y ^ 50, z ^ 38
        top = difference(polynomial, 0, a, b, c)
        equal(top, difference(polynomial, 63, a, b, c))
        equal(top, reduce(xor, (grid(*row) for row in
                                product((x, 25), (y, 50), (z, 38)))))
        equal(top, difference(polynomial, c, a, b) ^ difference(polynomial, 0, a, b))
        equal(difference(polynomial, 0, a, a, b), 0)
        totals[top] += 1
    return tuple(sorted(totals.items()))


def fibers():
    # Earliest lex triple dominates arbitrary quadratic noise and later triples.
    def mono(x, m):
        return int(x & m == m)

    peak = tight = 0
    for a, b in product((0, 3, 5, 9, 18, 48, 33, 2), repeat=2):
        for c in (0, 11, 21, 56):
            values = Counter()
            for x in range(64):
                low = mono(x, 7) ^ mono(x, a) ^ mono(x, c)
                high = mono(x, 56) ^ mono(x, b)
                values[low, high] += 1
            worst = max(values.values())
            require(worst <= 49)
            peak = max(peak, worst)
            tight += int(worst == 49)
    return peak, tight


def spectrum():
    # Exhaust all nonempty subsets of the three-bit space.
    checks = size = 0
    for mask in range(1, 256):
        A = [x for x in range(8) if bit(mask, x)]
        h = next(i for i in range(1, 4) if len(A) << i >= 8)
        coeff = [sum(1 - 2 * parity(x & a) for x in A) for a in range(8)]
        equal(sum(v * v for v in coeff), 8 * len(A))
        large = [a for a, v in enumerate(coeff) if 2 * abs(v) > len(A)]
        kernel = {x for x in range(8) if all(parity(x & a) == 0 for a in large)}
        support = {0}
        for _ in range(2 * h + 4):
            support = {x ^ y for x in support for y in A}
        require(kernel <= support)
        checks += 1
        size += len(kernel)
    return checks, size


def exterior():
    triples = [sum(1 << i for i in z) for z in combinations(range(7), 3)]
    hits = 0
    for a, b in product(triples, repeat=2):
        # Boolean product retains degree six precisely on disjoint pairs.
        top = int((a | b).bit_count() == 6)
        equal(top, int(a & b == 0))
        hits += top
    equal(hits, len(triples) * comb(4, 3))
    # Check contraction estimate in the report, and the cubic dimension drop.
    for d in (1, 2, 32, 96):
        b = 64 * d
        H = b ** 3 + 2
        for j in range(1, 4):
            required = 3 * comb(b, j)
            equal(Q(required, 4 * comb(b, j)), Q(3, 4))
            safe = comb(b - j * d, j)
            equal(Q(safe, comb(b, j)), prod(Q(b - j * d - i, b - i) for i in range(j)))
            require(4 * safe >= required)
        m = b
        for _ in range(3):
            cost = 16 * (8 * H + 2) * m + 2 * (16 * H + 8) * (8 * H + 2) * m ** 2
            nxt = 10 ** 5 * H ** 2 * (m + 1) ** 2
            require(nxt > cost + m + 8 * H + 1)
            require(16 * (16 * H + 8) < 1024 * H)
            m = nxt
    return hits


def kw():
    n = 5
    leaves = Counter()
    for x, y in product(range(1 << n), repeat=2):
        if parity(x) == parity(y):
            continue
        path = []
        for i in range(n - 1):
            left = bit(x, i)
            select = left ^ bit(y, i)
            path.append((left, select))
            if select:
                break
        else:
            i = n - 1
        equal(bit(x ^ y, i), 1)
        leaves[tuple(path)] += 1
    equal(len(leaves), 2 ** n - 2 + 2 ** (n - 1))
    return len(leaves), sum(leaves.values())


def restricted():
    # Two blocks of three. Support omits one bit. Check oriented endpoint laws.
    positions = (0, 1, 2, 3, 5)
    counts = [Counter(), Counter()]
    survive = 0
    for a, b, x in product(range(3), range(3, 6), range(64)):
        mask = (1 << a) | (1 << b)
        forced = (x & ~mask, x | mask)
        for e, y in enumerate(forced):
            counts[e][y & 47] += 1
        survive += int((forced[0] & 47).bit_count() < 3 <= (forced[1] & 47).bit_count())
    for e, law in enumerate(counts):
        var = Q()
        for y in range(64):
            if bit(y, 4):
                continue
            sums = [sum(2 * bit(y, i) - 1 for i in positions if i // 3 == j)
                    for j in range(2)]
            density = prod(1 + Q((2 * e - 1) * s, 3) for s in sums)
            equal(density, Q(law[y] * 32, 576))
            var += (density - 1) ** 2
        equal(var / 32, (1 + Q(3, 9)) * (1 + Q(2, 9)) - 1)
    equal(survive, sum(counts[1][x] - counts[0][x] for x in range(64)
                       if x.bit_count() >= 3))
    pairs = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
    tables = set()
    for data in range(1024):
        # Read just the weight-two live strings to recover the entire data word.
        code = sum(1 << i for i, x in enumerate(pairs)
                   if any(bit(data, j) and x & m == m for j, m in enumerate(pairs)))
        equal(code, data)
        tables.add(code)
    return Q(survive, 576), len(tables)


def replay():
    return {fn.__name__: fn() for fn in
            (moments, fragments, joins, cubic, fibers, spectrum, exterior, kw, restricted)}


EXPECTED = {
    "moments": (4, 17, 58, 167, 435, 1043),
    "fragments": (12288, 3328),
    "joins": (1936, 1736, 432, Q(677379859, 4194304)),
    "cubic": ((0, 992), (1, 672), (2, 608), (3, 288), (4, 448), (5, 448), (6, 320), (7, 320)),
    "fibers": (49, 18),
    "spectrum": (255, 1312),
    "exterior": 140,
    "kw": (46, 512),
    "restricted": (Q(5, 8), 1024),
}


def data_checks():
    witness = replay()
    obligations = {name: (lambda v, key=name: v[key] == EXPECTED[key])
                   for name in EXPECTED}
    damage = {
        "lost-partition": ("moments", (4, 17, 58, 167, 435, 1042)),
        "hole-charge": ("fragments", (12288, 3327)),
        "discount": ("joins", (1936, 1736, 432, Q(677379859, 4194303))),
        "grid-transfer": ("cubic", ((0, 991), (1, 673)) + witness["cubic"][2:]),
        "fiber-size": ("fibers", (50, 18)),
        "missing-sum": ("spectrum", (255, 1311)),
        "overlap": ("exterior", 141),
        "transcript": ("kw", (45, 512)),
        "forced-law": ("restricted", (Q(3, 8), 1024)),
        "missing-table": ("restricted", (Q(5, 8), 1023)),
    }
    return witness, obligations, {label: (name, {**witness, name: value})
                                  for label, (name, value) in damage.items()}


if __name__ == "__main__":
    results = replay()
    for label, target in EXPECTED.items():
        equal(results[label], target)
        print(label, results[label])
