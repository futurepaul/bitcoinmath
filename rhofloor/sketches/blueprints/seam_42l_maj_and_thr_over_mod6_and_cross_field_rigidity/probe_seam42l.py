#!/usr/bin/env python3
"""Finite checks for Seam 42L. No optimization-dependent checks or floating point."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def rank(matrix, prime=None):
    """Row reduction over the rationals or a prime field."""
    a = [[x % prime if prime else Q(x) for x in row] for row in matrix]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        v = a[r][col]
        scale = pow(v, -1, prime) if prime else Q(1, v)
        a[r] = [(x * scale) % prime if prime else x * scale for x in a[r]]
        for i in range(r + 1, len(a)):
            coef = a[i][col]
            if coef:
                row = [x - coef * y for x, y in zip(a[i], a[r])]
                a[i] = [x % prime for x in row] if prime else row
        r += 1
    return r


def controls():
    levels, dual = [0, 1, 5, 6], [-2, 3, -3, 2]
    for d in range(3):
        check(sum(c * x**d for c, x in zip(dual, levels)) == 0, "quadratic")
    check(all((c < 0) == (x % 5 == 0) for c, x in zip(dual, levels)), "signs")
    for m in range(1, 10):
        for z in range(m + 1):
            table = [int(j % 5 == 0) for j in range(m + 1)]
            score = table[0] + sum((table[j] - table[j - 1]) * (z >= j)
                                   for j in range(1, m + 1))
            check(score == table[z], "telescoping")
    for bits in product(range(2), repeat=8):
        pairs = [(bits[i:i + 2], bits[i + 2:i + 4]) for i in (0, 4)]
        coeff = sum(x * y for a, b in pairs for x in a for y in b)
        ip = sum((sum(a) % 2) * (sum(b) % 2) for a, b in pairs)
        check((3 * coeff % 6 == 0) == (ip % 2 == 0), "padded IP2")
    for t in range(1, 5):
        weights = []
        for j in range(10):
            weights.append(t - sum(weights[1::2]) if j % 2 == 0
                           else t - 1 - sum(weights[::2]))
            if j >= 2:
                check(abs(weights[j]) == abs(weights[j - 1]) + abs(weights[j - 2]),
                      "integer weight growth")
        for mask in range(1 << len(weights)):
            s = sum(w for j, w in enumerate(weights) if mask >> j & 1)
            check((s >= t) == (mask.bit_length() % 2 == 1), "dominance")
    laws = [(0, 1), (3, 4)]
    for p in (2, 3):
        check(sorted(x % p for x in laws[0]) == sorted(x % p for x in laws[1]),
              "CRT marginals")
    check([sum(x == 0 for x in law) for law in laws] == [1, 0], "CRT test")
    check(all((x in (0, 1)) == (i == 0) for i, law in enumerate(laws) for x in law),
          "joint decision")
    print("controls: quadratic obstruction, padded IP2, integer weights, CRT")


def block_controls():
    # Two three-bit codes. The extension treats illegal codes as ordinary integers.
    def sign(v, z):
        return 1 - 2 * ((v & z).bit_count() & 1)

    weights = [sum((1 if ((u & 7) + (u >> 3)) % 5 == 0 else -1) * sign(v, u)
                   for u in range(64)) for v in range(64)]
    check(sum(map(abs, weights)) <= 2**12, "weight bound")
    groups = 0
    for products, block in [(False, 1), (True, 1), (True, 2)]:
        # First group has five summands, the second just one. Compute every
        # code bit as a GF(2) polynomial on parity inputs by subset inversion.
        for width in (5, 1):
            size = width * (2 if products else 1)
            code = [((x & (x >> width)) if products else x).bit_count() % 5
                    for x in range(1 << size)]
            coeff = code[:]
            for i in range(size):
                for x in range(len(coeff)):
                    if x >> i & 1:
                        coeff[x] ^= coeff[x ^ (1 << i)]
            terms = []
            for monomial, c in enumerate(coeff):
                if not c:
                    continue
                variables = [j for j in range(size) if monomial >> j & 1]
                for slots in product(range(block), repeat=len(variables)):
                    term = sum(1 << (j * block + a) for j, a in zip(variables, slots))
                    terms.append((term, c))
            check(len(terms) <= (1 + block)**size, "ANF count")
            # Exhaust on single bits. For length two, test all parity vectors
            # using two complementary orientations for each vector.
            for x in range(1 << size):
                for fill in range(block):
                    raw = sum((((x >> j) & 1) ^ fill) << (j * block) for j in range(size))
                    if fill:
                        raw |= sum(2 << (j * block) for j in range(size))
                    result = 0
                    for term, c in terms:
                        if raw & term == term:
                            result ^= c
                    check(result == code[x], "raw parity substitution")
                    groups += 1
    for z in range(64):
        total = sum(w * (1 if 3 * (v & z).bit_count() % 6 == 0 else -1)
                    for v, w in enumerate(weights))
        check(total == (64 if ((z & 7) + (z >> 3)) % 5 == 0 else -64), "Walsh score")
    for k in range(2, 7):
        for diff in range(1 << (k - 1)):
            values = [sum((1 - 2 * (corner.bit_count() % 2))
                          * (((corner & diff).bit_count() + z) % 2)
                          for corner in range(1 << (k - 1))) for z in range(2)]
            wanted = 2**(k - 2) if diff == (1 << (k - 1)) - 1 else 0
            check(values[0] == -values[1] and abs(values[0]) == wanted, "row offsets")
    print("block controls:", groups, "code substitutions and 64 Walsh scores")


def move(mask, edges, targets):
    out = 0
    for i, row in enumerate(targets):
        if mask >> i & 1:
            for j, dest in enumerate(row):
                if edges >> (i * len(row) + j) & 1:
                    out ^= 1 << dest
    return out


def path_parity(layers, targets):
    active = (1 << len(targets)) - 1
    for edges in layers:
        active = move(active, edges, targets)
    return active.bit_count() & 1


def expand_paths(targets, k, block):
    for i in range(len(targets)):
        for choices in product(range(len(targets[0])), repeat=k):
            vertex = i
            labels = []
            for layer, choice in enumerate(choices):
                labels.append((layer * len(targets) + vertex) * len(targets[0]) + choice)
                vertex = targets[vertex][choice]
            for slots in product(range(block), repeat=k):
                yield sum(1 << (block * index + slot) for index, slot in zip(labels, slots))


def paths():
    check(4 * Q(3, 4)**10 < 1 and Q(27, 32)**8 < Q(1, 2), "constants")
    for k in range(2, 257):
        r = 32 * (2 * k - 1).bit_length()
        h = 3 * r // 4
        tail = Q(sum(comb(h, j) for j in range(r // 4)), 2**h)
        check(tail <= Q(27, 32)**(r // 4) <= Q(1, 2 * k), "binomial", k)
    # Small instance of the expansion condition, with distinct labeled edges.
    targets = tuple(tuple((i + j) % 8 for j in range(6)) for i in range(8))
    for mask in range(1 << 8):
        nbrs = {v for i, row in enumerate(targets) if mask >> i & 1 for v in row}
        check(mask.bit_count() < 2 or len(nbrs) >= 6, "expansion")
    instances = 0
    for targets, k, block in [(((0, 1), (0, 1)), 2, 2),
                              (((0, 1), (1, 1)), 3, 1)]:
        terms = list(expand_paths(targets, k, block))
        check(len(terms) == 2 * (2 * block)**k, "path count")
        size = 4 * block
        chunks = [sum((((x >> (i * block)) & ((1 << block) - 1)).bit_count() & 1) << i
                      for i in range(4)) for x in range(1 << size)]
        for word in range(1 << (k * size)):
            layers = [chunks[(word >> (size * j)) & ((1 << size) - 1)] for j in range(k)]
            score = 3 + 3 * sum((word & term) == term for term in terms)
            check((score % 6 == 0) == path_parity(layers, targets), "paths", word)
            instances += 1
    # Two copies in the first two layers, with an offset in every layer.
    targets = ((0, 1), (0, 1))
    table = {abc: path_parity(abc, targets) for abc in product(range(16), repeat=3)}
    tests = zero = 0
    for a, b, c, d in product(range(16), repeat=4):
        out = move(move(3, a ^ b, targets), c ^ d, targets)
        total = 0
        for z in range(16):
            last = z ^ 14
            v = (table[a ^ 7, c ^ 3, last] ^ table[b ^ 7, c ^ 3, last]
                 ^ table[a ^ 7, d ^ 3, last] ^ table[b ^ 7, d ^ 3, last])
            check(v == table[a ^ b, c ^ d, last], "alternating difference")
            total += 1 - 2 * v
        check(total == 16 * int(out == 0), "last average")
        tests += 1
        zero += int(out == 0)
    print("paths:", instances, "assignments,", tests, "corner tests, zero rate", Q(zero, tests))


def restrictions():
    # Exact survival law on three length-four blocks for a positive term.
    # Flipping signs preserves the fair law. The support bound also covers conflicts.
    length = 4
    for widths in product(range(length + 1), repeat=3):
        w = sum(widths)
        live_law = [0] * 4
        for slots in product(range(length), repeat=3):
            count = sum(i < width for i, width in zip(slots, widths))
            live_law[count] += 1
        for j in range(1, min(w, 3) + 1):
            prob = sum(Q(live_law[h], length**3 * 2**(w - h)) for h in range(j, 4)
                       if h <= w)
            bound = Q(comb(w, j), length**j) * Q(length + 1, 2 * length)**(w - j)
            check(prob <= bound <= 4 * Q(4, length)**j, "union", widths, j)
            if j == 1:
                check(bound <= Q(length + 1, length**2), "one layer", widths)
    for length in (4, 5, 8, 16, 64, 128):
        for w in range(1, 101):
            u = Q(length + 1, 2 * length)
            check(w * u**(w - 1) <= 2 * u, "layer maximum")
            for t in range(1, min(w // 2, 5) + 1):
                check(comb(w, 2 * t) * u**(w - 2 * t) <= 4 * 4**(2 * t), "cover")
    check(48 * (Q(1, 64**2) + Q(1, 4096)) < Q(1, 32), "cover tail")

    # Adaptive row deletion on 4 rows of 2 live layers, including opposite literals.
    terms = [(0b01010111, 0b01010010), (0b01010111, 0b01010011),
             (0b11111111, 0b01010010), (0b00001100, 0b00000100)]

    def cost(fixed, value):
        bad = []
        for mask, signs in terms:
            if fixed & mask & (value ^ signs):
                continue
            rest = mask & ~fixed
            if rest & 0x55 and rest & 0xaa:
                bad.append(rest)
        if not bad:
            return Q(0)
        offset = ((bad[0] & -bad[0]).bit_length() - 1) // 2 * 2
        bitmask = 3 << offset
        check(not (fixed & bitmask), "fresh row")
        result = 1 + Q(1, 4) * sum(cost(fixed | bitmask, value | j << offset)
                                      for j in range(4))
        check(result <= 2 * len(bad), "fair cleanup")
        return result

    print("restrictions: 125 supports, expected adaptive cost", cost(0, 0))


def fourier_and_patterns():
    # Represent a + b*zeta for zeta^2 = zeta - 1. Squared norm is a^2+ab+b^2.
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for signs in product((-1, 1), repeat=6):
        spectrum = [tuple(sum(signs[j] * roots[(-a * j) % 6][i] for j in range(6))
                          for i in range(2)) for a in range(6)]
        check(sum(a * a + a * b + b * b for a, b in spectrum) == 36, "Parseval")
        for j in range(6):
            x = y = 0
            for h, (a, b) in enumerate(spectrum):
                c, d = roots[(h * j) % 6]
                x += a * c - b * d
                y += a * d + b * c + b * d
            check((x, y) == (6 * signs[j], 0), "inversion")
    h, weight = 6, 7
    wild = [Q((-1)**i * 7**i, 3**(i + 1)) for i in range(h)]
    for b in range(h + 1):
        coeff = {}
        for j in range(b + 1):
            for idx in combinations(range(h), j):
                mask = sum(1 << i for i in idx)
                value = Q(1, 17) - sum(wild[i] for i in idx)
                cutoff = max(-weight, min(weight + 1, -(-value // 1)))
                coeff[mask] = 1 - 2 * cutoff - sum(c for m, c in coeff.items()
                                                     if m & mask == m)
                check(abs(coeff[mask]) <= (2 * weight + 1) * 2**j, "coefficient")
                offset = sum(c for m, c in coeff.items() if m & mask == m)
                for score in range(-weight, weight + 1):
                    check((score >= value) == (2 * score + offset > 0), "wild votes")
    print("voters: 64 full spectra, sparse-pattern interpolation for every activity cap")



def real_ranks():
    for m in range(1, 5):
        n = 1 << m
        pairs = range(n)
        had = [[1 - 2 * ((i & j).bit_count() % 2) for j in pairs] for i in pairs]
        eq = [[int(i == j) for j in pairs] for i in pairs]
        parity = [[int(v == 1) for v in row] for row in had]
        check(rank(eq) == rank(had) == n and rank(parity) >= n - 1, "high ranks")
        check(all(sum(x * y for x, y in zip(had[i], had[j])) == n * eq[i][j]
                  for i in pairs for j in pairs), "Walsh")
        # One exact rectangle, one equality cleared by a quadratic denominator
        # and one arbitrary system cleared by its failure count.
        den1 = [[1 + 64 * (i - j)**2 for j in pairs] for i in pairs]
        den2 = [[1 + 64 * (int((i + j) % 6 in (1, 2))
                           + int((3 * i - j) % 6 not in (1, 3, 4)))
                 for j in pairs] for i in pairs]
        check(rank(den1) <= 3 and rank(den2) <= 13, "denominators")
        clear = []
        for i in pairs:
            row = []
            for j in pairs:
                d, e = den1[i][j], den2[i][j]
                base = -1 + 4 * ((i & 1) * (j & 1))
                exact = base + 14 * (i == j) - 10 * (e == 1)
                scaled = base * d * e + 14 * e - 10 * d
                check(exact * scaled > 0, "cleared sign")
                row.append(scaled)
            clear.append(row)
        check(rank(clear) <= (2 + 2) * 3 * 13, "cleared rank")
    bits = list(product(range(2), repeat=2))
    forms = list(product(range(6), repeat=4))
    counts = 0
    for a in forms:
        for b in ((0, 0, 0, 0), (1, 2, 3, 4), (2, 0, 4, 0), (3, 3, 0, 0)):
            levels = [rank([a, b], p) for p in (2, 3)]
            larger = max(levels)
            matrix = [[int(all(sum(v * w for v, w in zip(form, x + y)) % 6 == 0
                               for form in (a, b))) for y in bits] for x in bits]
            check(sum(map(sum, matrix)) * 2**larger <= 16, "pivot density")
            check(rank(matrix) <= 2**levels[0] * 3**levels[1], "row types")
            counts += 1
    print("ranks:", counts, "projected systems, Walsh and rational sign tests")


def slice_and_field():
    # Polynomials mod 1+X+X^2+X^3+X^4. An order-five root lives in each field.
    def add(a, b, p):
        return tuple((x + y) % p for x, y in zip(a, b))

    def mul(a, b, p):
        c = [0] * 5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[(i + j) % 5] += x * y
        return tuple((c[i] - c[4]) % p for i in range(4))

    masks = [[int(a == u) for a in range(5) for _ in range(4)] for u in range(5)]
    prefixes = [[int(i < a * v % 5) for a in range(5) for i in range(4)] for v in range(5)]
    table = [[sum(x * y for x, y in zip(xs, ys)) for ys in prefixes] for xs in masks]
    check(table == [[i * j % 5 for j in range(5)] for i in range(5)], "code")
    zero, one, theta = (0,) * 4, (1, 0, 0, 0), (0, 1, 0, 0)
    for p in (2, 3):
        elements = list(product(range(p), repeat=4))
        for a in elements[1:]:
            check(len({mul(a, b, p) for b in elements}) == p**4, "field")
        roots = [one]
        for _ in range(5):
            roots.append(mul(roots[-1], theta, p))
        check(roots[5] == one and len(set(roots[:5])) == 5, "order")
        for u, v in product(product(range(5), repeat=2), repeat=2):
            ip = sum(i * j for i, j in zip(u, v)) % 5
            z = sum(table[i][j] for i, j in zip(u, v))
            value = zero
            for j in range(5):
                if (z + j) % 5 == 0:
                    value = add(value, roots[-j % 5], p)
            check(value == roots[ip], "character recovery", u, v, p)
        for h in range(1, 5):
            for err in product(range(p), repeat=h):
                hits = sum(sum(a * b for a, b in zip(err, form)) % p == 0
                           for form in product(range(p), repeat=h))
                check(hits == p**(h - int(any(err))), "linear hash")
    print("coded law: all 625 field pairs in dimension two, two characteristics")


def transitions():
    checks = 0
    for weights in product(range(-5, 6), repeat=4):
        d = len(weights)
        for z in product(range(2), repeat=d - 1):
            sums = [sum((w // (1 << j)) * bit for w, bit in zip(weights, (1,) + z))
                    for j in range(5)]
            check(sums[-1] <= 0, "top")
            check(all(0 <= a - 2 * b <= d for a, b in zip(sums, sums[1:])), "carry")
            cases = int(0 <= sums[0] <= d)
            cases += sum(0 <= b <= d and d < a <= 3 * d for a, b in zip(sums, sums[1:]))
            check(cases == int(sums[0] >= 0), "transition", sums)
            checks += 1
    print("threshold hash:", checks, "signed transition cases")


def circle():
    # Enumerate every adjacent rounding, with integer masses over the common grid.
    grid, bound = 257, 8
    vectors = [(-17, 23, -7, 1), (-17, 23, -7, 0), (17, -23, 7, 1),
               (0, 0, 0, 0), (5, 4, -10, -1)]
    largest = Q(0)
    for p in (2, 3):
        modulus = 1
        while modulus < 128 * bound:
            modulus *= p
        for vec in vectors:
            delta = sum(vec)
            check(grid > 128 * max(1, abs(delta)), "grid size")
            check(len({x * delta % grid for x in range(grid)}) == grid // gcd(delta, grid),
                  "grid fibers")
            errors = 0
            for x in range(grid):
                masses = {0: 1}
                for v in vec:
                    lo, rem = divmod(modulus * x * v, grid)
                    new = {}
                    for j, mass in masses.items():
                        for val, freq in ((lo, grid - rem), (lo + 1, rem)):
                            new[j + val] = new.get(j + val, 0) + mass * freq
                    masses = new
                check(sum(masses.values()) == grid**len(vec), "rounding law")
                for j, mass in masses.items():
                    accept = min(j % modulus, -j % modulus) <= bound
                    if accept != (delta == 0):
                        errors += mass
            error = Q(errors, grid**(len(vec) + 1))
            check(error < Q(1, 16), "circle error", p, delta, error)
            largest = max(largest, error)
        for n in range(256):
            for a in range(1, 5):
                digits = [comb(n, p**i) % p for i in range(a)]
                check(sum(c * p**i for i, c in enumerate(digits)) == n % p**a, "digits")
                for target in range(p**a):
                    is_equal = prod(1 - (c - (target // p**i % p))**(p - 1)
                                    for i, c in enumerate(digits)) % p
                    check(is_equal == int(n % p**a == target), "residue table")
    check(5 * (Q(1, 2**14) + 2 * Q(1, 2**15)) < Q(1, 512), "slice errors")
    print("rounding: maximum enumerated error", largest, "and exact digit tables")


def main():
    controls()
    block_controls()
    paths()
    restrictions()
    fourier_and_patterns()
    real_ranks()
    slice_and_field()
    transitions()
    circle()
    print("all finite checks passed")


if __name__ == "__main__":
    main()
