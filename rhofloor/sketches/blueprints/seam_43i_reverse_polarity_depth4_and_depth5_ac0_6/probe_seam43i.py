#!/usr/bin/env python3
"""Finite identities and adversarial examples for Seam 43I. Standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [x % p for x in row]
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                inverse = pow(x, -1, p)
                basis[i] = [(y * inverse) % p for y in v]
                break
            v = [(y - x * z) % p for y, z in zip(v, basis[i], strict=True)]
    return len(basis)


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def crt(a, b):
    return (3 * a + 4 * b) % 6


def witnesses():
    for a, b in product(range(2), range(3)):
        z = crt(a, b)
        check((z % 2, z % 3) == (a, b), "CRT", a, b)
    check((crt(0, 1), crt(1, 0)) == (4, 3), "split witnesses")
    for u, v in product(range(2), repeat=2):
        matches = [crt(u - a, v - b) == 0 for a, b in ((0, 1), (1, 0))]
        check(sum(matches) == u ^ v, "two matches", u, v)
    for a, b in product(range(4), repeat=2):
        f = bool(a & b)
        if f:
            check(a != 0 and b != 0, "empty positive")
        elif 3 in (a, b):
            check(0 in (a, b), "full negative")
        if a in (1, 2) and b in (1, 2):
            check(f == bool((a & 1) ^ (b >> 1)), "xor reduction", a, b)
    for t in (2, 3):
        laws = []
        for label in (0, 1):
            pairs = [(a, b) for a, b in product(range(1 << t), repeat=2)
                     if a.bit_count() == t - 1 and b.bit_count() == 1
                     and bool(a & b) == label]
            laws.append([{v: Fraction(col.count(v), len(col)) for v in set(col)}
                         for col in zip(*pairs, strict=True)])
        check(laws[0] == laws[1], "coupling", t)
    # Every signed six-increment list has a nonempty zero interval.
    prefixes = 0
    for increments in product(range(6), repeat=6):
        seen = {0}
        acc = 0
        for z in increments:
            acc = (acc + z) % 6
            if acc in seen:
                break
            seen.add(acc)
        else:
            raise ArithmeticError(("isolated point", increments))
        prefixes += 1
    hashes = 0
    for p in (2, 3):
        for n in range(1, 6):
            vectors = list(product(range(p), repeat=n))
            for z in vectors:
                nonzero = sum(sum(x * y for x, y in zip(z, w, strict=True)) % p != 0
                              for w in vectors)
                check(p * nonzero == (p - 1) * len(vectors) * any(z), "hash", p, z)
                hashes += 1
    check(all(i % 6 for i in range(1, 6)) and 6 % 6 == 0, "top count")
    print("CRT, couplings and top counts passed;", prefixes, "prefix lists;", hashes, "hash laws")


def masked_trials():
    check(Fraction(3, 4) ** 10 < Fraction(1, 17), "minor bound")
    check(Fraction(5 * 18 * 19, 6 * 17 * 17) < 1, "witness base")
    laws = boxes = 0
    for q in (2, 3, 5):
        side = q - 1
        grid = list(product(range(side), repeat=2))
        rows = [sum(1 << i for i, (r, _) in enumerate(grid) if r < a) for a in range(q)]
        cols = [sum(1 << i for i, (_, c) in enumerate(grid) if c < b) for b in range(q)]
        for a, b in product(range(q), repeat=2):
            check((rows[a] & cols[b]).bit_count() == a * b, "grid", q, a, b)
        for test in (lambda a, b: a == b, lambda a, b: a + 2*b == 2, lambda a, b: a*b == 1):
            nu = Counter((a * b) % q for a, b in product(range(q), repeat=2) if test(a, b))
            for x, y in product(range(q), repeat=2):
                found = Counter()
                for r, t in product(range(q), repeat=2):
                    a, b = (x + r) % q, (y + t) % q
                    offset = (x * t + y * r + r * t) % q
                    check((x * y + offset - a * b) % q == 0, "offset")
                    if test(a, b):
                        found[offset] += 1
                check(all(found[j] == nu[(x * y + j) % q] for j in range(q)), "law")
                laws += 1
        for v in product(range(4), repeat=q):
            gap = max(v) - min(v)
            for shift in range(1, q):
                distance = max(abs(a - v[(i + shift) % q]) for i, a in enumerate(v))
                check(distance * (q - 1) >= gap, "translate gap", v, shift)
                boxes += 1
        # Enumerate offset indicators across a two-coordinate field matrix.
        labels = list(product(range(q), repeat=2))
        for p in (2, 3):
            if p == q:
                continue
            for j in range(q):
                offset = [[int((x[0] + x[1] + 2*y[0] + y[1] + 1) % q == j)
                           for y in labels] for x in labels]
                check(rank(offset, p) <= q, "offset rank", q, p)
    for p in (2, 3):
        for d in range(22):
            m = [[comb(z, i) for i in range(d + 1)] for z in range(d + 1)]
            check(rank(m, p) == d + 1, "binomial interpolation", p, d)
            for a in range(d + 1):
                for z in range(d + 1):
                    entry = sum(comb(z, i) * (-1)**(i - a) * comb(i, a)
                                for i in range(a, d + 1)) % p
                    check(entry == int(z == a), "decoder", p, d, a, z)
    print("grid, offsets and interpolation passed;", laws, "masked laws;", boxes, "translate gaps")


def centered_digits():
    trials = points = 0
    for q in (2, 3):
        p = 6 // q
        for k in range(6):
            # Include a possible nonzero bias in the first slot.
            for coeff in product(range(q), repeat=k + 1):
                law = {0: Fraction(1)}
                for w in coeff:
                    next_law = Counter()
                    for value, prob in law.items():
                        next_law[value + w] += prob * Fraction(q - w, q)
                        if w:
                            next_law[value + w - q] += prob * Fraction(w, q)
                    law = next_law
                check(sum(law.values()) == 1 and sum(z * a for z, a in law.items()) == 0,
                      "centering", coeff)
                variance = sum(z*z*prob for z, prob in law.items())
                check(variance == sum(w * (q - w) for w in coeff), "variance")
                for z in law:
                    check(z % q == sum(coeff) % q, "residue")
                    for bound in range(6):
                        modulus = 1
                        while modulus <= 2 * bound:
                            modulus *= p
                        value = (z + bound) % modulus - bound
                        if abs(z) <= bound:
                            check(value == z, "representative", p, z, bound)
                    trials += 1
        for z in range(200):
            for i in range(5):
                check(comb(z, p**i) % p == (z // p**i) % p, "digit", z, p, i)
        # Evaluate the entire digit-test polynomial, including repeated bits.
        for bits in product(range(2), repeat=5):
            copies = [bit for i, bit in enumerate(bits) for _ in range(i + 1)]
            sym = [1] + [0] * (p**2 - 1)
            for bit in copies:
                for i in range(len(sym) - 1, 0, -1):
                    sym[i] = (sym[i] + bit * sym[i - 1]) % p
            for residue in range(p**2):
                indicator = 1
                for power in (1, p):
                    indicator *= 1 - (sym[power] - (residue // power) % p)**(p - 1)
                check(indicator % p == int(sum(copies) % (p**2) == residue), "digit table")
    for n in range(1, 81):
        powers = []
        for p in (2, 3):
            power = 1
            while power**2 <= n:
                power *= p
            powers.append(power)
        for z in range(n + 1):
            failed = [int(z % power != 0) for power in powers]
            check((crt(*failed) == 0) == (z == 0), "word test", n, z)
            points += 1
    print("centered and repeated-bit digits passed;", trials, "lift outcomes;", points, "word counts")


def multiply(a, b, n):
    modulus = (1 << n) ^ (1 << (n // 2)) ^ 1
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a >> n:
            a ^= modulus
        b >>= 1
    return out


def address_codes():
    tests = functions = 0
    for j in range(6):
        n = 2 * 3**j
        modulus = 3**(j + 1)
        check(pow(2, n, modulus) == 1 and pow(2, n // 2, modulus) != 1, "order", j)
        if j:
            check(pow(2, n // 3, modulus) != 1, "third order", j)
    for n in (2, 6):
        field = range(1 << n)
        table = [[multiply(a, b, n) for b in field] for a in field]
        for a in range(1, 1 << n):
            check(set(table[a]) == set(field), "nonunit", n, a)
        rows = []
        for a in field:
            values = []
            for y in field:
                power, val, z = 1, 0, y
                for _ in range(n // 2):
                    val ^= table[power][z]
                    power = table[power][a]
                    z = table[z][z]
                values.append(val)
            cols = [values[1 << i] for i in range(n)]
            for y in field:
                image = 0
                for i, col in enumerate(cols):
                    if (y >> i) & 1:
                        image ^= col
                check(image == values[y], "Frobenius linearity", n, a, y)
                for x in field:
                    b = (x & image).bit_count() % 2
                    for w in range(3):
                        v = (1 - w*w) % 3
                        check((b ^ v) == (b ^ (w == 0)), "Boolean ternary score")
                    functions += 1
            rows.append(sum(col << (n * i) for i, col in enumerate(cols)))
        for k in range(1, n // 2 + 1):
            for subset in combinations(rows, k):
                merged = 0
                for row in subset:
                    merged ^= row
                cols = [(merged >> (i * n)) & ((1 << n) - 1) for i in range(n)]
                check(binary_rank(cols) >= n // 2 + 1, "low rank address sum", n, subset)
                tests += 1
        radius = (n // 2) // 2
        balls = sum(comb(1 << n, i) for i in range(radius + 1))
        check(1 << binary_rank(rows) >= balls, "distance packing", n)
    print("field and address slices passed;", tests, "nonempty short sums;", functions, "bilinear values")


def filters():
    # Integer coefficient multiplicities implement a selection followed by a uniform hash.
    laws = shifted = 0
    for p in (2, 3):
        gamma = Fraction(p - 1, p)
        for k in range(10):
            choices = p * (k + 1)
            dist = [1] + [0] * (p - 1)
            for w in range(5 * (k + 1) + 1):
                mass = Fraction(sum(dist[1:]), choices**w)
                check(mass == gamma * (1 - Fraction(k, k + 1)**w), "hash filter", p, k, w)
                if w <= k:
                    check(mass <= 3 * gamma / 4, "near", p, k, w)
                if w >= 4 * (k + 1):
                    check(mass >= 15 * gamma / 16, "far", p, k, w)
                dist = [sum(dist) + k * p * x for x in dist]
                laws += 1
        q = 6 // p
        for weights in product(range(1, q), repeat=5):
            for a, x in product(range(32), repeat=2):
                bias = sum(w * ((a >> j) & 1) for j, w in enumerate(weights))
                old = sum(w * ((x >> j) & 1) for j, w in enumerate(weights))
                new = bias + sum(w * (1 - 2 * ((a >> j) & 1)) * (((x ^ a) >> j) & 1)
                                 for j, w in enumerate(weights))
                check(old == new, "shift", weights, a, x)
                shifted += 1
    print("sparse filters passed;", laws, "hash probabilities;", shifted, "anchor shifts")


def depth_five():
    systems = 0
    for p in (2, 3):
        r = 6
        masks = [[int(i != j) for j in range(r)] for i in range(r)]
        check(rank(masks, p) == r, "dense basis", p)
        target = [i % p for i in range(r)]
        for z in product(range(p), repeat=r):
            delta = [x - y for x, y in zip(z, target, strict=True)]
            outcomes = [sum(delta) - d for d in delta]
            check(all(x % p == 0 for x in outcomes) == (list(z) == target), "row ops", p, z)
            systems += 1
        # Keep one dense native equation, charge the other system via unary differences.
        q = 6 // p
        for z in product(range(2), repeat=r):
            delta = [x - (i & 1) for i, x in enumerate(z)]
            native = sum(delta)
            foreign = [sum(delta) - d for d in delta]
            zs = [crt(native, f) if p == 2 else crt(f, native) for f in foreign]
            check(all(value == 0 for value in zs) ==
                  (native % p == 0 and all(d % q == 0 for d in delta)), "CRT basis")
            systems += 1
    for k in range(1, 8):
        boolean = range(1 << k)
        a = [[int((x & y).bit_count() % 2 == 0) for y in boolean] for x in boolean]
        check(rank(a, 3) >= (1 << k) - 1, "Walsh foreign rank")
        ranks = []
        for residue in range(3):
            b = [sum(1 << y for y in boolean if (x & y).bit_count() % 3 == residue)
                 for x in boolean]
            ranks.append(binary_rank(b))
        check(sum(ranks) >= 1 << k, "ternary foreign ranks", k)
        # Equality of two words from one AND has the full address rank.
        identity = [sum(1 << y for y in boolean
                        if all(((x >> i) - (y >> i)) % 2 == 0 for i in range(k)))
                    for x in boolean]
        check(binary_rank(identity) == 1 << k, "singleton term rank", k)
    print("foreign ranks, equality and depth five passed;", systems, "system inputs")


if __name__ == "__main__":
    witnesses()
    masked_trials()
    centered_digits()
    address_codes()
    filters()
    depth_five()
    print("Seam 43I finite checks passed")
