"""Deterministic, exact finite checks for Seam 46I. No third-party modules."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def rank(rows, p):
    """Row elimination, with an independent column-span rank certificate."""
    a = [list(row) for row in rows]
    n = len(a)
    m = len(a[0])
    r = 0
    for j in range(m):
        pivot = next((i for i in range(r, n) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        scale = pow(a[r][j], -1, p)
        a[r] = [x * scale % p for x in a[r]]
        for i in range(r + 1, n):
            f = a[i][j]
            a[i] = [(x - f * y) % p for x, y in zip(a[i], a[r])]
        r += 1

    # Incremental column basis with trailing pivots, reducing from right to left.
    basis = {}
    for column in zip(*rows):
        v = list(column)
        for i in reversed(range(n)):
            if v[i] % p:
                if i not in basis:
                    basis[i] = v
                    break
                b = basis[i]
                v = [(x * b[i] - y * v[i]) % p for x, y in zip(v, b)]
    check(len(basis) == r, ("column certificate", n, m, p, r, len(basis)))
    return r


def parity_profile(d, p):
    # Compute in two ways, including all labelled Boolean cube points.
    a = [sum(comb(d, j) for j in range(d + 1) if (j + w) % p == 0) % 2
         for w in range(p)]
    b = [sum((v.bit_count() + w) % p == 0 for v in range(1 << d)) % 2
         for w in range(p)]
    check(a == b and set(a) == {0, 1}, ("parity profile", d, p))
    return a


def grids_and_ranks():
    vectors = list(product(range(5), repeat=2))
    grid = [[sum(x * y for x, y in zip(u, v)) % 5 for v in vectors]
            for u in vectors]
    for x, y in product(range(5), repeat=2):
        left = {4 * i + j for i in range(x) for j in range(4)}
        right = {4 * i + j for i in range(4) for j in range(y)}
        check(len(left & right) == x * y, ("grid", x, y))
    check(rank(grid, 5) == 2, "dot rank")
    for p in (2, 3, 5, 7):
        check(rank([[pow(i, j, p) for j in range(p)] for i in range(p)], p) == p,
              ("Vandermonde", p))
    best = []
    for d in range(1, 11):
        profile = parity_profile(d, 5)
        ranks = []
        for b in range(5):
            a = [[profile[(w + b) % 5] for w in row] for row in grid]
            ranks.append(rank(a, 3))
        check(sum(ranks) >= len(vectors), ("Fourier projection", d, ranks))
        best.append(max(ranks))
    check(best[1] > 2 ** (2 ** 2), "excludes a rank-one share after cancellation")
    print("grid=25 field ranks checked=2,3,5,7 shifted XOR maximum ranks", best)


def mobius(values):
    a = list(values)
    step = 1
    while step < len(a):
        for i in range(len(a)):
            if i & step:
                a[i] ^= a[i ^ step]
        step *= 2
    return a


def profiles_and_covers():
    n = 9
    d = 4
    cube_count = comb(n, d) * 2 ** (n - d)
    # Every literal product, including the constant, classified by width.
    histogram = Counter()
    for assignment in product((-1, 0, 1), repeat=n):
        width = n - assignment.count(-1)
        histogram[width] += 1
    for w in range(n + 1):
        check(histogram[w] == comb(n, w) * 2 ** w, ("products", w))
        # Permutations and bit flips reduce each orbit to this representative.
        support = (1 << w) - 1
        count = 0
        mod3_count = 0
        for coords in combinations(range(n), d):
            mask = sum(1 << i for i in coords)
            free = [i for i in range(1 << n) if not i & ~mask]
            for a in range(1 << n):
                if a & mask:
                    continue
                count += sum((a | t) & support == support for t in free) % 2
                mod3_count += sum((a | t).bit_count() % 3 == 0 for t in free) % 2
        expected = comb(w, d) * 2 ** (n - w)
        check(count == expected, ("coverage", w, count, expected))
        check(Fraction(count, cube_count) <= Fraction(2 ** d, comb(n, d)),
              ("bound", w))
    profile = parity_profile(d, 3)
    check(mod3_count == comb(n, d) * sum(comb(n - d, j) * profile[j % 3]
                                         for j in range(n - d + 1)), "MOD3 count")
    check(4 * mod3_count >= cube_count, "active density")
    r = [rank([[int((a.bit_count() + b.bit_count()) % 3 == 0)
                for b in range(1 << (n - i))] for a in range(1 << i)], 2)
         for i in range(n + 1)]
    check(max(r) <= 3, "flattenings")
    cap = max(comb(w, d) * 2 ** (n - w) for w in range(n + 1))
    lower = (mod3_count + cap - 1) // cap
    check(lower > max(r), "actual gap")
    print("literal products", sum(histogram.values()), "faces", cube_count,
          "MOD3 active", mod3_count, "CP lower", lower, "cut ranks", r)


def linear_labels():
    # GF(16) in GF(2)[X]/(X^4+X^3+X^2+X+1).
    def times_x(v):
        return (v << 1) ^ (31 if v & 8 else 0)

    theta = [1]
    for _ in range(4):
        theta.append(times_x(theta[-1]))
    check(len(set(theta)) == 5 and times_x(theta[-1]) == 1, "order five")
    for w in range(5):
        for common in (0, 1):
            val = 0
            for j in range(5):
                if ((j + w) % 5 == 0) ^ common:
                    val ^= theta[-j % 5]
            check(val == theta[w], "linear decoder")
    best = 0
    histogram = Counter()
    for slopes in product(range(16), repeat=4):
        values = [0]
        for c in slopes:
            values += [x ^ c for x in values]
        shifts = Counter(v ^ theta[i.bit_count() % 5] for i, v in enumerate(values))
        best = max(best, max(shifts.values()))
        histogram.update(shifts.values())
        histogram[0] += 16 - len(shifts)
    check(sum(histogram.values()) == 16 ** 5, "affine polynomial count")
    check(sum(i * h for i, h in histogram.items()) == 16 ** 5, "first moment")
    check(sum(i * (i - 1) * h for i, h in histogram.items()) == 16 * 15 * 16 ** 3,
          "two distinct points have independent values")
    check(best <= sum(comb(4, j) for j in range(4)), "agreement bound")

    words = range(1 << 8)
    rm = {sum(((a & x).bit_count() % 2 ^ b) << x for x in range(8))
          for a in range(8) for b in range(2)}
    check(rm == {v for v in words if all(not c or i.bit_count() <= 1
                                          for i, c in enumerate(mobius(
                                              [(v >> j) & 1 for j in range(8)])))},
          "affine code")
    labels = [sum(int((w + t.bit_count()) % 5 == 0) << t for t in range(8))
              for w in range(5)]
    distances = {b: min((b ^ c).bit_count() for c in rm) for b in words}
    scores = Counter(sum(distances[b ^ v] for v in labels) for b in words)
    check(min(scores) > 0 and sum(scores.values()) == 256, "joint decoder")
    print("GF16 affine maximum", best, "of 16, all ternary-side bit lists",
          sorted(scores.items()))


def switching():
    # A width-two CNF. Count canonical depth and actual F2 degree separately.
    clauses = ((1, -2), (2, 3), (-4, -5), (6, 7), (-8, 9), (9, 10))
    n = 10
    d = 2
    p = Fraction(1, 64)
    weights = Counter()
    counts = Counter()

    def state(clause, assignment):
        todo = []
        for lit in clause:
            value = assignment[abs(lit) - 1]
            if value < 0:
                todo.append(abs(lit) - 1)
            elif value == (lit > 0):
                return None
        return todo

    def depth(a):
        for clause in clauses:
            live = state(clause, a)
            if live is not None:
                if not live:
                    return 0
                levels = []
                for bits in product((0, 1), repeat=len(live)):
                    b = list(a)
                    for i, bit in zip(live, bits):
                        b[i] = bit
                    levels.append(depth(b))
                return len(live) + max(levels)
        return 0

    table = [int(all(any(((x >> (abs(lit) - 1)) & 1) == (lit > 0)
                         for lit in clause) for clause in clauses)) for x in range(1 << n)]
    for a in product((-1, 0, 1), repeat=n):
        live = [i for i, x in enumerate(a) if x < 0]
        base = sum(1 << i for i, x in enumerate(a) if x == 1)
        indices = [base]
        for i in live:
            indices += [x | (1 << i) for x in indices]
        coefficients = mobius([table[x] for x in indices])
        degree = max((i.bit_count() for i, x in enumerate(coefficients) if x), default=0)
        cost = depth(a)
        check(degree <= cost, ("switch", a))
        weights[degree >= d, cost >= d] += 2 ** len(live) * 63 ** (n - len(live))
        counts[len(live)] += 1
    for i in range(n + 1):
        check(counts[i] == comb(n, i) * 2 ** (n - i), "star counts")
    total = 128 ** n
    check(sum(weights.values()) == total, "restriction measure")
    a = Fraction(weights[True, True], total)
    b = Fraction(weights[True, True] + weights[False, True], total)
    bound = 2 * Fraction(8 * 2 * p, 1 - p) ** d
    check(0 < a < b <= bound < 1, ("nontrivial tail", a, b, bound))
    print("CNF restrictions", sum(counts.values()), "degree tail", a, "tree tail", b)


def group_word():
    identity = tuple(range(5))

    def mul(a, b):
        return tuple(a[i] for i in b)

    def inv(a):
        return tuple(a.index(i) for i in range(5))

    def fold(word):
        value = identity
        for a in word:
            value = mul(value, a)
        return value

    g = [a for a in permutations(range(5))
         if sum(a[i] > a[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    check(len(g) == 60, "A5 cardinality")
    check({mul(a, b) for a in g for b in g} == set(g), "closure")
    cycle = (1, 2, 3, 4, 0)
    flip = (0, 4, 3, 2, 1)
    check(cycle in g and flip in g and mul(flip, flip) == identity, "generators")
    blocks = {}
    for x, y in product(range(2), repeat=2):
        a = cycle if x else identity
        b = flip if y else identity
        blocks[x, y] = (a, b, inv(a), inv(b))
        check(fold(blocks[x, y]) == fold([cycle] * (2 * x * y)), "commutator")
    count = 0
    for pairs in product(blocks, repeat=6):
        hit = fold(letter for pair in pairs for letter in blocks[pair]) == identity
        check(hit == (sum(x * y for x, y in pairs) % 5 == 0), "word")
        count += hit
    check(count == 3 ** 6 + 6 * 3, "positive words")
    # Test the gauge law on all two-letter outputs, including every possible product.
    for end in (identity, cycle):
        a, b = flip, mul(inv(flip), end)
        actual = Counter((fold((inv(h), a, j)), fold((inv(j), b, h)))
                         for h, j in product(g, repeat=2))
        centralizer = sum(mul(h, end) == mul(end, h) for h in g)
        conjugates = {fold((inv(h), end, h)) for h in g}
        for c, d in product(g, repeat=2):
            check(actual[c, d] == centralizer * (mul(c, d) in conjugates), "gauge")
        check(centralizer * len(conjugates) == 60, "orbit")
    print("A5 words=4096 identity hits", count, "two-letter gauge tests=7200")


def tables_and_equality():
    exceptional = 0
    for code in range(64):
        def out(u, z):
            return (code >> (3 * u + z)) & 1

        switches = {(out(0, z), out(1, z)) for z in range(3)}
        if {(1, 0), (0, 1)} <= switches:
            exceptional += 1
            for u, z in product(range(2), range(3)):
                check(out(u, z) == (u ^ out(0, z)) or out(0, z) == out(1, z),
                      ("table", code))
    check(exceptional == 18, "exceptional tables")
    for a, b, c, d in product(range(2), repeat=4):
        if a + b == c + d == 1:
            check(((a & c) | (b & d)) == (a ^ d) == (b ^ c), "two successes")
    diagonal = sum(1 << (5 * i) for i in range(4))
    joint = Counter()
    for mask in range(1 << 16):
        def matrix(bits):
            return [[(bits >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]

        a, b = matrix(mask), matrix(mask ^ diagonal)
        r, s = rank(a, 2), rank(b, 3)
        joint[r, s] += 1
        ones = [i for i in range(4) if a[i][i]]
        indices = ones if len(ones) >= 2 else [i for i in range(4) if i not in ones]
        for i, j in product(indices, repeat=2):
            u = a[i][j] ^ (len(ones) < 2)
            z = b[i][j] ^ (len(ones) >= 2)
            check(u + z == 1 + (i == j), ("diagonal reduction", mask))
    for p, side in ((2, 0), (3, 1)):
        check(sum(count for rs, count in joint.items() if rs[side] == 0) == 1,
              "zero matrices")
        if p == 2:
            check(sum(count for rs, count in joint.items() if rs[side] == 4)
                  == prod(16 - 2 ** i for i in range(4)), "invertible matrices")
    check(sum(joint.values()) == 65536 and min(max(rs) for rs in joint) == 2,
          ("equality census", joint))
    print("tables", exceptional, "equality splits=65536 minimum max rank=2 optimizers",
          sum(v for pair, v in joint.items() if max(pair) == 2))


def energy_check():
    n = 32
    # A nonsymmetric, two-block, upper-triangular support U. Z is its
    # off-diagonal complement. Work with binary rows as packed integers.
    u = [[int((i % 2) <= (j % 2)) for j in range(n)] for i in range(n)]
    z = [[int(i == j or not u[i][j]) for j in range(n)] for i in range(n)]
    h, r = rank(u, 3), rank(z, 2)
    check(h == 2 and r == n, "ranks of disjoint support pair")
    rows = [sum(v << j for j, v in enumerate(row)) for row in z]
    sums = Counter(rows[i] ^ rows[j] for i, j in product(range(n), repeat=2))
    stages = [0, 0, 0]
    for a, b, c, d in product(range(n), repeat=4):
        if rows[a] ^ rows[b] != rows[c] ^ rows[d]:
            continue
        stages[0] += 1
        if u[a][c] and u[b][d]:
            stages[1] += 1
            order = (a, b, c, d)
            if all(u[i][j] for i, j in combinations(order, 2)):
                stages[2] += 1
                check(all(k % 2 == 0 for k in Counter(order).values()), "terminal relation")
    check(stages[0] == sum(v * v for v in sums.values()) == 3 * n * n - 2 * n,
          "collision count")
    check(stages[0] <= h ** 2 * stages[1] and stages[1] <= h ** 4 * stages[2],
          "merge bounds")
    check(0 < stages[2] < stages[1] < stages[0] <= h ** 6 * 3 * n ** 2 < n ** 4,
          ("nonvacuous merge", stages))
    print("dyadic n=32 collisions and successive survivors", stages)


def grouped():
    # Four arbitrary block factors on two bits each. Precompute the
    # 256-bit rectangle masks and compare a direct finite difference with
    # the product count for every one of the 16^4 choices.
    positions = list(range(4))
    masks = [[sum(1 << x for x in range(256) if f >> ((x >> (2 * i)) & 3) & 1)
              for f in range(16)] for i in positions]
    lower = [sum(1 << x for x in range(256) if not x & (1 << (2 * i)))
             for i in positions]
    distribution = Counter()
    for factors in product(range(16), repeat=4):
        word = (1 << 256) - 1
        for i, f in enumerate(factors):
            word &= masks[i][f]
        single = double = 0
        densities = [f.bit_count() for f in factors]
        for i in positions:
            diff = (word ^ (word >> (1 << (2 * i)))) & lower[i]
            single += diff.bit_count()
            for j in range(i):
                double += ((diff ^ (diff >> (1 << (2 * j)))) & lower[j]).bit_count()
        for d, count in ((1, single), (2, double)):
            total = 0
            for subset in combinations(positions, d):
                ways = 1
                for i, f in enumerate(factors):
                    if i in subset:
                        ways *= ((f ^ (f >> 1)) & 5).bit_count()
                    else:
                        ways *= densities[i]
                total += ways
            check(count == total <= 4 ** 4, ("variation", factors, d, count, total))
        distribution[single, double] += 1
    check(sum(distribution.values()) == 16 ** 4, "block products")
    peaks = [max(t[i] for t in distribution) for i in (0, 1)]
    # For each fixing of the four undesignated bits the product becomes
    # a subcube. The maximum is attained by ignoring all undesignated bits.
    expected = [16 * max(comb(h, d) * 2 ** (4 - h) for h in range(5))
                for d in (1, 2)]
    check(peaks == expected, ("peaks", peaks, expected))
    print("two-bit block products=65536 maximum active singles and pairs", peaks)


def indexed():
    # Three two-bit blocks. Expose one bit from each, with every fixing.
    hist = Counter()
    for chosen in product(range(2), repeat=3):
        for fixed in range(8):
            addresses = []
            for z in range(8):
                word = sum(((((z >> i) & 1) << chosen[i])
                            | (((fixed >> i) & 1) << (1 - chosen[i]))) << (2 * i)
                           for i in range(3))
                label = sum((((word >> (2 * i)) & 3).bit_count() % 2) << i
                            for i in range(3))
                check(label == z ^ fixed, "translation")
                addresses.append(label)
                hist[word] += 1
            check(set(addresses) == set(range(8)), "permutation")
    check(hist == Counter({i: 8 for i in range(64)}), "uniform cube law")
    samples = Counter(sum((w in (0, 1)) for w in ws) % 2
                      for ws in product(range(5), repeat=4))
    check(Fraction(samples[0] - samples[1], 5 ** 4) == Fraction(1, 5) ** 4,
          "XOR bias")
    # A fixed ternary response and an arbitrary decoder per address produce
    # at most one word per binary codeword. Count actual nearby words.
    patterns = {sum(((a & x).bit_count() % 2 ^ b) << x for x in range(8))
                for a in range(8) for b in (0, 1)}
    covered = sum(min((v ^ p).bit_count() for p in patterns) <= 1 for v in range(256))
    check(covered == 16 * 9 < 256, ("list volume", covered))
    print("indexed restrictions=64 near affine words", covered, "of 256")


def main():
    grids_and_ranks()
    profiles_and_covers()
    linear_labels()
    switching()
    group_word()
    tables_and_equality()
    energy_check()
    grouped()
    indexed()
    print("PASS")


if __name__ == "__main__":
    main()
