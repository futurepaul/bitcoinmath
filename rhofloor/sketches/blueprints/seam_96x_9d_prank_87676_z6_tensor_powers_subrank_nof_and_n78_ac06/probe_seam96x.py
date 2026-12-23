#!/usr/bin/env python3
"""Finite witnesses for the six proofs. All scalars and comparisons are exact."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial


def require(test, name):
    if test is not True:
        raise ValueError(name)


# z^2 = z+1 in the four-element field
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def times(values):
    value = 1
    for item in values:
        value = MUL[value][item]
    return value


def signs4():
    histogram = Counter()
    for coeffs in product(range(4), repeat=4):
        pattern = 0
        for x in range(4):
            y = 0
            for c in reversed(coeffs):
                y = MUL[x][y] ^ c
            pattern |= (y & 1) << x
        histogram[pattern] += 1
    table = tuple(histogram[i] for i in range(16))
    moments = []
    for mask in range(16):
        moments.append(sum(n * (4 - 2 * (p ^ mask).bit_count()) ** 4
                           for p, n in histogram.items()))
    return len(histogram), min(table), max(table), min(moments), max(moments)


def difference():
    # One anchor and four other legs. Duplicate any subset of those legs.
    data = ((1, 3), (2, 3), (1, 2), (3, 2))
    marks = ((2, 3), (1, 3), (2, 1), (3, 1))

    def evaluate(x, y, z):
        out = 0
        for j, item in enumerate(y):
            out ^= times([x] * j + [item] + z[:j] + z[j + 1:])
        return out

    codes = []
    for mask in range(16):
        flags = [(mask >> i) & 1 for i in range(4)]
        y = [a ^ (b * f) for (a, b), f in zip(data, flags)]
        z = [a ^ (b * f) for (a, b), f in zip(marks, flags)]
        code = 0
        for x in range(4):
            raw = 0
            for corner in product(*(range(1 + f) for f in flags)):
                raw ^= evaluate(x, [p[c] for p, c in zip(data, corner)],
                                [p[c] for p, c in zip(marks, corner)])
            require(raw == evaluate(x, y, z), "corner expansion")
            code = 4 * code + raw
        codes.append(code)
    return tuple(codes)


def decode_leaf():
    totals = Counter()
    for x, y, a, b in product(range(3), repeat=4):
        # Check recovery simultaneously on the whole basis of tables.
        row = Counter()
        for r, s in product(range(2), repeat=2):
            index = 2 * r + s
            if index == y:
                row[x, index, a, b] += 1
        require(row == {(x, y, a, b): 1}, "basis entry")
        totals[sum(row.values())] += 1
    diagonals = Counter()
    for x, y, a, b in product(range(3), repeat=4):
        diagonals[y == a == b, x == a == b] += 1
    return totals[1], tuple(diagonals[i, j] for i, j in product(range(2), repeat=2))


def syndrome():
    def word(i):
        return ((i & 0x53C9).bit_count() - (i & 0xA416).bit_count()) % 3
    fibers = Counter((word(x), word(x >> 1)) for x in range(65536))
    tag = max(fibers, key=fibers.get)
    reps = {}
    for x in range(65536):
        if (word(x), word(x >> 1)) == tag:
            reps.setdefault(x & 3, x)
    rows = set()
    for x in reps.values():
        rows.add(tuple((1, 2, 3)[(word(x) * (y & 1) +
                                   word(x >> 1) * (y >> 1)) % 3] for y in range(4)))
    return tuple(sorted(fibers.values())), tag, tuple(reps.values()), len(rows)


def switching():
    # Enumerate all live restrictions, all complete batches up to the cutoff.
    clauses = (((0, 0), (2, 1)), ((3, 1), (0, 1)), ((1, 0), (4, 1)),
               ((2, 0), (5, 0)), ((4, 0), (3, 0)))
    seen = set()
    counts = Counter()

    def visit(bits, encoded, log):
        if len(log) >= 3:
            key = tuple(encoded), log
            require(key not in seen, "switch encoding collision")
            seen.add(key)
            counts[len(log)] += 1
            return
        for clause in clauses:
            if any(bits[i] == s for i, s in clause):
                continue
            batch = [(j, i, 1 - s) for j, (i, s) in enumerate(clause) if bits[i] == 2]
            if not batch:
                return
            for ans in product(range(2), repeat=len(batch)):
                child, saved = bits.copy(), encoded.copy()
                history = list(log)
                for l, ((j, i, value), bit) in enumerate(zip(batch, ans)):
                    child[i] = bit
                    saved[i] = value
                    history.append((j, l + 1 == len(batch), bit))
                visit(child, saved, tuple(history))
            return

    for state in product(range(3), repeat=6):
        visit(list(state), list(state), ())
    return len(seen), counts[3], counts[4]


def circuit_budget():
    # exp(1) < 3, grouped column and matching tests, and a CNF.
    n, p, t, w, length = 2**45, 2, 32, 2, 8192
    e = j = 41
    u = 64
    groups = 2**48
    size = 2**1024
    live = 4 * (t + 1) * length
    tail = groups * (F(3 * length, 2**18 * e)**e + F(3 * live * length, n * j)**j)
    tail += 2 * size * (n + 1)**2 * F(16 * w * live, n)**u
    du = sum(comb(length, i) for i in range(u + 1))
    cost = size * 2**u * (3 * du * 3**(40 + e + 2*j))**p
    require(tail < 1 and cost < 2**length, "circuit inequalities")
    return live, du.bit_length(), cost.bit_length(), tail.denominator.bit_length() - tail.numerator.bit_length()


def phase_counts():
    # Row Gram fourth powers for a binary diagonal, plus the probability
    # generating polynomials of the numbers of active prime coordinates.
    rows = [[(-1)**((i & j).bit_count()) for j in range(16)] for i in range(16)]
    norm = sum(sum(a*b for a, b in zip(x, y))**2 for x in rows for y in rows)
    polynomials = []
    for prime in (2, 3, 5):
        dist = Counter()
        for x, y in product(product(range(2), repeat=4), repeat=2):
            diff = [a-b for a, b in zip(x, y)]
            active = sum(bool(sum(diff[:i]) % prime) for i in range(1, 5))
            dist[active] += 1
        for k in range(5):
            lhs = sum(v * comb(4-i, k) for i, v in dist.items())
            require(lhs * 2**k <= 256 * comb(4, k), "pivots")
        polynomials.append(tuple(dist[k] for k in range(5)))
    return norm, tuple(polynomials)


def leverage():
    # Row scales undo rational weights. Check both projection and minors.
    pairs = ((3, 4), (-4, 3), (0, 5), (5, 0))
    weights = (3, 11, 17, 29)
    raw = [(x*w, y*w) for (x, y), w in zip(pairs, weights)]
    v = [(F(x, w), F(y, w)) for (x, y), w in zip(raw, weights)]
    minors = tuple(abs(a*d - b*c) for (a, b), (c, d) in combinations(v, 2))
    p = [[F(a*c + b*d, 50) for a, b in v] for c, d in v]
    for i, j in product(range(4), repeat=2):
        require(sum(p[i][k] * p[k][j] for k in range(4)) == p[i][j], "projection")
    return minors, tuple(p[i][i] for i in range(4))

@cache
def places(k):
    if k == 1:
        return 3
    used = sum(i * places(i) for i in range(1, k) if k % i == 0)
    count, rem = divmod(2**k + 1 - used, k)
    require(rem == 0 and k * count >= 2**(k-1), "place counts")
    return count


def four_factor():
    prices = {1: 1, 2: 9}

    def jets(d, choices):
        length, cost = 0, 0
        for k, lengths in choices.items():
            require(len(lengths) <= places(k), "available places")
            length += k * sum(lengths)
            cost += prices[k] * sum(comb(h + 3, 4) for h in lengths)
        require(length >= 4 * (d-1) + 1, "Hermite length")
        prices[d] = cost
        return length

    jets(3, {1: [3, 2, 2], 2: [1]})
    prices[4] = 5 * prices[2]
    jets(5, {1: [3, 3, 3], 2: [1], 3: [1, 1]})
    prices[6] = 5 * prices[3]
    width = jets(31, {1: [5, 5, 5], 2: [2], 3: [1, 1],
                      4: [1]*3, 5: [1]*6, 6: [1]*9})
    grid = sum(2 * 1023**i for i in range(4))
    a = F(1023, 1022)**4
    loss = 16 * (a**3 - 1)
    cost = F(prices[31] * (4 + 7*a + 15*a**2), 1 - loss)
    require(grid <= 2**31 and loss < 1 and cost < 87676, "five-leg price")
    return tuple(prices.values()), width, grid, cost.numerator // cost.denominator


@cache
def split_sizes(s):
    sizes = {1, 2, 4, 8, 16}
    sizes.update(j * (s // (2*j)) for j in (1, 2, 4, 8))
    return tuple(sorted(a for a in sizes if 0 < a <= s // 2))


@cache
def split(s, k):
    return min(price(a, k) * price(s-a, k) for a in split_sizes(s))


@cache
def price(s, m):
    if s == 1 or m == 1:
        return m
    # A sublist of available upper bounds suffices.
    special = {(2, 2): 3, (4, 4): 45, (4, 6): 170}
    if (s, m) in special:
        return special[s, m]
    best = m**s
    if m < 50:
        best = min(best, split(s, m))
    need = s*(m-1) + 1
    layers = []
    end = (2*need - 1).bit_length()
    require(end <= 32, "common denominator")
    for k in range(1, end + 1):
        term = split(s, k)
        if k < m:
            term = min(term, price(s, k))
        for h in range(1, 10 if k < 5 else 2):
            cost = comb(s+h-2, h-1) * term
            layers.append((cost * factorial(32) // k, cost, k))
    spent = 0
    for _, cost, k in sorted(layers):
        take = min(places(k), (need + k-1) // k)
        need -= k * take
        spent += cost * take
        if need <= 0:
            return min(best, spent)
    raise ValueError("insufficient lengths")


def root_ranges():
    limits = (2, 8, 16, 32, 64, 128, 256)
    peaks = []
    for lo, hi in zip(limits, limits[1:]):
        scores = []
        for d in range(lo, hi):
            w = 1 + 4*d*d*2**d
            m = (4 * w**(d-1) - 1).bit_length()
            require(m <= 8*d*d, "extension degree")
            scores.append((F(3 * price(d, m) * 2**d, 9**d), d))
        peak, at = max(scores)
        peaks.append((-(-peak.numerator // peak.denominator), at))
    return tuple(peaks)


def induction_base():
    ratios = []
    for s in range(128, 256):
        value, m = max((price(s, k), k) for k in range(1, 41))
        ratio = F(24 * s * 20**s * value, 87**s)
        require(ratio <= 1, "small cap bound")
        ratios.append((ratio, s, m))
    peak, s, m = max(ratios)
    require(5 * 256 * 29**256 < 24 * 30**256, "tail bound")
    return len(ratios), s, m, (peak * 10**9).__floor__()


def triangular():
    # Exhaust the parameter grid for L(t)=(1,t) over five. Kernel elements
    # (-t*g,g), deg g < 3. Jet at t retains the value and first derivative.
    dims = []
    for t in range(5):
        ordinary = set()
        jets = set()
        for a, b, c in product(range(5), repeat=3):
            v = (a + b*t + c*t*t) % 5
            d = (b + 2*c*t) % 5
            pair = (-t*v % 5, v)
            ordinary.add(pair)
            jet = pair + ((-v - t*d) % 5, d)
            require((jet[2] + t*jet[3] + v) % 5 == 0, "double root")
            jets.add(jet)
        dims.append((len(ordinary), len(jets)))
    return tuple(dims)


def power_slices():
    # A contraction with support size w leaves w disjoint identity blocks.
    checks = []
    for u in (1, 2):
        short, block = 2**u, 4**u
        for p in (2, 3):
            counts = Counter()
            for vec in product(range(p), repeat=short):
                diagonals = [c for c in vec for _ in range(block)]
                counts[sum(map(bool, diagonals))] += 1
            for w in range(short + 1):
                require(counts[w*block] == comb(short, w) * (p-1)**w,
                        "contraction distribution")
            force = min(rank for rank in counts if rank)
            feasible = [(i + j + k, i, j, k)
                        for i, j, k in product(range(2*short+1), repeat=3)
                        if (i >= short or j + k >= force)
                        and (j >= short or i + k >= force)]
            checks.append((p, short, force, min(feasible)[0], counts[force]))
    return tuple(checks)


def crt():
    lifts = [(3*i + 4*j) % 6 for i in range(2) for j in range(3)]
    for x, y in product(lifts, repeat=2):
        require((x*y) % 6 == (3*(x % 2)*(y % 2) + 4*(x % 3)*(y % 3)) % 6,
                "product of lifts")
    return tuple(lifts), tuple(x for x in lifts if x*x % 6 == x)

def remainder(value, poly):
    while value.bit_length() >= poly.bit_length():
        value ^= poly << (value.bit_length() - poly.bit_length())
    return value


def binary_product(a, b):
    return sum_polys(a << i for i in range(b.bit_length()) if (b >> i) & 1)


def sum_polys(items):
    result = 0
    for value in items:
        result ^= value
    return result


def interpolation():
    # Build all finite binary places through degree six by trial division.
    moduli = []
    for k in range(1, 7):
        for poly in range(1 << k, 2 << k):
            if all(remainder(poly, q) for q in moduli):
                moduli.append(poly)
    powers = []
    for poly in moduli:
        h = (0, 5, 2, 1, 1, 1, 1)[poly.bit_length()-1]
        v = 1
        for _ in range(h):
            v = binary_product(v, poly)
        powers.append(v)
    pivots = {}
    widths = [p.bit_length()-1 for p in powers]
    for i in range(121):
        word = (1 << i) >> 116  # five reversed coefficients, in reverse order
        for q, width in zip(powers, widths):
            word = (word << width) ^ remainder(1 << i, q)
        while word:
            pos = word.bit_length()
            if pos not in pivots:
                pivots[pos] = word
                break
            word ^= pivots[pos]
    return len(moduli), sum(widths), len(pivots), max(pivots)


def union_matching():
    # Check both halves of one split of every graph on a 3x3 board, hence every edge.
    points = tuple(product(range(3), repeat=2))
    counts = Counter()
    for mask in range(512):
        edges = [p for i, p in enumerate(points) if mask >> i & 1]
        rows, cols = set(), set()
        for a, b in edges:
            if a not in rows and b not in cols:
                rows.add(a)
                cols.add(b)
        for subset in (edges[::2], edges[1::2]):
            require(all(a in rows or b in cols for a, b in subset), "cover")
        counts[len(rows)] += 1
    return tuple(counts[k] for k in range(4))

def place_table():
    return tuple(places(k) for k in range(1, 16))


def certificates():
    return (
        (signs4, (16, 16, 16, 10240, 10240), "fourth-moment"),
        (difference, (87, 171, 159, 208, 183, 196, 194, 126,
                      212, 67, 69, 154, 81, 166, 148, 214), "mixed-corner"),
        (decode_leaf, (81, (66, 6, 6, 3)), "diagonal-size"),
        (syndrome, ((7252, 7252, 7256, 7292, 7292, 7296, 7296, 7300, 7300),
                    (2, 1), (2, 16, 41, 51), 1), "extra-frequency"),
        (switching, (666, 530, 136), "batch-count"),
        (circuit_budget, (1081344, 536, 2680, 162), "restriction-tail"),
        (union_matching, (1, 49, 294, 168), "matching-size"),
        (phase_counts, (4096, ((16, 64, 96, 64, 16), (16, 40, 68, 78, 54),
                               (16, 40, 60, 70, 70))), "prime-pivot"),
        (leverage, ((25, 15, 20, 20, 15, 25), (F(1, 2),)*4), "projection"),
        (four_factor, ((1, 9, 34, 45, 122, 170, 2720), 121, 2143293440, 87675),
         "five-leg-floor"),
        (place_table, (3, 1, 2, 3, 6, 9, 18, 30, 56, 99, 186, 335, 630, 1161, 2182),
         "closed-place"),
        (interpolation, (23, 116, 121, 121), "jet-pivot"),
        (triangular, ((5, 25),)*5, "jet-image"),
        (root_ranges, ((87, 7), (258, 15), (390, 21), (330, 35), (43, 66), (1, 131)),
         "worst-arity"),
        (induction_base, (128, 131, 40, 649756471), "cap-maximum"),
        (power_slices, ((2, 2, 4, 4, 2), (3, 2, 4, 4, 4),
                        (2, 4, 16, 8, 4), (3, 4, 16, 8, 8)), "short-block"),
        (crt, ((0, 4, 2, 3, 1, 5), (0, 4, 3, 1)), "idempotent"),
    )


def alter_last(item):
    if isinstance(item, tuple):
        return item[:-1] + (alter_last(item[-1]),)
    return item + 1


def data_checks():
    witness = {}
    obligations = {}
    mutations = {}
    for evaluate, record, label in certificates():
        name = evaluate.__name__
        witness[name] = record
        answer = evaluate()
        obligations[name] = lambda w, n=name, a=answer: w[n] == a
    for evaluate, record, label in certificates():
        name = evaluate.__name__
        mutations[label] = name, {**witness, name: alter_last(record)}
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for name, check in obligations.items():
        require(check(witness) is True, name)
        print("PASS", name, witness[name])
    for label, (target, changed) in mutations.items():
        require(target in obligations, label)
        for name, check in obligations.items():
            require(check(changed) is (name != target), label)
        print("PASS targeted", label, target)
    print("PASS", len(obligations), "obligations", len(mutations), "isolated mutations")


if __name__ == "__main__":
    main()
