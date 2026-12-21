"""Small exact checks for the six arguments. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, lcm, prod
from functools import reduce
from operator import xor


def equal(actual, expected):
    if actual != expected:
        raise ValueError((actual, expected))


def parity(x):
    return x.bit_count() % 2


def counted(bits):
    # Elementary symmetric coefficients on binary inputs.
    poly = 1
    for bit in bits:
        poly ^= (poly << 1) * bit
    return sum(p * ((poly >> p) & 1) for p in (1, 2, 4, 8))


def weight_case():
    raw = [Q(-19, 3), Q(513, 5), Q(1, 7), Q(-170, 3),
           Q(31, 5), Q(-4), Q(9, 7), Q(3)]
    cut = sum(raw[:3])
    base = lcm(*(v.denominator for v in raw))
    weights = [int(abs(v) * base) for v in raw]
    threshold = int(base * (cut - sum(v for v in raw if v < 0)))
    out = []
    for bits in product(range(2), repeat=len(raw)):
        z = [b ^ int(v < 0) for b, v in zip(bits, raw)]
        digits = [counted([bit * ((w >> i) & 1) for bit, w in zip(z, weights)])
                  for i in range(20)]
        low = high = 0
        for i in range(0, 20, 4):
            block = sum(digits[i + j] << j for j in range(4))
            low += (block % 16) << i
            high += (block // 16) << (i + 4)
        generate = low & high
        propagate = low ^ high
        word = 0
        for i in range(24):
            carry = any(((generate >> j) & 1) and
                        all((propagate >> t) & 1 for t in range(j + 1, i))
                        for j in range(i))
            word += (((propagate >> i) & 1) ^ carry) << i
        score = sum(v * b for b, v in zip(bits, raw))
        equal(word - threshold, base * (score - cut))
        out.append(int(word >= threshold))
    return tuple(out)


def residue_and_ring():
    cases = 0
    for w in range(40):
        for selected in range(w + 1):
            if abs(2 * selected - w) <= 7:
                matched = [a for a in range(40) if a % 16 == w % 16
                           and abs(2 * selected - a) <= 7]
                equal(matched, [w])
                cases += 1
    lifts = []
    for p in range(1, 7):
        row = []
        for u in range(49):
            v = sum((-2) ** (j - 1) * comb(u, j) for j in range(1, p + 2))
            row.append(v % (2 << p))
        equal(row, [x % 2 for x in range(49)])
        total = sum(row[i % len(row)] for i in range(1 << p))
        equal(total % (2 << p), total)
        lifts.append(total)
    return cases, tuple(lifts)


def mul(a, b, field=19):
    # Binary field with modulus X^4 + X + 1, or X^5 + X^2 + 1.
    degree = field.bit_length() - 1
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a >> degree:
            a ^= field
        b >>= 1
    return result


def or_counts():
    # Two parity trials, F = 4, enumerate all 1024 seeds.
    misses = [0] * 16
    for a in range(32):
        powers = [1]
        for _ in range(7):
            powers.append(mul(powers[-1], a, 37))
        for mask in range(32):
            coeff = sum(parity(x & mask) << j for j, x in enumerate(powers))
            for z in range(16):
                misses[z] += (1 - parity(z & coeff)) * (1 - parity(z & (coeff >> 4)))
    return tuple(misses)


def cw():
    # Independent coefficient expansion, including the star.
    q = 4
    star = q + 1
    terms = []
    for i in range(1, q + 1):
        terms.append((1, 1, [(0, 0), (i, 1)], [(0, 0), (i, 1)], [(0, 0), (i, 1)]))
    forms = [(0, 0)] + [(i, 2) for i in range(1, q + 1)]
    terms.append((-1, 0, forms, forms, forms))
    for scale, shift in ((1, 0), (-q, 1)):
        terms.append((scale, shift, [(0, 0)], [(0, 0)], [(0, 0), (star, 3)]))
    tensor = {}
    for scale, shift, x, y, z in terms:
        for (a, i), (b, j), (c, k) in product(x, y, z):
            key = shift + i + j + k, a, b, c
            tensor[key] = tensor.get(key, 0) + scale
    target = {(3, 0, 0, star): 1}
    for i in range(1, q + 1):
        for v in set(permutations((i, i, 0))):
            target[(3,) + v] = 1
    equal({key: v for key, v in tensor.items() if v and key[0] <= 3}, target)
    return len(target)


def routing():
    orders = set()
    for switches in product(range(2), repeat=6):
        state = list(range(4))
        for (i, j), swap in zip(((0, 1), (2, 3), (0, 2), (1, 3), (0, 1), (2, 3)),
                                switches):
            if swap:
                state[i], state[j] = state[j], state[i]
        orders.add(tuple(state))
    equal(orders, set(permutations(range(4))))
    return len(orders)


def evaluate(coeff, x):
    v = 0
    for a in reversed(coeff):
        v = mul(v, x) ^ a
    return v


def convolution(first, second):
    out = [0] * (len(first) + len(second) - 1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            out[i + j] ^= mul(a, b)
    return out


def grid():
    # Scaled split U = {0,1}, X = {0,1,2,3}. W = z^2 + z.
    coeff = ((9, 2, 7, 3), (11, 4, 6, 8))
    parent = [0] * 8
    for j in range(4):
        term = [a[j] for a in coeff]
        for _ in range(j):
            term = convolution(term, [0, 1, 1])
        for i, a in enumerate(term):
            parent[i] ^= a
    word = tuple(evaluate(parent, i) for i in range(16))
    link, rows, columns = [], [], []
    image = [mul(v, v) ^ v for v in range(0, 16, 2)]
    equal(len(set(image)), 8)
    for v, y in zip(range(0, 16, 2), image):
        direction = v if v >= 4 else 4
        row = [evaluate([evaluate(a, y) for a in coeff], x ^ (b * direction))
               for b in range(2) for x in range(4)]
        rows.extend(row[:4])
        for u in range(2):
            address = u + (4 if v >= 4 else v)
            link.append(row[address])
    for y in image:
        for x in range(4):
            columns.append(evaluate([a ^ mul(b, x) for a, b in zip(*coeff)], y))
    equal(tuple(link), word)
    equal(columns, rows)
    # Check line multiplication and the locator square identity.
    for x, y in product(range(16), repeat=2):
        value = evaluate([evaluate(a, y) for a in coeff], x)
        e = x ^ mul(y, y) ^ 3
        a, b = mul(e, value), mul(e, mul(value, value))
        equal(mul(a, a), mul(e, b))
    return word, tuple(rows)


def restriction():
    # Average over all restrictions and compare the independent density formula.
    t, b = 3, 3
    n = t * b
    masks = [sum(1 << (j * b + pos) for j, pos in enumerate(choice))
             for choice in product(range(b), repeat=t)]
    outcomes = [0] * (1 << n)
    gates = (tuple(range(-4, 5)), (1,) * n, (3, -8, 4, -2, 12, 6, 1, -5, 5))
    for mask in masks:
        for x in range(1 << n):
            outcomes[x | mask] += 1
    total = len(masks) << n
    densities = []
    for x in range(1 << n):
        d = prod(2 * ((x >> (j * b)) & 7).bit_count() for j in range(t))
        equal(outcomes[x], d)
        densities.append(Q(d, len(masks)))
    variance = sum((d - 1) ** 2 for d in densities) / (1 << n)
    equal(variance, Q(b + 1, b) ** t - 1)
    survivals = []
    for weights in gates:
        values = [int(sum(abs(w) * ((x >> j) & 1) for j, w in enumerate(weights))
                      >= sum(map(abs, weights)) // 2 + 1)
                  for x in range(1 << n)]
        live = sum(values[x | mask] - values[x & ~mask]
                   for x in range(1 << n) for mask in masks)
        law = sum(v * (d - e) for v, d, e in zip(values, outcomes, reversed(outcomes)))
        equal(live, law)
        survivals.append(Q(live, total))
    majority = sum(comb(n - t, w) for w in range(2, 5))
    equal(survivals[1], Q(majority, 1 << (n - t)))
    # Across all tables each fixed live slope has at most 2^t + 1 cuts.
    slopes = (1, 2, 4)
    patterns = set()
    for table in product(range(2), repeat=8):
        bias = sum(table)
        pattern = tuple(int(sum(w * z for w, z in zip(slopes, bits)) >= bias)
                        for bits in product(range(2), repeat=3))
        patterns.add(pattern)
    return variance, tuple(survivals), len(patterns)


def rank3(matrix):
    a = [list(row) for row in matrix]
    pivots = 0
    for col in range(len(a[0])):
        index = next((i for i in range(pivots, len(a)) if a[i][col] % 3), None)
        if index is None:
            continue
        a[pivots], a[index] = a[index], a[pivots]
        row = a[pivots]
        for i in range(pivots + 1, len(a)):
            factor = a[i][col] * row[col]
            a[i] = [(x - factor * y) % 3 for x, y in zip(a[i], row)]
        pivots += 1
    return pivots


def ranks():
    # Every one-pair function plus row/column offsets has affine mixed part.
    side = range(8)
    folded = []
    for x in side:
        row = []
        for y in side:
            score = (x * x + y + 1 + sum((i + 1) * ((x >> i) & 1) *
                     ((y >> i) & 1) for i in range(3))) % 3
            row.append(score)
        folded.append(row)
    # Mixed finite differences recover the signed one-pair coefficients.
    for x, y in product(side, repeat=2):
        delta = folded[x][y] - folded[x][0] - folded[0][y] + folded[0][0]
        equal(delta % 3, ((x & y & 1) + (x & y & 2)) % 3)
    triangular = [[int(x >= y) for y in side] for x in side]
    walsh = [[(-1) ** parity(x & y) for y in side] for x in side]
    return tuple(map(rank3, (folded, triangular, walsh)))


def ternary():
    # Work in doubled Cartesian coordinates (real, imaginary / sqrt(3)).
    for sign, residue in product((-1, 1), range(3)):
        u = int(sign == 1 and residue != 0)
        v = int(sign == -1 and residue == 0)
        w = u * (3 - 2 * residue)
        a, b = ((2, 0), (-1, 1), (-1, -1))[residue]
        equal(2 * a - 1 - 3 * sign, 6 * (v - u))
        for orientation in (-1, 1):
            equal(((1 + sign) * (a - 2), (1 + sign) * b * orientation),
                  (-6 * u, 2 * w * orientation))
    # Weighted dual norm squared of all four linear forms.
    dual = []
    for plus, minus in product(range(2), repeat=2):
        c = 3 * (plus + minus - 1)
        dual.append(Q(4 * c * c, 3) + 9 + 12 * (plus - minus) ** 2)
    slack = 1 - Q(1, 2048) - Q(231, 1000) / Q(49, 100) ** 2
    if slack <= Q(1, 32):
        raise ValueError("Markov slack")
    return tuple(dual), slack


def pair_survival():
    # Matched restrictions, measured both directly and by a union over edges.
    n, t = 4, 2
    values = []
    weights = (1, 0, 3, -1, 0, 0, 0, -2)
    touched = [bool(a or b) for a, b in zip(weights[:n], weights[n:])]
    for x in range(1 << (2 * n)):
        values.append(int(sum(abs(w) for j, w in enumerate(weights)
                              if (x >> j) & 1) >= 3))
    influence = [Q(sum(v ^ values[x ^ (1 << j)] for x, v in enumerate(values)),
                   len(values)) for j in range(2 * n)]
    equal(sum(influence), Q(sum((2 * v - 1) * (2 * x.bit_count() - 2 * n)
                                for x, v in enumerate(values)), len(values)))
    f = sum(w != 0 for w in weights)
    if sum(influence) ** 2 > f:
        raise ValueError("influence")
    direct = edges = Q(0)
    for live in combinations(range(n), t):
        mask = sum((1 << j) + (1 << (j + n)) for j in live)
        active = sum(touched[j] for j in live)
        if active >= 2:
            direct += Q(sum(values[x | mask] - values[x & ~mask]
                            for x in range(len(values))), len(values))
            edges += sum(influence[j] for j in range(2 * n) if (mask >> j) & 1)
    if direct > (1 << (2 * t)) * edges:
        raise ValueError("edge charge")
    return direct / comb(n, t), edges / comb(n, t), sum(influence)


def evidence():
    weighted = weight_case()
    word, grid_values = grid()
    return dict(weighted=(sum(weighted), sum(i * v for i, v in enumerate(weighted))),
                counts=residue_and_ring(), biases=or_counts(), tensor=cw(), routes=routing(),
                parent=word, grid=grid_values, survival=restriction(), ranks=ranks(),
                forms=ternary(), pairs=pair_survival())


def low_degree_test():
    # Recover a degree-three line from four nonzero samples.
    def inv(v):
        return next(a for a in range(1, 16) if mul(v, a) == 1)

    def line(point):
        values = [bit ^ mul(step, point) for bit, step in zip(origin, direction)]
        return reduce(xor, (mul(mul(x ^ a ^ 1, y ^ b ^ 1), z ^ c ^ 1)
                            for a, b, c in support for x, y, z in [values]), 0)

    support = ((0, 0, 1), (1, 1, 0), (1, 0, 0))
    nodes = (1, 2, 3, 4)
    weights = [reduce(mul, (mul(y, inv(x ^ y)) for y in nodes if x != y), 1)
               for x in nodes]
    failures = 0
    for origin in product(range(2), repeat=3):
        for step in range(16):
            direction = (step, step ^ 11, mul(step, step))
            recovered = reduce(xor, (mul(weight, line(x))
                                     for x, weight in zip(nodes, weights)), 0)
            failures += recovered != int(origin in support)
    linear = [[parity(x & mask) for mask in range(16)] for x in range(16)]
    distance = min(sum(u ^ v for u, v in zip(a, b))
                   for a, b in combinations(linear, 2))
    return tuple(weights), failures, distance


def designs():
    # All affine graphs on four selected abscissae in the 16-element field.
    graphs = [{(x, mul(a, x) ^ b) for x in range(4)}
              for a, b in product(range(16), repeat=2)]
    meet = [0, 0]
    for a, b in combinations(graphs, 2):
        meet[len(a.intersection(b))] += 1
    # Exact gap in a single hybrid, including fair ties.
    gaps = []
    for bit, reject0, reject1 in product(range(2), repeat=3):
        flags = (reject0, reject1)
        gap = Q(reject0 + reject1, 2) - flags[bit]
        success = Q(1, 2) if reject0 == reject1 else Q(1 - flags[bit])
        equal(success - Q(1, 2), gap)
        gaps.append(gap)
    return tuple(meet), sum(abs(v) for v in gaps)


def data_checks():
    record = evidence()
    record["extension"] = low_degree_test()
    record["hybrid"] = designs()
    checks = {
        "weighted": lambda d: d["weighted"] == (57, 8226),
        "counts": lambda d: d["counts"] == (276, (1, 2, 4, 8, 16, 31)),
        "biases": lambda d: d["biases"] == (
             1024, 272, 288, 288, 288, 288, 304, 272, 288, 288, 304, 272, 304, 272, 288, 288),
        "tensor": lambda d: d["tensor"] == 13,
        "routes": lambda d: d["routes"] == 24,
        "parent": lambda d: d["parent"] == (9, 2, 1, 8, 15, 4, 9, 8, 3, 11, 7, 3, 8, 3, 5, 10),
        "grid": lambda d: d["grid"] == (
            9, 2, 12, 7, 0, 9, 1, 8, 5, 14, 0, 11, 15, 14, 13, 12,
            15, 7, 12, 4, 9, 13, 1, 5, 5, 14, 0, 11, 0, 15, 13, 2),
        "survival": lambda d: d["survival"] == (
            Q(37, 27), (Q(43, 64), Q(25, 32), Q(187, 288)), 9),
        "ranks": lambda d: d["ranks"] == (4, 8, 8),
        "forms": lambda d: d["forms"] == ((21, 21, 21, 21), Q(26281, 702464)),
        "pairs": lambda d: d["pairs"] == (Q(3, 8), Q(5, 12), Q(5, 4)),
        "extension": lambda d: d["extension"] == ((10, 15, 11, 15), 0, 8),
        "hybrid": lambda d: d["hybrid"] == ((24960, 7680), 2),
    }
    changes = {}
    for name, item in record.items():
        damaged = record.copy()
        if isinstance(item, tuple):
            index = next(i for i, x in enumerate(item) if isinstance(x, (int, Q)))
            damaged[name] = item[:index] + (item[index] + 1,) + item[index + 1:]
        else:
            damaged[name] = item - 1
        changes["alter_" + name] = (name, damaged)
    return record, checks, changes


def main():
    record, checks, _ = data_checks()
    for name, predicate in checks.items():
        if predicate(record) is not True:
            raise ValueError((name, record[name]))
    print("seam83w exact checks", len(checks), "weighted", record["weighted"],
          "routes", record["routes"], "ranks", record["ranks"])
    print("survival", *record["survival"][1], "paired", record["pairs"][0],
          "slack", record["forms"][1])


if __name__ == "__main__":
    main()
