"""Finite identities for the six sections of the report."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def check(condition, label):
    if not condition:
        raise SystemExit(label)


def sign(n):
    return 1 - 2 * (n & 1)


def binary_rank(rows):
    pivots = {}
    for x in rows:
        for _ in range(x.bit_length()):
            if not x:
                break
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def differential(k):
    rows = []
    for word in product(range(4), repeat=k):
        i = sum(v << (2 * j) for j, v in enumerate(word))
        rows.append((i, sum(1 << (i + (1 << (2 * j)))
                            for j, v in enumerate(word) if v == 0)))
    return [v for _, v in sorted(rows)]


def kun(n, rows):
    for row in rows:
        z = 0
        for j in range(row.bit_length()):
            if (row >> j) & 1:
                z ^= rows[j]
        if z:
            return False
    return 2 * binary_rank(rows) == 4 ** n - 2 ** n


def lattice():
    basis = ((1, 1, 1, 0), (0, 0, 0, 1), (2, 2, 0, 0), (2, 0, 2, 0))

    def derivative(a):
        return a[1] + a[2] - a[0]

    comm = []
    for mask in range(4):
        p = [sign((mask & i).bit_count()) for i in range(4)]
        for a in basis:
            comm.append(derivative([v * w for v, w in zip(a, p)])
                        - p[3] * derivative(a))
    check(sorted(comm) == [-4] * 5 + [0] * 11, "commutator")
    for k in range(1, 5):
        check(kun(k, differential(k)), "tensor differential")
    check(sum(comb(8, i) for i in range(9)) == len(differential(4)),
          "block size")


def triple_row(left, right, edges):
    return sum(1 << j for j, (a, b) in enumerate(edges)
               if (a in left and b in right) or (b in left and a in right))


def pivots():
    edges = list(combinations(range(7), 2))
    triples = list(combinations(range(7), 3))
    tests = [triple_row(s, t, edges) for s, t in combinations(triples, 2)
             if set(s).isdisjoint(t)]
    check({r.bit_count() for r in tests} == {9}, "disjoint triple rectangle")
    cross = list(product(range(4), range(4, 8)))
    other = [triple_row(s, t, cross) for s in combinations(range(4), 3)
             for t in combinations(range(4, 8), 3)]
    check((len(tests), binary_rank(tests), binary_rank(other)) == (70, 21, 16),
          "triple span")
    cells = [(0, 7)] + [(x,) for x in range(1, 7)]
    success = 0
    for u, v in product(cells, repeat=2):
        values = {(a.bit_count() + 2 * b.bit_count()) % 3
                  for a, b in product(u, v)}
        check(len(values) == 1, "constant ternary character")
        if len(u) * len(v) == 4:
            polar = sum((a & b).bit_count() for a, b in product(u, v)) % 2
            success += 4 * polar
    check(success == 4, "successful cells")
    return tests


def target2(w):
    a, b, c, d, u = w
    return sign((u == 0) + ((a + 1) & (b + 1) & (c + 1) & (d + 1) & 3).bit_count())


def dual():
    points = list(product(range(4), repeat=5))
    columns = []
    for i, j in product(range(3), range(2)):
        columns.append([sign((0 if i == 0 else x[i - 1]) + j * x[2])
                        for x in points])
    y = list(map(target2, points))
    check(F(sum(y), len(y)) == F(49, 128), "target bias")
    coeff = [sum(a * b for a, b in zip(y, z)) for z in columns]
    weights = [len(y) - a * sum(b * c for b, c in zip(row, coeff))
               for a, row in zip(y, zip(*columns))]
    check(min(weights) > 0, "positive density")
    check(all(sum(t * v * w for t, v, w in zip(y, z, weights)) == 0
              for z in columns), "weighted annihilation")
    for abc in product(range(-1, 2), repeat=3):
        errors = {x[2] & 1 for x, t in zip(points, y)
                  if t * (abc[0] + abc[1] * sign(x[0]) + abc[2] * sign(x[1])) <= 0}
        check(errors == {0, 1}, "localization")
    return min(weights), max(weights)


def closure_data():
    seen = [set(), set()]
    for a, b, c in product(range(16), repeat=3):
        parity = sum(i == 15 for i in (a, b, c)) % 2
        for j, pair in enumerate(combinations((a, b, c), 2)):
            seen[parity].add((j, pair))
    return seen


def width():
    # A letter restriction is indexed by a subset mask, including the full set.
    q = 4
    letters = range(q)
    whole = (1 << q) - 1
    weight = {x: 3 * sign(sum(x)) + x[0] * x[1] - x[2]
              for x in product(letters, repeat=3)}
    clauses = ((3, 6, 15), (12, 9, 6), (6, 15, 12), (15, 5, 3))

    def contains(masks, x):
        return all((mask >> i) & 1 for mask, i in zip(masks, x))

    lhs = abs(sum(v for x, v in weight.items()
                  if not any(contains(c, x) for c in clauses)))
    # p = 1 over 13. Scale both sides by cube volume and by 13 cubed.
    rhs = 0
    for rho in product(range(-1, q), repeat=3):
        parts = [range(1, whole + 1) if i == -1 else [1 << i] for i in rho]
        mu = max(abs(sum(v for x, v in weight.items() if contains(masks, x)))
                 for masks in product(*parts))
        rhs += mu * 12 ** (3 - rho.count(-1))
    gamma = sum(F(comb(3, j), 12 ** j) for j in (2, 3))
    check((1 - gamma) * lhs * 13 ** 3 <= rhs, "width inequality")
    check(closure_data() == [set(product(range(3), product(range(16), repeat=2)))] * 2,
          "two full closures")
    return lhs, rhs


def chunk_table(width):
    mask = (1 << width) - 1
    table = {}
    for x in product(range(mask + 1), repeat=4):
        vals = []
        for incoming in range(16):
            z = mask
            for i, v in enumerate(x):
                z &= v + ((incoming >> i) & 1)
            vals.append(z.bit_count() % 2)
        for j in range(4):
            for i in range(16):
                if (i >> j) & 1:
                    vals[i] ^= vals[i ^ (1 << j)]
        table[x] = [i for i, value in enumerate(vals) if value]
    return table


def carry():
    tables = {w: chunk_table(w) for w in (1, 2)}
    histogram = [0, 0]
    for x in product(range(8), repeat=4):
        z = 7
        for v in x:
            z &= v + 1
        ans = 0
        for start, width in ((0, 2), (2, 1)):
            key = tuple((v >> start) % (1 << width) for v in x)
            for term in tables[width][key]:
                ans ^= all((v + 1) % (1 << start) == 0
                           for i, v in enumerate(x) if (term >> i) & 1)
        check(ans == z.bit_count() % 2, "carry expansion")
        histogram[ans] += 1
    check(histogram == [3420, 676], "three columns")
    return histogram


def walk(charges):
    square = sum(i * i for i in charges)
    scale = 4 * square
    p = [{} for _ in range(1 + sum(charges))]
    p[0][0] = scale - sum(charges)
    tips = []
    i = 0
    for d in charges:
        last = 0
        for _ in range(d):
            i += 1
            p[last][i] = d if last == 0 else scale // 2
            p[i][last] = scale // 2
            last = i
        p[i][i] = scale // 2
        tips.append(i)
    return scale, p, tips


def scaled_apply(p, vector, removed):
    return [0 if i in removed else sum(v * vector[j] for j, v in row.items())
            for i, row in enumerate(p)]


def green(charges, subset):
    scale, p, tips = walk(charges)
    removed = {t for j, t in enumerate(tips) if subset & (1 << j)}
    current = [F(scale, len(removed))]
    for d, tip in zip(charges, tips):
        for j in range(1, d + 1):
            current.append(current[0] * (F(d - j, d) if tip in removed else 1))
    image = scaled_apply(p, current, removed)
    return [scale * x - y for x, y in zip(current, image)]


def kernel(charges, subset):
    scale, p, tips = walk(charges)
    removed = {t for j, t in enumerate(tips) if subset & (1 << j)}
    m = isqrt(16 * scale - 1) + 1
    initial = [1] + [0] * sum(charges)
    old = initial
    new = scaled_apply(p, old, removed)
    total = m
    for l in range(1, m):
        total = scale * total + 2 * (m - l) * new[0]
        following = [2 * a - scale * scale * b
                     for a, b in zip(scaled_apply(p, new, removed), old)]
        old, new = new, following
    return F(total, m * m * scale ** (m - 1))


def suppression(value, tips):
    return 0 <= value <= F(3, 16 * tips)


def star():
    for count in range(1, 6):
        upper = F(3, 16 * count)
        check([suppression(x, count) for x in (-upper, 0, upper, 2 * upper)]
              == [False, True, True, False], "interval endpoints")
    cases = 0
    for charges in ((1,), (1, 2, 3), (2, 1, 2, 4), (1, 1, 1, 1, 1)):
        scale, p, tips = walk(charges)
        check([sum(row.values()) for row in p] == [scale] * len(p), "Markov")
        base = kernel(charges, 0)
        check(F(2, 3) <= base <= 1, "root mass")
        ratios = [F(1)]
        for mask in range(1, 1 << len(tips)):
            check(green(charges, mask) == [scale] + [0] * sum(charges), "Green")
            ratio = kernel(charges, mask) * F(1, base)
            check(suppression(ratio, mask.bit_count()), "tip suppression")
            ratios.append(ratio)
        for a in product((-1, 0, 1), repeat=len(tips)):
            if not any(a):
                continue
            winner = next(x for x in a if x)
            for r in (1, 2):
                total = F(0)
                seen = 0
                for i, bit in enumerate(a):
                    if bit:
                        total += bit * ratios[seen] ** (2 * r)
                        seen |= 1 << i
                check(abs(total - winner) <= 2 * F(3, 16) ** (2 * r), "tail")
                cases += 1
    check(cases == 700, "signed lists")
    return cases


def cyclotomic(values):
    coeff = [0] * 4
    for exp in values:
        coeff[exp % 4] += sign(exp // 4)
    return tuple(coeff)


def cubic():
    # Mixtures of the three specified depths on four binary letters.
    inputs = list(product(range(2), repeat=4))
    cases = 0
    peaks = []
    for i, j, k in product(range(8), range(4), range(2)):
        def phase(x):
            a, b, c, d = x
            return i * a + 2 * j * b * c + 4 * k * a * c * d
        terms = [phase(x) + 4 * (sum(x) == 4) for x in inputs]
        v = cyclotomic(terms)
        a, b, c, d = v
        exact = a * a + b * b + c * c + d * d
        radical = a * b + b * c + c * d - d * a
        squared = cyclotomic(x - y for x, y in product(terms, repeat=2))
        check(squared == (exact, radical, 0, -radical), "phase autocorrelation")
        # Use a rational upper bound on the squared magnitude.
        bound = 2 * exact + 3 * abs(radical)
        check(bound <= 392, "sharp finite cubic maximum")
        peaks.append(bound)
        cases += 1
    check(cyclotomic([0] * 15 + [4]) == (14, 0, 0, 0), "constant obstruction")
    return cases, max(peaks)


def chirp(p):
    # Exponents are in units of one twelfth of a turn.
    points = list(product(range(p), repeat=2))
    unit = 12 // p

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    def phase(x):
        return 3 * sum(x) if p == 2 else -8 * dot(x, x)

    for z, w in product(points, repeat=2):
        add = tuple((a + b) % p for a, b in zip(z, w))
        check((phase(add) - phase(z) - phase(w) + unit * dot(z, w)) % 12 == 0,
              "chirp polarization")
    # Squared Fourier magnitude via the exact roots of order four or three.
    for xi in points:
        terms = [phase(z) - unit * dot(xi, z) for z in points]
        exps = [(a - b) % 12 for a, b in product(terms, repeat=2)]
        if p == 2:
            check(exps.count(0) - exps.count(6) == 4, "fourth roots")
        else:
            check(exps.count(0) - exps.count(4) == 9, "third roots")


def defects(p):
    chirp(p)
    points = list(product(range(p), repeat=2))
    counts = {st: 0 for st in product(points, repeat=2)}
    good = 0
    for (a, b), (u, v) in product(points, repeat=2):
        s = ((a + u) % p, v)
        t = ((-u) % p, (b - v) % p)
        counts[s, t] += 1
        x = s[0] * s[1]
        y = t[0] * t[1]
        error = (x + y - a * b) % p
        good += error == 0
        for c, d in points:
            exps = [((x + y) * c * d - c * z) % p for z in range(p)
                    if (error * d - z) % p == 0]
            check(exps == [a * b * c * d % p], "rank split")
    check(set(counts.values()) == {1}, "two-sided bijection")
    check(good == p ** 2 + (p ** 2 - 1) * p, "bilinear defect")
    return good


def contraction(p, n):
    return sum(all((x * y * z) % p == 0 for x, y, z in word)
               for word in product(product(range(p), repeat=3), repeat=n))


def shared_star():
    bits = range(4)
    h = [[sign((a & b).bit_count()) for b in bits] for a in bits]
    gram = [[sum(x * y for x, y in zip(r, s)) for r in h] for s in h]
    check(gram == [[4 * (i == j) for j in bits] for i in bits], "Walsh inverse")
    ceiling = []
    for x, y, z, v, a in product(bits, repeat=5):
        recovered = 0
        masked = 0
        for b in bits:
            recovered += (x == b) * h[b][y] * h[b][z] * h[b][v] * h[b][a]
            if all((b & w) == b for w in (x, y, z, v, a)):
                masked += (-2) ** b.bit_count()
        check(recovered == sign((x & (y ^ z ^ v ^ a)).bit_count()), "shared terms")
        check(masked == sign((a & x & y & z & v).bit_count()), "selector mask")
        diagonal = (gram[x][y] * gram[x][z] * gram[x][v] * gram[x][a])
        check(diagonal == 256 * (x == y == z == v == a), "five-leg extraction")
        ceiling.append(masked)
    for p in (2, 3):
        check(contraction(p, 2) == (p ** 3 - (p - 1) ** 3) ** 2, "direct sum")
    return sum(ceiling)


def data_checks():
    charges = (1, 2, 3)
    witness = {
        "boundary": differential(3),
        "pivots": pivots(),
        "projection": dual(),
        "closures": closure_data(),
        "width": width(),
        "chunks": carry(),
        "current": green(charges, 5),
        "filter": [kernel(charges, i) for i in range(8)],
        "cubic": cyclotomic([0] * 15 + [4]),
        "defect": [defects(p) for p in (2, 3)],
        "slices": [contraction(p, 2) for p in (2, 3)],
        "selector": shared_star(),
    }
    obligations = {
        "boundary": lambda w: kun(3, w["boundary"]),
        "pivots": lambda w: binary_rank(w["pivots"]) == 21,
        "projection": lambda w: w["projection"] == (464, 1584),
        "closures": lambda w: all(len(s) == 768 for s in w["closures"]),
        "width": lambda w: w["width"] == (28, 465702),
        "chunks": lambda w: w["chunks"] == [3420, 676],
        "current": lambda w: w["current"] == [56] + [0] * 6,
        "filter": lambda w: all(0 <= 16 * i.bit_count() * w["filter"][i]
                                <= 3 * w["filter"][0] for i in range(1, 8)),
        "cubic": lambda w: w["cubic"] == (14, 0, 0, 0),
        "defect": lambda w: w["defect"] == [10, 33],
        "slices": lambda w: w["slices"] == [49, 361],
        "selector": lambda w: w["selector"] == 900,
    }
    rows = witness["boundary"].copy()
    rows[0] |= 1
    altered = [s.copy() for s in witness["closures"]]
    altered[0].remove((0, (0, 0)))
    filt = witness["filter"].copy()
    filt[7] = filt[0]
    examples = (
        ("loop on initial vector", "boundary", rows),
        ("drop edge coordinate", "pivots", [x & -2 for x in witness["pivots"]]),
        ("zero minimum density", "projection", (0, 1584)),
        ("missing pattern", "closures", altered),
        ("wrong free-letter scale", "width", (28, 465703)),
        ("miss final carry", "chunks", [3421, 675]),
        ("leaking current", "current", [56, 0, 1, 0, 0, 0, 0]),
        ("ignore deletions", "filter", filt),
        ("erase constant bias", "cubic", (0, 0, 0, 0)),
        ("reuse one shift", "defect", [10, 32]),
        ("shared inputs", "slices", [56, 361]),
        ("all selectors empty", "selector", 1024),
    )
    edits = {name: (key, {**witness, key: value}) for name, key, value in examples}
    return witness, obligations, edits


def main():
    lattice()
    w, predicates, edits = data_checks()
    for name, predicate in predicates.items():
        check(predicate(w), name)
    for label, (name, altered) in edits.items():
        check([k for k, f in predicates.items() if not f(altered)] == [name], label)
    check(star() == 700, "filters")
    check(cubic() == (64, 392), "phase cases")
    print("tensor pairs, disjoint triples, localization", w["projection"])
    print("width and carry", w["width"], w["chunks"])
    print("700 filtered lists and 64 cubic mixtures")
    print("rank test and direct sum", w["defect"], w["slices"], w["selector"])
    print("targeted controls", len(edits))


if __name__ == "__main__":
    main()
