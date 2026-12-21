"""Finite exact tests for Seam 87W. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def bits(n):
    return tuple(product(range(2), repeat=n))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def batches(record):
    rows = ((-2, 4, 1, -3, 2), (1, -1, 0, 2, -1), (3, -5, -1, 2, 0),
            (0, 0, 4, -3, 1), (-1, -2, 3, 1, -4))
    cuts = (1, 0, -1, 2, -2)
    weights = (3, -7, 9, 4, -2)
    possible, observed, residuals, actual = [], [], [], []
    for x in bits(3):
        outside = [dot(row[2:], x) - c for row, c in zip(rows, cuts)]
        live = tuple(int(z + sum(min(0, v) for v in row[:2]) < 0 <=
                         z + sum(max(0, v) for v in row[:2]))
                     for z, row in zip(outside, rows))
        tables = [tuple(int(dot(a + x, row) >= c) for row, c in zip(rows, cuts))
                  for a in bits(2)]
        possible.append(live)
        observed.append(tuple(int(min(col) != max(col)) for col in zip(*tables)))
        baseline = dot(weights, tables[0])
        for values in tables:
            delta = [flag * (v - old) for flag, v, old in zip(live, values, tables[0])]
            require(sum(map(abs, delta)) <= sum(live), "sparse cap")
            residuals.append(baseline + dot(delta, weights))
            actual.append(dot(values, weights))
    record("batch extrema", possible, observed, "drop crossing", 0, (0,) * 5)
    record("signed shift", residuals, actual, "erase baseline", 4, 0)

    u = ((2, -1, 3), (-5, 2, 0))
    v = ((-7, 1, 4), (3, 1, -2))
    direct, split = [], []
    for x, y in product(bits(3), repeat=2):
        control = int(sum(x) + 2 * sum(y) >= 4)
        direct.append(sum(x[i] * y[j] * (sum(y) >= (5-sum(x))//2) * sum(a[i] * b[j] for a, b in zip(u, v))
                          for i, j in product(range(3), repeat=2)))
        total = 0
        for a, b in zip(u, v):
            left = dot(x, a)
            for j in range(abs(left).bit_length()):
                if (abs(left) >> j) & 1:
                    total += (-1 if left < 0 else 1) * (dot(y, b) << j)
        split.append(total * control)
    record("bilinear words", split, direct, "reverse sign", -1, -split[-1])


def counting(record):
    digits, division = [], []
    for w in range(82):
        digits.append(tuple(comb(w, 3**j) % 3 for j in range(5)))
        division.append(tuple(w // 3**j % 3 for j in range(5)))
    record("ternary digits", digits, division, "lose high digit", 81, digits[0])
    # Full binomial sampling. Enumerate successful compatibility intervals.
    widths = []
    for w in range(64):
        hits = 0
        for v in range(w + 1):
            if abs(3 * v - w) <= 13:
                candidates = [z for z in range(w % 27, 64, 27) if abs(3 * v - z) <= 13]
                require(candidates == [w], "residue ambiguity")
                hits += 1
        widths.append(hits)
    sizes = [min(w, (w + 13) // 3) - max(0, (w - 11) // 3) + 1 for w in range(64)]
    record("window", widths, sizes, "open endpoint", 13, sizes[13] - 1)
    moments = []
    for w in range(1, 24):
        m = sum(comb(w, v) * 2**(w - v) * (3 * v - w)**4 for v in range(w + 1))
        moments.append(F(m, 3**w))
    # One centered draw has moments 0,2,2,6.
    record("sample fourth moment", moments, [6*w + 24*comb(w, 2) for w in range(1, 24)],
           "ignore pairings", -1, 6 * 23)

    radix = 8
    decoded, totals = [], []
    for words in ((7, 7, 7), (63, 1), (511, 1), (4095, 4095, 4094), (56, 7),
                  (8, 0, 7), (453, 189, 70), (52, 39, 503)):
        raw = [sum(z // radix**j % radix for z in words) for j in range(6)]
        q, r = zip(*(divmod(z, radix) for z in raw))
        prev = (0,) + q[:-1]
        sums = [x + y for x, y in zip(r, prev)]
        b = [sum(int(sums[j] >= radix and all(u == radix - 1 for u in sums[j+1:i+1]))
                 for j in range(i + 1)) for i in range(6)]
        digits = [(z + t) % radix for z, t in zip(sums, [0] + b[:-1])]
        decoded.append(sum(z * radix**j for j, z in enumerate(digits)))
        totals.append(sum(words))
    record("carry chain", decoded, totals, "break propagation", 2, 0)

    for p in (1, 4, 7):
        col = [int(j % 3 == 1) for j in range(100)]
        diffs = []
        while col:
            diffs.append(col[0])
            col = [b - a for a, b in zip(col, col[1:])]
        ring = 3**(p + 1)
        require(all(v % ring == 0 for v in diffs[2*p+3:]), "difference tail")
        reconstructed = [sum(comb(w, j) * d for j, d in enumerate(diffs[:2*p+3])) % ring
                         for w in range(100)]
        expected = [int(w % 3 == 1) for w in range(100)]
        require(reconstructed == expected, "lift")
    record("ring lift", reconstructed, expected, "forget linear term", 1, 0)


def joint_lift(record):
    # Actual separated expansions, then integer subset sums across four batches.
    xs = bits(3)
    mod = 27
    direct, lifted = [], []
    for x, y in product(xs, repeat=2):
        total, expected = 0, 0
        for a, b in bits(2):
            terms = [(1, 1), (a, y[0]), (x[1], b), (x[2], y[1]), (x[2], y[1]),
                     (x[0], y[2]), (b, a)]
            w = 1 + a*y[0] + x[1]*b + 2*x[2]*y[1] + x[0]*y[2] + a*b
            expected += int(w % 3 == 1)
            for j, coeff in enumerate((0, 1, -2, 3, -3, 0, 9)):
                for subset in combinations(terms, j):
                    left = prod(r for r, c in subset)
                    right = prod(c for r, c in subset)
                    total += coeff * left * right
        lifted.append(total % mod)
        direct.append(expected)
    record("batch product", lifted, direct, "drop one batch", 0, lifted[0]-1)


def tensor(record):
    # Interpolate the first four coefficients on an entire small tensor basis.
    observed, desired = [], []
    q = 3
    for a, b, c in product(range(q+1), range(q+1), range(q+2)):
        def value(t):
            first = sum((int(a == 0) + t * (i == a)) * (int(b == 0) + t * (i == b))
                        * (int(c == 0) + t * (i == c)) for i in range(1, q+1))
            second = prod(int(i == 0) + t*t * (1 <= i <= q) for i in (a, b, c))
            last = (1 - q*t) * (a == b == 0) * (int(c == 0) + t**3 * (c == q+1))
            return t * first - second + last
        # The middle product actually goes through degree six. Use seven samples.
        samples = [value(t) for t in range(7)]
        coeff, basis = [F(0)] * 7, [F(1)]
        for j in range(7):
            for i, z in enumerate(basis):
                coeff[i] += samples[0] * z
            basis = [(v - j * w) / (j + 1) for v, w in zip([F(0)] + basis, basis + [F(0)])]
            samples = [v - u for u, v in zip(samples, samples[1:])]
        observed.append(tuple(coeff[:4]))
        i, j, k = sorted((a, b, c))
        present = (a == b == 0 and c == q+1) or (i == 0 and 1 <= j == k <= q)
        desired.append((0, 0, 0, int(present)))
    record("tensor coefficient", observed, desired, "drop star", q+1, (0, 0, 0, 0))


def rank(matrix, p):
    pivots = {}
    for row in matrix:
        vec = [x % p for x in row]
        for j, x in enumerate(vec):
            if x:
                if j not in pivots:
                    pivots[j] = [y * pow(x, -1, p) % p for y in vec]
                    break
                for i, y in enumerate(pivots[j]):
                    vec[i] = (vec[i] - x*y) % p
    return len(pivots)


def channels(record):
    u = ((1, 1), (1, 0), (0, 1))
    v = ((1, 0, 1), (0, 1, 1))
    matrix = [[dot(row, col) % 2 + 2 * (i == j) for j, col in enumerate(zip(*v))]
              for i, row in enumerate(u)]
    require(rank(matrix, 2) == 2, "binary rank")
    test, truth = [], []
    for x, y in product(bits(3), repeat=2):
        total = dot(x, [dot(row, y) for row in matrix])
        left = [dot(x, col) % 2 for col in zip(*u)]
        right = [dot(row, y) % 2 for row in v]
        test.append(int(dot(left, right) % 2 == 0 and total % 3 == 0))
        truth.append(int(total % 6 == 0))
    record("joint CRT", test, truth, "wrong parity", 0, 0)
    m = 5
    actual, support = [], []
    for mask in range(1 << (m+1)):
        table = [(mask >> i) & 1 for i in range(m+1)]
        actual.append(rank(([table[(x & y).bit_count()] for y in range(1 << m)]
                            for x in range(1 << m)), 3))
        coeffs = [sum(comb(j, i) * (-1)**(j-i) * table[i] for i in range(j+1))
                  for j in range(m+1)]
        support.append(sum(comb(m, j) for j, c in enumerate(coeffs) if c % 3))
    record("symmetric rank", actual, support, "collapse full rank", 1, 1)

    # All affine ternary predictors for four independent signs.
    cube = bits(4)
    errors = [sum((dot(row, x) + a - (-1)**sum(x)) % 3 != 0 for x in cube)
              for row in product(range(3), repeat=4) for a in range(3)]
    lower = sum(comb(4, j) for j in range(2))
    require(min(errors) >= lower, "parity dimension")
    record("parity obstruction", [min(errors), lower], [6, 5], "beat dimension", 0, 4)


def evaluate(values, t, p):
    # Interpolation on consecutive residues in a prime field.
    total = 0
    for j, val in enumerate(values):
        num, den = 1, 1
        for i in range(len(values)):
            if i != j:
                num *= t - i
                den *= j - i
        total += val * num * pow(den, -1, p)
    return total % p


def descent(record):
    p = 17
    # Existentially eliminate y from (x OR y) AND (NOT x OR NOT y).
    def formula(x, y):
        return (x + y - x*y) * (1 - x*y) % p

    def elimination(x):
        return (1 - (1 - formula(x, 0)) * (1 - formula(x, 1))) % p

    samples = [elimination(j) for j in range(5)]
    line = [evaluate(samples, t, p) for t in range(p)]
    record("line replies", line, [elimination(t) for t in range(p)],
           "alter internal query", 2, (line[2] + 1) % p)
    linear = [((1-t) * line[0] + t * line[1]) % p for t in range(p)]
    record("degree reduction", linear, [1] * p, "skip reduction", 2, line[2])
    collisions = []
    for j in range(5):
        fake = samples.copy()
        fake[j] += 1
        collisions.append(sum(evaluate(fake, t, p) == line[t] for t in range(p)))
    record("false line", collisions, [4] * 5, "excess roots", 0, 5)

    # Compare base-two logs of the grid, without expanding later towers.
    grid = list(range(40, 44))
    for j in range(4):
        grid.append(1 << grid[j])
    successors = [v.bit_length() - 1 for v in grid[4:]]
    record("padding recurrence", successors, grid[:4], "pad too short", 1, 40)
    selected, frontier = [], []
    for t in range(2, 18):
        schedules = [set(range(i, t+1, 2)) for i in range(t-1)]
        b = min(set(range(t)) - {min(s) for s in schedules})
        lengths = [2**(j+3) for j in range(t+1)]
        cost = lengths[b]**2 + 1
        hard = {j for j in range(t+1) if j == 0 or lengths[j]**2 < cost}
        valid = {j for j in range(t+1) if j == t or lengths[j+1]**2 >= cost}
        selected.append(tuple(hard & valid))
        frontier.append((b,))
        require(not any(s <= valid and s & hard for s in schedules), "scheduler")
    record("padding boundary", selected, frontier, "use next layer", 0, (2,))


def squares(record):
    # Denominator five for all one-bit laws. W, B and L scaled by five.
    totals = [0] * 7
    cases = [0, 0, 0]
    moments = []
    incoming_cases, outgoing_cases = [], []

    def check(chips, p):
        n = len(p)
        space = range(1 << n)
        last = len(chips) - 1
        first = [next(j for j in range(last+1) if j == last or chips[j][x])
                 for x in space]
        answer = [chips[-1][x] if j == last else j % 2 for x, j in enumerate(first)]
        prob, weight, flips, early, sens, l, b = [], [], [], [], [], [], []
        for x in space:
            w = [5 - v if x >> i & 1 else v for i, v in enumerate(p)]
            prob.append(prod(5 - v for v in w))
            weight.append(w)
            adj = [x ^ (1 << i) for i in range(n)]
            flips.append(adj)
            early.append([i for i, y in enumerate(adj) if first[y] < first[x]])
            l.append(sum(w[i] for i in early[x]))
            sens.append([sum(w[i] for i, y in enumerate(adj) if chip[x] != chip[y])
                         for chip in chips])
            b.append(sens[x][first[x]])
            changed = sum(w[i] for i, y in enumerate(adj) if answer[x] != answer[y])
            require(changed <= l[x] + b[x], "earlier flip")
            totals[answer[x]] += prob[x] * changed
        require(sum(prob) == 5**n, "product law")
        incoming = [0] * len(space)
        edges = []
        for x in space:
            bound = 0
            for i in early[x]:
                y = flips[x][i]
                j = first[y]
                mass = prob[x] * weight[x][i]
                incoming[y] += mass
                require(mass == prob[y] * weight[y][i], "reversal")
                terms = (sens[x][j], b[y], l[y])
                bound += weight[x][i] * sum(terms)
                edges.append((mass, terms))
                for h in early[x]:
                    z = flips[x][h]
                    if first[z] == j:
                        cases[0] += 1
                        require(chips[j][x] != chips[j][z], "common chip")
                    elif first[z] > j:
                        both = flips[y][h]
                        if first[both] > j:
                            cases[1] += 1
                            require(chips[j][both] != chips[j][y], "partner")
                        else:
                            cases[2] += 1
                            require(i in early[z], "reverse partner")
            require(l[x]**2 <= 2 * bound, "square bound")
            totals[2] += prob[x] * l[x]**2
            totals[3] += prob[x] * bound
        require(all(incoming[x] <= prob[x] * b[x] for x in space), "incoming")
        for r in (9, 6, 4):
            aa = dot(prob, [z**r for z in l])
            dd = dot(prob, [sum(z**r for z in row) for row in sens])
            costs = [sum(m * z[i]**(r-1) for m, z in edges) for i in range(3)]
            require(max(costs[:2]) <= dd and costs[2]**r <= dd * aa**(r-1), "edge powers")
            require(aa <= 2**(r-1) * 3**(r-2) * sum(costs), "moment")
        # Retain fourth powers for the aggregate check.
        cubes = costs
        totals[4] += aa
        totals[5] += dd
        totals[6] += sum(cubes)
        incoming_cases.append(sum(incoming))
        outgoing_cases.append(dot(prob, l))
        if n > 2:
            moments.append(tuple(cubes))

    # Exhaust all time assignments on a square, including arbitrary chip overlaps.
    for stop in product(range(4), repeat=4):
        heads = [[int(v == j) for v in stop] for j in range(3)]
        check(heads + [[0, 1, 0, 1]], (1, 3))
    for mask in range(16):
        heads = []
        for i in range(4):
            heads.append([((x ^ mask) >> i & 1) & (x >> ((i+1) % 4) & 1)
                          for x in range(16)])
        check(heads + [[x & 1 for x in range(16)]], (1, 2, 3, 4))
    coverage = all(cases) and all(totals) and all(map(sum, moments))
    require(coverage, "square coverage")
    record("directed edges", [totals[0]], [totals[1]], "delete direction", 0, 0)
    record("first stop mass", incoming_cases, outgoing_cases, "omit predecessors", -1, 0)
    record("square cases", cases, lambda counts: all(v > 0 for v in counts), "ignore earlier partner", 2, 0)
    def inequalities(values):
        square, partners, fourth, chip_sum, cubic = values
        return (0 < square <= 2 * partners and 0 < fourth <= 72 * cubic
                and max(0, cubic - 2 * chip_sum)**4 <= chip_sum * fourth**3)
    require(inequalities((2, 1, 72, 1, 1)), "closed endpoints")
    require(not inequalities((3, 1, 72, 1, 1)), "missing partner")
    require(not inequalities((2, 1, 73, 1, 1)), "excess moment")
    record("fourth powers", totals[2:], inequalities, "zero mixed charge", 4, 0)


def refresh(record):
    # Verify diagonalization and the conditional transport estimate.
    space = bits(3)
    pi = [F(1, 3), F(2, 5), F(3, 4)]
    u = F(2, 7)
    def measure(x):
        return prod(v if b else 1-v for b, v in zip(x, pi))

    def transition(x, y):
        return prod((1-u) * (a == b) + u * (v if b else 1-v)
                    for a, b, v in zip(x, y, pi))

    def chip(x):
        a, b, c = x
        return (a & b) | ((a | b) & c)

    kernel = [[transition(x, y) for y in space] for x in space]
    observed, predicted = [], []
    for mask in space:
        basis = [prod(b-v for flag, b, v in zip(mask, x, pi) if flag) for x in space]
        observed.extend(dot(row, basis) for row in kernel)
        predicted.extend(z * (1-u)**sum(mask) for z in basis)
    record("refresh spectrum", observed, predicted, "erase constant", 0, 0)
    law = [measure(x) for x in space]
    cond, sensitivity = [], []
    for x, row in zip(space, kernel):
        cond.append(sum(z for y, z in zip(space, row) if chip(x) != chip(y)))
        sensitivity.append(sum((1-v if b else v) for i, (b, v) in enumerate(zip(x, pi))
                               if chip(x) != chip(x[:i] + (1-b,) + x[i+1:])))
    lhs = dot(law, [z*z for z in cond])
    rhs = 4*u*u * dot(law, [z*z for z in sensitivity])
    require(0 < lhs <= rhs, "conditional change")
    record("transport energy", [lhs, rhs], [F(3858779, 105884100), F(2267, 11025)],
           "lose refresh square", 1, rhs / u)
    # At stationarity the two crossing directions have equal mass.
    left = sum(w*z for x, w, z in zip(space, law, cond) if chip(x))
    right = sum(w*z for x, w, z in zip(space, law, cond) if not chip(x))
    record("stationary flow", [left], [right], "drop reverse flow", 0, 0)


def data_checks():
    witness, obligations, edits = {}, {}, {}
    def record(name, observed, expected, defect, position, wrong):
        witness[name] = tuple(observed)
        if callable(expected):
            obligations[name] = lambda data: expected(data[name])
        else:
            target = tuple(expected)
            obligations[name] = lambda data: data[name] == target
        damaged = list(observed)
        damaged[position] = wrong
        edits[defect] = (name, tuple(damaged))

    for run in (batches, counting, joint_lift, tensor, channels, descent, squares, refresh):
        run(record)
    controls = {label: (key, {**witness, key: changed})
                for label, (key, changed) in edits.items()}
    return witness, obligations, controls


def main():
    witness, obligations, controls = data_checks()
    require(len(controls) == len(obligations) >= 10, "control count")
    for name, check in obligations.items():
        require(check(witness), name)
    for name, (key, changed) in controls.items():
        require([k for k, f in obligations.items() if not f(changed)] == [key], name)
    print("Seam 87W exact checks", len(obligations), "targeted", len(controls))
    print("Square cases", *witness["square cases"])
    print("Weighted square and moment totals", *witness["fourth powers"])


if __name__ == "__main__":
    main()
