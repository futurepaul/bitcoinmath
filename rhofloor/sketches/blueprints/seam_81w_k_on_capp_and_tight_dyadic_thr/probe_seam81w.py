"""Finite rational replays for the six loops. Run directly or via data_checks."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from copy import deepcopy


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def masks(n):
    return range(1 << n)


def parity(a):
    return (-1) ** a.bit_count()


def sparse():
    d, q = 3, 4
    sums = [0] * (1 << d)
    counts = sums.copy()
    components = sums.copy()
    for x in product(range(q), repeat=d):
        for y in product(range(q), repeat=d):
            matches = sum((u == v) << i for i, (u, v) in enumerate(zip(x, y)))
            circuit = 1 - 2 * sum((u >= v) - (u > v) for u, v in zip(x, y))
            require((circuit < 0) == bool(matches), "raw equality")
            value = circuit + (1 if matches else 0) * F(1, 3)
            for s in masks(d):
                if matches & s == s:
                    counts[s] += 1
                    sums[s] += value
                components[s] += value * prod(q * ((matches >> i) & 1) - 1
                                              for i in range(d) if s >> i & 1)
    means = tuple(u / F(v) for u, v in zip(sums, counts))
    coeffs = tuple(F(v, q ** (2 * d)) for v in components)
    signed = sum(parity(s) * coeffs[s] for s in masks(d))
    for k in range(1, 8):
        width = 16 * k * (1 << k)
        a_inv = 16 * 3 ** k
        require(0 < k * a_inv * (1 + 2 * a_inv) ** (1 << (k - 1)) <= 1 << width,
                "net coverage")
    return means, coeffs, signed


def sparse_ok(item):
    means, coeffs, signed = item
    transform = tuple(sum(coeffs[t] for t in masks(3) if t & s == t) for s in masks(3))
    dual = sum((-1) ** s.bit_count() * 2 ** (3 - s.bit_count()) * means[s]
               for s in masks(3))
    return means == transform and signed == dual and means[-1] == F(-14, 3)


def kernels():
    vals = []
    for length in range(1, 14):
        degree = 2 * length + 1
        line = [F(1)]
        for s in range(1, length + 1):
            z = 1 - F(2 * s, length)
            a, b = F(1), z
            for _ in range(1, degree):
                a, b = b, 2 * z * b - a
            line.append(((1 - b) / (degree ** 2 * (1 - z))) ** 2)
        vals.append(tuple(line))
    for h in range(1, 10):
        for x in range(1, 2 ** h, 2):
            residues = [x % (1 << i) for i in range(h + 2, 0, -1)]
            j = max(i for i in range(len(residues)) if 4 * x <= 1 << (h + 2 - i))
            require(all(residues[i] == x for i in range(j + 1)), "initial periods")
            require(8 * x > 1 << (h + 2 - j), "decisive period")
    return tuple(vals)


def kernel_ok(lines):
    for length, line in enumerate(lines, 1):
        if len(line) != length + 1 or line[0] != 1:
            return False
        e = F(length, (2 * length + 1) ** 2)
        if sum(line[1:]) > 2 * e ** 2:
            return False
        for s, v in enumerate(line[1:], 1):
            if not 0 <= v <= (e / s) ** 2:
                return False
    return len(lines) == 13


def wires():
    n = 6
    points = tuple(masks(n))
    rows = cols = points
    trace = []
    for a, b in ((1, 9), (13, 6), (42, 37)):
        left = lambda x: (x ^ a) // 3
        right = lambda y: (y ^ b) // 3
        mid = sorted(map(left, rows))[len(rows) // 2]
        high = 2 * sum(right(y) <= mid for y in cols) >= len(cols)
        rows = tuple(x for x in rows if left(x) >= mid) if high else tuple(
            x for x in rows if left(x) <= mid)
        cols = tuple(y for y in cols if (right(y) <= mid) == high)
        require(all((left(x) >= right(y)) == high for x in rows for y in cols),
                "rectangle fix")
        trace.append((len(rows), len(cols), sum(parity(x & y) for x in rows for y in cols)))
    carry = []
    for x in points:
        for y in points:
            z = 8 * (x & y).bit_count() + 7
            carry.append(1 - 2 * ((z + 1) // 16 - z // 16))
    return trace, tuple(carry)


def wires_ok(item):
    trace, carry = item
    r = c = 64
    for i, j, corr in trace:
        if 2 * i < r or 2 * j < c or corr ** 2 > 64 * i * j:
            return False
        r, c = i, j
    return carry == tuple((-1) ** sum((x >> t & 1) * (y >> t & 1) for t in range(6))
                          for x in range(64) for y in range(64))


def emissions(rows, j):
    order = tuple(sorted(rows, key=lambda i: (points[i][j], i)))
    if len(order) == 1:
        yield 0, order
        return
    half = len(order) // 2
    yield 0, order[half:]
    for part in (order[:half], order[half:]):
        for depth, group in emissions(part, j):
            yield depth + 1, group


def features(rows, dims=()):
    if len(dims) == 3:
        yield dims, frozenset(rows)
        return
    for depth, subset in emissions(rows, len(dims)):
        yield from features(subset, (*dims, depth))


def select(rows, cuts):
    if len(cuts) == 0:
        yield (), frozenset(rows)
        return
    j = 3 - len(cuts)
    order = tuple(sorted(rows, key=lambda i: (points[i][j], i)))
    if points[order[-1]][j] < cuts[0]:
        return
    if len(rows) == 1:
        for key, subset in select(order, cuts[1:]):
            yield (0, *key), subset
        return
    half = len(rows) // 2
    below = points[order[half - 1]][j] < cuts[0]
    if not below:
        for key, subset in select(order[half:], cuts[1:]):
            yield (0, *key), subset
    for key, subset in select(order[half:] if below else order[:half], cuts):
        yield (1 + key[0], *key[1:]), subset


def orthants():
    global points
    points = tuple(((3 * i) % 7, ((i ^ 9) * 5) % 6, (i // 3) % 5) for i in range(32))
    rows = tuple(range(len(points)))
    fs = list(features(rows))
    registry = set(fs)
    used = {}
    for key, subset in fs:
        require(sum(key) <= 5 and used.get(key, set()).isdisjoint(subset), "tuple packing")
        used.setdefault(key, set()).update(subset)
    selected = set()
    z = [0] * len(fs)
    trace = []
    for i in range(0, 32, 2):
        inc = [(i in f) - (i + 1 in f) for _, f in fs]
        sign = -1 if sum(a * b for a, b in zip(z, inc)) > 0 else 1
        selected.add(i + (sign < 0))
        z = [a + sign * b for a, b in zip(z, inc)]
        trace.append((sum(a ** 2 for a in z), sum(b ** 2 for b in inc)))
    losses = []
    for cut in product(range(-1, 8), range(7), range(6)):
        records = list(select(rows, cut))
        require(registry.issuperset(records), "emission absent")
        hit = {i for i in rows if all(x >= y for x, y in zip(points[i], cut))}
        require(set().union(*(f for _, f in records)) == hit, "orthant coverage")
        require(sum(len(f) for _, f in records) == len(hit), "overcount")
        require(len(set(k for k, _ in records)) == len(records), "repeated tuple")
        loss = 2 * len(selected & hit) - len(hit)
        require(loss ** 2 <= len(records) * trace[-1][0], "orthant error")
        losses.append(abs(loss))
    return len(fs), len(used), trace, tuple(sorted(selected)), max(losses)


def orthants_ok(item):
    count, depth_count, trace, chosen, worst = item
    bound = comb(8, 3)
    old = 0
    for norm, step in trace:
        if norm > old + step or step > 2 * bound:
            return False
        old = norm
    return (len(chosen) == 16 and depth_count <= bound and count <= bound * 32
            and old <= 32 * bound and worst ** 2 <= old * bound)



def multiply(a, b):
    return tuple(x * y for x, y in zip(a, b))


def mixture(atoms, weights):
    return tuple(F(sum(multiply(vals, weights)), sum(weights)) for vals in zip(*atoms))


def mean2(vec):
    return F(sum(t ** 2 for t in vec), len(vec))


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def compress(atoms, weights, m):
    scale = 16 * m
    gram = [[sum(multiply(a, b)) * scale // len(a) for a in atoms] for b in atoms]
    total = sum(weights)
    target = [sum(multiply(row, weights)) for row in gram]
    cost = [0] * len(atoms)
    result = []
    for t in range(1, m + 1):
        values = [total * (row[i] + 2 * cost[i]) - 2 * t * target[i]
                  for i, row in enumerate(gram)]
        k = values.index(min(values))
        result.append(atoms[k])
        cost = [x + y for x, y in zip(cost, gram[k])]
    err = mean2(diff(mixture(result, [1] * m), mixture(atoms, weights)))
    require(m * err <= 2, "Gram error")
    return result, err


def powers():
    m = 11
    bits = list(product(range(2), repeat=5))
    atoms = [(1,) * len(bits), (0,) * len(bits)]
    for a, c, sign in [((1, 0, -3, 2, 1), 1, 1), ((-2, 4, 1, -4, 0), 0, -1),
                       ((2, 2, -1, 0, -1), 2, 1), ((0, 0, 3, 2, -1), 0, -1)]:
        atoms.append(tuple(sign * (sum(multiply(a, x)) >= c) for x in bits))
    weights = [3, 10, 4, 2, 1, 6]
    left, el = compress(atoms[:3], weights[:3], m)
    right, er = compress(atoms[3:], weights[3:], m)
    root, em = compress(left + right, [17] * m + [9] * m, m)
    z = mixture(atoms, weights)
    cur = [atoms[0]]
    errors = [el, er, em]
    moments = []
    residual = []
    for t in range(1, 10):
        a = [multiply(v, u) for v in cur for u in root]
        cur, err = compress(a, [1] * len(a), m)
        errors.append(err)
        approx = mixture(cur, [1] * m)
        residual.append(mean2(diff(approx, tuple(v ** t for v in z))))
        moments.append(sum(approx) / F(len(z)))
    # Normalized primitive of (4x^2-3)^4
    coeff = [F(comb(4, j) * 4 ** j * (-3) ** (4 - j), 2 * j + 1) for j in range(5)]
    poly = tuple(c / sum(coeff) for c in coeff)
    exact = sum(sum(c * x ** (2 * j + 1) for j, c in enumerate(poly)) for x in z) / len(z)
    estimate = sum(multiply(poly, moments[::2]))
    bound = sum(abs(c) for c in poly) ** 2 * max(residual)
    return tuple(errors), tuple(residual), exact, estimate, bound


def powers_ok(item):
    errors, residual, exact, estimate, bound = item
    return (all(0 <= 11 * v <= 2 for v in errors)
            and all(v <= 9 * i ** 2 * max(errors) for i, v in enumerate(residual, 1))
            and (estimate - exact) ** 2 <= bound and abs(exact) <= 1)


def read_scale():
    charges = []
    for order in range(1, 36):
        require(factorial(4 * order) <= 4 ** (4 * order) * factorial(order) ** 4,
                "factorial interpolation")
    for width in (4, 6, 8, 10):
        ell = 1 << width
        k = ell // width
        h = 0
        while 3 ** h < 1 << (ell + h):
            h += 1
        levels = [1] * (h + 1)
        for _ in range(1, k):
            acc = 1
            next_row = []
            for v in levels:
                next_row.append(acc)
                acc += v
            levels = next_row
        charges.append((ell, k, h, levels[-1]))
    return tuple(charges)


def read_ok(item):
    for ell, k, h, count in item:
        if not 2 * 3 ** (h - 1) < 1 << (ell + h) <= 3 ** h:
            return False
        if count != sum(comb(h, i) for i in range(k)):
            return False
        if count * (k - 1) ** (k - 1) > (3 * h) ** (k - 1):
            return False
    return len(item) == 4


def tilted():
    moments = []
    for probs in ((F(1, 3), F(2, 5), F(3, 4), F(4, 7), F(1, 6)),
                  (F(1), F(1, 4), F(1, 7), F(0), F(3, 5))):
        cube = list(product(range(2), repeat=len(probs)))
        mass = {x: prod(p if t else 1 - p for t, p in zip(x, probs)) for x in cube}
        tables = []
        for a, b, c, d, e in cube:
            f = ((a & b) | (c & d)) & ((1 - a) | e | b)
            g = (e & (a | c)) | ((1 - b) & d & (a | e))
            tables.append((f, g, F(2 * f - 3 * g + 1, 10)))
        values = dict(zip(cube, tables))
        require(sum(mass.values()) == 1, "product law")
        directed = [[0, 0], [0, 0]]
        ws = {}
        for x in cube:
            w = [0, 0, 0]
            comm = 0
            for i, p in enumerate(probs):
                y = tuple(t ^ (j == i) for j, t in enumerate(x))
                chance = 1 - p if x[i] else p
                for j, delta in enumerate(diff(values[x], values[y])):
                    w[j] += chance * abs(delta)
                comm += chance * (values[x][2] - values[y][2]) * parity(sum(y) >> 1)
            require(abs(comm) <= w[2], "refresh commutator")
            require(10 * w[2] <= 2 * w[0] + 3 * w[1], "overlap")
            for j in range(2):
                directed[j][values[x][j]] += mass[x] * w[j]
            ws[x] = w
        for j in range(2):
            m = tuple(sum(mass[x] * ws[x][j] ** i for x in cube) for i in range(1, 9))
            u = sum(mass[x] * values[x][j] for x in cube)
            moments.append((tuple(directed[j]), m, min(u, 1 - u)))
    return moments


def tilted_ok(item):
    for (left, right), m, u in item:
        if left != right or left + right != m[0]:
            return False
        for j in (1, 2):
            if m[j - 1] ** 4 > 16 * m[4 * j - 1] * u ** 3:
                return False
    return len(item) == 4



def flow_norm(x):
    return F(sum(v ** 2 for v in x[:4]), 2) + x[-1] ** 2


def reflect(x, open_edges):
    # Two unit-resistance paths in parallel with one external edge.
    u = F(x[0] + x[1], 2) + x[4]
    v = F(x[2] + x[3], 2) + x[4]
    a, b = (2 * u - v) / 3, (2 * v - u) / 3
    proj = (a, a, b, b, a + b)
    return tuple((2 * y - z) * (2 * t - 1) for y, z, t in zip(proj, x, open_edges))


def network():
    replay = []
    for a, b, c in product(range(2), repeat=3):
        edges = (a, b, 1 - a, c, 1)
        truth = b if a else c
        vec = (0, 0, 0, 0, 1)
        acc = (0,) * 5
        for _ in range(36):
            acc = tuple(x + y for x, y in zip(acc, vec))
            vec = reflect(vec, edges)
            require(flow_norm(vec) == 1, "resistance isometry")
        val = flow_norm(acc) / 36 ** 2
        replay.append((truth, val))
    return tuple(replay)


def network_ok(item):
    return len(item) == 8 and all(F(1, 2) <= v <= 1 if t else 0 <= v <= F(1, 256)
                                  for t, v in item)


def translated():
    global points
    points = ((0, 0, 0),) * 8
    exact = ((0, 0, 0),)
    defects = []
    for step in ((3, 0, 2), (-1, 2, 0), (1, 2, 2), (0, -1, -2), (2, -3, 1),
                 (1, 1, -1), (-3, 0, -2)):
        def extend(rows):
            return rows + tuple(tuple(x + y for x, y in zip(row, step)) for row in rows)
        exact = extend(exact)
        points = extend(points)
        fs = list(features(tuple(range(16))))
        cost = [0] * len(fs)
        kept = []
        for i in range(8):
            delta = [(i in f) - (i + 8 in f) for _, f in fs]
            flip = sum(multiply(cost, delta)) > 0
            kept.append(points[i + 8 * flip])
            cost = [x + (1 - 2 * flip) * y for x, y in zip(cost, delta)]
        cuts = product(*(sorted(set(row[k] for row in exact)) for k in range(3)))
        prior = local = current = 0
        for x, y, z in cuts:
            def eval_rows(rows):
                return F(sum(a >= x and b >= y and c >= z for a, b, c in rows), len(rows))
            truth, doubled, new = map(eval_rows, (exact, points, kept))
            prior = max(prior, abs(doubled - truth))
            local = max(local, abs(doubled - new))
            current = max(current, abs(new - truth))
        defects.append((prior, local, current))
        points = tuple(kept)
    return tuple(defects)


def translated_ok(item):
    prev = 0
    for before, cost, now in item:
        if before > prev or now > before + cost:
            return False
        prev = now
    return len(item) == 7 and prev > 0


def data_checks():
    tests = {
        "sparse": (sparse, sparse_ok), "kernel": (kernels, kernel_ok),
        "wires": (wires, wires_ok), "halving": (orthants, orthants_ok),
        "translates": (translated, translated_ok), "compression": (powers, powers_ok),
        "reads": (read_scale, read_ok), "tilt": (tilted, tilted_ok),
        "flow": (network, network_ok),
    }
    w = {name: fn() for name, (fn, _) in tests.items()}
    checks = {name: (lambda cand, key=name, rule=rule: rule(cand[key]))
              for name, (_, rule) in tests.items()}
    altered = {}

    def change(name, label, path, value):
        def replace(seq, rest):
            if not rest:
                return value
            i, *other = rest
            copied = list(seq)
            copied[i] = replace(seq[i], other)
            return type(seq)(copied)
        copy = deepcopy(w)
        copy[name] = replace(copy[name], path)
        altered[label] = (name, copy)

    change("sparse", "drop-high-component", (1, -1), 0)
    change("sparse", "wrong-dual", (2,), F(77, 25))
    change("kernel", "first-hit-lost", (2, 0), 0)
    change("kernel", "late-hit-leak", (-1, -1), F(1, 50))
    change("wires", "thin-rectangle", (0, 0, 1), 31)
    change("wires", "carry-flipped", (1, 65), 1)
    change("halving", "positive-cross", (2, 0, 0), 9)
    change("halving", "excess-depth", (1,), 57)
    change("translates", "translation-inflation", (-1, 0), 1)
    change("compression", "biased-Gram", (0, 0), F(2, 11) + F(1, 100))
    change("compression", "lost-power", (1, 0), F(1, 2))
    change("reads", "group-missed", (-1, -1), w["reads"][-1][-1] - 1)
    change("reads", "height-too-small", (0, 2), 27)
    change("tilt", "one-way-pivots", (0, 0, 0), 0)
    change("tilt", "wrong-eighth", (1, 1, 7), 0)
    change("flow", "false-cut", (0, 1), F(1, 255))
    change("flow", "true-path", (-1, 1), F(1, 3))
    return w, checks, altered


def main():
    w, checks, edits = data_checks()
    for name, test in checks.items():
        require(test(w), name)
    for case, (target, candidate) in edits.items():
        missed = next((key for key, test in checks.items() if not test(candidate)), None)
        require(missed == target, case)
    # Check the edge of the power error envelope, independently of the small replay.
    require(powers_ok(((F(1, 144),), (F(1, 16), F(1, 4)), F(1), F(0), F(1))),
            "power envelope endpoint")
    print("sparse dual", w["sparse"][2], "kernels", len(w["kernel"]))
    print("rectangles", w["wires"][0], "carry", len(w["wires"][1]))
    count, tuples, trace, kept, worst = w["halving"]
    print("features", count, tuples, "potential", trace[-1][0], "max error", F(worst, 32))
    print("translation errors", *(item[-1] for item in w["translates"]))
    print("smoother exact and compressed", *w["compression"][2:4])
    print("read stress (log S,k,H,bits)", [(l, k, h, g.bit_length()) for l, k, h, g in w["reads"]])
    print("tilted second moments", *(item[1][1] for item in w["tilt"]))
    print("flow min true", min(v for t, v in w["flow"] if t),
          "max false", max(v for t, v in w["flow"] if not t))
    print("OK", len(checks), "families", len(edits), "targeted cases")


if __name__ == "__main__":
    main()

