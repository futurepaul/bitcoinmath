"""Small exact witnesses for the six loops. Python standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product


@cache
def tree_trial():
    # Nodes 1..31 have inorder locations equal to their indices.
    levels = defaultdict(list)
    for v in range(1, 32):
        levels[5 - (v & -v).bit_length()].append(v)
    order = sum((levels[k] for k in range(5)), [])
    paths = dict(zip(order, (bin(v)[3:] for v in range(1, 32))))
    neighbors = defaultdict(set)
    for a in paths.values():
        # Every lower root is reached by one turn and a straight run.
        lower = [a]
        for lead, tail in (("0", "1"), ("1", "0")):
            lower.extend(a + lead + tail * j for j in range(4 - len(a)))
        for b in lower:
            union = {v for v, p in paths.items()
                     if p in (a, a + "0", a + "1", b, b + "0", b + "1")}
            for v in union:
                neighbors[v].update(union.difference({v}))
    colors = {}
    books = Counter()
    amplitude = {}
    for v in order:
        used = {colors[w] for w in neighbors[v] if w in colors}
        colors[v] = min(set(range(32)).difference(used))
        key = (len(paths[v]), colors[v])
        root = v & -v
        amplitude[v] = -root if books[key] > 0 else root
        books[key] += amplitude[v]
    totals = []
    # V(z) has ones in the first z positions. Compute its squared folded
    # norm directly, sweeping unit edges instead of pairing jumps.
    for x, t in product(range(33), repeat=2):
        lo, hi = sorted((x, t))
        active = [v for v in order if lo <= v < hi]
        exact = sum((v & -v) ** 2 * abs(x - v) for v in active)
        folded = 0
        for edge in range(lo, hi):
            block = Counter()
            for v in active:
                block[colors[v]] += amplitude[v] * (int(edge < x) - int(edge < v))
            folded += sum(coef ** 2 for coef in block.values())
        totals.append((exact, folded - exact))
    return (tuple(colors.values()), sum(map(len, neighbors.values())),
            tuple(amplitude[v] for v in order), len(totals),
            sum(s for s, d in totals), sum(d for s, d in totals),
            sum(abs(d) for s, d in totals),
            max(Q(abs(d), max(s, 1)) for s, d in totals))


@cache
def inverse_trial():
    points = (0, 1, 4, 6, 11)
    slopes = (0, 2, 3, 7, 10)
    widths = [b - a for a, b in zip(points, points[1:])]
    primitive = [0]
    for width, slope in zip(widths, slopes):
        primitive.append(primitive[-1] + width * slope)
    direct = []
    dual = []
    for i, j in product(range(5), repeat=2):
        direct.append(primitive[i] - primitive[j] - slopes[j] * (points[i] - points[j]))
        dual.append(sum(length * abs(slopes[j] - slopes[k])
                        for k, length in enumerate(widths) if (k < i) != (k < j)))
    # Full strip area and best single rectangle in each finite diagram.
    diagram = []
    for h in range(1, 10):
        heights = [2 ** i for i in range(1, h + 1)]
        widths = [Q(1, value) for value in heights]
        diagram.append((sum(a * b for a, b in zip(heights, widths)),
                        max(a * sum(widths[i:]) for i, a in enumerate(heights))))
    return tuple(primitive), tuple(direct), tuple(dual), tuple(diagram)


@cache
def cone_trial():
    rows = list(product((0, 1), repeat=3))
    rays = set()
    for a, b in combinations(rows, 2):
        cross = tuple(a[i - 2] * b[i - 1] - b[i - 2] * a[i - 1] for i in range(3))
        for sign in (-1, 1):
            v = tuple(sign * x for x in cross)
            if any(v) and all(sum(i * j for i, j in zip(row, v)) >= 0 for row in rows):
                rays.add(v)
    columns = list(permutations((1, 3, 9)))
    matrix = [[sum(i * j for i, j in zip(row, col)) for col in columns] for row in rows]
    # Mix the three binary ray columns using the corresponding weights.
    mix = []
    for row in rows:
        for col in columns:
            mix.append(sum(sum(u * v for u, v in zip(row, ray)) ** 2 *
                           sum(u * v for u, v in zip(col, ray)) for ray in rays))
    ratio = Q(matrix[1][0] * matrix[4][-1], matrix[1][-1] * matrix[4][0])
    return (tuple(sorted(rays)), tuple(sorted(Counter(mix).items())),
            mix == sum(matrix, []), ratio)


@cache
def graded_trial():
    # On this alphabet the identity polynomial suffices on the leading
    # spectrum. The trace approximation squares all signed layers.
    words = list(product((0, 1), repeat=4))
    base = 2 ** 128
    weights = (base ** 3, base ** 2, base, 1)
    totals = Counter()
    traces = [0, 0, 0, 0]
    norms = [0, 0, 0, 0]
    count = Counter()
    pairs = []
    for x, y in product(words, repeat=2):
        last = 0
        z = []
        for i, (a, b) in enumerate(zip(x, y)):
            mismatch = a ^ b
            entry = mismatch - last * (1 + a * b)
            last = mismatch
            z.append(entry)
            traces[i] += entry
            norms[i] += entry ** 2
        totals.update(z)
        count[next((a for a in z if a), 0)] += 1
        value = sum(w * a for w, a in zip(weights, z))
        square = sum(w * a ** 2 for w, a in zip(weights, z))
        pairs.append((value, square))
    return (tuple(traces), tuple(norms), tuple(sorted(totals.items())),
            tuple(sorted(count.items())), min(v for v, w in pairs),
            min(v for v, w in pairs if v), max(v for v, w in pairs),
            sum(v == w == 0 for v, w in pairs),
            all(100 * abs(v - w) <= v for v, w in pairs))


@cache
def frame_trial():
    # Two arrays of two bits. Frame-only distribution vs uniform mixture.
    tables = list(product((0, 1), repeat=4))
    frames = Counter()
    marks = list(product((0, 1), (2, 3)))
    for i, j in marks:
        for a, b in product((0, 1), repeat=2):
            cells = []
            for sigma in (0, 1):
                cell = [y for y in tables if (y[i] ^ a, y[j] ^ b) == (sigma, sigma)]
                cells.append(Q(sum(y[0] == y[2] for y in cell), len(cell)))
            frames[tuple(cells)] += 1
    mean = sum(sum(pair) * n for pair, n in frames.items())
    # An event fixing three specified coordinates of a much larger block.
    # Compare the observed q-moment to p^(100q/101) after clearing roots.
    L = 2 ** 20
    q = 10
    p = Q(1, 8)
    moment = Q(L - 3, L) * p ** q + Q(3, 2 * L) * (2 * p) ** q
    return (tuple(sorted(frames.items())), mean, moment * L * 8 ** q,
            moment ** 101 <= p ** (100 * q), Q(2 ** (q + 1), L), Q(q, 101))


@cache
def local_trial():
    # Odd charge at the cut of a seven-cycle. For any edge pair the
    # shorter path determines their parity. The signed density realizes it.
    strings = list(product((-1, 1), repeat=7))
    edges = list(combinations(range(7), 2))
    density = []
    for z in strings:
        density.append(1 + sum(z[i] * z[j] * (1 if j - i <= 3 else -1)
                               for i, j in edges))
    projections = Counter()
    for i, j in edges:
        for a, b in product((-1, 1), repeat=2):
            mass = sum(w for z, w in zip(strings, density) if (z[i], z[j]) == (a, b))
            projections[(a * b == (1 if j - i <= 3 else -1), mass)] += 1
    # Partition a prefix by two unrelated classes and retain the portions
    # safe on the class-specific edges. The exceptional budget is global.
    contributions = Counter()
    costs = []
    for z in strings:
        active = range(12)
        for y in active:
            part = (y % 3, y % 2)
            i, j = part[0], 4 + part[1]
            if z[i] * z[j] == (1 if j - i <= 3 else -1):
                contributions[part] += 1
        costs.append(sum(z[y % 3] * z[4 + y % 2] ==
                         (1 if 4 + y % 2 - y % 3 <= 3 else -1) for y in active))
    return (tuple(sorted(Counter(density).items())), sum(density),
            tuple(sorted(projections.items())), tuple(sorted(contributions.values())),
            sum(costs), max(costs), tuple(sorted(Counter(costs).items())),
            sum(w * n for w, n in zip(density, costs)),
            sum(n ** 2 for n in costs), sum(w ** 2 for w in density))


@cache
def powers_trial():
    # Twice each margin clears the halves before normalization.
    out = []
    for a, b in product(range(3), repeat=2):
        weights = [(1 + 2 * d) ** (2 * a) * (1 - 2 * d) ** (2 * b)
                   for d in (i - j for i, j in product(range(5), repeat=2))]
        out.append(Q(sum(weights[::6]), sum(weights)))
    return tuple(out)


def data_checks():
    colors = (0, 1, 2, 3, 4, 3, 4, 0, 2, 5, 6, 5, 6, 0, 1,
              1, 4, 5, 6, 0, 2, 3, 7, 4, 7, 0, 1, 5, 6, 2, 3)
    amps = (16, 8, 8, 4, 4, -4, -4, 2, 2, 2, 2, -2, -2, -2, 2,
            1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1)
    slacks = (0, 2, 6, 30, 63, 0, 0, 3, 23, 53, 6, 0, 0, 8, 29,
              12, 2, 0, 0, 15, 47, 27, 20, 0, 0)
    strips = tuple((i, 2 - Q(2, 2 ** i)) for i in range(1, 10))
    rays = ((0, 0, 1), (0, 1, 0), (1, 0, 0))
    half = Q(1, 2)
    denominators = (25, 425, 17465, 425, 14265, 720585, 17465, 720585, 37812825)
    witness = {
        "jump": (colors, 274, amps, 1089, 1939608, -107876, 219260, Q(332, 1047)),
        "inverse": ((0, 0, 6, 12, 47), slacks, slacks, strips),
        "cone": (rays, tuple((i, 6) for i in (0, 1, 3, 4, 9, 10, 12, 13)), True, 81),
        "spectral": ((128, -32, -32, -32), (128, 224, 224, 224),
                     ((-2, 96), (-1, 96), (0, 512), (1, 320)), ((0, 16), (1, 240)),
                     0, 1, 2 ** 384, 16, True),
        "frame": ((((0, 0), 2), ((half, half), 12), ((1, 1), 2)),
                  16, 1050109, True, Q(1, 512), Q(10, 101)),
        "local": (((-6, 16), (-2, 42), (2, 42), (6, 14), (10, 14)), 128,
                  (((False, 0), 42), ((True, 64), 42)), (128,) * 6, 768, 10,
                  ((2, 16), (4, 32), (6, 32), (8, 32), (10, 16)), 1536, 5376, 2816),
        "powers": tuple(Q(5, d) for d in denominators),
    }
    checks = {"jump": tree_trial, "inverse": inverse_trial, "cone": cone_trial,
              "spectral": graded_trial, "frame": frame_trial,
              "local": local_trial, "powers": powers_trial}
    obligations = {key: (lambda w, name=key, f=fn: w[name] == f())
                   for key, fn in checks.items()}
    mutations = {}
    for key, record in witness.items():
        for i, item in enumerate(record):
            damaged = dict(witness)
            damaged[key] = record[:i] + (damage(item),) + record[i + 1:]
            mutations[f"{key}-field-{i}"] = (key, damaged)
    return witness, obligations, mutations


def damage(value):
    if isinstance(value, tuple):
        return (damage(value[0]),) + value[1:]
    if isinstance(value, bool):
        return not value
    return value + 1


def main():
    witness, obligations, mutations = data_checks()
    for name, fn in obligations.items():
        if fn(witness) is not True:
            raise ValueError((name, witness[name]))
        print("PASS", name)
    for label, (expected, candidate) in mutations.items():
        for name, fn in obligations.items():
            if fn(candidate) is not (name != expected):
                raise ValueError((label, name))
        print("PASS", label, expected)
    print("PASS all", len(obligations), len(mutations))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
