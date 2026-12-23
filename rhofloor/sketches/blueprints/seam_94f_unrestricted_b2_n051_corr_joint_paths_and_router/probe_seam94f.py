"""Finite exact checks for the six formula and routing loops."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import product, combinations
from math import comb
from operator import xor


def require(ok, context):
    if not ok:
        raise ValueError(context)


def bits(v, width):
    return [i for i in range(width) if v >> i & 1]


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


# Signed trees. An integer denotes a literal index. Operators 0,1
# mean xor and product, and the next bit negates the output.
def evaluate(tree, x):
    if type(tree) is int:
        return x >> tree & 1
    op, flip, left, right = tree
    a, b = evaluate(left, x), evaluate(right, x)
    return flip ^ (a & b if op else a ^ b)


def parity(xs):
    return reduce(lambda a, b: (0, 0, a, b), xs)


def dm(a, b):
    return (1, 1, (1, 1, a, (0, 1, b, 7)), (1, 1, (0, 1, a, 7), b))



def drift():
    # Literal loss and product loss by restriction for two read-once witnesses.
    # Tuple format for helper: (constant or None, leaf count, product count).
    def prune(t, i, bit):
        if type(t) is int:
            return (bit, 0, 0) if i == t else (None, 1, 0)
        op, sign, a, b = t
        z, l, s = prune(a, i, bit)
        w, m, u = prune(b, i, bit)
        if z is None and w is None:
            return None, l + m, s + u + op
        if op and (z == 0 or w == 0):
            return sign, 0, 0
        return None, l + m, s + u

    examples = [(1, 0, parity(range(3)), parity(range(3, 6))),
                (1, 0, (1, 1, 0, 1), (1, 1, 2, 3))]
    costs = []
    for tree in examples:
        _, l, s = prune(tree, -1, 0)
        sample = []
        for i in range(l):
            deltas = []
            for bit in range(2):
                _, m, u = prune(tree, i, bit)
                deltas.append((l - m, s - u))
            sample.append(tuple(sorted(deltas)))
        require(len(set(sample)) == 1, "query symmetry")
        costs.append(sample[0])
    return tuple(costs)


def check_drift(w):
    if w != (((1, 0), (1, 0)), ((1, 1), (2, 2))):
        return False
    for t in range(13):
        alpha = F(t, 12)
        expected = min(1, F(3, 2) * (1 - alpha))
        got = min(sum(l - alpha * s for l, s in row) * F(1, 2) for row in w)
        if got != expected:
            return False
        for m in range(1, 9):
            for a in range(m + 1):
                if (1 - alpha) * (2 * m + a) + 2 * alpha * (m - a) < 2 * m * got:
                    return False
    return True


def clock():
    eta = F(1, 1000)
    a = F(1, 3) - 3 * eta
    # Band invariant including the final (possibly overshooting) step.
    start, h = 1400, 1400
    # j = 8
    value = 8 - eta - a
    while value > 7 - F(1, 3) + 2 * eta:
        value -= (8 - value - eta) * F(1, h - 1)
        h -= 1
        require((8 - value - eta) * h == a * start, "band telescope")
    return h, a, start


def cover():
    # Complementary 4+4 parity supports on eight inputs.
    banks = [v for v in range(128) if v.bit_count() == 4]
    return tuple(min(sum((v & x).bit_count() >= 2 and
                         (x & ~v).bit_count() >= 2 for v in banks)
                     for x in range(256) if x.bit_count() == h)
                 for h in range(4, 9))


def ext_rank(n, terms):
    rows = []
    for v in range(1 << n):
        rows.append(reduce(xor, (1 << (v | u) for u in terms if not v & u), 0))
    return rank(rows)


def slices():
    # All independent pairs of binary equations on three disjoint pairs.
    totals = Counter()
    for a, b in combinations(range(1, 64), 2):
        cols = [(a >> i & 1) + 2 * (b >> i & 1) for i in range(6)]
        pivots = []
        touched = set()
        for i, col in enumerate(cols):
            if i // 2 in touched:
                continue
            if rank([cols[j] for j in pivots] + [col]) > len(pivots):
                pivots.append(i)
                touched.add(i // 2)
        free = [i for i in range(6) if i // 2 not in touched]
        for mask in range(1 << len(free)):
            v = sum(1 << free[i] for i in bits(mask, len(free)))
            candidates = [v | sum(1 << pivots[j] for j in bits(y, len(pivots)))
                          for y in range(1 << len(pivots))]
            sol = [z for z in candidates if not ((a & z).bit_count() & 1)
                   and not ((b & z).bit_count() & 1)]
            require(len(sol) == 1, "pivot solvability")
            require(all((sol[0] >> (2 * i) & 3) != 3 for i in touched),
                    "spoiled products")
        totals[len(free)] += 1
    base = tuple(ext_rank(2 * i, [3 << (2 * j) for j in range(i)])
                 for i in range(1, 5))
    return base, tuple(sorted(totals.items()))


def slice_ok(w):
    base, counts = w
    return (base == tuple((4 ** i - 2 ** i) // 2 for i in range(1, 5))
            and counts == ((2, 1890), (4, 63))
            and (1 - 2 * F(2, 5) ** 2) ** 5 < F(1, 5)
            and 10 ** 3 < 2 ** 10)


def path(tree, x, y):
    out = []
    while type(tree) is not int:
        op, sign, a, b = tree
        if op:
            zero = x if evaluate(tree, x) == sign else y
            direction = evaluate(a, zero)
        else:
            direction = int(evaluate(a, x) == evaluate(a, y))
        out.append((op, direction))
        tree = tree[2 + direction]
        require(evaluate(tree, x) != evaluate(tree, y), "route")
    require(x ^ y == 1 << tree, "leaf matching")
    return tuple(out)


def split_xor(a, b):
    for (gate, i), (_, j) in zip(a, b):
        if i != j:
            return gate == 0
    raise ValueError("no split")


def kw(tree, n):
    load = Counter()
    width = 0
    ys = set()
    for x in range(1 << n):
        if evaluate(tree, x):
            continue
        routes = []
        for i in range(n):
            y = x ^ (1 << i)
            if evaluate(tree, y):
                ys.add(y)
                routes.append(path(tree, x, y))
                load[routes[-1]] += 1
        width += max(j for j in range(len(routes) + 1)
                     if any(all(split_xor(a, b) for a, b in combinations(group, 2))
                            for group in combinations(routes, j)))
    energy = sum(v * v for v in load.values())
    require(energy <= width * len(ys), "joint charge")
    return sum(load.values()), len(load), width, len(ys), energy


def paths():
    # All gate choices with output signs in a balanced four-leaf tree on three bits.
    count = 0
    for ops in product(range(4), repeat=3):
        for i, j, k, l in product(range(3), repeat=4):
            gates = [(x & 1, x >> 1) for x in ops]
            tree = (*gates[0], (*gates[1], i, j), (*gates[2], k, l))
            kw(tree, 3)
            count += 1
    # Index 7 is fixed zero on these slices.
    x, y = parity((0, 1)), parity((2, 3))
    return count, kw((0, 0, x, y), 4), kw(dm(x, y), 4), kw(dm(dm(0, 1), dm(2, 3)), 4)


def storage():
    answers = set()
    for table in product(range(4), repeat=4):
        answers.add(tuple(int(table[u] == v)
                          for u, v in product(range(4), repeat=2)))
    return len(answers), {sum(row) for row in answers}


def matching(neighbors):
    # Construct an assignment for every demand set.
    used = []
    for i, j in combinations(range(8), 2):
        pool = (neighbors[i], neighbors[i], neighbors[j], neighbors[j])
        def fill(pos, taken):
            if pos == len(pool):
                return taken
            for t in bits(pool[pos] & ~taken, 5):
                found = fill(pos + 1, taken | (1 << t))
                if found:
                    return found
            return 0
        used.append(fill(0, 0))
    return len(used) == 28 and all(v.bit_count() == 4 for v in used)


def toeplitz():
    # Scaled seed-uniformity check with r=3 rows, 5 columns.
    counts = [Counter() for _ in range(7)]
    alive = 0
    for seed in range(128):
        rows = [seed >> i & 31 for i in range(3)]
        for v in range(1, 8):
            counts[v - 1][reduce(xor, (rows[i] for i in bits(v, 3)))] += 1
        alive += int(rank(rows) == 3)
    frequencies = tuple((len(c), min(c.values()), max(c.values())) for c in counts)
    return alive, frequencies


# Fourier interpolation at length 15, in the field with z^4 = z+1.
def multiply(a, b):
    out = 0
    for i in range(4):
        if b >> i & 1:
            out ^= a
        a <<= 1
        if a & 16:
            a ^= 19
    return out


times = tuple(tuple(multiply(i, j) for j in range(16)) for i in range(16))


def matmul(a, b):
    cols = list(zip(*b))
    return [[reduce(xor, (times[x][y] for x, y in zip(row, col)), 0)
             for col in cols] for row in a]


def interpolate(matrix, mark):
    # Eliminate unmarked columns from each marked column on unmarked rows.
    order = [j for j in range(15) if j not in mark] + sorted(mark)
    work = [[row[j] for j in order] for row in matrix]
    cut = 15 - len(mark)
    for i in range(cut):
        pivot = next(j for j in range(i, cut) if work[i][j])
        for row in work:
            row[i], row[pivot] = row[pivot], row[i]
        inv = times[work[i][i]].index(1)
        for row in work:
            row[i] = times[inv][row[i]]
        for j in range(15):
            if j != i:
                scale = work[i][j]
                for row in work:
                    row[j] ^= times[scale][row[i]]
    error = [[0] * 15 for _ in range(15)]
    for i in range(15):
        for j in range(cut, 15):
            error[i][order[j]] = work[i][j]
    return error


def fourier():
    powers = [1]
    for _ in range(14):
        powers.append(times[2][powers[-1]])
    require(len(set(powers)) == 15 and times[2][powers[-1]] == 1, "order")
    masks = {1, 2, 4, 8}
    f, g = [[[powers[(s * i * j) % 15] for j in range(15)]
             for i in range(15)] for s in (-1, 1)]
    e, h = (interpolate(m, masks) for m in (f, g))
    for mat in (e, h):
        for i, j in product(range(15), repeat=2):
            a = mat[i][j]
            require(not a or (i >= 11 and j in masks), "corner support")
            require(times[a][a] == mat[i][2 * j % 15], "doubling")
    weights = []
    for shift in range(15):
        def synthesize(left, right):
            scaled = [[times[u][g[shift][j]] for j, u in enumerate(row)]
                      for row in left]
            return matmul(scaled, list(zip(*right)))
        dense = synthesize(f, g)
        sparse = synthesize(e, h)
        for i, j in product(range(15), repeat=2):
            require(dense[i][j] == int((i - j) % 15 == shift), "convolution")
            require(sparse[i][j] in (0, 1), "binary descent")
            require(not sparse[i][j] or min(i, j) >= 11, "physical support")
        weights.append(sum(map(sum, sparse)))
    return tuple(weights)


def tail_counts():
    # Formal marked-tuple counts, without using repeated factors for CRT.
    d, t = 400, 10
    scale = 15 ** d
    thin = sum(comb(d, j) * 4 ** j * 11 ** (d - j)
               for j in range(d + 1) if abs(15 * j - 4 * d) > 15 * t)
    near = sum(comb(d, j) * 88 ** j * 137 ** (d - j) for j in range(8 * t + 1))
    return scale, thin, near


@lru_cache(None)
def build():
    return dict(drift=drift(), clock=clock(), cover=cover(), slices=slices(),
                paths=paths(), storage=storage(), hall=tuple(x for x in range(32)
                if x.bit_count() == 3)[:8], toeplitz=toeplitz(),
                fourier=fourier(), tail=tail_counts())


def clock_ok(z):
    h, a, n = z
    return (a == F(991, 3000) and n == 1400 and
            h * (1 + a) <= n * a < (h + 1) * (1 + a))


def cover_ok(z):
    # Count bad 4-subsets with at most one survivor, in either half.
    ref = []
    for h in range(4, 9):
        ref.append(comb(8, 4) // 2 - comb(8 - h, 4) - h * comb(8 - h, 3))
    return tuple(ref) == z


def path_ok(z):
    expected = tuple((32, l, 128 // l, 8, 1024 // l) for l in (4, 8, 16))
    return z == (4 ** 3 * 3 ** 4,) + expected


def tail_ok(z):
    size, thin, near = z
    # Independent integer recurrence for the two binomial counts.
    def count(a, b, accept):
        v = [1]
        for _ in range(400):
            v = [a * x + b * y for x, y in zip([0] + v, v + [0])]
        return sum(x for j, x in enumerate(v) if accept(j))
    return (size == 15 ** 400 and 0 < thin < size and 0 < near < size ** 2
            and thin == count(4, 11, lambda j: j <= 96 or j >= 117)
            and near == count(88, 137, lambda j: j <= 80))


def data_checks():
    witness = dict(build())
    tests = {
        "drift": check_drift,
        "clock": clock_ok,
        "cover": cover_ok,
        "slices": slice_ok,
        "paths": path_ok,
        "storage": lambda z: z == (4 ** 4, {4}),
        "hall": matching,
        "toeplitz": lambda z: z == (112, ((32, 4, 4),) * 7),
        "fourier": lambda z: z == (6, 7, 9, 9, 9, 10, 10, 12, 13, 12, 10, 7, 5, 4, 5),
        "tail": tail_ok,
    }
    obligations = {name: (lambda w, key=name, check=check: check(w[key]))
                   for name, check in tests.items()}
    mutations = {}
    def damage(label, key, value):
        mutations[label] = key, dict(witness, **{key: value})
    damage("miss-parent", "drift", (witness["drift"][0], ((1, 1), (2, 1))))
    h, a, n = witness["clock"]
    damage("early-band-exit", "clock", (h + 1, a, n))
    damage("lose-partition", "cover", (17,) + witness["cover"][1:])
    base, counts = witness["slices"]
    damage("wrong-product-rank", "slices", ((1, 6, 27, 120), counts))
    damage("omit-equation-pair", "slices", (base, ((2, 1889), (4, 63))))
    damage("merge-physical-leaves", "paths", witness["paths"][:-1] + ((32, 8, 8, 8, 64),))
    damage("omit-row", "storage", (255, {4}))
    damage("slot-collision", "hall", (7, 7) + witness["hall"][2:])
    damage("biased-seed", "toeplitz", (112, ((32, 3, 5),) * 7))
    damage("rotate-frequency", "fourier", witness["fourier"][::-1])
    size, thin, near = witness["tail"]
    damage("drop-mark", "tail", (size, thin - 1, near))
    damage("extra-support", "tail", (size, thin, near + 1))
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for name, predicate in obligations.items():
        require(predicate(witness), name)
        value = witness[name]
        print(name, tuple(x.bit_length() for x in value) if name == "tail" else value)
    for label, (target, damaged) in mutations.items():
        require(not obligations[target](damaged), label)
    print("checks", len(obligations), "negative controls", len(mutations))


if __name__ == "__main__":
    main()
