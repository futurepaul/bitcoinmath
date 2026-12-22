"""Finite checks for the six sections. All ratios and powers are exact."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache


def check(ok, tag):
    if not ok:
        raise ValueError(tag)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def exterior(n, terms):
    rows = []
    for i in range(1 << n):
        v = 0
        for a in terms:
            if not i & a:
                v ^= 1 << (i | a)
        rows.append(v)
    return rank(rows)


def bias_checks():
    # All nonempty homogeneous top parts in four variables.
    hist = Counter()
    for degree in range(1, 5):
        layer = [i for i in range(16) if i.bit_count() == degree]
        lower = [i for i in range(16) if i.bit_count() < degree]
        evaluations = [sum(1 << x for x in range(16) if x & i == i)
                       for i in range(16)]
        perturb = [0]
        for i in lower:
            perturb += [x ^ evaluations[i] for x in perturb]
        for mask in range(1, 1 << len(layer)):
            terms = [i for j, i in enumerate(layer) if mask >> j & 1]
            lead = 0
            for i in terms:
                lead ^= evaluations[i]
            r = exterior(4, terms)
            for h in perturb:
                wt = (lead ^ h).bit_count()
                check(r <= min(wt, 16 - wt), "top part")
                hist[r] += 1
    check(sum(hist.values()) == 65534, "all nonconstants")
    return tuple(sorted(hist.items()))


def rotations():
    # Scaled-down geometric slice. Retain all first indices at Q slots.
    g, r, step, rem = 29, 4, 9, 3
    n = (r + 12) * g + rem
    gap = n - (r + 5) * g
    kept = set(range(0, g - step + 1, step))
    counts = []
    for slots in ((0, 1, 3), (0, 1)):
        free = {j + i for j in kept for i in slots}
        free.update(range(4 * g, 5 * g))
        dead = {j % n for j in range(-gap, 5 * g)} - free
        blocks = [(i,) for i in (0, 1, 3)]
        blocks.extend(range(i * g, (i + 1) * g) for i in range(5, 5 + r))
        hist = Counter()
        for j in range(n):
            loss = sum(all((i + j) % n in dead for i in block)
                       for block in blocks)
            if j in kept:
                check(loss == 3 - len(slots), "selected rotations")
            else:
                check(loss >= 2, "discarded rotations")
            hist[loss] += 1
        counts.append(tuple(sorted(hist.items())))
    for p in (29, 31):
        check(pow(2, p - 1, p * p) != 1 and pow(2, p - 1, p) == 1,
              "extension")
    return tuple(counts)


def exp_price(x):
    # ln(128) is smaller than the proved constant 5.
    return F(128, x * (1 - x))


def potential_grid():
    total = 0
    for i, j, l, r in product(range(1, 9), repeat=4):
        x, y = F(i, 9), F(j, 9)
        q = l + r - max((1 - x) * r, (1 - y) * l)
        left = (exp_price(x) * l) ** (9 * l) * (exp_price(y) * r) ** (9 * r)
        right = exp_price(x * y) ** int(9 * q) * (l + r) ** (9 * (l + r))
        check(left >= right, "entropy charge")
        total += 1
    return total


# Nodes are (kind, left, right). Negative kinds complement their output.
@lru_cache(None)
def full(tree):
    if isinstance(tree, int):
        return F(1, 2), F(1), False
    op, a, b = tree
    x, l, _ = full(a)
    y, r, _ = full(b)
    swap = False
    if abs(op) == 1:
        p, cost = x + y - 2 * x * y, l + r
    else:
        p = x * y
        swap = r + y * l < l + x * r
        cost = min(l + x * r, r + y * l)
    return (p if op > 0 else 1 - p), cost, swap


@lru_cache(None)
def schedule(tree, z):
    cost = full(tree)[1]
    if z < 1:
        return cost, None
    if isinstance(tree, int):
        return F(0), ()
    op, a, b = tree
    l, r = full(a)[1], full(b)[1]
    parts = (z, z) if abs(op) == 1 else (z * F(l, l + r), z * F(r, l + r))
    trial = schedule(a, parts[0])[0] + schedule(b, parts[1])[0]
    if trial >= cost:
        return cost, None
    return trial, parts


def simulate(tree, z, assignment):
    # Return true bit, number queried, formal degree bound.
    parts = schedule(tree, z)[1]
    if isinstance(tree, int):
        return assignment >> tree & 1, int(parts is None), int(parts is not None)
    op, a, b = tree
    if parts is None:
        if full(tree)[2]:
            a, b = b, a
        parts = (F(0), F(0))
        x, l, da = simulate(a, parts[0], assignment)
        if not x and abs(op) == 2:
            return int(op < 0), l, 0
    else:
        x, l, da = simulate(a, parts[0], assignment)
    y, r, db = simulate(b, parts[1], assignment)
    if abs(op) == 1:
        return (x ^ y) ^ int(op < 0), l + r, max(da, db)
    return (x & y) ^ int(op < 0), l + r, da + db


def trials():
    check(schedule(0, F(1)) == (F(0), ()), "unit leaf free")
    check(schedule(0, F(1, 2)) == (F(1), None), "fractional leaf paid")
    out = []
    for i, j in product((-2, 1, 2), repeat=2):
        tree = (2, (i, 0, (2, 1, 2)), (j, (-2, 3, 4), (1, 5, (2, 6, 7))))
        p, q, _ = full(tree)
        for z in map(F, range(9)):
            rows = [simulate(tree, z, x) for x in range(256)]
            ones, cost, deg = map(tuple, zip(*rows))
            check(sum(ones) == 256 * p, "transcript bit")
            check(sum(cost) == 256 * schedule(tree, z)[0], "transcript price")
            check(max(deg) <= z, "transcript degree")
            out.append((sum(cost), max(deg), sum(ones)))
    return tuple(map(sum, zip(*out)))


def fields(table):
    return tuple((table >> j & 1) + 2 * (table >> (4 + j) & 1)
                 for j in range(4))


def router():
    sig = [fields(t) for t in range(256)]
    hits = 0
    for t, row in enumerate(sig):
        for a, chunk, seed, color in product(range(2), range(2), range(8), range(2)):
            offset = 4 * a + 2 * chunk
            direct = ((t >> offset & 3) & (seed >> color)).bit_count() & 1
            mask = (seed >> color & 3) << (2 * chunk)
            ans = sum((mask >> j & 1) * (v >> a & 1) for j, v in enumerate(row)) & 1
            check(ans == direct, "lookup routing")
            hits += ans
    # Every subset has maximal entropy. Also test parity advantage.
    for subset in range(16):
        counts = Counter()
        for row in sig:
            key = tuple(v for i, v in enumerate(row) if subset >> i & 1)
            counts[key] += 1
        check(len(counts) == 4 ** subset.bit_count(), "independent support")
        check(set(counts.values()) == {4 ** (4 - subset.bit_count())}, "uniform")
        for support in range(16):
            delta = Counter()
            for row in sig:
                key = tuple(v for i, v in enumerate(row) if subset >> i & 1)
                parity = sum(v & 1 for i, v in enumerate(row) if support >> i & 1) & 1
                delta[key] += 1 - 2 * parity
            adv = F(sum(map(abs, delta.values())), 256)
            check(adv == int(support & subset == support), "advantage")
    return hits


def stairs(groups):
    p = len(groups)
    base = p // 2
    orderings = list(permutations(groups))
    values = []
    for a, b in product(range(base), repeat=2):
        depth = (a + b) % base
        tc = 0
        for row in orderings:
            before = row[:depth]
            r = rank(before)
            pair = row[depth:depth + 2]
            tc += sum(rank(before + (x,)) - r for x in pair)
            tc -= rank(before + pair) - r
        values.append(F(tc, len(orderings)))
    heights = [F(sum(rank(row[:i + 1]) - rank(row[:i]) for row in orderings),
                 len(orderings)) for i in range(base + 1)]
    check(sum(values) == base * (heights[0] - heights[-1]), "Latin sum")
    return tuple(values)


def prices(l, r, mul):
    a, b = l
    c, d = r
    if mul:
        return min(a, c), b + d
    return min(a + c, b + d), min(a + d, b + c)


def bands():
    count = 0
    for a, b, c, d in product(range(1, 7), repeat=4):
        for mul in (False, True):
            result = prices((a, b), (c, d), mul)
            drop = a + b + c + d - sum(result)
            target = max(a, c) if mul else max(abs(a - b), abs(c - d))
            check(drop == target, "drop")
            if mul:
                check(drop >= min(result), "cut price")
            count += 1
    w = (2, 1)
    charges = []
    for j in range(1, 10):
        parent = prices(w, w, True)
        check(parent == (2, 1 << j), "cap prices")
        charges.append((2 * sum(w) - sum(parent)) * (1024 >> j))
        w = parent
    return count, tuple(charges)


def widgets():
    count = 0
    for b in range(2):
        for word in range(1 << 12):
            result = 0
            for side in range(2):
                cap = 1
                for i in range(6):
                    x = word >> (6 * side + i) & 1
                    gate = x | (x ^ b ^ side)
                    check(gate == (x | (b ^ side)), "shared bit")
                    cap &= gate
                result ^= cap
            live = word >> (6 * b) & 63
            check(result == int(live != 63), "surviving cap")
            count += result
    return count


def data_checks():
    witness = dict(terms=(3, 12, 48), prices=(2, 8), fields=(1, 2, 4, 8),
                   costs=(F(1, 4), F(3, 2)), slots=(0, 1, 3), growth=(2, 5))
    tests = {
        "rank": lambda w: exterior(6, w["terms"]) == 28,
        "drop": lambda w: prices((2, 4), (2, 4), True) == w["prices"],
        "support": lambda w: rank(w["fields"]) == 4,
        "evaluation": lambda w: full((2, 0, 1))[:2] == w["costs"],
        "spacing": lambda w: len({a - b for a, b in combinations(w["slots"], 2)}) == 3,
        "amplification": lambda w: (1 - 2 * F(2, 5) ** w["growth"][0]) ** w["growth"][1] < F(1, 5)
    }
    damaged = {
        "overlap": ("rank", dict(witness, terms=(3, 12, 24))),
        "lost passing cost": ("drop", dict(witness, prices=(2, 4))),
        "duplicate field": ("support", dict(witness, fields=(1, 2, 4, 4))),
        "always evaluate": ("evaluation", dict(witness, costs=(F(1, 4), 2))),
        "repeated gap": ("spacing", dict(witness, slots=(0, 1, 2))),
        "short sum": ("amplification", dict(witness, growth=(2, 4)))
    }
    return witness, tests, damaged


def main():
    witness, tests, _ = data_checks()
    for name, test in tests.items():
        check(test(witness), name)
    print("rank histogram", bias_checks())
    print("rotation losses", rotations())
    print("potential grid", potential_grid(), "transcripts", trials())
    print("router ones", router())
    print("stairs", stairs((1, 2, 4, 8)), stairs((1, 1, 2, 2)), stairs((1, 2, 3, 4, 5, 6)))
    print("prices and bands", bands(), "widget ones", widgets())


if __name__ == "__main__":
    main()
