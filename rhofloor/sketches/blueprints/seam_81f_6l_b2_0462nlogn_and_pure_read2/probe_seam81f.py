"""Finite checks for deletion, conditional variance and cubic lifting."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def same(observed, expected):
    if observed != expected:
        raise RuntimeError((observed, expected))


# Trees are literals (variable, phase) or (gate, left, right, phase).
def trees(names):
    if len(names) == 1:
        for sign in range(2):
            yield names[0], sign
        return
    for k in range(1, len(names)):
        for a, b in product(trees(names[:k]), trees(names[k:])):
            if len(a) == 2 and a[0] in names[k:]:
                continue
            if len(b) == 2 and b[0] in names[:k]:
                continue
            if len(set(names)) == 1:
                continue
            for op in "AOX":
                yield op, a, b, 0


def size(t):
    if type(t) is int:
        return 0, 0
    if len(t) == 2:
        return 1, 0
    op, a, b, _ = t
    i, j = size(a)
    k, l = size(b)
    return i + k, j + l + (op != "X")


def thin(t, i, bit):
    if type(t) is int:
        return t
    if len(t) == 2:
        return bit ^ t[1] if i == t[0] else t
    op, a, b, sign = t
    u, w = thin(a, i, bit), thin(b, i, bit)
    if type(w) is int:
        w, u = u, w
    if type(u) is int:
        if op == "A" and not u or op == "O" and u:
            return u ^ sign
        sign ^= u if op == "X" else 0
        if type(w) is int:
            return w ^ sign
        return w[:-1] + (w[-1] ^ sign,)
    return op, u, w, sign


def deletion():
    count = tight = total = 0
    for names in ((0, 1, 2, 3), (0, 1, 0, 2), (0, 1, 0, 1)):
        for tree in trees(names):
            l, m = size(tree)
            leaf = nonlinear = 0
            for i in sorted(set(names)):
                for value in range(2):
                    a, b = size(thin(tree, i, value))
                    leaf += l - a
                    nonlinear += m - b
            slack = 3 * (leaf - 2 * l) - nonlinear
            check(slack >= 0, "deletion drift")
            count += 1
            tight += int(slack == 0 and m > 0)
            total += slack
    witness = ("O", ("A", (0, 0), (1, 0), 0), ("A", (2, 0), (3, 0), 0), 0)
    losses = [size(thin(witness, i, b)) for i in range(4) for b in range(2)]
    same(losses, [(2, 1), (3, 2)] * 4)
    return count, tight, total


def fixed_tree():
    # All restrictions of a selector block on three bits.
    tables = []
    for z in range(128):
        tab = 0
        for x in range(8):
            bit = sum((z >> (i - 1)) & 1 for i in range(1, 8) if x & i == i) % 2
            tab |= bit << x
        tables.append(tab)
    same(len(set(tables)), 128)
    # Unique unary slots on the two leaves and the stem of one AND.
    family = set()
    for left, right, stem in product(range(4), repeat=3):
        t = 0
        for x in range(4):
            a = (left >> (x & 1)) & 1
            b = (right >> (x >> 1)) & 1
            t |= ((stem >> (a & b)) & 1) << x
        family.add(t)
    same(set(range(16)) - family, {6, 9})
    return len(tables), sum(tables), len(family)


def variance():
    # a and b encode means in half units on one private external bit
    # and one shared bit. The two private external bits are disjoint.
    grid = [a for a in product(range(3), repeat=4) if 4 <= sum(a) <= 7]
    count = equality = negative = strict = score = 0
    for a, b in product(grid, repeat=2):
        x, y = sum(a), sum(b)
        sa = 4 * sum(i * i for i in a) - x * x
        sb = 4 * sum(i * i for i in b) - y * y
        means = [a[i] * b[j] + a[i + 1] * b[j + 1]
                 for i, j in product((0, 2), repeat=2)]
        z = sum(means)
        variance_z = 4 * sum(i * i for i in means) - z * z
        g = (x * x + sa) * (y * y + sb) - (x * y) ** 2
        delta = g * z * (32 - z) - variance_z * x * y * (64 - x * y)
        check(delta >= 0, "conditional variance contraction")
        count += 1
        equality += int(delta == 0)
        negative += int(2 * z < x * y)
        score += delta
        u = max(Q(sa, x * (8 - x)), Q(sb, y * (8 - y)))
        if 0 < u < 1:
            check(g < u * x * y * (64 - x * y), "interior contraction")
            strict += 1
    return count, equality, negative, strict, score


def sensitivity():
    biases = (Q(2, 5), Q(1, 3), Q(3, 4), Q(1, 2))
    def values(x):
        a, b, c, d = x
        left = (a & b) | c
        right = (b | d) & (1 ^ c)
        return left, right, left & right

    directed = [0, 0]
    second = mean = charge = 0
    for x in product(range(2), repeat=4):
        mass = 1
        for bit, p in zip(x, biases):
            mass *= p if bit else 1 - p
        a, b, f = values(x)
        scores = [0, 0, 0]
        for i, p in enumerate(biases):
            y = x[:i] + (x[i] ^ 1,) + x[i + 1:]
            for j, (old, new) in enumerate(zip(values(x), values(y))):
                scores[j] += (old ^ new) * (1 - p if x[i] else p)
        w = scores[2]
        if f:
            check(w <= scores[0] + scores[1], "directed AND")
        directed[f] += mass * w
        charge += mass * a * b * (scores[0] + scores[1])
        second += mass * w * w
        mean += mass * f
    same(directed[0], directed[1])
    return mean, directed[0], second, charge


def split_counts():
    d = 8
    loads = [0] * d
    for w, j in product(range(1 << d), range(d)):
        other = w ^ (1 << j)
        if w < other:
            loads[d - (w ^ other).bit_length()] += 1
    same(loads, [128] * d)
    # Squared scaling for parity and a NAND fixed point in Z[p], p^2=1-p.
    a, b = 1, 0
    for _ in range(8):
        a, b = 2 * b, 2 * (a - b)
    return sum(loads), max(loads), a, b


def multi(x):
    total = 0
    for jump in (1, 4):
        for start in range(0, 16, 4 * jump):
            bits = 1
            for j in range(3):
                value = (x >> (start + j * jump)) & ((1 << jump) - 1)
                bits &= value.bit_count() % 2
            total ^= bits
    return total


def span(basis):
    points = [0]
    for v in basis:
        points += [x ^ v for x in points]
    return points


def triple_value(fun, base, triple):
    return sum(fun(base ^ z) for z in span(triple)) % 2


def multiscale():
    flat = [mask << offset for offset in range(0, 16, 4) for mask in (10, 12)]
    same(sum(map(multi, span(flat))), 0)
    local = [mask << offset for offset in range(0, 16, 4) for mask in (9, 10, 12)]
    expected = [tuple(local[i:i + 3]) for i in range(0, 12, 3)]
    for base in (0, 73, 12345, 65535):
        same([t for t in combinations(local, 3) if triple_value(multi, base, t)], expected)
    return len(span(flat)), len(expected), multi(7), multi(273)


def coordinate_columns(n, forms, directions):
    rows = []
    for form in forms:
        for x, y in combinations(directions, 2):
            row = 0
            for i, j, k in form:
                for a, b, c in permutations((i, j, k)):
                    row ^= (((x >> a) & (y >> b)) & 1) << c
            rows.append(row)
    return [sum(((row >> u) & 1) << k for k, row in enumerate(rows))
            for u in range(n)]


def reduce_column(z, basis):
    tag = 0
    while z:
        i = z.bit_length()
        if i not in basis:
            break
        val, correction = basis[i]
        z ^= val
        tag ^= correction
    return z, tag


def lift(n, forms, t):
    fresh = list(range(n))
    reservoir, directions, centers, gaps = [], [], [], []
    for j in range(t):
        columns = coordinate_columns(n, forms, directions)
        basis = {}
        before = len(reservoir)
        for u in reservoir + fresh:
            z, correction = reduce_column(columns[u], basis)
            if z:
                basis[z.bit_length()] = z, correction ^ (1 << u)
                if u in fresh:
                    reservoir.append(u)
                    fresh.remove(u)
        gap = len(reservoir) - before
        check(gap <= len(forms) * max(0, j - 1), "rank gap")
        gaps.append(gap)
        center = fresh.pop(0)
        centers.append(center)
        residue, correction = reduce_column(columns[center], basis)
        same(residue, 0)
        directions.append((1 << center) ^ correction)
    mask = sum(1 << i for i in centers)
    same([v & mask for v in directions], [1 << i for i in centers])
    same(len(set(span(directions))), 1 << t)
    return directions, tuple(gaps)


def evaluate(form, x):
    return sum((x >> a) & (x >> b) & (x >> c) & 1 for a, b, c in form) % 2


def dense_forms():
    n, t = 26, 6
    same(n, t + 2 * comb(t - 1, 2))
    forms = [[], []]
    state = 81
    for indices in combinations(range(n), 3):
        state = (1664525 * state + 1013904223) % (1 << 32)
        for j in range(2):
            if state & (1 << (29 + j)):
                forms[j].append(indices)
    return forms


def reservoir_trial():
    forms = dense_forms()
    n, t = 26, 6
    vectors, gaps = lift(n, forms, t)
    # Compute all restricted values independently, including the dependent table.
    points = span(vectors)
    scores = []
    for base in (0, 812345):
        tables = [[evaluate(form, x ^ base) for x in points] for form in forms]
        tables.append([a ^ b for a, b in zip(*tables)])
        for values in tables:
            scores.append(sum(values))
            for i in range(t):
                for j in range(len(values)):
                    if j & (1 << i):
                        values[j] ^= values[j ^ (1 << i)]
            check(all(not v or j.bit_count() <= 2 for j, v in enumerate(values)),
                  "fixed-hole degree")
    return tuple(vectors), gaps, tuple(scores)


def sharp_lift():
    # Assign a separate pivot for every pair row through the penultimate center.
    n, t = 17, 5
    centers = [0, 1, 4, 9, 16]
    # Use fresh variables in increasing order. Place two pivots after center two,
    # four after center three and six after center four.
    forms = [[], []]
    for j in range(1, 4):
        for i in range(j):
            for e in range(2):
                forms[e].append((centers[i], centers[j], centers[j] + 1 + 2 * i + e))
    vectors, gaps = lift(n, forms, t)
    same(vectors, [1 << i for i in centers])
    same(gaps, (0, 0, 2, 4, 6))
    return sum(gaps), len(vectors)


def through_zero():
    # Exact largest zero-space histogram on four bits, modulo constants.
    masks = [i for i in range(1, 16) if i.bit_count() <= 2]
    all_spaces = {1}
    level = {1}
    for _ in range(4):
        following = set()
        for old in level:
            for v in range(1, 16):
                if old >> v & 1:
                    continue
                shifted = sum(1 << (x ^ v) for x in range(16) if old >> x & 1)
                following.add(shifted | old)
        level = following
        all_spaces.update(level)
    same(len(all_spaces), 67)
    histograms = []
    for degree in (2, 3):
        if degree == 3:
            masks.extend(i for i in range(1, 16) if i.bit_count() == 3)
        monomials = [sum(1 << x for x in range(16) if x & i == i) for i in masks]
        hist = [0] * 5
        for code in span(monomials):
            largest = max(s.bit_count() for s in all_spaces if not s & code)
            hist[largest.bit_length() - 1] += 1
        histograms.append(tuple(hist))
    return tuple(histograms)


def budgets():
    out = []
    for m in (4, 16, 64, 256):
        n = m ** 4
        t = 1
        while t + 1 + m * comb(t, 2) <= n:
            t += 1
        j = 0
        while n > j + m * comb(j, 2) + m * (3 + 2 * j):
            j += 1
        out.append((t, (t - m) // (m + 1), j))
    return tuple(out)


TESTS = dict(drift=deletion, slots=fixed_tree, contraction=variance,
             directed=sensitivity, pairs=split_counts, cubic=multiscale,
             lift=reservoir_trial, pivots=sharp_lift, flats=through_zero,
             budgets=budgets)

EXPECTED = {
    "drift": (3024, 344, 19648),
    "slots": (128, 16256, 14),
    "contraction": (2401, 27, 648, 1520, 184768544),
    "directed": (Q(1, 30), Q(121, 1800), Q(283, 1800), Q(47, 600)),
    "pairs": (1024, 128, 3328, -5376),
    "cubic": (256, 4, 1, 1),
    "lift": ((1, 2, 20, 876, 88324, 3153028), (0, 0, 2, 4, 6, 6),
             (28, 36, 32, 32, 28, 32)),
    "pivots": (12, 5),
    "flats": ((0, 168, 735, 120, 1), (0, 1563, 13335, 1485, 1)),
    "budgets": ((12, 1, 10), (91, 4, 89), (725, 10, 723), (5794, 21, 5792)),
}


def results():
    return {name: compute() for name, compute in TESTS.items()}


def edits(row, prefix):
    if type(row) is tuple:
        for i, part in enumerate(row):
            for key, replacement in edits(part, f"{prefix}.{i}"):
                yield key, row[:i] + (replacement,) + row[i + 1:]
    else:
        yield prefix, row + 1


def joint_tables(x):
    a = evaluate(((0, 1, 2), (1, 4, 7), (8, 9, 12), (4, 7, 14)), x)
    b = sum((x >> i) & (x >> (i + 1)) & 1 for i in range(0, 16, 2)) % 2
    c = sum((x >> i) & (x >> (i + 5)) & 1 for i in range(11)) % 2
    return a ^ b ^ (x & 1), a ^ c ^ ((x >> 1) & 1)


def joint_witness():
    base = 5711
    directions = []
    examined = []
    while True:
        j = len(directions)
        if 16 <= j + comb(j, 2) + 2 * (3 + 2 * j):
            break
        points = span(directions)
        pivots = sum(1 << (u.bit_length() - 1) for u in directions)
        checked = 0
        for z in range(65535, 0, -1):
            if z & pivots:
                continue
            checked += 1
            if all(joint_tables(base ^ z ^ v) == joint_tables(base) for v in points):
                directions.append(z)
                examined.append(checked)
                break
        else:
            raise RuntimeError("joint extension")
    return base, tuple(directions), tuple(examined)


def vanishes(w):
    return all(joint_tables(w["base"] ^ v) == joint_tables(w["base"])
               for v in span(w["joint"]))


def zero_cubics(w):
    vectors = w["directions"]
    for form in dense_forms():
        values = [evaluate(form, v) for v in span(vectors)]
        for a, b, c in combinations(range(len(vectors)), 3):
            if sum(values[i] for i in span((1 << a, 1 << b, 1 << c))) % 2:
                return False
    return True


def transfer(w):
    # Check both fixed-hole versions of a two-variable transfer.
    rows = w["holes"]
    return all(rows[e][x] == ((x & 1) ^ ((x >> 1) & e))
               for e in range(2) for x in range(4))


def semantic_checks(w, obligations, changes):
    base, directions, examined = joint_witness()
    w.update(base=base, joint=directions, directions=w["lift"][0],
             holes=((0, 1, 0, 1), (0, 1, 1, 0)))
    obligations.update({
        "joint-rank": lambda a: len(set(span(a["joint"]))) == 4,
        "joint-values": vanishes,
        "lift-rank": lambda a: len(set(span(a["directions"]))) == 64,
        "trilinear": zero_cubics,
        "transfer": transfer,
    })
    changes["repeat.joint"] = "joint-rank", dict(w, joint=(directions[0],) * 2)
    changes["repeat.lift"] = "lift-rank", dict(w, directions=(1,) * 6)
    for i, u in enumerate(directions):
        for k in range(16):
            altered = list(directions)
            altered[i] = u ^ (1 << k)
            candidate = dict(w, joint=tuple(altered))
            if not vanishes(candidate):
                changes[f"joint.{i}.{k}"] = "joint-values", candidate
                break
        else:
            raise RuntimeError("joint negative control")
    for i in range(6):
        altered = list(w["directions"])
        altered[i] ^= 1 << 25
        changes[f"lift-column.{i}"] = "trilinear", dict(w, directions=tuple(altered))
    for e, x in product(range(2), range(4)):
        copy = [list(row) for row in w["holes"]]
        copy[e][x] ^= 1
        changes[f"hole.{e}.{x}"] = "transfer", dict(w, holes=copy)
    return base, directions, examined


def data_checks():
    witness = results()
    obligations = {}
    changes = {}
    for name, row in witness.items():
        obligations[name] = lambda w, k=name: w[k] == EXPECTED[k]
        for key, replacement in edits(row, name):
            changes[key] = name, {**witness, name: replacement}
    semantic_checks(witness, obligations, changes)
    return witness, obligations, changes


if __name__ == "__main__":
    original, rules, samples = data_checks()
    observed = {k: original[k] for k in TESTS}
    for key, rule in rules.items():
        check(rule(original), key)
    for key, (expected, candidate) in samples.items():
        check(not rules[expected](candidate), key)
    print("data", len(samples))
    base, directions, examined = joint_witness()
    same((base, directions, examined), (5711, (65534, 32763), (2, 5)))
    check(vanishes(dict(base=base, joint=directions)), "joint table values")
    check(zero_cubics(dict(directions=observed["lift"][0])), "dense cubic")
    print("joint", base, directions, examined)
    same(observed, EXPECTED)
    for label, result in observed.items():
        print(label, result)
