"""Seam 82W. Exact finite witnesses, with independent reference computations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def elementary(bits, size):
    coeff = [1] + [0] * (size - 1)
    for bit in bits:
        for j in reversed(range(1, size)):
            coeff[j] ^= bit & coeff[j - 1]
    return sum(j * coeff[j] for j in (1, 2, 4))


def residue_witness():
    hist = Counter()
    for bits in product(range(2), repeat=12):
        sample = sum(bits[::2])
        low = elementary(bits, 8)
        candidates = tuple(a for a in range(13)
                           if a % 8 == low and abs(a - 2 * sample) <= 3)
        check(low == sum(bits) % 8, "elementary residue")
        hist[sample, sum(bits), candidates] += 1
    return dict(hist)


def residue_ok(hist):
    ref = {}
    for u, v in product(range(7), repeat=2):
        w = u + v
        near = [z for z in range(max(0, 2 * u - 3), min(13, 2 * u + 4))]
        recovered = tuple(z for z in near if (z ^ w) & 7 == 0)
        if abs(u - v) < 4 and recovered != (w,):
            return False
        ref[u, w, recovered] = comb(6, u) * comb(6, v)
    return hist == ref


def batch_witness():
    # Each term has a batch-dependent row mask and column mask.
    rows = []
    for x, y in product(range(6), repeat=2):
        total = 0
        for b in range(8):
            bits = [int((i * b + x) % 7 <= i) * int((b + i * y) % 6 < 4)
                    for i in range(7)]
            for j in range(1, 5):
                total += (-2) ** (j - 1) * sum(prod(t) for t in combinations(bits, j))
        rows.append(total % 16)
    return rows


def batch_ok(rows):
    ref = []
    for x, y in product(range(6), repeat=2):
        value = 0
        for b in range(8):
            left = {i for i in range(7) if (i * b + x) % 7 <= i}
            right = {i for i in range(7) if (b + i * y) % 6 <= 3}
            value += len(left.intersection(right)) % 2
        ref.append(value)
    return rows == ref


def tensor_witness():
    # Sparse triples (index, order in the indeterminate, coefficient).
    q = 4
    unit = [(0, 0, 1)]
    factors = []
    for i in range(1, q + 1):
        form = unit + [(i, 1, 1)]
        factors.append((1, 1, form, form, form))
    long = unit + [(i, 2, 1) for i in range(1, q + 1)]
    factors.append((0, -1, long, long, long))
    star = unit + [(q + 1, 3, 1)]
    factors.extend([(0, 1, unit, unit, star), (1, -q, unit, unit, star)])
    terms = Counter()
    for shift, c, x, y, z in factors:
        for trio in product(x, y, z):
            index, degree, factor = zip(*trio)
            terms[shift + sum(degree), index] += c * prod(factor)
    return {key: v for key, v in terms.items() if v and key[0] <= 3}


def tensor_ok(terms):
    ref = {(3, (0, 0, 5)): 1}
    for i, axis in product(range(1, 5), range(3)):
        indices = [i] * 3
        indices[axis] = 0
        ref[3, tuple(indices)] = 1
    return terms == ref


def packing_witness():
    rows = []
    for a in range(1, 9):
        r = 66 * a
        blocks = comb(r, a) * comb(r - a, a)
        excluded = 2 * blocks * comb(r // 2, a) ** 2
        slots = comb(r - 2 * a, r // 2 - a)
        rows.append((excluded, slots, blocks * 64 ** (r - 2 * a)))
    return rows


def packing_bounds(r, covered):
    return 66 ** r <= covered * (r + 1) ** 2 and covered <= 66 ** r


def packing_ok(rows):
    if len(rows) != 8:
        return False
    for a, (used, total, covered) in enumerate(rows, 1):
        r = a * 66
        patterns = comb(r, 2 * a) * comb(2 * a, a)
        if used != patterns * 2 * comb(33 * a, a) ** 2:
            return False
        if total != comb(64 * a, 32 * a) or used >= total:
            return False
        if covered != patterns << (384 * a):
            return False
        if not packing_bounds(r, covered):
            return False
        top = 66 ** r
        bottom = -(-top // (r + 1) ** 2)
        for test_size, expected in ((top, True), (bottom, True), (bottom - 1, False),
                                    (top + 1, False)):
            if packing_bounds(r, test_size) != expected:
                return False
    return True


def forced_witness():
    weights = (3, 0, 5, 1, 4, 0, 7, 2, 0)
    hist = Counter()
    for live in product(range(3), range(3, 6), range(6, 9)):
        rest = [w for i, w in enumerate(weights) if i not in live]
        shift = sum(weights[i] for i in live)
        for fixed in product(range(2), repeat=6):
            score = sum(a * b for a, b in zip(rest, fixed))
            hist[score, score + shift] += 1
    return dict(hist)


def forced_ok(hist):
    # Independently force a random coordinate per block by density weighting.
    blocks = [(3, 0, 5), (1, 4, 0), (7, 2, 0)]
    lo = Counter()
    hi = Counter()
    for chunks in product(tuple(product(range(2), repeat=3)), repeat=3):
        score = sum(sum(w * x for w, x in zip(block, bits))
                    for block, bits in zip(blocks, chunks))
        hi[score] += prod(sum(bits) for bits in chunks)
        lo[score] += prod(3 - sum(bits) for bits in chunks)
    first = Counter()
    second = Counter()
    for (a, b), count in hist.items():
        if a > b:
            return False
        first[a] += count
        second[b] += count
    return first == lo and second == hi


def escapes(sample, point):
    # Columns (0,0) or (1,t). Count the indispensable columns by direction.
    nonzero = set(sample) - {0}
    return point != 0 and point not in nonzero and len(nonzero) < 2


def span_witness():
    rows = {}
    for t in range(1, 5):
        for size in range(1, 6):
            hist = Counter()
            for draw in product(range(size), repeat=t + 1):
                count = sum(escapes(draw[:j] + draw[j + 1:], y)
                            for j, y in enumerate(draw))
                hist[count, escapes(draw[:-1], draw[-1])] += 1
            rows[t, size] = dict(hist)
    return rows


def span_ok(rows):
    for (t, size), hist in rows.items():
        if sum(hist.values()) != size ** (t + 1):
            return False
        for (n, last), count in hist.items():
            if n > 2 or count <= 0 or n < int(last):
                return False
        for n in range(3):
            if (t + 1) * hist.get((n, True), 0) != n * sum(
                    hist.get((n, v), 0) for v in (False, True)):
                return False
    return len(rows) == 20


def interpolation_witness():
    table = {}
    for a in range(1, 13):
        nodes = [1] + [16 * j * j for j in range(1, a + 1)]
        table[a] = {x: prod(Q(y, y - x) for y in nodes if y != x) for x in nodes}
    return table


def interpolation_ok(table):
    for a, row in table.items():
        if len(row) != a + 1 or sum(map(abs, row.values())) >= 3:
            return False
        for j in range(a + 1):
            if sum(w * x ** j for x, w in row.items()) != int(j == 0):
                return False
    return len(table) == 12


def var(x):
    return x * (1 - x)


def mean(values):
    seq = list(values)
    return Q(sum(seq), len(seq))


def block_witness():
    # U,V,Z and private unbiased two-bit numbers. Conditional means in quarters.
    tables = [tuple(Q(x, 4) for x in numerators)
              for numerators in product(range(1, 5), repeat=4)
              if sum(numerators) in (8, 10, 12)]
    # Include blocks ignoring Z for equality in the variance bound.
    keep = [a for a in tables if a[0] <= a[1] and a[2] <= a[3]][:16]
    data = []
    for a, b in product(keep, repeat=2):
        x, y = mean(a), mean(b)
        sa = mean((u - x) ** 2 for u in a)
        sb = mean((u - y) ** 2 for u in b)
        conditional = [mean(a[2 * u + i] * b[2 * v + i] for i in range(2))
                       for u, v in product(range(2), repeat=2)]
        z = mean(conditional)
        sp = mean((w - z) ** 2 for w in conditional)
        data.append((x, y, z, sa, sb, sp))
    return data


def block_ok(rows):
    for x, y, z, sa, sb, sp in rows:
        if 2 * min(x, y) < 1 or var(z) <= 0:
            return False
        if (z - x * y) ** 2 > sa * sb:
            return False
        w = (sa * y ** 2 + sb * x ** 2 + sa * sb) / var(x * y)
        u = max(sa / var(x), sb / var(y))
        if sp > w * var(z) or w > u - u * (1 - u) * var(x) * var(y) / var(x * y):
            return False
    return len(rows) == 256


def tree(bits):
    if len(bits) == 1:
        return bits[0]
    half = len(bits) // 2
    a = tree(bits[:half])
    b = tree(bits[half:])
    return (a & (1 - b)) | ((1 - a) & b)


def influence_witness():
    data = []
    for k in (1, 2, 4):
        for bias in (Q(1, 5), Q(1, 4), Q(1, 2)):
            law = [Q(1, 2)] * k + [bias]
            masses = [Q(0), Q(0)]
            acc = Q(0)
            for point in product(range(2), repeat=len(law)):
                bit = tree(point[:k]) | point[k]
                actual = tree(point[:k])
                expected = sum(point[:k]) % 2
                check(actual == expected, f"parity of {point[:k]} expected {expected}, got {actual}")
                mass = prod(p if t else 1 - p for p, t in zip(law, point))
                acc += mass * bit
                for i, p in enumerate(law):
                    other = list(point)
                    other[i] = 1 - other[i]
                    if bit != (tree(other[:k]) | other[k]):
                        masses[bit] += mass * (p if other[i] else 1 - p)
            data.append((k, bias, acc, *masses))
    return data


def influence_ok(rows):
    for k, p, acc, i0, i1 in rows:
        if 2 * acc != 1 + p or i0 != i1:
            return False
        if 4 * i1 != k * (1 - p) + 2 * var(p):
            return False
    return len(rows) == 9


def cube_cases():
    cube = tuple(product(range(2), repeat=3))
    h = [a & (b | c) for a, b, c in cube]
    g = [(a | b) & (c | (1 - a)) for a, b, c in cube]
    score = [Q(3 * u - 2 * v, 20) for u, v in zip(h, g)]
    signs = [1 - 2 * (a ^ b ^ c) for a, b, c in cube]
    return cube, h, g, score, signs


def damping_witness():
    cube, h, g, score, f = cube_cases()
    check(h == [0, 0, 0, 0, 0, 1, 1, 1], "first formula")
    check(g == [0, 0, 1, 1, 0, 1, 0, 1], "second formula")
    check([20 * x for x in score] == [0, 0, -2, -2, 0, 1, 3, 1], "weighted score")
    traces = []
    for u in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
        for i, point in enumerate(cube):
            kernel = [prod(1 - u / 2 if a == b else u / 2
                           for a, b in zip(point, other)) for other in cube]
            check(sum(kernel) == 1, "Markov row")
            noise = sum(q * y for q, y in zip(kernel, f))
            comm = sum(q * (y - score[i]) * z
                       for q, y, z in zip(kernel, score, f))
            upper = sum(q * (3 * abs(a - h[i]) + 2 * abs(b - g[i]))
                        for q, a, b in zip(kernel, h, g)) / 20
            traces.append((u, i, noise, comm, upper))
    return traces


def damping_ok(rows):
    cube, h, g, score, f = cube_cases()
    for u, i, noise, comm, upper in rows:
        if noise != f[i] * (1 - u) ** 3 or abs(comm) > upper:
            return False
        # Recompute via the subset of refreshed coordinates.
        values = []
        for mask in range(8):
            fresh = [j for j in range(8) if ((j ^ i) & mask) == (j ^ i)]
            weight = u ** mask.bit_count() * (1 - u) ** (3 - mask.bit_count())
            values.append(weight * mean((score[j] - score[i]) * f[j] for j in fresh))
        if comm != sum(values):
            return False
        for z in (Q(-1), Q(0), Q(1), Q(3, 2)):
            rate = -2 * upper * z ** 2 + 2 * z * (abs(comm) + upper)
            if rate > 2 * upper:
                return False
    return len(rows) == 32


def protocol_witness():
    # One rectangle test. Row x indicates a set of active digit positions.
    # A sampled column kills the row iff some selected digit meets it.
    cap = 1
    census = Counter()
    for x, s, t, y in product(range(8), repeat=4):
        if x & (s | t):
            continue
        missing = (y & ~(s | t)).bit_count()
        hits = (x & y).bit_count()
        census[missing <= cap, hits] += 1
    return dict(census)


def protocol_ok(hist):
    if any(success and n > 1 for success, n in hist):
        return False
    # Coordinate independent enumeration by (training OR, unseen hit).
    one = Counter()
    for a, b, c, d in product(range(2), repeat=4):
        if a * (b + c) == 0:
            one[(1 - max(b, c)) * d, a * d] += 1
    ref = Counter()
    for triple in product(one, repeat=3):
        unseen, hits = map(sum, zip(*triple))
        ref[unseen < 2, hits] += prod(one[entry] for entry in triple)
    return hist == ref


def prefix_witness():
    # Send a basis from the entire zero set here. This isolates deterministic
    # deletion and iteration from the exchangeability test on random samples.
    cols = tuple(range(16))
    indices = tuple(range(12))
    vectors = {(j, y): (y >> (j % 4)) & 3 for j in indices for y in cols}
    rows = {}
    for x in range(16):
        coeff = [(1 - 2 * (j % 2)) * ((x >> (j // 3)) & 1) for j in indices]
        digit = {(j, y): coeff[j] * ((v & 1) - (v >> 1))
                 for (j, y), v in vectors.items()}
        for y in cols:
            active = indices
            for stage in range(2):
                selected = []
                while len(active) > 1:
                    cut = len(active) // 2
                    left, right = active[:cut], active[cut:]
                    sample = [z for z in cols if all(digit[j, z] == 0 for j in left)]
                    candidates = [j for j in left if
                                  escapes([vectors[j, z] for z in sample], vectors[j, y])]
                    if len(candidates) > 1:
                        check(any(digit[j, y] for j in left), "empty failure")
                        active = left
                    else:
                        selected.extend(candidates)
                        active = right
                selected.extend(active)
                active = tuple(selected)
                check(len(active) <= (5, 4)[stage], "prefix shrinkage")
            full = tuple(digit[j, y] for j in indices)
            first = next((j for j in active if digit[j, y]), None)
            rows[x, y] = (full, first, active)
    return rows


def prefix_ok(rows):
    for values, chosen, active in rows.values():
        hits = [j for j, d in enumerate(values) if d]
        if tuple(sorted(set(active))) != active:
            return False
        if not hits:
            if chosen is not None:
                return False
            continue
        if chosen != hits[0] or chosen not in active:
            return False
        score = 0
        for d in values:
            score = score * 4 + d
        if score * values[chosen] <= 0:
            return False
    return len(rows) == 256


def data_checks():
    table = {
        "residue": (residue_witness(), residue_ok),
        "batch": (batch_witness(), batch_ok),
        "tensor": (tensor_witness(), tensor_ok),
        "packing": (packing_witness(), packing_ok),
        "forced": (forced_witness(), forced_ok),
        "span": (span_witness(), span_ok),
        "prefix": (prefix_witness(), prefix_ok),
        "cap": (protocol_witness(), protocol_ok),
        "scalar": (interpolation_witness(), interpolation_ok),
        "contraction": (block_witness(), block_ok),
        "parity": (influence_witness(), influence_ok),
        "damping": (damping_witness(), damping_ok),
    }
    witness = {k: pair[0] for k, pair in table.items()}
    obligations = {k: (lambda w, name=k, rule=pair[1]: rule(w[name]))
                   for k, pair in table.items()}
    damage = {}

    def change(label, key, part):
        damage[label] = (key, dict(witness, **{key: part}))

    def alter(key, index, item):
        copy = witness[key].copy()
        copy[index] = item
        return copy

    change("false-carry", "residue", alter("residue", (1, 2, (2,)), 0))
    change("lost-term", "batch", alter("batch", 0, witness["batch"][0] + 1))
    change("order-leak", "tensor", alter("tensor", (2, (0, 0, 0)), 1))
    change("lost-star", "tensor", alter("tensor", (3, (0, 0, 5)), 0))
    ex, slots, capacity = witness["packing"][0]
    change("capacity", "packing", alter("packing", 0, (ex, slots, capacity - 1)))
    change("wrong-law", "forced", alter("forced", (0, 0), 2))
    change("asymmetry", "span", alter("span", (2, 3), {(1, False): 27}))
    change("rank-three", "span", alter("span", (2, 3), {(3, True): 27}))
    where = next(k for k, row in witness["prefix"].items() if row[1] is not None)
    values, first, active = witness["prefix"][where]
    short = tuple(j for j in active if j != first)
    change("delete-first", "prefix", alter("prefix", where, (values, first, short)))
    change("false-success", "cap", alter("cap", (True, 2), 1))
    order = min(witness["scalar"])
    altered_weights = witness["scalar"][order].copy()
    node = max(altered_weights)
    altered_weights[node] = -altered_weights[node]
    change("node-weight", "scalar", alter("scalar", order, altered_weights))
    block = witness["contraction"][0]
    change("variance", "contraction", alter("contraction", 0, (*block[:-1], Q(1))))
    row = witness["parity"][0]
    change("direction", "parity", alter("parity", 0, (*row[:-1], row[-1] + 1)))
    outside = (Q(1, 4), Q(3, 4), Q(3, 16), Q(0), Q(0), Q(0))
    change("low-bias", "contraction", alter("contraction", 0, outside))
    step = witness["damping"][10]
    change("commutator", "damping", alter("damping", 10, (*step[:3], Q(1), step[4])))
    change("degree", "damping", alter("damping", 10, (*step[:2], Q(2), *step[3:])))
    return witness, obligations, damage


def main():
    data, rules, changes = data_checks()
    for key, rule in rules.items():
        check(rule(data), key)
    for name, (key, damaged) in changes.items():
        check(not rules[key](damaged), name)
    print("A residues", sum(data["residue"].values()), "batch", len(data["batch"]),
          "tensor", len(data["tensor"]), "packing", len(data["packing"]),
          "forced", sum(data["forced"].values()))
    print("B span", sum(sum(row.values()) for row in data["span"].values()),
          "cap", sum(data["cap"].values()), "prefix", len(data["prefix"]), "interpolation", len(data["scalar"]))
    print("C blocks", len(data["contraction"]), "parity", len(data["parity"]),
          "damping", len(data["damping"]))
    print("PASS obligations", len(rules), "targeted", len(changes))


if __name__ == "__main__":
    main()

