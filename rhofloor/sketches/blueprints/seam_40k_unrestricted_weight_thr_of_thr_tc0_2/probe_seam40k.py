#!/usr/bin/env python3
"""Finite checks for Seam 40K. No optimization-sensitive checks or numerical solvers."""
from fractions import Fraction
from hashlib import shake_256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt


def check(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def cube(n):
    return tuple(product((0, 1), repeat=n))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sign(v):
    check(v != 0, "non-strict sign")
    return 1 if v > 0 else -1


def parity(bits):
    return (-1) ** sum(bits)


def rank(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        for i in range(r + 1, len(a)):
            ratio = Fraction(a[i][j], a[r][j])
            a[i] = [x - ratio * y for x, y in zip(a[i], a[r], strict=True)]
        r += 1
    return r


def sign_matrix(a):
    return [tuple(map(sign, row)) for row in a]


def rank_checks():
    for n in range(2, 9):
        triangular = [tuple(1 if i >= j else -1 for j in range(n)) for i in range(n)]
        witness = [[2 * i - 2 * j + 1 for j in range(n)] for i in range(n)]
        check(rank(triangular) == n and rank(witness) == 2, "comparison", n)
        check(sign_matrix(witness) == triangular, "comparison signs", n)
        # Two nonproportional sign rows exclude sign rank one.
        check(triangular[0][0] * triangular[1][1] !=
              triangular[0][1] * triangular[1][0], "minor", n)

    h = [tuple((-1) ** dot(x, y) for y in cube(2)) for x in cube(2)]
    normal = (1, 1, 1, -1)
    witness = []
    for row in h:
        aligned = [v * w for v, w in zip(row, normal, strict=True)]
        witness.append([v * aligned.count(-w) for v, w in zip(row, aligned, strict=True)])
    check(sign_matrix(witness) == h and rank(witness) == 3, "H4 rank-three witness")
    check(all(dot(row, normal) == 0 for row in witness), "null vector")
    cuts = [tuple(s * sign(2 * j - 2 * i + 1) for j in range(4))
            for s in (-1, 1) for i in range(5)]
    for order in permutations(range(4)):
        check(any(tuple(row[i] for i in order) not in cuts for row in h), "H4 order")
    for row in h:
        check(any(all(sum(c[j] != row[j] for c in triple) <= 1 for j in range(4))
                  for triple in combinations_with_replacement(cuts, 3)), "H4 mixture", row)
    print("Sign ranks verified for comparisons and H4, including the H4 error-1/3 mixtures.")


def margin_checks():
    tiny = Fraction(1, 1 << 100)
    for x, y in cube(2):
        left = int(2 * x + y >= 2)
        right = int(2 * x - y >= 2)
        score = left - right - tiny
        check(sign(score) == (1 if x * y else -1), "cancellation", x, y)
    for m in range(1, 7):
        norm = 4 * ((1 << m) - 1) + 1
        gap = min(abs(2 * (x - y) - 1) for x, y in product(range(1 << m), repeat=2))
        check(gap == 1 and Fraction(gap, norm) < Fraction(1, 2 * ((1 << m) - 1)),
              "comparison margin", m)
    for t in (2, 3):
        k = 2
        xs, ys = cube(k), cube((t - 1) * k)
        cols = [tuple(int(all(y[j::k])) for j in range(k)) for y in ys]
        h = [[(-1) ** dot(x, v) for v in cols] for x in xs]
        check(max(map(cols.count, cols)) == (2 ** (t - 1) - 1) ** k, "column count")
        for w in product((-1, 0, 1), repeat=t * k):
            order = sorted(range(len(ys)), key=lambda j: dot(w[k:], ys[j]))
            for cut in range(-2, 3):
                stats = {}
                corr = 0
                for i, x in enumerate(xs):
                    hits = sum(dot(w, x + ys[j]) >= cut for j in order)
                    offset = len(ys)
                    # Decompose the suffix from right to left in decreasing powers.
                    for level in reversed(range(len(ys).bit_length())):
                        length = 1 << level
                        if hits & length:
                            offset -= length
                            check(offset % length == 0, "dyadic alignment")
                            value = sum(h[i][j] for j in order[offset:offset + length])
                            stats[level] = stats.get(level, 0) + value
                            corr += value
                    check(offset == len(ys) - hits, "dyadic length")
                bound_sq = len(xs) ** 2 * len(ys) * max(map(cols.count, cols))
                check(all(v * v <= bound_sq for v in stats.values()), "GIP level", w)
                check(corr == sum(h[i][j] for i, x in enumerate(xs)
                                  for j, y in enumerate(ys) if dot(w, x + y) >= cut),
                      "GIP sum", w)
    print("Tiny-margin cancellation, comparison and two- and three-party dyadic sums verified.")


def restriction_checks():
    k, m = 3, 2
    a = k * m
    selections = list(product(*(range(i * m, (i + 1) * m) for i in range(k))))
    for w in product((-1, 0, 1), repeat=a):
        f = sum(bool(v) for v in w)
        for r in range(1, k + 1):
            hits = sum(sum(w[i] != 0 for i in live) >= r for live in selections)
            check(hits * m ** r <= len(selections) * f ** r, "thin tail", w, r)
        for live in selections:
            frozen = [i for i in range(a) if i not in live]
            wf = [w[i] for i in frozen]
            shifts = [dot(x, wf) for x in cube(a - k)]
            live_w = [v for v in (w[i] for i in live) if v]
            low = sum(min(0, v) for v in live_w)
            for cut in range(-2, 4):
                survivors = sum(shift + low < cut <= shift + low + len(live_w)
                                for shift in shifts)
                steps = sum(shifts.count(cut - low - j) for j in range(1, len(live_w) + 1))
                check(survivors == steps, "path", w, live, cut)
                check(steps <= len(live_w) * comb(f - len(live_w), (f - len(live_w)) // 2)
                      * (1 << (len(wf) - f + len(live_w))), "antichain", w)
    # All functions on at most two of four live variables share the degree-two span.
    points = cube(4)
    basis = [[int(all(x[i] for i in indices)) for x in points]
             for d in range(3) for indices in combinations(range(4), d)]
    check(rank(basis) == 11, "degree two")
    for i, j in combinations(range(4), 2):
        for truth in cube(4):
            row = [truth[2 * x[i] + x[j]] for x in points]
            check(rank(basis + [row]) == len(basis), "thin span", i, j, truth)
    check(8 ** 40 < (1 << 24) * 7 ** 35, "entropy bound")
    print("Thin tails, path counts, antichains and the common low-degree span verified.")


def fibers(n, addr, masks, frozen):
    """Each mask is a singleton (i,) or (i,j,orientation) with second bit u xor orientation."""
    fixed = sorted(set(range(n)) - set(addr) -
                   {i for mask in masks for i in mask[:2]})
    result = []
    for z in cube(len(addr)):
        row = []
        for u in cube(len(masks)):
            x = [0] * n
            for i, bit in zip(fixed + list(addr), frozen + z, strict=True):
                x[i] = bit
            for mask, bit in zip(masks, u, strict=True):
                x[mask[0]] = bit
                if len(mask) == 3:
                    x[mask[1]] = bit ^ mask[2]
            row.append((tuple(x), parity(u)))
        result.append(row)
    return result


def mask_checks():
    masks = [(0,), (1, 2, 1)]
    f = fibers(4, [3], masks, ())
    for w in product(range(-2, 3), repeat=4):
        annihilated = w[0] == 0 or w[1] == w[2]
        cuts = set()
        for c in range(-9, 10):
            proj = tuple(sum(s * (dot(x, w) >= c) for x, s in row) for row in f)
            cuts.add(proj)
            check(not annihilated or proj == (0, 0), "mask", w, c)
        check(len(cuts) <= 9, "cut count", w)
    # Exact depth-two circuit using one conjunction for each positive full input.
    # Keep all its top coefficients fixed as the table changes.
    inputs = cube(6)
    def target(x):
        return parity((x[2], x[3])) * (2 * x[x[5]] - 1)
    terms = [x for x in inputs if target(x) == 1]
    for table in cube(2):
        for z, row in enumerate(f):
            total = 0
            for x, s in row:
                y = table + x
                score = -1 + 2 * sum(sum(int(i == j) for i, j in zip(y, t, strict=True)) == 6
                                     for t in terms)
                check(score == target(y), "DNF realization")
                total += s * score
            check(total == 4 * (2 * table[z] - 1), "mask recovery")
    # Disjoint probes sampled without replacement. With two probes kept, each
    # coordinate exposure can be charged to the eligibility of the other one.
    for w in product((-1, 0, 1), repeat=5):
        for size in (1, 2):
            def passes(indices, orientation):
                if size == 1:
                    return bool(w[indices[0]])
                return w[indices[0]] + (-1) ** orientation * w[indices[1]] != 0
            seen, one, both, exposures = 0, 0, 0, [0] * 5
            for seq in permutations(range(5), 2 * size + 1):
                for u, v in cube(2):
                    seen += 1
                    good = passes(seq[:size], u)
                    one += good
                    if good and passes(seq[size:2 * size], v):
                        both += 1
                        for i in seq:
                            exposures[i] += 1
            check(both <= one and max(exposures) * (5 - size) <= (2 * size + 1) * one,
                  "eligibility", w, size)
            if size == 1:
                d = sum(bool(x) for x in w)
                check(both * 20 == seen * d * (d - 1), "falling factorial")
    print("Parity annihilation, exact depth-two realization and disjoint-probe charges verified.")


def matchings(vertices):
    if not vertices:
        yield ()
        return
    for j in range(1, len(vertices)):
        for rest in matchings(vertices[1:j] + vertices[j + 1:]):
            yield ((vertices[0], vertices[j]),) + rest


def matching_checks():
    # Check the target on every matching section, including an odd length.
    for n in (4, 5):
        for pairs in matchings(tuple(range(n + n % 2))):
            edges = [(i, j) for i, j in pairs if j < n]
            for settings in product(cube(2), repeat=len(edges)):
                for z in cube(len(edges)):
                    inputs = [[0] * n, [0] * n]
                    for (i, j), (side, flip), bit in zip(edges, settings, z, strict=True):
                        inputs[side][i], inputs[side][j] = bit, bit ^ flip
                        inputs[1 - side][i] = 1
                    check((-1) ** dot(*inputs) == parity(z), "matching target", n, pairs)
    n = 4
    trials = list(matchings(tuple(range(n))))
    for weights in product(product((-1, 0, 1), repeat=n), repeat=2):
        hits = sum(abs(row[i]) == abs(row[j]) for row in weights
                   for i, j in combinations(range(n), 2))
        surviving = 0
        for pairs in trials:
            ways = 1
            for i, j in pairs:
                ways *= sum(row[i] + direction * row[j] != 0
                            for row in weights for direction in (-1, 1))
            surviving += ways
        # A rational lower bound on exp(-hits/(8n)) from the tangent at zero.
        prob = Fraction(surviving, len(trials) * 4 ** (n // 2))
        check(prob <= 1 - Fraction(hits, 8 * n), "matching survival", weights, hits)
    print("Matching restrictions verified in dimensions four and five, all 6561 gate vectors at four.")



def isolation_checks():
    # Every nonempty mod-two functional on the two-dimensional cube.
    n = 2
    points = cube(n)
    d = 8 * len(points)
    h = 4 * d * (isqrt(n - 1) + 1)
    totals = [0] * (1 << len(points))
    for w in product(range(-d, d + 1), repeat=n):
        scores = [dot(x, w) for x in points]
        for subset in range(1, len(totals)):
            jumps = sorted(scores[i] for i in range(len(points)) if subset >> i & 1)
            # The number of integer thresholds in [-h,h] giving odd parity.
            count = 0
            if len(jumps) % 2:
                count += jumps[0] + h + 1
                jumps = jumps[1:]
            count += sum(b - a for a, b in zip(jumps[::2], jumps[1::2], strict=True))
            totals[subset] += count
    trials = (2 * d + 1) ** n * (2 * h + 1)
    minimum = Fraction(min(totals[1:]), trials)
    check(544 * minimum >= 1 and minimum == Fraction(352, 11115), "isolation", minimum)
    print("Exact minimum odd-parity probability in dimension two =", minimum)


def bank_checks():
    n, width = 6, 512
    # Fixed test data, independent of all the restrictions below.
    data = shake_256(b"Seam 40K projection test").digest((n + 1) * width)
    bank = [([data[i + j] - 128 for j in range(n)], 2 * (data[i + n] - 128))
            for i in range(0, len(data), n + 1)]
    signatures = {x: sum(int(dot(x, w) >= c) << i for i, (w, c) in enumerate(bank))
                  for x in cube(n)}
    minimum = width
    count = 0
    for addr in combinations(range(n), 2):
        rest = sorted(set(range(n)) - set(addr))
        choices = [((), z) for z in cube(4)]
        choices += [(((i,), (j,)), z) for i, j in combinations(rest, 2) for z in cube(2)]
        for j in rest[1:]:
            p, q = sorted(set(rest[1:]) - {j})
            choices += [(((rest[0], j, u), (p, q, v)), ()) for u, v in cube(2)]
        for masks, frozen in choices:
            count += 1
            rows = []
            for fiber in fibers(n, addr, masks, frozen):
                vector = 0
                for x, _ in fiber:
                    vector ^= signatures[x]
                rows.append(vector)
            sums = [0]
            for row in rows:
                sums += [row ^ old for old in sums]
            minimum = min(minimum, min(s.bit_count() for s in sums[1:]))
    check(count == 780 and minimum == 44, "bank", count, minimum)
    print("Shared bank on", count, "ordinary or projected cubes, minimum binary distance =", minimum)


def main():
    rank_checks()
    margin_checks()
    restriction_checks()
    mask_checks()
    matching_checks()
    isolation_checks()
    bank_checks()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
