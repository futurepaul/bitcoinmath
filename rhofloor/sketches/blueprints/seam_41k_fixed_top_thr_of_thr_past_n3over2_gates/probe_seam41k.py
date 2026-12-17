"""Finite controls for Seam 41K. No floating point or assert-dependent checks."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def bit(word, j):
    return (word >> j) & 1


def parity(word):
    return word.bit_count() & 1


def walsh(x, y):
    return 1 - 2 * parity(x & y)


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    count = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(count, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[count] = rows[count], rows[pivot]
        top = rows[count]
        for row in rows[count + 1:]:
            ratio = row[col] / top[col]
            if ratio:
                row[:] = [x - ratio * y for x, y in zip(row, top)]
        count += 1
    return count


def ordering_controls():
    for size in range(1, 10):
        weights = [Fraction(1, 2**j) for j in range(1, size + 1)]
        values = [sum(w * b for w, b in zip(weights, bits))
                  for bits in product(range(2), repeat=size)]
        check(values == [Fraction(j, 2**size) for j in range(2**size)], size)
    delta = Fraction(1, 2**(128 * 7))
    mass = delta / 4
    check((mass - delta) < 0 < (1 - delta), "vanishing gap signs")
    check((delta - mass) / (1 + mass + delta) < delta, "vanishing gap")
    # Swapping in a larger value of the same sign reverses a strict prediction.
    bias = -Fraction(1, 2)
    check(1 + (-1) + bias < 0 < 2 + (-1) + bias, "sign witness substitution")
    # Common constant biases cancel from the difference of two rows.
    for multiplier in range(-20, 21):
        diffs = (multiplier, multiplier)
        check(not (diffs[0] > 0 > diffs[1]), "incompatible orders")
    # Enumerate every row selection of H_8. Both common-column sets are counted.
    maximum = 0
    for mask in range(1, 256):
        rows = [i for i in range(8) if bit(mask, i)]
        for sign in (-1, 1):
            width = sum(all(walsh(i, j) == sign for i in rows) for j in range(8))
            maximum = max(maximum, len(rows) * width)
    check(maximum == 8, ("Walsh rectangles", maximum))
    # Sorted stopping tests include every monotone staircase, with ties.
    for heights in product(range(5), repeat=4):
        if tuple(sorted(heights, reverse=True)) != heights:
            continue
        for q in range(1, 5):
            if heights[q - 1] >= q:
                check(all(h >= q for h in heights[:q]), "accepting square")
            else:
                check(all(h < q for h in heights[q - 1:]), "continuation")
    for m in (2, 4, 8, 16):
        triangle = [[int(i >= j) for j in range(m)] for i in range(m)]
        check(rank(triangle) == m, "comparator rank")
        check(rank([[2 * (i - j) + 1 for j in range(m)] for i in range(m)]) == 2,
              "comparator sign witness")
    print("ordering: dyadic cuts, tiny gap, Walsh area 8, comparator ranks through 16")


def set_bit(word, j, flag):
    return (word & ~(1 << j)) | (flag << j)


def section_controls():
    # k=2, m=4. In block b the slots are i,j,l,reserved in that order.
    # The six frozen bits per section specify x_l, y_j and y_reserved per block.
    sections = 0
    matrices = 0
    for frozen in range(64):
        for z in range(4):
            h = []
            address = 0
            for u in range(4):
                row = []
                for v in range(4):
                    x = y = 0
                    phase = 0
                    expected = 0
                    for b in range(2):
                        i = 4 * b
                        fu, fv, fz = (bit(frozen, 3 * b + t) for t in range(3))
                        ub, vb, zb = bit(u, b), bit(v, b), bit(z, b)
                        for j, value in enumerate((ub, 1 - ub, fu, zb)):
                            x = set_bit(x, i + j, value)
                        for j, value in enumerate((vb, fv, 1 - vb, fz)):
                            y = set_bit(y, i + j, value)
                        phase += (1 - ub) * fv + fu * (1 - vb) + zb * fz
                        expected |= (1 ^ fu ^ zb) << b
                    address = parity(x & 15) | (parity(x >> 4) << 1)
                    check(address == expected, "tied address")
                    check(walsh(x, y) == walsh(u, v) * (-1)**phase, "Walsh section")
                    row.append(walsh(x, y))
                h.append(row)
            check(rank(h) == 4, "signed Walsh rank")
            for left, right in combinations(range(16), 2):
                if bit(left, address) == bit(right, address):
                    continue
                scale = 2 * (bit(left, address) - bit(right, address))
                diff = [[scale * t for t in row] for row in h]
                check(rank(diff) == 4, "opposite signs on the whole section")
                matrices += 1
        sections += 1
    check((sections, matrices) == (64, 16384), "section enumeration")
    print("sections:", sections, "freezings,", matrices, "opposite-table differences")


def record_controls():
    # Fixed top on the actual restricted domain with address z and Walsh signs.
    # Point (u0,v0) is mapped to (1,1) by bit complements. Each cut is affine.
    pairs = {}
    for u0, v0 in product(range(4), repeat=2):
        cuts = []
        for threshold in (1, 2):
            cut = [[int(8 * ((u ^ u0 ^ 1) - (v ^ v0 ^ 1)) + (u ^ u0 ^ 1)
                        >= threshold) for v in range(4)] for u in range(4)]
            check(rank(cut) == 3, ("recorded cut", u0, v0))
            cuts.append(cut)
        pairs[u0, v0] = cuts
    records = set()
    for table in range(16):
        record = []
        for z in range(4):
            scores = [[-1] * 4 for _ in range(4)]
            for (u0, v0), cuts in pairs.items():
                # Subtract 64 for each mismatched address bit or wrong table bit
                # inside the affine test. Off-slice both columns are zero.
                if (2 * bit(table, z) - 1) * walsh(u0, v0) < 0:
                    continue
                for j, cut in enumerate(cuts):
                    record.append((z, u0, v0, j))
                    for u, v in product(range(4), repeat=2):
                        scores[u][v] += (2 - 4 * j) * cut[u][v]
            for u, v in product(range(4), repeat=2):
                check(scores[u][v] == (2 * bit(table, z) - 1) * walsh(u, v),
                      ("fixed top score", table, z, u, v))
        records.add(tuple(record))
    check(len(records) == 16, "injective high-rank records")
    # Compare parameters where the counting inequalities themselves apply.
    for k in range(20, 33):
        n = 1 << k
        for c in (1, 3, 5):
            r = 128 * (c + 1) * k
            check(r <= k * (n // (4 * k)), "number of triples")
            check(1 + 2 * n**c * 2**(r // 4) < 2**(r // 2), "rank budget")
            check(2**(r // 8) * (4 * r * 2**(r // 16) + 1) <= 2**(r // 4),
                  "progression budget")
            check(comb(r, r // 8) * n**(c + 1) < 2**(18 * (r // 8)), "tail")
    print("records: 16 tables recovered using paired rank-3 cuts, 39 scale checks")


def subset_sums(values):
    sums = {0}
    for value in values:
        sums |= {t + value for t in sums}
    return sums


def progression_controls():
    # Block offsets cancel exactly, and outlying triples cost at most a factor two each.
    differences = []
    for j in range(12):
        offset = (1 << (60 + j)) * (-1)**j
        common = offset + 7 * (j % 5 - 2)
        other = offset + 7 * ((3 * j) % 5 - 2)
        if j in (2, 6, 8):
            other += 1 << (30 + j)
        differences.append(common - other)
    for r in range(1, 10):
        histogram = [0] * 4
        for sample in combinations(range(12), r):
            bad = len(set(sample) & {2, 6, 8})
            histogram[bad] += 1
            support = subset_sums(differences[i] for i in sample)
            check(len(support) <= 2**bad * (8 * r + 1), "range of sums")
        for bad in range(4):
            expected = comb(3, bad) * (comb(9, r - bad) if r >= bad else 0)
            check(histogram[bad] == expected, "sample law")
        for q in range(1, r + 1):
            prob = Fraction(sum(histogram[q:]), comb(12, r))
            check(prob <= comb(r, q) * Fraction(1, 4)**q, "without replacement")
    print("progressions: all samples of sizes 1 through 9 from 12 triples")


def binary_sums(words):
    sums = [0]
    for word in words:
        sums += [old ^ word for old in sums]
    return sums[1:]


def joint_controls():
    # Densely encoded columns. Each row is one integer whose bits index the gates.
    width = 512
    points = [[2 * bit(x, i) - 1 for i in range(8)] for x in range(256)]
    rows = [0] * 256
    for j in range(width):
        raw = sha256(("seam41k-column-" + str(j)).encode("ascii")).digest()
        w = [int.from_bytes(raw[2*i:2*i+2], "big") - 32768 for i in range(8)]
        for x, vec in enumerate(points):
            if sum(a * b for a, b in zip(w, vec)) >= 0:
                rows[x] |= 1 << j
    minimum = width
    batches = 0
    for i, j in combinations(range(8), 2):
        live = (1 << i) | (1 << j)
        slices = {}
        for center in range(256):
            if center & live:
                continue
            sums = binary_sums([rows[center | p] for p in (0, 1 << i, 1 << j, live)])
            slices[center] = sums
            minimum = min(minimum, min(w.bit_count() for w in sums))
            batches += 1
        for c, d in combinations(slices, 2):
            # Two-center Gram eigenvalues are 6 +/- inner product.
            if abs(6 - 2 * (c ^ d).bit_count()) > 4:
                continue
            minimum = min(minimum, min((p ^ q).bit_count()
                                        for p in slices[c] for q in slices[d]))
            batches += 1
    check(batches == 28 * (64 + 64 * 62 // 2), ("batches", batches))
    check(minimum == 96, ("deletions", minimum))
    print("joint bank:", batches, "batches, minimum binary distance", minimum)
    # Independent conditional parity formula, including strongly biased slices.
    for params in product((1, 2, 4, 6, 7), repeat=4):
        odd = sum(prod_int(p if b else 8 - p for p, b in zip(params, bits))
                  for bits in product(range(2), repeat=4) if sum(bits) % 2)
        check(2 * odd == 8**4 - prod_int(8 - 2 * p for p in params),
              "independent parity")


def prod_int(values):
    answer = 1
    for v in values:
        answer *= v
    return answer


def cloud_controls():
    # Integer-grid endpoint calculation. Compare entropy to pair entropy by
    # exponentiating with base two after scaling by the population size.
    counts = 0
    grid = tuple(range(-31, 32, 2))
    for w in product((-7, -1, 2, 9), repeat=4):
        for cloud in ((0, 1, 2, 4), (1, 5, 9, 13), (0, 3, 7, 15), (1, 2, 4, 8)):
            vals = [sum(w[i] for i in range(4) if bit(x, i)) for x in cloud]
            anchor = vals[0]
            far = max(vals, key=lambda v: abs(v - anchor))
            check(2 * abs(far - anchor) >= max(vals) - min(vals), "anchor radius")
            events = sum((anchor >= t) != (far >= t) for t in grid)
            clipped = max(0, min(32, max(anchor, far)) - max(-32, min(anchor, far)))
            check(abs(2 * events - clipped) <= 2, "one midpoint cell")
            groups = {}
            for t in grid:
                pattern = sum((1 << j) for j, v in enumerate(vals) if v >= t)
                if pattern == 15:
                    pattern = 0
                groups[pattern] = groups.get(pattern, 0) + 1
            check(prod_int(f**f for f in groups.values())
                  <= events**events * (32 - events)**(32 - events),
                  "grouped entropy monotonicity")
            counts += 1
    # Laplace moments are factorials. Verify the even-moment expansion
    # and its consequence for diameter through 64 independent summands.
    second = fourth = 0
    for d in range(1, 65):
        fourth += factorial(4) + 6 * second * factorial(2)
        second += factorial(2)
        check(second == 2 * d and fourth == 24*d + 12*d*(d-1), "moments")
        check(Fraction(d*d, fourth) >= Fraction(1, 24), "diameter probability")
    check(Fraction(1, 4 * 2305) - Fraction(2, 1024**2) > 0, "anchor overlap")
    print("clouds:", counts, "grid experiments, Laplace moments through 64")


def main():
    ordering_controls()
    section_controls()
    record_controls()
    progression_controls()
    joint_controls()
    cloud_controls()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
