"""Finite checks for Seam 49I. All decisions use integers or exact rationals."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def rank(rows, p):
    a = [list(row) for row in rows]
    h = 0
    for j in range(len(a[0])):
        k = next((i for i in range(h, len(a)) if a[i][j] % p), None)
        if k is None:
            continue
        a[h], a[k] = a[k], a[h]
        a[h] = [v * pow(a[h][j], -1, p) % p for v in a[h]]
        for i in range(h + 1, len(a)):
            c = a[i][j]
            a[i] = [(x - y * c) % p for x, y in zip(a[i], a[h])]
        h += 1
    return h


def gate_and_transport():
    # Column z has table[z][row]. Column 1 is 01, column 2 is 10.
    columns = ((0, 0), (0, 1), (1, 0), (1, 1))
    counts = Counter()
    lifts = 0
    best = F(1)
    for codes in product(range(4), repeat=3):
        t = [columns[i] for i in codes]
        sw = 1 in codes and 2 in codes
        has_const = 0 in codes or 3 in codes
        is_rectangle = lambda u: len({tuple(i for i, c in enumerate(u) if c[b])
                                      for b in (0, 1) if any(c[b] for c in u)}) <= 1
        rect = is_rectangle(t)
        co = is_rectangle([(1 - a, 1 - b) for a, b in t])
        check(sw == any(t[i][0] > t[i][1] and t[j][1] > t[j][0]
                        for i, j in product(range(3), repeat=2)), "checkerboard")
        if sw:
            counts["exceptional" if has_const else "pure"] += 1
            for u, v, bias in product(range(2), range(2), range(6)):
                z0, z1 = codes.index(1), codes.index(2)
                score = (bias + 3 * (u - bias) + 4 * (z0 + (z1 - z0) * v - bias)) % 6
                check(t[score % 3][score % 2] == u ^ v, "CRT with shifted bias")
                lifts += 1
            continue
        counts["nested"] += 1
        counts["rect"] += int(rect)
        counts["co"] += int(co)
        if not co:
            # Find the AND minor actually used by the reverse compiler.
            check(any([t[j][i] for i in (a, 1-a) for j in (c, d)] == [0, 0, 0, 1]
                      for a, c, d in product(range(2), range(3), range(3))), "AND")
        orient = int(2 in codes)
        # With denominator 6, enumerate feasible allocations of row-one mass
        # for each ordered column histogram. Intervals must be attained.
        for n0 in range(7):
            for n1 in range(7 - n0):
                n = (n0, n1, 6 - n0 - n1)
                c = sum(x for x, a in zip(n, codes) if a == 3)
                s = sum(x for x, a in zip(n, codes) if a in (1, 2))
                values = [set() for _ in range(7)]
                for r in product(*(range(x + 1) for x in n)):
                    v = sum((x-y)*col[orient] + y*col[1-orient]
                            for x, y, col in zip(n, r, t))
                    values[sum(r)].add(v)
                for p, vals in enumerate(values):
                    lo, hi = c + max(0, p+s-6), c + min(p, s)
                    check(vals == set(range(lo, hi + 1)), "attainable interval")
                    best = min(best, F(6-hi+4*lo, 30))
                    counts["fibres"] += 1
    check(counts == dict(nested=46, pure=6, exceptional=12, rect=22, co=22,
                         fibres=9016), "classification")
    check(lifts == 432, "offset count")
    check(best == F(1, 10), "coupling minimum")
    # With exact marginal equality, false-positive mass of decoupling is sharp.
    for loss in range(4):
        universe = set(range(6))
        positive = universe - set(range(loss))
        left, right = positive, universe - set(range(3, 3+loss))
        check(len(left & right) == 6 - 2*loss, "routed lower endpoint")
        check(len(left) == len(right) == len(positive), "routed margins")
    check(F(4, 5) - 8*F(1, 100) - F(1, 100) == F(71, 100), "routing gap")
    print("tables 46=22+24 18=6+12 | 432 lifts | 9016 fibres min 1/10 | routing 71/100")


def shared_terms():
    # Orient ternary factors as row components times column components.
    r = list(product(range(3), repeat=2))
    pts = list(product(range(2), repeat=2))
    a = [[sum(v*w for v, w in zip(x, y)) % 2 for y in pts] for x in pts]
    b = [[int(sum(v*w for v, w in zip(x, y)) % 3 == 1) for y in r] for x in r]
    check(rank(a, 2) == 2 and rank(b, 3) == 5, "example native ranks")
    # Information rank rises at degree two, including the constant in both.
    basis = [[1]*4, [x[0] for x in pts], [x[1] for x in pts]]
    cross = [x[0]*x[1] for x in pts]
    for p in (2, 3):
        check((rank(basis, p), rank(basis+[cross], p)) == (3, 4), "four rows")
    # Every two-dimensional ternary dot product packed alongside binary parity.
    pairs = 0
    for x, y, u, v in product(r, r, pts, pts):
        pairs += 1
        score = sum(3*i*j for i, j in zip(u, v))
        score += sum(4*c*d*int(i == c)*int(j == d)
                     for i, j in zip(x, y) for c, d in product((1, 2), repeat=2))
        check(score % 2 == sum(i*j for i, j in zip(u, v)) % 2, "binary packing")
        check(score % 3 == sum(i*j for i, j in zip(x, y)) % 3, "ternary packing")
    check(pairs == 1296, "product count")
    # Distinct unit-weight partition cells from three auxiliary bits.
    cells = [frozenset(a for a in range(8) if (a & m).bit_count() % 2 == b)
             for m in range(1, 6) for b in (0, 1)]
    check(len(set(cells)) == 10, "distinct cells")
    for w in range(1, 6):
        check(all(sum(x in cell for cell in cells[:2*w]) == w for x in range(8)),
              "unit lift")
    # A BBR-style nonzero test is not an XOR on the same scores.
    failures = {((3*int(k % 4 != 0) + 4*int(k % 3 != 0)) % 6) for k in range(1, 12)}
    check(failures == {1, 3, 4}, "both CRT failures really occur")
    table = [(int(i in (1, 2, 3, 4)), int((i+3) % 6 in (1, 2, 3, 4))) for i in (0, 4, 2)]
    check(table == [(0, 1), (1, 1), (1, 0)], "exceptional simultaneous failure")
    for word in range(64):
        accept = [i for i in range(6) if word >> i & 1]
        comp = len(accept) > 3
        tests = [i for i in range(6) if (i in accept) != comp]
        check(len(tests) + int(comp) <= 3, "expansion cost")
        check(all((int(comp) ^ int(i in tests)) == int(i in accept)
                  for i in range(6)), "binary expansion")
    print("CRT 1296 products | native ranks 2,5 | degree 3->4 | failures 1,3,4")


def binom(z, j):
    return comb(z, j) if z >= 0 else (-1)**j * comb(j-z-1, j)


def carry(z, modulus):
    return (z + next(k*modulus for k in range(3) if (z + k*modulus) % 3 == 0)) // 3


def parity_carry(z):
    return (z + (0, 2, -2)[z % 3]) // 3


def check_carries():
    count = 0
    for z in range(-200, 201):
        y = parity_carry(z)
        check(y % 2 == z % 2 and y == -parity_carry(-z), "odd parity carry")
        check(abs(3*y-z) <= 2, "bounded increment")
        for j in range(1, 10):
            check((binom(y, j) - sum(binom(z, 3*j-i) for i in range(3))) % 3 == 0,
                  "signed Lucas carry")
        # For modulus five the increments from floor(z/3) are 0,2,4.
        v = carry(z, 5)
        check((3*v-z) % 5 == 0 and v-z//3 == (0, 2, 4)[z % 3], "mod-five carry")
        for j in range(1, 10):
            rhs = sum(binom(z, 3*(j-l))*binom(v-z//3, l) for l in range(j+1))
            check((binom(v, j)-rhs) % 3 == 0, "generalized carry")
            count += 1
    check(count == 401*9, "carry orders")
    for n in range(-9, 10):
        check(rank([[binom(n+i, j) for j in range(9)] for i in range(9)], 3) == 9,
              "shifted interpolation")
    # All ternary-valued signed leaves in a two-level tree of arity three.
    hist = Counter()
    for leaves in product((-1, 0, 1), repeat=9):
        y = parity_carry(sum(parity_carry(sum(leaves[i:i+3])) for i in (0, 3, 6)))
        check(y % 2 == sum(leaves) % 2, "two-level parity")
        hist[y] += 1
    check(hist == {-1: 4921, 0: 9841, 1: 4921}, "parity histogram")
    print("carries 401 signed inputs x 9 orders | two levels 4921,9841,4921")


def scale_checks():
    # Uniform 16-by-16 grid. Three disjoint matchings at different label sizes.
    scales = Counter()
    boxes = []
    for k in (2, 4, 8):
        for a in range(k):
            boxes.append((k, a))
            scales[k] += F(1, k)
    check(scales == {2: 1, 4: 1, 8: 1}, "mass by scale")
    for cut in (2, 4, 8, 16):
        dense, tail = [], Counter()
        for x, y in product(range(16), repeat=2):
            hits = [(k, a) for k, a in boxes if x % k == a == y % k]
            dense.append(sum(k < cut for k, _ in hits) % 2)
            tail.update(k for k, _ in hits if k >= cut)
            check((dense[-1] + sum(k >= cut for k, _ in hits)) % 2 == len(hits) % 2,
                  "split parity")
        check(rank([dense[i:i+16] for i in range(0, 256, 16)], 2) <=
              sum(k for k in scales if k < cut), "prefix rank")
        check(all(F(tail[k], 256) == (F(1, k) if k >= cut else 0) for k in scales),
              "tail means")
    # Disjointness on h pairs. Count 3^h ones and the largest contained box.
    h = 4
    sizes = []
    for family in range(1, 1 << (1 << h)):
        union = 0
        for a in range(1 << h):
            if (family >> a) & 1:
                union |= a
        sizes.append(family.bit_count() * (1 << (h-union.bit_count())))
    ones = sum((x & y) == 0 for x, y in product(range(16), repeat=2))
    check((ones, max(sizes), F(ones, isqrt(max(sizes))*16)) == (81, 16, F(81, 64)),
          "positive cover cost")
    print("scales 2,4,8 | disjointness 81 ones max box 16 cost >=81/64")


def relation_checks():
    # X' projects to zero. All legal X words, pivot anywhere, other symbols 0,+/-2.
    words = [w for w in product(range(4), repeat=4) if w.count(1) == 1]
    bad, total = 0, 0
    for w in words:
        for W, j in product(range(5), repeat=2):
            decisions = []
            for lam in range(1, 5):
                b = (-1 + lam*(W-j)) % 5
                bits = [int((t+b) % 5 == 0) for t in w+(0,)*4]
                if W == j:
                    check(sum(bits) == 1 and bits[w.index(1)] == 1, "pivot")
                if lam*(W-j) % 5 == 2:
                    check(not any(bits), "zero word")
                decisions.append(sum(bits) % 2)
                total += 1
            bad += (all(decisions) != (W == j))
    check((len(words), total, bad) == (108, 10800, 0), "affine decoder")
    # Every bit split on the eight slots where only the dense parity cancels.
    n = 0
    for dense in range(256):
        if dense.bit_count() % 2:
            continue
        for residual in range(256):
            foreign = 1 ^ dense ^ residual
            check((foreign.bit_count()+residual.bit_count()) % 2 == 1, "slot parity")
            n += 1
    check(n == 32768, "all residuals")
    print("pivot 108 words 10800 shifts | 32768 residual masks")


def three_branches():
    pairs = 0
    for a, b in product(range(8), repeat=2):
        pairs += 1
        c = (a & b).bit_count()
        h = 3-(a ^ b).bit_count()
        check(h == 3-a.bit_count()-b.bit_count()+2*c, "equalities")
        check(a.bit_count()+b.bit_count() >= 2*int(c > 0), "positive sizes")
        check(int(c > 0) <= c <= 3*int(c > 0), "overlap")
    check(pairs == 64, "support pair count")
    # Common empty support on 1/20 of each label, otherwise matching
    # singleton supports on positives and distinct ones on negatives.
    hist = {}
    for label in range(2):
        law = Counter({(0, 0): F(1, 20)})
        for i, j in product(range(3), repeat=2):
            if (i == j) == label:
                law[1 << i, 1 << j] = F(19, 20*(3 if label else 6))
        check(sum(law.values()) == 1, "endpoint mass")
        hist[label] = tuple(tuple(sum(p for xy, p in law.items() if xy[side] == v)
                                  for v in range(8)) for side in range(2))
        rate = sum(p for (x, y), p in law.items() if bool(x & y) != bool(label))
        check(rate == (F(1, 20) if label else 0), "endpoint error")
        agreements = sum(p * F(3-(x ^ y).bit_count(), 3) for (x, y), p in law.items())
        check(agreements == (1 if label else F(11, 30)), "agreement endpoint")
    check(hist[0] == hist[1], "singleton margins")
    # Weighted sign f(0)=-1, f(other)=2/3.
    check((-1+4*F(2, 3))*F(1, 5) == (1+F(2, 3))*F(1, 5) == F(1, 3), "flat spectrum")
    check(F(1, 3)-F(16, 3)*5*F(1, 100) == F(1, 15), "three-branch margin")
    check(F(1, 3)+F(2, 5)*F(1, 15)*F(1, 3) == F(77, 225), "weighted bias")
    ratios = []
    for n in (3, 4, 5):
        best = F(0)
        for x, y in product(range(1 << n), repeat=2):
            hit = (x ^ y).bit_count()
            off = sum(((x >> i) ^ (y >> j)) & 1 for i, j in product(range(n), repeat=2)
                      if i != j)
            if not off:
                check(not hit, "zero denominator")
            else:
                best = max(best, F(hit*(n-1), off))
        ratios.append(best)
    check(ratios == [3, 3, F(5, 2)], "singleton obstruction")
    print("three branches 64 pairs bias 77/225 | singleton ratios 3,3,5/2")


def windows():
    # Test a fixed CRT window, including a nonzero offset and all high digits.
    p, q, start = 8, 9, 34
    def basis(z, t, a, prime):
        return sum((-1)**(j-a)*comb(j, a)*comb(z, j) for j in range(a, t)) % prime
    count = 0
    for z in range(start, start+p*q):
        for b in range(start, start+p*q):
            u, v = basis(z, p, b % p, 2), basis(z, q, b % q, 3)
            check(u == int(z % p == b % p) and v == int(z % q == b % q),
                  "native period indicators")
            check(((3*(1-u)+4*(1-v)) % 6 == 0) == (z == b), "window equality")
            count += 1
    check(count == 5184, "window count")
    weights = Counter(sum(int((s+t) % 5 == 0) for t in (0, a, b, a+b)) % 2
                      for a, b, s in product(range(1, 5), range(1, 5), range(5)))
    check(weights == {0: 32, 1: 48}, "mixed differences")
    for a, b in product(range(1, 5), repeat=2):
        check(sum(sum((s+t) % 5 == 0 for t in (0, a, b, a+b)) % 2
                  for s in range(5)) >= 2, "each pair of steps")
    # Noise baseline and the paired-list sufficient estimate.
    check(F(3, 4)*(1-2*F(1, 10))**2 == F(12, 25), "paired lower")
    check(F(9, 25)**20*5 < F(12, 25)**20, "marked contribution")
    check((F(121, 12))**8 < 2**100, "unmarked choice")
    print("CRT window 5184 | mixed changes 48/80 min 2/5 | noise 12/25")


if __name__ == "__main__":
    gate_and_transport()
    shared_terms()
    check_carries()
    scale_checks()
    relation_checks()
    three_branches()
    windows()
