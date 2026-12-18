"""Finite exact checks for the fixed-party arguments. No external packages."""

from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod


def check(ok, what):
    if not ok:
        raise AssertionError(what)


def rank(matrix, p):
    rows = [[v % p for v in row] for row in matrix]
    dim = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(dim, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[dim] = rows[dim], rows[pivot]
        inv = pow(rows[dim][col], -1, p)
        ref = rows[dim] = [v * inv % p for v in rows[dim]]
        for j in range(dim + 1, len(rows)):
            if (v := rows[j][col]):
                rows[j] = [(a - v * b) % p for a, b in zip(rows[j], ref)]
        dim += 1
    return dim


def trans(matrix):
    return list(zip(*matrix))


def bucket_pair():
    labels = list(product(range(3), range(2), range(2)))

    def edge(a, b):
        return int((b[0] - a[0]) % 3 == 1 and a[2] == b[1])

    def same(a, b):
        return int(a == b or (a[:2] == b[:2] and labels[0] not in (a, b)))

    m = [[edge(a, b) + edge(b, a) for b in labels] for a in labels]
    pairs = [[(1 - v, v + same(a, b)) for b, v in zip(labels, row)]
             for a, row in zip(labels, m)]
    return tuple([[entry[k] for entry in row] for row in pairs] for k in (0, 1))


def merge_counts(u, z, p):
    # Leaves in old order (a,b,c,d), then (a,b) and (c,d), then a,c,b,d.
    counts = [0, 0, 0]
    for a, b, c, d in product(range(len(z)), repeat=4):
        if any((v - w - x + y) % p for v, w, x, y in zip(z[a], z[b], z[c], z[d])):
            continue
        counts[0] += 1
        if not (u[a][b] and u[c][d]):
            continue
        counts[1] += 1
        if not (u[a][c] and u[a][d] and u[c][b] and u[b][d]):
            continue
        counts[2] += 1
        check(all((int(i == a) - int(i == b) - int(i == c) + int(i == d)) % p == 0
                  for i in (a, b, c, d)), "unbalanced terminal label")
    return counts


def unit(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def energies_on_subsets(rows, p, t, weights):
    # Coalesce equal multisets with their full ordered multiplicities.
    n = len(rows)
    fibres = {}
    for indices in combinations_with_replacement(range(n), t):
        value = tuple(sum(row[i] for i in indices) % p for row in trans(rows))
        count = factorial(t) // prod(factorial(k) for k in Counter(indices).values())
        mask = sum(1 << i for i in set(indices))
        fibres.setdefault(value, Counter())[mask] += count * prod(weights[i] for i in indices)
    out = [0] * (1 << n)
    for fibre in fibres.values():
        for a, x in fibre.items():
            for b, y in fibre.items():
                out[a | b] += x * y
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                out[mask] += out[mask ^ (1 << i)]
    return out


def check_energy():
    u = [list(map(int, word)) for word in (
        "11100001", "11011010", "01110111", "10110110",
        "00011111", "10011110", "11110010", "11000001")]
    z = [[int(i == j or not val) for j, val in enumerate(row)]
         for i, row in enumerate(u)]
    for marks, rows, p, expected in ((u, z, 3, [178, 104, 54]),
                                     (z, u, 2, [200, 104, 58])):
        h = rank(marks, 6 // p)
        r = rank(rows, p)
        check((h, r) == (6, 6) and u != [list(row) for row in trans(u)], "directed ranks")
        counts = merge_counts(marks, rows, p)
        baseline = energies_on_subsets(unit(8), p, 2, [1] * 8)[-1]
        check(counts[0] == energies_on_subsets(rows, p, 2, [1] * 8)[-1], "ordered energy")
        check(counts == expected and counts[2] < baseline < counts[0], "strict pruning")
        check(counts[1] * h**2 >= counts[0] and counts[2] * h**4 >= counts[1], "merge bound")
        print("directed merge", p, counts, "formal", baseline)

    u, z = bucket_pair()
    n = len(u)
    bad = {(i, j) for i, j in product(range(n), repeat=2) if i != j and u[i][j] and z[i][j]}
    check(len(bad) == 10 and all(i and j for i, j in bad), "exposed label and true errors")
    check(all(u[i][i] and z[i][i] for i in range(n)), "diagonals")
    for marks, rows, p, r in ((u, z, 3, 9), (z, u, 2, 6)):
        check(rank(rows, p) == r < n, "bucket deficiency")
        check(all(rank(sub, p) == 3 for sub in combinations(rows, 3)), "triple independence")
        check(any(rank(sub, p) < 4 for sub in combinations(rows, 4)), "four-row relations")
        ranks = [rank([row for i, row in enumerate(marks) if mask >> i & 1], 6 // p)
                 for mask in range(1, 1 << n)]
        weights = [1 + (i * i + i) % 5 for i in range(n)]
        for t in (1, 2, 4):
            actual = energies_on_subsets(rows, p, t, weights)
            formal = energies_on_subsets(unit(n), p, t, weights)
            strict = 0
            for mask, h in enumerate(ranks, 1):
                factor = min(h**t, comb(2*h + t - 1, t))**t
                check(formal[mask] <= actual[mask] <= formal[mask] * factor, "weighted moment")
                strict += int(formal[mask] < actual[mask])
            check((strict > 0) == (t > 1), "small and large moments")
            print("bucket", p, t, "strict sublists", strict, "ratio", Fraction(actual[-1], formal[-1]))
        # Recomputing ranks after also restricting coordinates breaks the relaxation.
        pair = next(iter(bad))
        small = [[rows[i][j] for j in pair] for i in pair]
        check(rank(small, p) == 1 and energies_on_subsets(small, p, 1, [1, 1])[-1] == 4,
              "principal obstruction")
        check(energies_on_subsets(unit(2), p, 1, [1, 1])[-1] == 2, "principal formal")
        h = max(ranks)
        check(comb(2*h + 15, 16) < h**16, "strict compression at order sixteen")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_isolation():
    # Enumerate all nonzero one-check codes on four addresses. Some exclude
    # every pivot unit word, so prescribed zeroes alone cannot do the job.
    good = forbidden_units = 0
    for row in product(range(5), repeat=4):
        if not any(row):
            continue
        choices = {0}
        success = False
        for i, b in enumerate(row):
            if any((x - b) % 5 in choices for x in choices):
                check(any((dot(row, prev) + b) % 5 == 0
                          for prev in product((0, 2, 3), repeat=i)), "code pivot")
                success = True
                break
            larger = choices | {(x + 2*b) % 5 for x in choices}
            check(2*len(larger) >= 3*len(choices), "five-cycle growth")
            choices = larger
        check(success, "one-check isolation")
        good += 1
        forbidden_units += int(all(row))
    check((good, forbidden_units) == (624, 256), "nontrivial parity checks")
    short = [(x, y) for x, y in product(range(5), repeat=2) if (x+y) % 5 == 0]
    check(len(short) == 5 and not any(1 in pair and 4 not in pair for pair in short),
          "one-check length-two obstruction")
    compression = [[1, 3, 0], [2, 1, 0]]
    reduced = [[1, 3, 0], [1, 3, 0]]
    check(rank(compression, 5) == 1 and rank(reduced, 5) == 1, "singular projections")
    compression[1][1] = 2
    check(rank(compression, 5) == 2, "regular projection")
    subset = [v for v in product(range(5), repeat=3) if v[0] or v[1]]
    images = [set(tuple(dot(a, v) % 5 for a in proj) for v in subset)
              for proj in (reduced, compression)]
    check([len(img) for img in images] == [5, 24], "compressed row losses")
    print("one-check codes", good, "without unit word", forbidden_units)


def check_residues():
    points = list(product(range(5), repeat=2))
    for x, y in product(range(5), repeat=2):
        check(sum(int(i < x and j < y) for i, j in product(range(4), repeat=2)) == x*y,
              "bit grid")
    signs = (1, 1, 1, -1, -1, -1)
    offsets = (1, 0, 2, 3, 0, 3)
    for p in (2, 3):
        q = 6 // p
        patterns = [bits for bits in product((0, 1), repeat=6) if dot(signs, bits) % p == 0]
        check(rank(patterns, p) == 5 and rank(patterns, q) == 6, "native-only relation")
        failures = unsigned = stray = 0
        for bits in patterns:
            for shift in range(5):
                target = [int((b - 1 + shift) % 5 == 0) for b in offsets]
                slot = [x ^ y for x, y in zip(bits, target)]
                value = dot(signs, slot) % p
                if shift in (0, 2):
                    check(bool(value) == (shift == 0), "two-residue separation")
                    unsigned += int(bool(sum(slot) % p) != bool(value))
                    slot[0] ^= 1
                    failures += int(bool(dot(signs, slot) % p) != (shift == 0))
        check(failures > 0 and (unsigned > 0) == (p == 3), "wrong-sign and flipped-bit controls")

        slices = []
        for j in range(5):
            matrix = []
            for wi, w in enumerate(points):
                row = []
                for y in points:
                    tests = []
                    for lam in range(1, 5):
                        v = tuple(lam*b % 5 for b in y)
                        e = (-1 - lam*j) % 5
                        bits = patterns[(wi + 3*v[0] + v[1] + e) % len(patterns)]
                        answers = [bit ^ int((offset + dot(w, v) + e) % 5 == 0)
                                   for bit, offset in zip(bits, offsets)]
                        tests.append(int(dot(signs, answers) % p != 0))
                    wanted = int(dot(w, y) % 5 == j)
                    stray += int(any(tests) and not wanted)
                    check(prod(tests) == wanted, "four rescalings")
                    row.append(wanted)
                matrix.append(row)
            slices.append(matrix)
        check(stray > 0, "one scale does not suffice")
        # Inverse character pairing by integer histograms. Equal rows give
        # 25 copies of the identity, unequal rows give five copies of all roots.
        for w, u in product(points, repeat=2):
            hist = Counter((dot(w, y) - dot(u, y)) % 5 for y in points)
            check(hist == ({0: 25} if w == u else dict.fromkeys(range(5), 5)), "orthogonality")
        ranks = [rank(mat, q) for mat in slices]
        check(sum(ranks) >= 25 and min(ranks) < 25, "character and deficient slices")
        print("isolation", p, "slice ranks", ranks, "stray", stray, "unsigned errors", unsigned)


def check_masks():
    # Three tests. The first two exercise both kinds of deletion, the last
    # shows why mass alone does not give a small row/column cover.
    n = 80
    for p in (2, 3):
        mat = [[int((i == 0 and j < 60) or
                    (1 <= i < 13 and j in (1, 3)) or (11 <= i < 20 and j in (4, 7)))
                for j in range(n)] for i in range(n)]
        total = sum(map(sum, mat))
        heavy = [i for i, row in enumerate(mat) if sum(row)**2 > total]
        basis = []
        for i, row in enumerate(mat):
            if i not in heavy and rank(basis + [row], p) > len(basis):
                basis.append(row)
        cols = [j for j, col in enumerate(trans(basis)) if any(col)]
        check(rank(mat, p) == 3 and heavy == [0] and len(basis) == 2 and len(cols) == 4,
              "basis pruning")
        check(all(i in heavy or j in cols or not mat[i][j]
                  for i, j in product(range(n), repeat=2)), "joint cover")
        check(rank(unit(n), p) == n and n < total, "sparser full-rank diagonal")

    # Mean vectors for translated tests on one field coordinate.
    def pred(a, b):
        return int(a == b and a != 0)

    law = Counter((a*b) % 5 for a, b in product(range(5), repeat=2) if pred(a, b))
    translates = set()
    for u, v in product(range(5), repeat=2):
        observed = Counter((u*t + s*v + s*t) % 5 for s, t in product(range(5), repeat=2)
                           if pred((u+s) % 5, (v+t) % 5))
        means = tuple(Fraction(observed[i], 25) for i in range(5))
        check(means == tuple(Fraction(law[(u*v+i) % 5], 25) for i in range(5)), "translate means")
        translates.add(means)
    check(len(translates) == 5 and law[0] == 0 and sum(law.values()) > 0, "label recovery")

    exceptional = constant = bad = 0
    for bits in product((0, 1), repeat=6):
        cols = list(zip(bits[:3], bits[3:]))
        if (0, 1) not in cols or (1, 0) not in cols:
            continue
        exceptional += 1
        constant += int(any(a == b for a, b in cols))
        for row, (a, b) in product(range(2), cols):
            if (row ^ a) != (a, b)[row]:
                check(a == b, "only constant columns can fail")
                bad += 1
    check((exceptional, constant, bad) == (18, 12, 12), "table checks")
    branch_bad = 0
    for a, b, c, d in product(range(2), repeat=4):
        out = (a & c) | (b & d)
        if (a ^ d) != out or (b ^ c) != out:
            check(a == b or c == d, "singleton reduction")
            branch_bad += 1
    check(0 < branch_bad < 12, "failure and success off promise")
    # Same marginals, mutually incompatible joint decoders.
    laws = []
    for target in (0, 1):
        joint = [(bit, bit ^ target) for bit in range(2)]
        laws.append(([Counter(side) for side in trans(joint)], Counter(joint),
                     sum(a ^ b for a, b in joint)))
    check(laws[0][0] == laws[1][0] and laws[0][1] != laws[1][1]
          and [law[2] for law in laws] == [0, 2], "marginals do not couple")
    print("coupling", exceptional, constant, "bad cases", bad, branch_bad, "translates", len(translates))


def check_conversion():
    # Each pair of 2-bit blocks supplies a single foreign bit.
    v = list(product(range(4), repeat=3))
    blocks = [[[((x[i] & y[i]).bit_count() % 2) for y in v] for x in v] for i in range(3)]
    parity = [[sum(vals) % 2 for vals in zip(*rows)] for rows in zip(*blocks)]
    joint = rank([row for block in blocks for row in block], 3)
    check(joint == 9 and rank(parity, 3) == 63 and rank(parity, 2) == 6, "parity expansion")
    v = list(product(range(3), repeat=3))
    blocks = [[[int(x[i]*y[i] % 3 == j) for y in v] for x in v]
              for i in range(3) for j in (1, 2)]
    joint3 = rank([row for block in blocks for row in block], 2)
    tests = [[[int((sum(a*b for a, b in zip((1, -1)*3, vals)) - j) % 3 == 0)
               for vals in zip(*rows)] for rows in zip(*blocks)] for j in range(3)]
    ranks = [rank(m, 2) for m in tests]
    check(joint3 == 6 and max(ranks) > joint3 and sum(ranks) >= 27, "ternary expansion")
    print("foreign conversion", (joint, 63), (joint3, ranks))


def check_mixed_minors():
    # Pairs of columns for the designated binary and ternary minors.
    # Modulo the other prime these coordinates still carry information.
    cols = ((1, 2), (2, 1), (1, 3), (3, 1))
    bad = tuple((a, a) for a, _ in cols)
    for p, indices in ((2, (0, 1)), (3, (2, 3))):
        check(rank([cols[i] for i in indices], p) == 2, "invertible designated minor")
        check(rank([bad[i] for i in indices], p) == 1, "dependent rows control")

    def distribution(columns):
        hist = Counter({(0, 0): 1})
        for a, b in columns * 64:
            nxt = hist.copy()
            for (x, y), count in hist.items():
                nxt[(x+a) % 6, (y+b) % 6] += count
            hist = nxt
        check(sum(hist.values()) == 2**256, "mass of all mixed readings")
        return hist

    gamma64 = Fraction(3, 4)**32
    bound = Fraction(1, 36) * (1 + gamma64)**2 * (1 + 2*gamma64)**2
    regular, singular = distribution(cols), distribution(bad)
    check(Fraction(1, 36) < Fraction(max(regular.values()), 2**256) < bound
          < Fraction(max(singular.values()), 2**256), "point mass separates singular control")

    def passes(hist):
        return Fraction(sum(count for (x, y), count in hist.items() if x and y), 2**256)

    check(passes(regular) < 25 * bound < passes(singular), "witness rejection")
    print("mixed minors", len(regular), len(singular), "outcomes")


def check_nof():
    # One cylinder intersection, full flattenings.
    size = 7
    for p in (2, 3):
        for i in range(3):
            flat = []
            for x in range(size):
                row = []
                for y, z in product(range(size), repeat=2):
                    abc = [y, z]
                    abc.insert(i, x)
                    a, b, c = abc
                    row.append(int(a == b) * int(b == c))
                flat.append(row)
            check(rank(flat, p) == size, "diagonal flattening")
    dense = [[int((x.bit_count() + y.bit_count() + z.bit_count()) % 3 == 0)
              for y, z in product(range(8), repeat=2)] for x in range(8)]
    check([rank(dense, p) for p in (2, 3)] == [3, 3], "dense bottom test")

    # Enumerate every binary intersection on three single bits. Its
    # correlation with (-1)^(xyz) is bounded by the one-coordinate box test.
    triples = list(product(range(2), repeat=3))
    corr = Counter()
    for f, g, h in product(range(16), repeat=3):
        value = sum((1 - 2*x*y*z) * (f >> (2*y+z) & 1) * (g >> (2*x+z) & 1)
                    * (h >> (2*x+y) & 1) for x, y, z in triples)
        corr[abs(value)] += 1
    check(max(corr) == 6 and Fraction(max(corr), 8)**4 < Fraction(3, 4), "cylinder bound")
    check(sum(corr.values()) == 4096 and corr[0] > 0 and corr[6] > 0, "cylinder extremes")

    # Three GIP bits. The truncated real parity polynomial must fail
    # beyond the promised overlap. Verify the real interpolation as well.
    failures = 0
    for x, y, z in product(range(8), repeat=3):
        active = (x & y & z).bit_count()
        trunc = active - 2*comb(active, 2)
        failures += int(trunc != active % 2)
        check((trunc == active % 2) == (active <= 2), "overlap cutoff")
        score = 1 + 5*active
        values = (1, 6, 11, 16)
        decoded = sum((v % 6 in (0, 4)) *
                      prod(Fraction(score-w, v-w) for w in values if w != v)
                      for v in values)
        check(decoded == int(score % 6 in (0, 4)), "integer score interpolation")
    check(failures == 1, "unique excessive overlap")
    print("NOF", sum(corr.values()), "max numerator", max(corr), "overlap failures", failures)


if __name__ == "__main__":
    check_isolation()
    check_residues()
    check_masks()
    check_energy()
    check_conversion()
    check_mixed_minors()
    check_nof()
    print("all exact checks passed")
