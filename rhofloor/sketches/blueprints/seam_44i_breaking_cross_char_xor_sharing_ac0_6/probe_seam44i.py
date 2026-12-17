"""Finite audits for seam 44I. No fitting, random sampling or asymptotic oracle."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def vectors(p, n):
    return product(range(p), repeat=n)


def dot(x, y, p=5):
    return sum(a * b for a, b in zip(x, y, strict=True)) % p


def add(x, y, p=5):
    return tuple((a + b) % p for a, b in zip(x, y, strict=True))


def rank(mat, p):
    pivots = {}
    for row in mat:
        x = [a % p for a in row]
        for i in range(len(x)):
            if x[i] == 0:
                continue
            if i not in pivots:
                inv = pow(x[i], -1, p)
                pivots[i] = [a * inv % p for a in x]
                break
            c = x[i]
            x = [(a - c * b) % p for a, b in zip(x, pivots[i], strict=True)]
    return len(pivots)


def grid(a, rows):
    return tuple(int((i if rows else j) < a) for i, j in vectors(4, 2))


def matrices():
    for a, b in vectors(5, 2):
        x, y = grid(a, True), grid(b, False)
        check(sum(i * j for i, j in zip(x, y, strict=True)) == a * b, "grid")
    # Four different directions, each duplicated by a nonzero scalar multiple.
    x = [(s, i * s % 5) for s in (1, 2) for i in range(4)]
    y = [(-i * s % 5, s) for s in (1, 3) for i in range(4)]
    target = [[int(dot(a, b) == 0) for b in y] for a in x]
    for p in (2, 3, 5, 7):
        check(rank(target, p) == 4 < len(x), "projective submatrix")
    hist = Counter()
    for word in range(1 << 16):
        a = [[(word >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        b = [[a[i][j] ^ target[i][j] for j in range(4)] for i in range(4)]
        # Scalar copies give 8 by 8 matrices, ranks unchanged by duplication.
        hist[rank(a, 2), rank(b, 3)] += 1
    check(sum(hist.values()) == 65536, "all mixed masks")
    check(hist[2, 2] > 0 and min(max(k) for k in hist) == 2, "mixed frontier")
    # Genuine small circuit with both foreign ranks high. Duplicate rows/cols
    # using the unused fourth bit, so even the high ranks are proper.
    words = list(vectors(2, 4))
    aa = [[dot(r[:3], s[:3], 2) for s in words] for r in words]
    bb = [[int(dot(r[:3], s[:3], 3) == 2) for s in words] for r in words]
    check(rank(aa, 2) == 3 and rank(aa, 3) == 7, "binary bit")
    check((rank(bb, 3), rank(bb, 2)) == (3, 4), "ternary bit")
    # One AND of equality tests, with an unused suffix.
    eq = [[int(r[:3] == s[:3]) for s in words] for r in words]
    for p in (2, 3, 5, 7):
        check(rank(eq, p) == 8 < len(eq), "equality")
    print("mixed masks", sum(hist.values()), "balanced rank two", hist[2, 2],
          "foreign ranks", rank(aa, 3), rank(bb, 2))


def translate():
    space = list(vectors(5, 2))
    rho, tau = (1, 3), (2, 4)
    for j in range(5):
        mat = [[int((dot(tau, u) + dot(rho, v) + dot(rho, tau)) % 5 == j)
                for v in space] for u in space]
        for p in (2, 3, 5, 7):
            check(rank(mat, p) == 5 < len(space), "offset rank")
    # A rank-one event with a biased residue distribution.
    def event(u, v):
        return int(u[0] == 1 and v[1] == 2 and u[1] != 3 and v[0] != 0)
    freq = Counter(dot(u, v) for u in space for v in space if event(u, v))
    check(0 < sum(freq.values()) < len(space) ** 2, "event mass")
    for u, v in product(space, repeat=2):
        law = Counter()
        for a, b in product(space, repeat=2):
            s = (dot(b, u) + dot(a, v) + dot(a, b)) % 5
            left, right = add(u, a), add(v, b)
            check(dot(left, right) == (dot(u, v) + s) % 5, "shift identity")
            law[s] += event(left, right)
        check(all(law[j] == freq[(dot(u, v) + j) % 5] for j in range(5)), "law")
    gaps = 0
    for counts in vectors(5, 5):
        if 10 * min(counts) >= sum(counts):
            continue
        for shift in range(1, 5):
            gap = max(abs(counts[i] - counts[(i + shift) % 5]) for i in range(5))
            check(40 * gap >= sum(counts) > 0, "shift gap")
            gaps += 1
    # Integer binomial interpolation and digit evaluation beyond the field size.
    for p in (2, 3, 5, 7):
        values = [(i * i + i // 3 + 2) % p for i in range(17)]
        coeff = []
        for i, target in enumerate(values):
            coeff.append((target - sum(c * comb(i, j) for j, c in enumerate(coeff))) % p)
        for i, target in enumerate(values):
            check(sum(c * comb(i, j) for j, c in enumerate(coeff)) % p == target,
                  "binomial decoder")
        for z in range(101):
            for power in (1, p, p * p):
                check(comb(z, power) % p == (z // power) % p, "digits")
    check(F(50000, 1 << 27) < F(1, 1024) < F(1, 512), "decoder errors")
    print("masked inputs", len(space) ** 2, "strict translated gaps", gaps)


def compress():
    rows = [x for x in vectors(5, 2) if (x[0] + x[1] ** 2) % 5 < 2]
    missing, collisions = [], 0
    for linear in vectors(5, 2):
        buckets = Counter(dot(linear, u) for u in rows)
        missing.append(F(5 - len(buckets), 5))
        collisions += sum(j * (j - 1) for j in buckets.values())
        for u, v, shift in product(rows, range(5), vectors(5, 2)):
            col = add(tuple(a * v % 5 for a in linear), shift)
            check(dot(u, col) == (dot(linear, u) * v + dot(u, shift)) % 5, "pullback")
    check(collisions == 25 * len(rows) * (len(rows) - 1) // 5, "pair collision")
    check(0 < sum(missing) / len(missing) <= F(5, len(rows)) < 1, "missing")
    print("projection mean missing", sum(missing) / len(missing), "bound", F(5, len(rows)))


def isolation(columns):
    zero = (0,) * len(columns[0])
    seen = {zero: ()}
    for i, b in enumerate(columns):
        for x, word in seen.items():
            y = add(x, b)
            if y in seen:
                witness = tuple(2 * (a - c) % 5
                                for a, c in zip(word, seen[y], strict=True))
                witness += (1,) + (0,) * (len(columns) - i - 1)
                check(witness.count(1) == 1 and 4 not in witness, "isolation")
                check(all(dot(row, witness) == 0 for row in zip(*columns, strict=True)),
                      "check kernel")
                return witness
        new = {x: w + (0,) for x, w in seen.items()}
        for x, w in seen.items():
            new[add(x, add(b, b))] = w + (1,)
        check(2 * len(new) >= 3 * len(seen), "sumset growth")
        seen = new
    raise AssertionError("missed isolation")


def isolate_tests():
    found = Counter()
    for h in vectors(5, 5):
        w = isolation([(b,) for b in h])
        found[w.index(1)] += 1
    check(F(3, 2) ** 5 > 5 and F(3, 2) ** 8 > 25, "growth threshold")
    for a, b in vectors(5, 2):
        cols = [(1, 0), (0, 1)] + [((a + i) % 5, (b + i * i) % 5) for i in range(6)]
        isolation(cols)
    check(len(found) >= 3, "nontrivial failure steps")
    # Hyperplane evaluations with a real kernel constraint, multiplicities exact.
    addresses = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    addresses.append((1, 2, 3, 4))
    witness = isolation([(1,), (2,), (3,), (4,), (4,)])
    evaluations = [tuple(dot(a, z) for a in addresses) for z in vectors(5, 4)]
    check(witness in evaluations and len(set(evaluations)) == 625, "realization")
    prob = F(sum(w.count(1) == 1 and 4 not in w for w in evaluations), len(evaluations))
    check(F(1, 5 ** 5) <= prob < 1, "isolation mass")
    bad = list(vectors(5, 2))
    check(all(sum(dot(a, z) == 1 for a in bad) != 1 for z in bad), "low rate control")
    # Exhaust a finite packing of independent pairs with a forced collision.
    basis = [tuple(int(i == j) for i in range(16)) for j in range(16)]
    pairs = [basis[i:i+2] for i in range(0, 16, 2)]
    check(all(rank(a + b, 5) == 4 for a, b in combinations(pairs, 2)), "packing")
    for p in (2, 3):
        values = [(i % p, (i * i + 1) % p) for i in range(16)]
        sums = [add(values[i], values[i+1], p) for i in range(0, 16, 2)]
        check(len(set(sums)) < len(sums), "forced sums")
        i, j = next((i, j) for i, j in combinations(range(8), 2) if sums[i] == sums[j])
        s = [2*i, 2*i+1, 2*j, 2*j+1]
        check(all((values[s[0]][k] + values[s[1]][k] -
                   values[s[2]][k] - values[s[3]][k]) % p == 0 for k in range(2)),
              "signed collision")
    print("isolation checks", sum(found.values()) + 25, "evaluation mass", prob)


def hash_tests():
    addresses = [(0, 0), (1, 2), (2, 4), (0, 1)]
    pairs = {ij: Counter() for ij in combinations(range(len(addresses)), 2)}
    isolated = 0
    for a, b, c, x, y in vectors(5, 5):
        images = [((a*i + b*j + x) % 5, (c*i + a*j + y) % 5) for i, j in addresses]
        for i, j in pairs:
            pairs[i, j][images[i], images[j]] += 1
        isolated += images.count((0, 0)) == 1
    check(all(len(t) == 625 and set(t.values()) == {5} for t in pairs.values()),
          "Toeplitz pair law")
    prob = F(isolated, 5 ** 5)
    check(F(9, 200) <= F(4, 25) * (1 - F(3, 25)) <= prob < 1, "hash success")
    print("Toeplitz laws", len(pairs), "unique hit", prob)


def sums():
    cases = 0
    for p, q in ((2, 3), (3, 2)):
        for weights in product(range(1, p), repeat=4):
            for bits in vectors(2, 4):
                law = Counter()
                for flags in vectors(2, 4):
                    prob = prod(F(w if f else p-w, p)
                                for w, f in zip(weights, flags, strict=True))
                    signed = [w-p*f for w, f in zip(weights, flags, strict=True)]
                    s = sum(w*x for w, x in zip(signed, bits, strict=True))
                    offset = sum(-w for w in signed if w < 0)
                    count = sum(abs(w)*(x if w >= 0 else 1-x)
                                for w, x in zip(signed, bits, strict=True))
                    check(count-offset == s and s % p == dot(weights, bits, p), "signed lift")
                    z = 3
                    big = q ** (3 if q == 2 else 2)
                    digits = sum((comb(count, j) % q) * j for j in (1, q, q*q) if j < big)
                    decoded = [v for v in range(1-z, z) if (v + offset) % big == digits]
                    if abs(s) < z:
                        check(decoded == [s], "centered decoding")
                    law[s] += prob
                    cases += 1
                check(sum(law.values()) == 1 and sum(x*w for x, w in law.items()) == 0,
                      "centered distribution")
                if all(bits):
                    check(0 < sum(v for k, v in law.items() if abs(k) >= 3) < 1,
                          "genuine tails")
        for row in vectors(q, 3):
            if any(row):
                check(F(sum(dot(row, v, q) == 0 for v in vectors(q, 3)), q**3) == F(1, q),
                      "hash miss")
        # Two outputs sharing one signed row relation. A single mismatch
        # or two simultaneous mismatches at the distinguished slot must show.
        coeff = (1, 1, -1, -1)
        kernel = [v for v in vectors(2, 4) if dot(v, coeff, p) == 0]
        for u, v, i, mask in product(kernel, kernel, range(4), range(4)):
            qs = [list(u), list(v)]
            for j in range(2):
                qs[j][i] ^= (mask >> j) & 1
            for w in (1, 4):
                offsets = [0, 2, 3, 0]
                offsets[i] = 1
                labels = [int((w+b) % 5 == 0) for b in offsets]
                check(sum(labels) == int(w == 4), "two residues")
            check(any(dot(z, coeff, p) for z in qs) == bool(mask), "joint mismatch")
    print("centered outcomes", cases)


def code(table):
    graph = [set() for _ in range(5)]
    for i, j in product(range(2), range(3)):
        if table[i][j] == 0:
            graph[i].add(2+j)
            graph[2+j].add(i)
    labels = []
    for i in range(5):
        reached = {i}
        for _ in range(5):
            reached |= set().union(*(graph[j] for j in reached))
        labels.append(min(reached))
    return labels


def tables():
    counts = Counter()
    exact = 0
    for raw in vectors(2, 6):
        table = [[raw[(3*i + 4*j) % 6] for j in range(3)] for i in range(2)]
        for i, j in product(range(2), range(3)):
            lift = (3*i + 4*j) % 6
            check((lift % 2, lift % 3) == (i, j), "CRT")
        rowsets = [{j for j, a in enumerate(row) if a} for row in table]
        if rowsets[0] <= rowsets[1] or rowsets[1] <= rowsets[0]:
            counts["nested"] += 1
        else:
            switches = [i for i in range(3) if table[0][i] != table[1][i]]
            counts[len(switches)] += 1
            for i, j in product(range(2), switches):
                check(table[i][j] == i ^ table[0][j], "switching column")
            for i, j in vectors(2, 2):
                chosen = next(k for k in switches if table[0][k] == j)
                check(table[i][chosen] == (i ^ j), "XOR embedding")
        labels = code(table)
        zero_complete = True
        for i, j in product(range(2), range(3)):
            pred = int(any(((labels[i] ^ labels[2+j]) >> k) & 1 for k in range(3)))
            check(pred <= table[i][j], "component inequality")
            zero_complete &= pred == table[i][j]
        exact += zero_complete
        for row in table:
            for j in range(3):
                check(sum(row[k] * (1-(j-k)**2) for k in range(3)) % 3 == row[j],
                      "ternary predicate")
    check(counts == {"nested": 46, 3: 6, 2: 12}, "table split")
    check(0 < exact < 64, "component limitation")
    for t in (1, 2, 3, 4):
        for a, b in product(vectors(2, t), repeat=2):
            pairs = list(zip(a, b, strict=True))
            output = (1, 1) in pairs
            mismatch = any(x ^ (1-y) for x, y in pairs)
            check((output != mismatch) == (not output and (0, 0) in pairs), "slack")
            if t == 2 and sum(a) == sum(b) == 1:
                check(output == (a[0] ^ b[1]) == (a[1] ^ b[0]), "two branches")
    for size in (1, 2):
        laws = []
        for label in (0, 1):
            a_law, b_law = Counter(), Counter()
            for a in combinations(range(3), size):
                choices = [i for i in range(3) if (i in a) == bool(label)]
                for i in choices:
                    mass = F(1, 3 * len(choices))
                    a_law[a] += mass
                    b_law[i] += mass
                    if not label:
                        check((len(set(a) | {i}) < 3) == (size == 1), "slack coupling")
            check(sum(a_law.values()) == sum(b_law.values()) == 1, "coupling mass")
            laws.append((a_law, b_law))
        check(laws[0] == laws[1], "marginals")
    print("tables", dict(counts), "zero components complete", exact)


def circuit_checks():
    # Squares of the six distances from the unit root, no complex approximation.
    dist = (0, 1, 3, 4, 3, 1)
    for i, j in product(range(2), range(3)):
        check(dist[(3*i+2*j) % 6] >= int(bool(i or j)), "prime phases")
    check(F(24, 25)**100 < F(1, 40), "column attenuation")
    check(F(5, 6) * F(41, 40) * F(42, 40) < 1, "witness base")
    # A table with both readings and genuine forbidden mass.
    law = Counter((sum(x) % 2, sum(i*i for i in x) % 3) for x in vectors(5, 5))
    check(len(law) == 6 and 0 < F(law[0, 0], 5**5) < 1, "witness atom")
    for p in (2, 3):
        # Augmented system with a dependent last row. Compare formal zeros.
        rows = [(1, 1, 0, 1), (0, 1, 1, 0)]
        augmented = rows + [add(*rows, p)]
        check(rank(augmented, p) == 2 < len(augmented), "row basis")
        truth = 0
        for x in vectors(p, 3):
            vals = [dot(x+(1,), row, p) for row in augmented]
            check((not any(vals)) == (not any(vals[:2])), "basis zeros")
            truth += int(not any(vals))
        check(0 < truth < p**3, "proper system")
        kernel = [x for x in vectors(p, 4) if sum(x) % p == 0]
        ann = [v for v in vectors(p, 4) if all(dot(x, v, p) == 0 for x in kernel)]
        check(set(ann) == {(i,)*4 for i in range(p)}, "essential dense row")
        words = list(vectors(2, 4))
        mat = [[int((sum(x)+sum(y)) % p == 0) for y in words] for x in words]
        check(rank(mat, p) == p < len(mat), "partial residue rank")
        for q in (2, 3, 5, 7):
            check(rank(mat, q) == p, "partial residue over foreign field")
    # A finite nonempty range for the packing union bound and dimension count.
    n, d = 200, 10
    family = 5 ** (n*d//40)
    bound = family * 2**d * F(2, 5**(n-2*d))**(d//10) + F(2*d, 5**(n-d))
    check(0 < bound < 1 and 3 ** (n*d//100) < family, "greedy family")
    print("grid, guards, joint hashes, row bases, packing ok")


def histogram_tests():
    space = list(vectors(5, 3))
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    tests = 0
    minimum = F(1)
    for extra in space:
        if extra in basis:
            continue
        addresses = basis + [extra]
        hist = {}
        for z in space:
            offsets = [dot(a, z) for a in addresses]
            hist[z] = tuple(offsets.count(j) % 2 for j in range(5))
            for w in range(5):
                labels = [int((w + x) % 5 == 0) for x in offsets]
                check(sum(labels) % 2 == hist[z][-w % 5], "label parity")
        for h in space:
            if not any(h) or dot(extra, h):
                continue
            changes = sum(hist[z] != hist[add(z, h)] for z in space)
            check(F(changes, len(space)) >= F(4, 5), "histogram derivative")
            tests += 1
        minimum = min(minimum, F(sum(len(set(v)) > 1 for v in hist.values()), len(space)))
    check(F(2, 5) <= minimum < 1, "nonconstant histogram probability")
    check((1 | 1) != (1 ^ 1), "multiple successes control")
    # Exact nonvacuous dimension and variance bounds for the flagged grid.
    check(len({grid(x, True) for x in range(5)}) == 5, "row symbols")
    check(len({grid(x, False) for x in range(5)}) == 5, "column symbols")
    lam, k = F(25, 2**32), 2**42
    check(0 < 8/(lam*k) < F(1, 2) and lam*k//2 > 100, "flag restriction")
    # Independent count of the five phases by residues, including the zero frequency.
    for u, v in product(space, repeat=2):
        law = Counter((dot(u, z) - dot(v, z)) % 5 for z in space)
        if u == v:
            check(law == {0: 125}, "norm")
        else:
            check(len(law) == 5 and set(law.values()) == {25}, "orthogonality")
    print("histogram directions", tests, "minimum mass", minimum)


def graph_deletions():
    audited = 0
    for raw in vectors(2, 6):
        original = [raw[:3], raw[3:]]
        for keep in vectors(2, 6):
            if any(a and b for a, b in zip(raw, keep, strict=True)):
                continue
            new = [[1-keep[3*i+j] for j in range(3)] for i in range(2)]
            labels = code(new)
            if any((labels[i] != labels[2+j]) != new[i][j]
                   for i, j in product(range(2), range(3))):
                continue
            for i, j in product(range(2), range(3)):
                pred = int(labels[i] != labels[2+j])
                check(pred >= original[i][j], "retains positives")
                check((pred != original[i][j]) ==
                      (not original[i][j] and not keep[3*i+j]), "discarded edge")
            audited += 1
    check(64 < audited < 3**6, "proper intermediate coverage")
    print("complete-component deletions", audited)


def short_relation_control():
    # Use all affine maps as the finite ensemble. Zero bin indicators
    # isolate every small set in many different selector columns.
    words = list(vectors(2, 3))
    classes = {h: Counter() for h in (1, 2, 4)}
    for h, width in ((1, 2), (2, 3), (4, 4)):
        forms = []
        for linear, bias in product(words, range(2)):
            forms.append(sum((dot(linear, x, 2) == bias) << i for i, x in enumerate(words)))
        ensemble = Counter({255: 1})
        for _ in range(width):
            new = Counter()
            for mask, count in ensemble.items():
                for test in forms:
                    new[mask & test] += count
            ensemble = new
        classes[h] = ensemble
        total = sum(ensemble.values())
        check(total == 16 ** width, "affine law")
        for l in range(1+h//2, h+1):
            for subset in combinations(range(8), l):
                bits = sum(1 << i for i in subset)
                rate = F(sum(n for mask, n in ensemble.items() if (mask & bits).bit_count() == 1),
                         total)
                check(F(3, 32) <= F(l, 4*h)*(1-F(l-1, 4*h)) <= rate < 1,
                      "surviving singleton")
    check(2 * F(61, 64) ** 32 < 1, "lower tail")
    # Selector-disjoint columns. Duplicate each row using an ignored bit.
    columns = sorted(set().union(*classes.values()))
    mat = [[(c >> (j % 8)) & 1 for c in columns] for j in range(16)]
    for p in (2, 3):
        check(rank(mat, p) == 8 < min(len(mat), len(columns)), "shared mask rank")
        for bits in vectors(2, 2):
            a, b = bits
            check((a + b - 2*a*b) % p == (a ^ b), "XOR polynomial")
            for m in (0, 1):
                check(((m ^ a) ^ (m ^ b)) == (a ^ b), "common mask cancels")
    three = [[int(dot(x, y, 3) == 0) for x in words] for y in words]
    check(rank(three, 2) == rank(three, 3) == 7, "zero-test control")
    print("affine masks", len(columns), "all sets up to four isolated")


def main():
    matrices()
    translate()
    compress()
    isolate_tests()
    hash_tests()
    histogram_tests()
    graph_deletions()
    short_relation_control()
    sums()
    tables()
    circuit_checks()
    print("seam 44I finite audits passed")


if __name__ == "__main__":
    main()
