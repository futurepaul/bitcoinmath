#!/usr/bin/env python3
"""Finite certificates and counterchecks for 58S. Run with or without -O."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def vectors(p, length):
    return product(range(p), repeat=length)


def rank(rows, p):
    pivots = {}
    for row in rows:
        u = {i: a % p for i, a in enumerate(row) if a % p}
        while u:
            j = min(u)
            if j not in pivots:
                inv = pow(u[j], -1, p)
                pivots[j] = {i: a * inv % p for i, a in u.items()}
                break
            factor = u[j]
            for i, a in pivots[j].items():
                val = (u.get(i, 0) - factor * a) % p
                if val:
                    u[i] = val
                else:
                    u.pop(i, None)
    return len(pivots)


def exponents():
    count = bills = 0
    for m in (*range(1, 41), 64, 100):
        g = [2**i - 1 for i in range(m + 1)]
        s = 1 + Q(1, 1 + g[-1] + g[-2])
        t = [a * (s - 1) for a in g]
        check(t[0] == 0 and t[-1] < 1, "scratch")
        check(s + t[-1] + t[-2] == 2, "two segment prices")
        for i in range(1, m + 1):
            check(s + 2 * t[i - 1] - t[i] == 1, "scan")
            check(1 - t[i - 1] + t[i - 1] == 1, "purchase")
            bills += 2
        count += 1
    check(Q(3, 2) * (2 - Q(6, 5)) == Q(6, 5), "route balance")
    for k in range(2, 102):
        s, d = 2 + Q(1, 2 * k), 1 - Q(1, 2 * k)
        rows = [(1, -1, 1 + Q(1, k)), (1, 1, 3), (0, 1, 1), (0, -1, 0)]
        prices = (Q(1, 2), Q(1, 2), 0, 0)
        slack = [v - x * s - y * d for x, y, v in rows]
        check(slack[:2] == [0, 0] and min(slack[2:]) > 0, "sampler primal")
        dual = [sum(w * row[j] for w, row in zip(prices, rows)) for j in range(3)]
        check(dual == [1, 0, s], "sampler dual")
        for theta in range(17):
            z = Q(theta, 16)
            power = 2 + z / 4
            check(8 - 3 * power == power + (1 - z) - 1, "collision balance")
            check(power <= Q(9, 4), "diagonal")
            bills += 2
        count += 1
    check((count, bills) == (142, 5368), "LP coverage")
    return count, bills


def differences():
    # Two rectangle triples give arbitrary shifts of the central vector.
    words = list(vectors(5, 3))
    index = {w: i for i, w in enumerate(words)}
    rows = []
    for x in words:
        for direction in range(3):
            y = tuple(int(i == direction) for i in range(3))
            xy = tuple((a + b) % 5 for a, b in zip(x, y))
            row = [0] * 125
            for sign, word in ((1, xy), (-1, x), (-1, y), (1, (0, 0, 0))):
                row[index[word]] += sign
            rows.append(row)
    check(len(rows) == 375, "second difference count")
    # Mixed triangular shifts with distinct baselines and reversed orientations.
    mixed = []
    for dx in product(range(1, 5), repeat=3):
        row = [0] * 125
        for mask in vectors(2, 3):
            z = tuple((b + s * d * bit) % 5
                      for b, s, d, bit in zip((3, 0, 1), (1, -1, -1), dx, mask))
            row[index[z]] += (-1)**(3 - sum(mask))
        check(Counter(row) == {0: 117, 1: 4, -1: 4}, "eight corners")
        for pair in combinations(range(3), 2):
            marginal = Counter()
            for w, c in zip(words, row):
                marginal[tuple(w[i] for i in pair)] += c
            check(set(marginal.values()) == {0}, "proper-subset cancellation")
        mixed.append(row)
    for p in (2, 3):
        check(rank(rows, p) == 124, "all vertical functions modulo scalar")
        check(rank(mixed, p) == 64, "triple interaction")
    # Whole port cycles survive asymmetric part deletions.
    cycles = [set(range(4 * i, 4 * i + 4)) for i in range(5)]
    parts = [cycles[0] | cycles[3], cycles[1], cycles[2] | cycles[4]]
    loss = Counter()
    for x in range(20):
        gone = set.union(*(s for s in parts if x in s))
        want = ((0, 3), (1,), (2, 4), (0, 3), (2, 4))[x // 4]
        check(gone == {4 * i + j for i in want for j in range(4)}, "partner closure")
        for y in set(range(20)) - gone:
            ports = tuple(4 * (y // 4) + (y + j) % 4 for j in (-1, 1))
            cycle = sorted(cycles[y // 4])
            check(ports == (cycle[cycle.index(y) - 1], (cycle + cycle)[cycle.index(y) + 1]),
                  "oriented rectangle anchors")
            neighbors = set(ports)
            check(len(neighbors - gone) == 2, "two internal neighbors")
        loss[len(gone)] += 1
    check(loss == {4: 4, 8: 16}, "asymmetric losses")
    return len(rows), len(mixed), sum(loss.values())


def boundary(flow):
    out = Counter()
    for (x, y), value in flow.items():
        out[x] += value
        out[y] -= value
    return {i: a % 5 for i, a in out.items() if a % 5}


def routing():
    # Trisect each K4 edge. Pair extra degree-two ports to finish a cubic host.
    base = list(combinations(range(4), 2))
    routes = {(u, v): (u, 4 + i, 10 + i, v) for i, (u, v) in enumerate(base)}
    host = [e for path in routes.values() for e in zip(path, path[1:])]
    host += [(4 + i, 10 + (i + 1) % 6) for i in range(6)]
    check(Counter(x for e in host for x in e) == {i: 3 for i in range(16)}, "cubic host")
    check(len({frozenset(e) for e in host}) == 24, "simple host")
    bunch = {i: {i} for i in range(4)}
    for u, a, b, v in routes.values():
        bunch[u].add(a)
        bunch[v].add(b)
    check(sum(map(len, bunch.values())) == len(set.union(*bunch.values())) == 16,
          "disjoint branch sets")
    # Different vertical tags with arbitrarily many incident edits.
    forbidden = [(i, j) for i, j in combinations(range(16), 2) if j >= 4]
    check(len(forbidden) == 114 and max(sum(v < 4 for v in e) for e in forbidden) == 1,
          "conflict restriction")
    # A middle path may visit each bunch repeatedly; trim on the correct side.
    middle = [4, 0, 4, 20, 21, 10, 1, 10]
    end = next(j for j, x in enumerate(middle) if x in bunch[1])
    start = max(j for j, x in enumerate(middle[:end]) if x in bunch[0])
    check(middle[start:end + 1] == [4, 20, 21, 10], "middle trim")
    # Actual flow transport including a nonzero charge path on a used route.
    fibers = Counter()
    edges = [((u, i), (v, i)) for u, v in base for i in range(3)]
    edges += [((u, i), (u, (i + 1) % 3)) for u in range(4) for i in range(3)]
    for x, level in product(range(4), range(3)):
        defect = (x, level)
        for a, b, c in vectors(5, 3):
            f = dict.fromkeys(edges, 0)
            if x:
                f[((0, 0), (x, 0))] += 1
            for i in range(level):
                f[((x, i), (x, i + 1))] += 1
            for i in range(3):
                f[((0, i), (0, (i + 1) % 3))] += a
                f[((2, i), (2, (i + 1) % 3))] += c
            f[((0, 0), (1, 0))] += b
            f[((1, 0), (1, 1))] += b
            f[((0, 1), (1, 1))] -= b
            f[((0, 0), (0, 1))] -= b
            check(boundary(f) == ({} if defect == (0, 0) else {(0, 0): 1, defect: 4}),
                  "hidden boundary")
            lifted = Counter({((0, 0), (4, 0)): -1})
            for ((u, i), (v, j)), z in f.items():
                if u == v:
                    lifted[((u, i), (v, j))] += z
                else:
                    path = routes[u, v]
                    for r, s in zip(path, path[1:]):
                        lifted[((r, i), (s, i))] += z
            check(boundary(lifted) == {(4, 0): 1, defect: 4}, "routed boundary")
            check(len(lifted) == 66 and all(sum(z % 5 == j for j in range(5)) == 1
                                            for z in lifted.values()), "lifted labels")
            fibers[defect, f[((2, 0), (2, 1))] % 5] += 1
    check(len(fibers) == 60 and set(fibers.values()) == {25}, "flow fiber sizes")
    return len(host), len(forbidden), len(fibers), sum(fibers.values())


def edits():
    # Truth functions modulo local additive terms on a Boolean subcube.
    words = list(vectors(2, 4))
    rows = [[1] * 16] + [[w[i] for w in words] for i in range(4)]
    a = [x * y for x, y, z, t in words]
    b = [x + y - x * y for x, y, z, t in words]
    c = [z * t for x, y, z, t in words]
    for p in (2, 3):
        check([rank(rows + [a, b, c][:i], p) for i in range(4)] == [5, 6, 6, 7],
              "quotient rank")
    n = down = 0
    for q in (2, 3, 6):
        for phase, bit, j in product(range(q), range(2), range(q)):
            e = bool(bit)
            x, z = phase == j, phase == (j - 1) % q
            good = []
            for y in (False, True):
                clauses = (e or x or not y, e or not x or y,
                           not e or not y or z, not e or y or not z)
                if all(clauses):
                    good.append(y)
            check(good == [(phase + bit) % q == j], "signed append")
            down += int(phase + bit == q and j == 0)
            n += 1
    check((n, down) == (98, 3), "wrap coverage")
    # Probability-weighted scan. Some branches lose a later live term for free.
    probs = Counter()
    costs = (1, 2, 4, 3)
    for coins in vectors(2, 4):
        mass = Q(1)
        for toss, cost in zip(coins, costs):
            mass *= Q(cost if toss else 5 - cost, 5)
        hit = any(coins[i] for i in (0, 1, 3))
        residual = 0 if hit else 6 - 3 * coins[2]
        probs[residual] += mass
    check(probs == {0: Q(101, 125), 3: Q(96, 625), 6: Q(24, 625)}, "scan law")
    for u in range(1, 8):
        check(sum(mass for j, mass in probs.items() if j >= u) <= Q(4, 5)**u, "scan tail")
    return n, down, len(probs)


def closure():
    # The second relation is short only modulo the first purchased block.
    traces = []
    for p in (2, 3):
        held = [(1, 1, 1, 0, 0, 0, 0), (1, 0, 0, 1, 1, 1, 0)]
        pool = [tuple(int(i == j) for j in range(7)) for i in range(7)]
        bought = set()
        stages = []
        for _ in range(3):
            basis = held + [pool[i] for i in sorted(bought)]
            old = rank(basis, p)
            fresh = [i for i in range(7) if i not in bought]
            witness = next((s for k in (1, 2, 3) for s in combinations(fresh, k)
                            if rank(basis + [pool[i] for i in s], p) < old + k), ())
            stages.append(witness)
            bought.update(witness)
        check(stages == [(0, 1, 2), (3, 4, 5), ()], "triangular closure")
        traces.append(len(bought))
        # Check equal conditional fibers, including empty and inconsistent prescriptions.
        fibers = Counter()
        for word in vectors(p, 7):
            scores = tuple(sum(a * b for a, b in zip(row, word)) % p for row in held)
            if scores == (1, 0) and word[1] == 0:
                fibers[word[:6], word[6]] += 1
        check(len(fibers) == p**4 and set(fibers.values()) == {1}, "joint fiber count")
        check(all(fibers[w, x] == 1 for w in {s for s, _ in fibers} for x in range(p)),
              "unbought conditional law")
        check(sum(fibers.values()) == p**4, "conditional mass")
    # Actual support metric on a finite product of row spaces.
    comparisons = 0
    for p in (2, 3):
        space = [(a, a, b, b) for a, b in vectors(p, 2)]
        def dist(u, v):
            return sum(x != y for x, y in zip(u, v))
        for word in vectors(p, 4):
            anchor = min(space, key=lambda u: dist(word, u))
            for row in space:
                check(4 * dist(word, row) >= 2 * dist(word, anchor) + dist(anchor, row),
                      "translated distance")
                comparisons += 1
    check(comparisons == 793, "distance coverage")
    return *traces, comparisons


def short_trees():
    # Two separated balance equations, then one additional held score.
    triples = [w for w in vectors(5, 3) if sum(w) % 5 == 0]
    check(len(triples) == 25, "balance count")
    check((1, 2, 3) not in triples and (1, 2, 2) in triples, "wrong boundary")
    fibers = Counter()
    joint = Counter()
    branches = 0
    for left, right in product(triples, repeat=2):
        w = left + right
        fibers[w[0], w[3]] += 1
        if (w[0] + w[1] + w[4]) % 2 == 0 and w[5] != 3:
            joint[w[0], w[3]] += 1
        # Maximal packing misses a third disjunct, hit by reading its common edge.
        tests = [{0: 1, 1: 2}, {0: 4, 2: 0}, {3: 0, 5: 1}]
        residual = []
        for test in tests:
            if all(w[i] == a for i, a in test.items() if i in (0, 1, 3, 5)):
                residual.append({i: a for i, a in test.items() if i not in (0, 1, 3, 5)})
        check(all(len(test) <= 1 for test in residual), "batch shrink")
        def read(t):
            return all(w[i] == a for i, a in t.items())
        check(any(map(read, residual)) == any(map(read, tests)), "branch certificate")
        branches += 1
    check(len(fibers) == 25 and set(fibers.values()) == {25}, "separated fibers")
    oracle = Counter()
    for x, y, z, t in vectors(5, 4):
        if (x + y + t) % 2 == 0 and (-z - t) % 5 != 3:
            oracle[x, z] += 1
    check(joint == oracle and sum(joint.values()) == 252 and len(joint) == 25,
          "conditioned fiber histogram")
    # Interpolated estimate with integer powers, failure 4/5, gamma=1/2.
    for u, j in product(range(9), range(1, 12)):
        a, b = Q(4, 5)**u, Q(1, 2)**(j - 2 * u)
        check(min(a, b)**16 <= a**15 * b <= Q(1, 2)**(j + u), "interpolation")
    return branches, len(joint), sum(joint.values())


def census(raw, held):
    out = set()
    for support, shift, table in raw:
        const = shift + sum(held[i] * a for i, a in support if i in held)
        left = tuple(sorted((i, a) for i, a in support if i not in held))
        accepted = tuple(sorted({(x - const) % 6 for x in table}))
        if left and accepted:
            out.add((left, accepted))
    return out


def core(edges, power):
    degree = Counter()
    for e in edges:
        for k in range(len(e) + 1):
            degree.update(combinations(e, k))
    best = max(degree, key=lambda s: degree[s] * power**len(s))
    petals = [tuple(x for x in e if x not in best) for e in edges if set(best) <= set(e)]
    check(len(petals) == degree[best], "core multiplicity")
    check(len(set(petals)) == len(petals), "unique petals")
    for e in petals:
        for j in range(1, len(e) + 1):
            for t in combinations(e, j):
                check(sum(set(t) <= set(f) for f in petals) * power**j <= len(petals),
                      "weighted codegree")
    return best, petals


def hypergraphs():
    abc = ((0, -1), (1, 1), (2, -1))
    raw = [(abc, 0, []), (abc, 0, [0, 2]), (abc[::-1], 2, [2, 4]),
           (abc[1:], 0, [5, 1]), (abc[1:], 2, [2]), (abc[:1], 1, [0])]
    expected = {(((1, 1), (2, -1)), (1, 5)), (((1, 1), (2, -1)), (0,))}
    check(census(raw, {0: 5}) == expected, "normalized class census")
    for x, y in vectors(6, 2):
        vals = (5, x, y)
        actual = any((shift + sum(vals[i] * a for i, a in sup)) % 6 in table
                     for sup, shift, table in raw)
        check(actual == ((x - y) % 6 in {0, 1, 5}), "signed recoding")
    family = list(combinations(range(5), 3))
    totals = Counter()
    for mask in range(1, 1 << len(family)):
        edges = [e for j, e in enumerate(family) if mask >> j & 1]
        # Rational score chosen independently of the asymptotic scale.
        s, petals = core(edges, Q(3, 2))
        if len(edges) > Q(3, 2)**3:
            check(len(s) < 3, "proper core")
            rebuilt = [tuple(sorted(s + petal)) for petal in petals]
            check(rebuilt == [e for e in edges if set(s) <= set(e)], "all petal sources")
            check(min(map(len, petals)) == 3 - len(s), "uniform residual size")
        totals[len(s)] += 1
    check(totals == {0: 48, 1: 585, 2: 365, 3: 25}, "family coverage")
    for a in (0, 1, 2):
        edges = [tuple(range(a)) + tuple(range(3 + 3*i, 6 - a + 3*i)) for i in range(12)]
        s, petals = core(edges, 2)
        check(s == tuple(range(a)) and len(petals) == 12, "core sizes")
    # One six-valued sampled leaf per residue covers every assignment of a two-site core.
    for signs in product((-1, 1), repeat=3):
        for x, y in vectors(6, 2):
            hits = [z for z in range(6) if (signs[0]*x + signs[1]*y + signs[2]*z) % 6 == 4]
            check(len(hits) == 1, "core word cover")
    check(len({(1 + 2*x) % 2 for x in range(6)}) == 1, "nonunit obstruction")
    return tuple(sorted(totals.items()))


def moments():
    # Two colors, two intersecting petals per color, all eight sample indicators.
    # A biased eight-label interaction depends on the sample pattern itself.
    # Collapse CRT values to parity for this tilt, keeping counts of ternary lifts.
    groups = (((0, 1, 2), (1, 2, 3)), ((4, 5, 6), (4, 6, 7)))
    check([len(set(a) & set(b)) for a, b in groups] == [2, 2], "colored overlaps")
    hist = Counter()
    for bits in vectors(2, 8):
        signs = (-1)**sum(bits) + (-1)**sum(bits[i] for i in (0, 3, 5, 7))
        events = tuple(tuple(sum(bits[i] for i in e) % 2 for e in group) for group in groups)
        hist[events, signs] += 1
    check(sum(hist.values()) == 256, "eight-label histogram")
    # A fixed inner coloring, probabilities of accepting parity equations.
    mu = Q(1, 8)
    check(mu == 2 * Q(1, 2)**4, "fixed-color denominator")
    ideal = tilted = unsigned = total = 0
    for mask in vectors(2, 8):
        pattern = 1 if mask[3] == mask[5] else -1
        for (events, sign), multiplicity in hist.items():
            xs = [sum(int(parity == 0 and all(mask[i] for i in e))
                      for e, parity in zip(group, ev)) for group, ev in zip(groups, events)]
            val = (1 - xs[0]*8)**2 * (1 - xs[1]*8)**2
            envelope = (1 + xs[0]*8)**2 * (1 + xs[1]*8)**2
            weight = multiplicity * (32 + sign * pattern)
            total += weight
            ideal += multiplicity * val
            tilted += weight * val
            unsigned += multiplicity * envelope
    check(total == 32 * 2**16, "tilted normalization")
    # E X^2 = 1/8 + 2/(16*4), so the relative variance is 9.
    check(ideal == 81 * 2**16 and unsigned == 169 * 2**16, "conditional moment")
    check(0 < abs(tilted - 32 * ideal) <= 2 * unsigned, "signed expansion error")
    # Exact CRT values for a wedge. Distinct nonempty families vs repeated supports.
    wedge = Counter()
    for a, b, c, d in vectors(6, 4):
        wedge[(a + b - c) % 6, (b - c + d) % 6] += 1
    check(len(wedge) == 36 and set(wedge.values()) == {36}, "two-coordinate wedge fibers")
    # Empirical upper domination. Simultaneous upper bounds need not hit a star.
    tail = misses = 0
    for draws in product(range(5), repeat=5):
        load = draws.count(0)
        tail += int(load > 4 * 5 * Q(1, 5))
        misses += int(load == 0)
    check((tail, misses) == (1, 1024), "iid domination")
    for k in range(2, 11):
        check(36 * sum(Q(comb(k, j), (4096*k)**j) for j in range(1, k + 1)) <= Q(1, 64),
              "all overlap orders")
    return len(hist), total, ideal, tilted, unsigned, sum(wedge.values())


def span(rows, p):
    return {tuple(sum(x * b for x, b in zip(coef, col)) % p for col in zip(*rows))
            for coef in vectors(p, len(rows))}


def distance(u, v, free):
    return sum(u[i] != v[i] for i in free)


def overlap():
    # One coordinate per edge in this slice. Last edge erased from both sides.
    all_edges = set(range(6))
    left = {0, 1, 2, 3}
    right = {1, 2, 3, 4}
    common = left & right
    erased = all_edges - (left | right)
    check(erased == {5} and common == {1, 2, 3}, "joint erasures")
    counts = []
    for p in (2, 3):
        A = span([(1, 1, 1, 1, 0, 0), (1, 0, 0, 0, 0, 0)], p)
        B = span([(0, 1, 1, 1, 2, 0), (0, 0, 0, 1, 1, 0)], p)
        for radius in (0, 1):
            def delta(a, b):
                return tuple((a[i] - b[i]) % p for i in sorted(common))
            pairs = [(a, b) for a in A for b in B if distance(a, b, common) <= 2 * radius]
            kernel = [(a, b) for a in A for b in B if delta(a, b) == (0, 0, 0)]
            diff = {delta(a, b) for a in A for b in B}
            little = {d for d in diff if sum(x != 0 for x in d) <= 2 * radius}
            check(len(kernel) == p**2 and len(diff) == p**2, "difference fibers")
            check(len(pairs) == len(kernel) * len(little), "pair fiber multiplicity")
            dimension = rank([a + b for a, b in pairs], p)
            check(dimension == 4 - rank(diff, p) + rank(little, p), "kernel plus short image")
            check(dimension == (2 if radius == 0 else 4), "intersection dimension")
            stitched = {tuple(a[i] if i in left else b[i] if i in right else y
                              for i in range(6)) for a, b in pairs for y in range(p)}
            check(rank(stitched, p) <= dimension + len(erased), "stitched dimension")
            both = 0
            for w in vectors(p, 6):
                x = min(distance(a, w, left) for a in A)
                y = min(distance(b, w, right) for b in B)
                if x <= radius and y <= radius:
                    both += 1
                    check(any(distance(w, v, all_edges) <= 2 * radius for v in stitched),
                          "coverage of common slots")
            counts.append((len(pairs), len(stitched), both))
    check(counts == [(4, 8, 8), (12, 16, 64), (9, 27, 27), (45, 81, 459)],
          "joint tube cardinalities")
    return tuple(counts)


def purchase():
    # Greedy stopping, strict equality and exact two-prime ledger boundaries.
    pool = [(0, 0, 0)] * 2 + [(1, 0, 0)] * 5 + [(0, 1, 0)] * 3 + [(0, 0, 1)]
    spaces = {frozenset(span(rows, 2)) for rows in product(list(vectors(2, 3)), repeat=3)}
    check(len(spaces) == 16, "binary subspace count")
    removed = set()
    cost = 0
    for space in sorted(spaces, key=lambda s: (len(s), sorted(s))):
        dim = rank(space, 2)
        slots = {j for j, r in enumerate(pool) if r in space} - removed
        if len(slots) > 3 * dim:
            removed.update(slots)
            cost += dim
    check(removed == set(range(7)) and cost == 1, "strict price and free zero")
    for space in spaces:
        indices = {j for j, r in enumerate(pool) if r in space} - removed
        check(len(indices) <= 3 * rank(space, 2), "stopped ledger")
    essential = Counter()
    for mask in range(64):
        table = {(z % 2, z % 3) for z in range(6) if mask >> z & 1}
        two = any(((0, y) in table) != ((1, y) in table) for y in range(3))
        three = any(len({(x, y) in table for y in range(3)}) > 1 for x in range(2))
        essential[two, three] += 1
    check(essential == {(False, False): 2, (True, False): 2,
                        (False, True): 6, (True, True): 54}, "essential prime counts")
    return len(spaces), len(removed), cost, sum(essential.values())


def companion():
    # Four closed Boolean resolution steps, two different deletions share a side.
    # Input clauses are inconsistent in this toy, unrelated to the asymptotic graph.
    inputs = [{1, 2}, {1, -2}, {-1, 3}, {-1, -3}]
    lines = inputs[:]
    steps = [(0, 1, 2), (4, 2, 1), (4, 3, 1), (5, 6, 3)]
    ancestors = [{i} for i in range(4)]
    triggers = 0
    for h, (i, j, pivot) in enumerate(steps, 4):
        check(pivot in lines[i] and -pivot in lines[j], "marked pivot")
        line = (lines[i] - {pivot}) | (lines[j] - {-pivot})
        lines.append(line)
        ancestors.append(ancestors[i] | ancestors[j] | {h})
        for bits in vectors(2, 3):
            def true(lit):
                return bool(bits[abs(lit) - 1]) == (lit > 0)
            check(tuple(true(i) for i in (1, 2, 3)) == bits, "literal polarity")
            check(tuple(true(-i) for i in (1, 2, 3)) == tuple(1 - b for b in bits),
                  "negative literal polarity")
            def live(clause):
                return any(true(z) for z in clause)
            check(not (live(lines[i]) and live(lines[j])) or live(line), "closed step")
            if not live(line) and true(-pivot):
                check(not live(lines[i]), "switch antecedent")
                triggers += 1
    check(lines[4:] == [{1}, {3}, {-3}, set()], "derived lines")
    check(ancestors[5] & ancestors[6] == {0, 1, 4}, "shared closed side")
    check(triggers == 10, "switch count")
    # Extra fixture for the collision inequality. Count once per slot and demand.
    raw = [[(4, 0, 2), (4, 0, 2), (5, 0, 3)],
           [(4, 0, 2), (4, 1, 2), (5, 0, 2)],
           [(4, 0, 3), (6, 0, 3)],
           [(4, 0, 2), (4, 1, 2), (6, 0, 3)]]
    charges = [set(w) for w in raw]
    for j, slots in enumerate(charges):
        check({h for h, _, _ in slots} <= ancestors[5 + j // 2], "side ancestry")
    heads = Counter(h for w in charges for h in {x[0] for x in w})
    loads = Counter(slot for w in charges for slot in w)
    check(heads == {4: 4, 5: 2, 6: 2}, "uncolored multiplicity")
    check(loads == {(4, 0, 2): 3, (4, 1, 2): 2, (4, 0, 3): 1,
                    (5, 0, 2): 1, (5, 0, 3): 1, (6, 0, 3): 2}, "colored multiplicity")
    off = sum(len(a & b) for i, a in enumerate(charges)
              for j, b in enumerate(charges) if i != j)
    mass = sum(map(len, charges))
    square = sum(x*x for x in loads.values())
    check((mass, off, square) == (10, 10, 20), "diagonal and off-diagonal")
    check(square == mass + off and mass**2 <= len(loads) * square, "Cauchy")
    for z in range(2, 6):
        for values, pairs in ((tuple(loads.values()), off), ((3, 3, 1), 12)):
            lhs = z * (z - 1) * sum(x >= z for x in values)
            check(lhs <= pairs, "load tail")
            if pairs == 12:
                check((lhs == pairs) == (z == 3), "sharp load tail")
    # Track first absence, including a name that comes back at the exit edge.
    events = [{0, 1, 2, 3}, {0, 1, 3}, {0, 2, 3}, {0, 4}]
    first = {}
    common = events[0].copy()
    for step, line in enumerate(events[1:], 1):
        for x in common - line:
            first[x] = step
        common &= line
    check(first == {1: 2, 2: 1, 3: 3} and common == {0}, "first disappearance")
    # Repeated demands cannot select the same hit line in a single inner run.
    available = [{i, i + 1, i + 2} for i in range(6)]
    hits = set()
    history = []
    for x in (1, 3, 5):
        current = [j for j, line in enumerate(available) if not line & hits and x in line]
        history.append(tuple(current))
        hits.add(x)
    check(history == [(0, 1), (2, 3), (4, 5)], "retain inner answers")
    return triggers, len(ancestors[-1]), mass, off, square


def main():
    results = {}
    for test in (exponents, differences, routing, edits, closure, short_trees,
                 hypergraphs, moments, overlap, purchase, companion):
        results[test.__name__] = test()
    for key, result in results.items():
        print(key, result)
    print("PASS 58S", sha256(repr(tuple(results.values())).encode()).hexdigest())


if __name__ == "__main__":
    main()
