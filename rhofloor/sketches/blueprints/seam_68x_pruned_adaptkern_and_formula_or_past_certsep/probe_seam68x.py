#!/usr/bin/env python3
"""Finite arithmetic for Seam 68X. Standard library only."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def check(label, actual, expected):
    if actual != expected:
        raise RuntimeError((label, actual, expected))


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            a = v[j]
            if a:
                if j not in pivots:
                    pivots[j] = [b * pow(a, -1, p) % p for b in v]
                    break
                v = [(b - a * c) % p for b, c in zip(v, pivots[j], strict=True)]
    return len(pivots)


def spaces(p, n, h):
    if h > n:
        return 0
    return prod(p**n - p**i for i in range(h)) // prod(p**h - p**i for i in range(h))


def lagrange(p, layers, u):
    coeff = [Q(1)]
    for v in layers:
        if u != v:
            coeff = [(a - b * p**v) / (p**u - p**v)
                     for a, b in zip([Q(0)] + coeff, coeff + [Q(0)], strict=True)]
    return tuple(coeff)


def at(poly, x):
    return sum(c * x**i for i, c in enumerate(poly))


def projected():
    # The second diagonal matrix depends on the sampled vector. The dictionary
    # of nullities depends on the actual first answer, even at the same depth.
    score = Counter()
    for z in range(16):
        def ker(mask):
            return tuple(i for i in range(16) if i & mask == 0)

        source = ker(z)
        j = (len(source)).bit_length() - 1
        for a in range(5):
            weight = at(lagrange(2, range(5), a), len(source)) / 2**a
            check("normalized mass", weight * len(source), int(a == j))
            if weight:
                for v in source:
                    target = ker(z | v)
                    support = range(a + 1)
                    for b in support:
                        coeff = lagrange(2, support, b)
                        # Expand the powers as actual ordered tuples of witnesses.
                        estimate = sum(c * sum(1 for _ in product(target, repeat=i))
                                       for i, c in enumerate(coeff))
                        check("adaptive reachable support", estimate, int(2**b == len(target)))
                        score[z] += weight * estimate * sum(int(bool(y & 3)) for y in target) / 2**b
        direct = sum(Q(sum(bool(y & 3) for y in ker(z | v)), len(ker(z | v)))
                     for v in source) / len(source)
        check("two observations", score[z], direct)
    check("sampled payoff sum", sum(score.values()), Q(15, 4))
    # Conditional expectation on two disjoint designated regions.
    groups = ((3, 5, 7, 9), (1, 2, 3, 4))
    loss, cost = 0, Q(0)
    for v, tests in enumerate(groups):
        counts = [sum((x & w).bit_count() % 2 == 1 for w in tests)
                  for x in range(16) if x % 2 == v]
        mean = Q(sum(counts), len(counts))
        loss += counts.count(0)
        cost += sum((1 - y / mean)**2 for y in counts)
    check("envelope loss", loss, 1)
    check("envelope risk", cost, Q(58, 25))
    return tuple(score.values()), (Q(loss, 16), cost / 16)


def alt_hist(p):
    hist = Counter()
    for entries in product(range(p), repeat=6):
        m = [[0] * 4 for _ in range(4)]
        for (i, j), a in zip(combinations(range(4), 2), entries, strict=True):
            m[i][j], m[j][i] = a, -a
        hist[4 - rank(m, p)] += 1
    return tuple(hist[i] for i in range(5))


def alternating():
    out = []
    for p in (2, 3, 5):
        hist = alt_hist(p)
        exact = (p**2 - 1) * (p**2 + 1) * (p**2 + p + 1) // (p + 1)
        check("alternating rank two", hist, (p**6 - 1 - exact, 0, exact, 0, 1))
        for l in range(5):
            check("fixed space expectation", sum(c * spaces(p, k, l) for k, c in enumerate(hist)),
                  spaces(p, 4, l) * p**comb(4-l, 2))
        e = [at(lagrange(p, (0, 2), 0), p**k) for k in (0, 2, 4)]
        check("missed layer", e, [1, 0, -p**2])
        mass = spaces(p, 4, 2) + p**2
        # Same underlying matrix twice. Both signed rows survive on overflow.
        check("shared-query square", sum(c * a*a for c, a in zip(hist[::2], e, strict=True)),
              hist[0] + p**4)
        for h in range(2, 20, 2):
            for k in range(h, 2*h+2, 2):
                row = sum(spaces(p, k, u) * abs(at(lagrange(p, range(u, h, 2), u), p**k))
                          for u in range(0, h, 2))
                check("spaced norm", row**3 <= (16*h)**3 * p**(h*h+3*h*(k-h)), True)
        out.append((hist, Q(mass + 1, p**6), Q(p**4, p**6)))
    return tuple(out)


# F_27 = F_3[X] / (X^3-X-1). Rows below use the coefficient basis.
TRITS = tuple(product(range(3), repeat=3))


def multiply(x, y):
    a = [0] * 5
    for i, b in enumerate(x):
        for j, c in enumerate(y):
            a[i+j] += b*c
    for i in (4, 3):
        a[i-3] += a[i]
        a[i-2] += a[i]
    return TRITS.index(tuple(t % 3 for t in a[:3]))


def joint():
    mul = tuple(tuple(multiply(x, y) for y in TRITS) for x in TRITS)
    blocks = []
    for x in range(27):
        cube = mul[x][mul[x][x]]
        block = [TRITS[mul[c][v]] for v in (x, cube) for c in (9, 3, 1)]
        blocks.append(tuple(zip(*block, strict=True)))
    census = Counter()
    for x, y in product(range(27), repeat=2):
        dim = rank((TRITS[x], TRITS[y]), 3)
        check("evaluation basis", rank(blocks[x]+blocks[y], 3), 3*dim)
        census[dim] += 1
    check("ordered pairs", census, {0: 1, 1: 104, 2: 624})
    # S has signs ++--. One of its bits enters the binary projection.
    # R has two fresh pure-binary switches, giving strict support dominance.
    joint_law = Counter(((a ^ u ^ v), (a+b-c-d) % 3)
                        for a, b, c, d, u, v in product(range(2), repeat=6))
    check("strict binary fiber", joint_law,
          {(i, j): (12, 10, 10)[j] for i in range(2) for j in range(3)})
    weights = (6, 5, 5)
    matrices = Counter()
    for coeff in product(range(3), repeat=6):
        nullity = 3 - rank([[sum(v*c for v, c in zip(row, coeff, strict=True))
                             for row in blocks[x]] for x in (9, 3, 1)], 3)
        matrices[nullity] += prod(weights[c] for c in coeff)
    check("joint total", sum(matrices.values()), 16**6)
    check("joint support", set(matrices), {0, 1, 3})
    check("all two-spaces", matrices[3], 6**6)
    ratios = []
    for d, h in ((3, 2), (32, 2), (512, 16)):
        a = spaces(3, d, h) * Q(3, 8)**(d*h)
        ratios.append(a / (8 * Q(1, 3)**(h*h)))
    check("overflow explosion", [r > 1 for r in ratios], [False, True, True])
    return tuple(sorted(matrices.items())), tuple(ratios)


def extractor():
    # The last free coordinate contributes linearly. Also check all affine
    # lines in F_17^2, measuring variation via exact counts, not phases.
    hist = Counter()
    for slope in range(18):
        for c in range(17):
            pts = [(c, t) if slope == 17 else (t, (c+slope*t) % 17) for t in range(17)]
            vals = Counter((x*x+y) % 17 for x, y in pts)
            hist[Q(sum(abs(vals[y]-1) for y in range(17)), 34)] += 1
    check("simplex lines", hist, {Q(0): 17, Q(8, 17): 289})
    law = Counter((x**4+2**3+3**2+y) % 17 for x, y in product(range(17), repeat=2))
    check("flat extractor", law, {a: 17 for a in range(17)})
    check("persistent kernel", spaces(17, 2, 2), 1)
    return tuple(sorted(hist.items()))


# Fixed integer coefficient rows and offsets from Scout B's two ten-map lists.
RAW = (((9, 8, 31, 6), 14), ((14, 15, 0, 6), 6), ((4, 4, 21, 31), 8),
       ((7, 17, 0, 9), 6), ((14, 1, 5, 15), 9), ((23, 16, 2, 14), 6),
       ((30, 7, 2, 18), 0), ((28, 22, 11, 20), 11), ((30, 30, 12, 4), 14),
       ((6, 27, 1, 24), 12))
SMALL = (((1, 2, 7, 3), 1), ((7, 7, 6, 7), 0), ((4, 0, 2, 5), 4),
         ((4, 4, 1, 2), 8), ((7, 0, 4, 0), 14), ((2, 1, 0, 6), 13),
         ((6, 0, 3, 2), 5), ((3, 3, 3, 2), 10), ((1, 7, 1, 6), 10),
         ((6, 3, 6, 6), 3))


def bit(x):
    return x.bit_count() & 1


def linear(rows, x):
    return sum(bit(r & x) << i for i, r in enumerate(rows))


def graphs(maps, bottleneck):
    result = []
    for x in range(32):
        u = linear((31, 10, 8), x) if bottleneck else x
        hits = {linear(h, u) ^ c for h, c in maps}
        result.append(tuple(int(y in hits) for y in range(16)))
    return tuple(result)


def stats(rows):
    peak = max(sum(sorted((sum(row[i] for i in cols) for row in rows), reverse=True)[:4])
               for cols in combinations(range(16), 4))
    return sum(map(sum, rows)), len(set(rows)), rank(rows, 101), rank(rows, 3), peak


def rank_checks():
    raw, small = graphs(RAW, False), graphs(SMALL, True)
    records = stats(raw), stats(small)
    check("scout rank", tuple(r[:3] for r in records), ((235, 32, 16), (240, 8, 8)))
    # A linear-size full-basis inner product, no bottleneck.
    ip = tuple(tuple(bit(i & j) for j in range(16)) for i in range(16))
    sign = tuple(tuple(1-2*a for a in row) for row in ip)
    check("full rank sign", rank(sign, 3), 16)
    check("rows", len(set(ip)), 16)
    trials = 0
    for b in range(1, 6):
        dist = Counter(sum(x*y for x, y in zip(lam, v, strict=True)) % 3
                       for lam in product(range(3), repeat=b)
                       for v in product(range(2), repeat=b) if any(v))
        check("one OR, one sum", dist, {j: (2**b-1)*3**(b-1) for j in range(3)})
        trials += sum(dist.values())
    check("nonzero patterns through length five", trials, 8967)
    # A three-map OR on the scout split. Check every ternary combination.
    one = [graphs([g], False) for g in RAW[:3]]
    total = Counter()
    for lam in product(range(3), repeat=3):
        A = [[sum(lam[i]*one[i][x][y] for i in range(3)) % 3 for y in range(16)]
             for x in range(32)]
        check("sum bound", rank(A, 3) <= sum(rank(M, 3) for M in one), True)
        for x, row in enumerate(A):
            for y, a in enumerate(row):
                total[x, y] += a*a % 3
    check("compression identity", tuple(tuple(total[x, y] for y in range(16)) for x in range(32)),
          tuple(tuple(18*z for z in row) for row in graphs(RAW[:3], False)))
    return records


def weight_coeff(a, b, threshold):
    # Newton differences at a, then Vandermonde translation to ordinary counts.
    values = [int(i >= threshold) for i in range(a, b+1)]
    diffs = []
    while values:
        diffs.append(values[0])
        values = [(y-x) % 3 for x, y in zip(values, values[1:])]
    return tuple(sum(diffs[i]*(-1)**(i-j)*comb(a+i-j-1, i-j)
                     for i in range(j, len(diffs))) % 3 for j in range(len(diffs)))


def amplify():
    intervals = 0
    for n in (5, 9, 15, 27):
        for a in range(1, n//2+1):
            b = n-a
            co = weight_coeff(a, b, n//2+1)
            values = [sum(c*comb(i, j) for j, c in enumerate(co)) % 3
                      for i in range(a, b+1)]
            check("translated binomial basis", values, [int(i > n//2) for i in range(a, b+1)])
            intervals += 1
    n, a = 1001, 300
    co = weight_coeff(a, n-a, 501)
    for i in range(a, n-a+1):
        check("window", sum(c*comb(i, j) for j, c in enumerate(co) if c) % 3, int(i > 500))
    # Uniform translations remove arbitrary row and column masks.
    err = Counter()
    for x, y, u, v in product(range(8), repeat=4):
        R, C = (x ^ u), (y ^ v)
        masked = bit(R & C) ^ (R == 1) ^ (C < 2)
        pred = masked ^ (R == C)
        corrected = pred ^ (R == 1) ^ (C < 2) ^ bit((u & y) ^ (v & x) ^ (u & v))
        err[x, y] += corrected ^ bit(x & y)
    check("translate error law", err, {(x, y): 8 for x, y in product(range(8), repeat=2)})
    for p in (Q(7, 16), Q(9, 16)):
        bad = sum(comb(n, j)*p**j*(1-p)**(n-j) for j in range(n+1)
                  if j < a or j > n-a or (j > 500) != (p > Q(1, 2)))
        check("tail below rigidity", 0 < bad < Q(1, 512), True)
    return intervals, co[:8], co[-8:]


CLAUSES = ((3, 0), (3, 0), (12, 4), (7, 2), (25, 9), (18, 18), (1, 1))


def paths(live, z, fixed_only):
    # A violated scope prescribes z on the newly live bits. For W, retain
    # exactly the paths compatible with the frozen assignment.
    def walk(used, forced):
        free = live & ~used
        count = 0
        next_steps = []
        for scope, value in CLAUSES:
            if (forced ^ value) & scope & ~free:
                continue
            if not fixed_only and (z ^ value) & scope:
                continue
            width = (scope & free).bit_count()
            if width == 0 or (not fixed_only and width == 1):
                count += 1
            if width > 1:
                next_steps.append((used | (scope & live), (forced & ~scope) | value))
        if not fixed_only and not used and count:
            return Q(0)
        value = 1 + (1 if fixed_only else -1) * sum(walk(u, f) for u, f in next_steps)
        return Q(value, count if used else 1)
    return walk(0, z & ~live)


def width():
    mean = Q(0)
    for live, z in product(range(32), repeat=2):
        check("signed path", paths(live, z, False),
              int(all((z & s) != v for s, v in CLAUSES)))
        stars = live.bit_count()
        mean += paths(live, z, True) * Q(15**(5-stars), 32*16**5)
    theta = 3 * Q(2, 15)**2 + Q(2, 15)**3
    check("expected width mass", 1 < mean < 1/(1-theta), True)
    for c, w in product(range(1, 4), range(4)):
        perms = Counter(int(order[0] < c) for order in permutations(range(c+w)))
        check("marker", Q(perms[1], sum(perms.values())), Q(c, c+w))
    return mean


def cells():
    # Exact fourth moment of the masked table on every 2-by-3 cell.
    peaks = Counter()
    for cell in range(1, 64):
        hist = Counter(sum((1-2*(bit(i & j) ^ ((a >> i) & 1) ^ ((b >> j) & 1)))
                           for i, j in product(range(2), range(3)) if cell >> (3*i+j) & 1)
                       for a, b in product(range(4), range(8)))
        d = cell.bit_count()
        moment = Q(sum(v*k**4 for k, v in hist.items()), sum(hist.values()))
        check("even row and column counts", moment <= 9*d*d, True)
        check("unbiased sign", sum(v*k for k, v in hist.items()), 0)
        peaks[d] = max(peaks[d], moment)
    return tuple(peaks.values())


def data_checks():
    """Independent obligations for tools/mutate, with intentional first failures."""
    w = dict(
        layers=lagrange(3, (0, 2, 4), 2),
        diagonal=projected()[0],
        alt=alt_hist(3),
        cover=((1, 3), (2, 4)),
        switch=tuple((a ^ u ^ v, (a+b-c-d) % 3)
                     for a, b, c, d, u, v in product(range(2), repeat=6)),
        field=tuple(multiply(x, x) for x in TRITS),
        plane=tuple((x**4+8+9+y) % 17 for x, y in product(range(17), repeat=2)),
        graph=graphs(RAW, False), compressed=graphs(SMALL, True),
        co=weight_coeff(3, 12, 8),
        path=tuple(paths(live, z, False) for live in (7, 15, 31) for z in range(32)),
        cells=cells(),
        law=joint()[0],
        masks=tuple(bit(x & y) ^ (x == 1) ^ (y < 2) for x, y in product(range(8), repeat=2))
    )

    def cover(d):
        # The family of exceptional sets is generated by these two pairs.
        pairs = d["cover"]
        return (all(any(set(a) <= set(e) for a in pairs) for e in ((1, 3), (2, 4)))
                and sum(Q(1, 2)**len(set(a)) for a in pairs) <= Q(1, 2))

    def square(d):
        # Squaring (a X^2+b X+c) using X^3=X+1.
        return len(d["field"]) == 27 and all(
            TRITS[i] == ((2*a*b+c*c) % 3, (a*a+2*a*b+2*b*c) % 3, (a*a+b*b+2*a*c) % 3)
            for i, (c, b, a) in zip(d["field"], TRITS, strict=True))

    def row(d, name, maps):
        if len(d[name]) != 32:
            return False
        for x, line in enumerate(d[name]):
            v = x if name == "graph" else linear((31, 10, 8), x)
            expected = [int(any(all(bit(h[j] & v) == ((c ^ y) >> j) & 1
                                    for j in range(4)) for h, c in maps)) for y in range(16)]
            if tuple(expected) != line:
                return False
        return True

    def trits(d):
        seq = d["switch"]
        if len(seq) != 64:
            return False
        return all(item == (bit(i & 35), (bit(i & 32)+bit(i & 16)-bit(i & 8)-bit(i & 4)) % 3)
                   for i, item in enumerate(seq))

    def mask(d):
        return len(d["masks"]) == 64 and all(
            (x == 1) ^ (y < 2) ^ bit(x & y) == d["masks"][8*x+y]
            for x, y in product(range(8), repeat=2))

    obligations = {
        "layers": lambda d: len(d["layers"]) == 3 and
        [at(d["layers"], i) for i in (1, 9, 81)] == [0, 1, 0],
        "diagonal": lambda d: d["diagonal"] == (Q(7, 16), Q(1, 4), Q(1, 4), 0)*4,
        "alt": lambda d: d["alt"] == (468, 0, 260, 0, 1),
        "cover": cover, "switch": trits, "field": square,
        "plane": lambda d: len(d["plane"]) == 289 and all(
            (v-i % 17) % 17 == (i//17)**4 % 17 for i, v in enumerate(d["plane"])),
        "graph": lambda d: row(d, "graph", RAW),
        "compressed": lambda d: row(d, "compressed", SMALL),
        "co": lambda d: len(d["co"]) == 10 and all(
            sum(c*comb(i, j) for j, c in enumerate(d["co"])) % 3 == (i >= 8)
            for i in range(3, 13)),
        "path": lambda d: d["path"] == tuple(int(all((z & s) != v for s, v in CLAUSES))
                                              for z in range(32))*3,
        "cells": lambda d: d["cells"] == (1, 8, 21, 64, 89, 72),
        "law": lambda d: d["law"] == ((0, 9203360), (1, 7527200), (3, 6**6)),
        "masks": mask
    }
    cases = {}

    def damage(key, kind, value):
        bad = deepcopy(w)
        bad[key] = value
        cases[key + "-" + kind] = (key, bad)

    for key, seq in w.items():
        damage(key, "lost-last", seq[:-1])
    for key in ("layers", "diagonal", "alt", "field", "co", "plane", "path", "cells", "masks"):
        seq = w[key]
        damage(key, "shift", (seq[0]+1,) + seq[1:])
    damage("cover", "wrong-pair", ((1, 2), (2, 4)))
    damage("cover", "cost", ((1,), (2, 4)))
    damage("switch", "swapped", tuple(reversed(w["switch"])))
    damage("switch", "binary-leak", ((1, 0),)+w["switch"][1:])
    damage("law", "preserve-mass", ((0, 9203361), (1, 7527200), (3, 46655)))
    for key in ("graph", "compressed"):
        rows = w[key]
        damage(key, "wrong-column", ((1-rows[0][0],) + rows[0][1:],) + rows[1:])
        damage(key, "swap-rows", (rows[1], rows[0]) + rows[2:])
    return w, obligations, cases


def main():
    diag, risk = projected()
    check("designated regions", risk, (Q(1, 16), Q(29, 200)))
    print("adaptive", sum(diag), "loss/risk", *risk)
    for p, (hist, error, square) in zip((2, 3, 5), alternating(), strict=True):
        print("alternating", p, hist, "vector", error, "shared", square)
    law, ratios = joint()
    check("exact mixed census", law, ((0, 9203360), (1, 7527200), (3, 46656)))
    print("joint STOP", law, "ratio bits", tuple(q.numerator.bit_length()-q.denominator.bit_length()
                                                for q in ratios))
    print("simplex", extractor())
    rec = rank_checks()
    check("link peaks", rec, ((235, 32, 16, 16, 16), (240, 8, 8, 8, 16)))
    print("graphs", rec)
    check("width weight", width(), Q(4258497, 4194304))
    print("signed 1024", width())
    print("binomial windows", amplify()[0], "cell fourth moments", tuple(map(int, cells())))
    witness, obligations, cases = data_checks()
    for key, predicate in obligations.items():
        check(("baseline", key), predicate(witness), True)
    for name, (key, candidate) in cases.items():
        check(("damage", name), obligations[key](candidate), False)
    print("obligations", len(obligations), "damages", len(cases))


if __name__ == "__main__":
    main()
