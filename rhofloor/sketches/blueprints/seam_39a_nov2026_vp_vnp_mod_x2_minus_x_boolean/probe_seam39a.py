#!/usr/bin/env python3
"""Finite checks for Seam 39A. No network, packages, randomness or file I/O."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O or -OO.")


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def toggle(a, key):
    if key in a:
        a.remove(key)
    else:
        a.add(key)


def rank2(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def rank_q(rows):
    pivots = {}
    for original in rows:
        row = list(map(Fraction, original))
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [Fraction(v, x) for v in row]
                break
            row = [a - x * b for a, b in zip(row, pivots[j])]
    return len(pivots)


def zeta(a):
    z = a.copy()
    for b in bits(len(z) - 1):
        for j in range(len(z)):
            if j & b:
                z[j] ^= z[j ^ b]
    return z


def vector(support, n):
    z = [0] * (1 << n)
    for m in support:
        z[m] ^= 1
    return z


def indices(a):
    return {i for i, x in enumerate(a) if x}


def convolution(a, b):
    z = set()
    for u in a:
        for v in b:
            toggle(z, u | v)
    return z


def cut_rank(support, left):
    # Compress unused rows and columns. Each input is a set of nonzero positions.
    rows = defaultdict(int)
    cols = {}
    for m in support:
        col = m & ~left
        rows[m & left] ^= 1 << cols.setdefault(col, len(cols))
    return rank2(rows.values())


def algebra():
    fs = [indices([(i >> j) & 1 for j in range(8)]) for i in range(256)]
    tables = [zeta(vector(a, 3)) for a in fs]
    for a, ta in zip(fs, tables):
        assert indices(zeta(ta)) == a and convolution(a, a) == a
        for cut in range(8):
            assert cut_rank(a, cut) == cut_rank(indices(ta), cut)
        for b, tb in zip(fs, tables):
            c = convolution(a, b)
            assert zeta(vector(c, 3)) == [x & y for x, y in zip(ta, tb)]
            for cut in range(1, 4):
                assert cut_rank(c, cut) <= cut_rank(a, cut) * cut_rank(b, cut)
    for r in range(1, 8):
        # Product of r bit equalities. Restrict each factor to {0,1}^2.
        eq = {x | (y << r) for x in range(1 << r) for y in range(1 << r)
              if all(1 ^ ((x >> i) & 1) ^ ((y >> i) & 1) for i in range(r))}
        assert cut_rank(eq, (1 << r) - 1) == 1 << r
        assert cut_rank(eq, sum((1 << i) | (1 << (i + r)) for i in range(r // 2))) == 1
    print("Boolean algebra: 65536 products, zeta, all tiny cuts, equality products OK")


def pm_check(n, edges):
    matchings = []
    for choice in combinations(range(len(edges)), n // 2):
        if len({u for i in choice for u in edges[i]}) == n:
            matchings.append(sum(1 << i for i in choice))
    values = [int(any(x & m == m for m in matchings)) for x in range(1 << len(edges))]
    return matchings, indices(zeta(values))


def matching_ghosts():
    for n in (4, 6):
        edges = list(combinations(range(n), 2))
        _, anf = pm_check(n, edges)
        tours = {sum(1 << edges.index(tuple(sorted((i, j))))
                     for i, j in zip((0,) + p, p + (0,)))
                 for p in permutations(range(1, n))}
        assert {s for s in anf if s.bit_count() == n} == tours
    two = [(4 * c + i, 4 * c + (i + 1) % 4) for c in range(2) for i in range(4)]
    odd = [(0, 1)] + [(u, v) for u in range(2, 5) for v in range(5, 8)
                      if (u, v) not in {(2, 5), (3, 6)}]
    for e, count, deg in [(two, 4, [2] * 8), (odd, 3, [1, 1, 2, 2, 2, 2, 3, 3])]:
        pm, anf = pm_check(8, e)
        assert len(pm) == count and 255 in anf
        assert sorted(Counter(u for edge in e for u in edge).values()) == deg
        assert all(any(u < (4 if e == two else 2) for u in edge) ==
                   all(u < (4 if e == two else 2) for u in edge) for edge in e)
        cover_count = sum(1 for r in range(1, count + 1) for s in combinations(pm, r)
                          if all(any(m & b for m in s) for b in bits(255)))
        assert cover_count == (7 if count == 4 else 1)
    print("PM: K4 and K6 slices OK, 2 C4 and K2 + (K3,3 minus two edges) both ghosts")


def cycle_count(p):
    seen = set()
    k = 0
    for v in range(len(p)):
        if v not in seen:
            k += 1
            while v not in seen:
                seen.add(v)
                v = p[v]
    return k


def xor_gadget():
    outs = [(1, 2), (0, 4), (3, 7), (2, 4), (3, 5), (0, 6), (5, 7), (1, 6)]
    covers = [p for p in product(*outs) if len(set(p)) == 8]
    assert Counter((p[0], p[1], cycle_count(p)) for p in covers) == Counter(
        (i, j, c) for i, j in [(1, 4), (2, 0)] for c in [1, 3])
    for w0, w1, u0, u1 in product(range(2), repeat=4):
        weights = [([0, w0, w1][p[0]]) * (u0 if p[1] == 0 else u1) for p in covers]
        hc = sum(h for p, h in zip(covers, weights) if cycle_count(p) == 1)
        det = sum((-1) ** (8 - cycle_count(p)) * h for p, h in zip(covers, weights))
        assert hc == w0 * u1 + w1 * u0
        assert sum(weights) == -det == 2 * hc
    print("XOR gadget: 2 cycles, 2 disconnected covers, all 16 weights OK")


def tour_support(n, arcs):
    idx = {arc: 1 << i for i, arc in enumerate(arcs)}
    return {sum(idx[a] for a in zip((0,) + p, p + (0,))) for p in permutations(range(1, n))}


def all_cuts():
    for n in (3, 4):
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
        ts = tour_support(n, arcs)
        parity = indices(zeta(vector(ts, len(arcs))))
        existence = {x for x in range(1 << len(arcs)) if any(x & t == t for t in ts)}
        assert existence != parity
        for f in (existence, parity):
            # Exclude constant derivatives using the values on opposite pairs.
            for h in range(1, 1 << len(arcs)):
                delta = int(h in f)
                assert any(((x in f) ^ ((x ^ h) in f)) != delta for x in f)
        for p in permutations(range(n)):
            fixed = sum(all(((s >> i) ^ (s >> p[i])) & 1 == 0 for i in range(n))
                        for s in range(1, 1 << n, 2))
            assert fixed == 1 << (cycle_count(p) - 1)
        assert {m for m in indices(zeta(vector(existence, len(arcs)))) if m.bit_count() <= n} == ts
        for mask in range(1 << (len(arcs) - 1)):
            assert cut_rank(ts, mask) == cut_rank(parity, mask)
    for n, expected in enumerate([2, 6, 12, 31, 64, 160], start=3):
        arcs = list(product(range(n), repeat=2))
        ts = tour_support(n, arcs)
        cut = (1 << (n * (n // 2))) - 1
        assert cut_rank(ts, cut) == expected
        # One representative per distinct image of the upper rows.
        reps = {}
        for t in ts:
            u = t & cut
            reps[tuple(sorted((a.bit_length() - 1) % n for a in bits(u)))] = t
        assert len(reps) == comb(n, n // 2) - 1
        assert all(((a & cut) | (b & ~cut) in ts) == (a == b)
                   for a in reps.values() for b in reps.values())
    print("HC: all arc bipartitions through n=4, row minors and ranks through n=8 OK")


def selector(k, pad=0):
    # Vertex 0 is c_0. The tail of the backbone has pad extra vertices.
    n = 11 * k + 1 + pad
    adj = [set() for _ in range(n)]
    base = 2 * k + 1 + pad
    for i in range(2 * k + pad):
        adj[i].add(i + 1)

    def segment(a):
        for u in (a, a + 1):
            adj[u].add(u + 1)
            adj[u + 1].add(u)

    variable = {}
    for i in range(k):
        a = base + 6 * i
        segment(a)
        segment(a + 3)
        adj[i].add(a)
        adj[a + 5].add(i + 1)
        adj[a + 2].add(a + 3)
        adj[a + 3].add(0)
        adj[base - 1].add(a + 2)
        b = base + 6 * k + 3 * i
        segment(b)
        adj[k + i].add(b)
        adj[b + 2].add(k + i + 1)
    for i, j in product(range(k), repeat=2):
        a, b = base + 6 * i, base + 6 * k + 3 * j
        adj[a].add(b + 2)
        adj[b].add(a + 5)
        variable[a, b + 2] = 1 << (i * k + j)
        variable[b, a + 5] = 1 << (k * k + i * k + j)
    return adj, variable


def enumerate_tours(adj, variable):
    answer = Counter()
    full = (1 << len(adj)) - 1

    def dfs(v, seen, used):
        if seen == full:
            if 0 in adj[v]:
                answer[used | variable.get((v, 0), 0)] += 1
            return
        for w in adj[v]:
            if not seen & (1 << w):
                dfs(w, seen | (1 << w), used | variable.get((v, w), 0))

    dfs(0, 1, 0)
    return answer


def projection_checks():
    # One clause on two signed literals. Each path carries a variable on
    # an ordinary forward arc. Check the direction and the unique extension.
    for signs in product([0, 1], repeat=2):
        adj = [set() for _ in range(15)]
        weights = {}
        for i, positive in enumerate(signs):
            start = 3 + 6 * i
            end = start + 5
            adj[i].update([start, end])
            adj[start].add(1 - i)
            adj[end].add(1 - i)
            for j in range(start, end):
                adj[j].add(j + 1)
                adj[j + 1].add(j)
            a, b = start + 2, start + 3
            if not positive:
                a, b = b, a
            adj[a].remove(b)
            adj[a].add(2)
            adj[2].add(b)
            weights[start, start + 1] = 1 << i
        expected = Counter(mask for mask in range(4)
                           if sum((mask >> i) & 1 == signs[i] for i in range(2)) == 1)
        assert enumerate_tours(adj, weights) == expected
    # Easy all-cut control. List every length-four directed cycle once.
    for k in (1, 2, 3):
        graph = {}
        for i, j in product(range(k), repeat=2):
            graph[i, k + j] = 1 << (i * k + j)
            graph[k + j, 2 * k + j] = 0
            graph[2 * k + j, 3 * k + i] = 1 << (k * k + i * k + j)
            graph[3 * k + i, i] = 0
        found = Counter()
        for path in permutations(range(4 * k), 4):
            if path[0] == min(path):
                arcs = list(zip(path, path[1:] + path[:1]))
                if all(a in graph for a in arcs):
                    found[sum(graph[a] for a in arcs)] += 1
        assert found == Counter((1 << i) | (1 << (k * k + i)) for i in range(k * k))
    print("Projection: signed exactly-one gadgets and directed 4-cycle control OK")


def binary_blocks(t):
    adj = [set() for _ in range(5 * t)]
    var = {}
    for i in range(t):
        s, a, b, c, e = range(5 * i, 5 * (i + 1))
        adj[s].update([a, c])
        adj[a].update([b, e])
        adj[c].update([b, e])
        adj[b].update([a, c])
        adj[e].add((e + 1) % (5 * t))
        var[s, a] = 1 << i
        var[c, b] = 1 << (t + i)
    return adj, var


def selector_checks():
    for t in range(1, 7):
        terms = enumerate_tours(*binary_blocks(t))
        assert terms == Counter(x | (((1 << t) - 1 - x) << t) for x in range(1 << t))
        assert cut_rank(terms, (1 << t) - 1) == 1 << t
    for k, pad in [(1, 0), (1, 4), (2, 0), (2, 3), (3, 0), (4, 0)]:
        m = k * k
        terms = enumerate_tours(*selector(k, pad))
        assert terms == Counter((1 << i) | (1 << (m + i)) for i in range(m))
        if k <= 3:
            assert all(sum(c for t, c in terms.items() if t & x == t)
                       == ((x >> m) & x).bit_count() for x in range(1 << (2 * m)))
    for r in range(1, 10):
        for is_or in (False, True):
            rows = [[int(bool(x & y)) if is_or else (x & y).bit_count() % 2
                     for y in range(1 << r)] for x in range(1 << r)]
            assert rank2(sum(v << j for j, v in enumerate(row)) for row in rows) == (
                (1 << r) - 1 if is_or else r)
            if r <= 5:
                assert rank_q(rows) == (1 << r) - 1
    # Count disjoint ordered pairs under three deterministic colorings.
    n = 12
    arcs = list(permutations(range(n), 2))
    for color in (lambda i, j: i < j, lambda i, j: i % 2, lambda i, j: (i + j) % 2):
        red = {a for a in arcs if color(*a)}
        blue = set(arcs) - red
        d = sum(not set(a) & set(b) for a in red for b in blue)
        good = sum((a, b) in red and (c, e) in blue for a, b, c, e in permutations(range(n), 4))
        assert good == d >= len(red) * (len(blue) - 4 * n)
    print("Selector: all tours k=1..4, all assignments k<=3, OR/IP ranks and colors OK")


def easy_grid():
    # Label (incoming bit, outgoing bit) encoded as 2 * incoming + outgoing.
    def constraint(i):
        j = (i + 1) % 4
        return [4 * i + 1, 4 * i + 3, 4 * j + 2, 4 * j + 3]

    factors = [(0, list(range(4 * i, 4 * i + 4))) for i in range(4)]
    factors += [(1, constraint(i)) for i in range(4)]
    tests = [(c, sum(1 << j for j in variables)) for c, variables in factors]
    easy = [int(all(c ^ ((m & variables).bit_count() & 1) for c, variables in tests))
            for m in range(1 << 16)]
    target = {sum(1 << (4 * i + 2 * a[i - 1] + a[i]) for i in range(4))
              for a in product(range(2), repeat=4)}
    anf = indices(zeta(easy))
    assert len(target) == 16 and {m for m in anf if m.bit_count() <= 4} == target
    assert easy != zeta(vector(target, 16))
    formal_slice = {sum(1 << (4 * i + x) for i, x in enumerate(choices))
                    for choices in product(range(4), repeat=4)}
    # 4-bit exponent fields suffice for this product and its formal square.
    p = {0}
    for c, variables in factors:
        out = p.copy() if c else set()
        for var in variables:
            for t in p:
                toggle(out, t + (1 << (4 * var)))
        p = out
    assert len(p) == 49438
    for power in [1, 2]:
        folded, raw = set(), set()
        for t in p:
            exps = [((power * t) >> (4 * j)) & 15 for j in range(16)]
            m = sum(1 << j for j, e in enumerate(exps) if e)
            toggle(folded, m)
            if max(exps) == 1 and sum(exps) == 4:
                toggle(raw, m)
        assert folded == anf and raw == (formal_slice if power == 1 else set())
    assert cut_rank(formal_slice, 0x0F0F) == 1
    for left in range(16):
        cut = sum(15 << (4 * j) for j in range(4) if left >> j & 1)
        boundary = sum(((left >> i) ^ (left >> ((i + 1) % 4))) & 1 for i in range(4))
        assert cut_rank(target, cut) == 1 << boundary
        assert cut_rank(indices(easy), cut) == cut_rank(anf, cut) >= 1 << boundary
    print("C4 grid: 65536 values, 49438 formal terms, squaring, all slot cuts OK")
    return factors, target


def paid_cuts(gates, d, w, expected):
    """Compute coefficients and reverse contexts as packed functions on all labels."""
    nlabels = 1 << w
    words = 1 << (d * w)
    all_words = (1 << words) - 1
    masks = (1 << d) - 1
    assert d >= 2
    tables = []
    for op, a, b in gates:
        p = defaultdict(int)
        if op == "x":
            p[1 << a] = sum(1 << u for u in range(words)
                            if (u >> (w * a)) & (nlabels - 1) == b)
        elif op == "1":
            p[0] = all_words
        elif op == "+":
            for h in [a, b]:
                for s, t in tables[h].items():
                    p[s] ^= t
        else:
            assert op == "*"
            for u, r in tables[a].items():
                for v, t in tables[b].items():
                    p[u | v] ^= r & t
        tables.append({s: t for s, t in p.items() if t})
    assert tables[-1][masks] == expected
    # A state is (current set, union of the sibling sets seen above).
    pending = [defaultdict(int) for _ in gates]
    pending[-1][masks, 0] = all_words
    stops = defaultdict(int)
    touched = defaultdict(set)
    for g in reversed(range(len(gates))):
        op, a, b = gates[g]
        for (s, outside), values in pending[g].items():
            if not values or s not in tables[g]:
                continue
            assert (s | outside) == masks
            if 3 * s.bit_count() <= 2 * d:
                assert 3 * s.bit_count() > d
                stops[g, s] ^= values & tables[g][s]
                touched[g, s].add(outside & s)
            elif op == "+":
                for h in (a, b):
                    pending[h][s, outside] ^= values
            else:
                assert op == "*"
                for u, r in tables[a].items():
                    for v, t in tables[b].items():
                        if u | v != s:
                            continue
                        if u.bit_count() >= v.bit_count():
                            pending[a][u, outside | v] ^= values & t
                        else:
                            pending[b][v, outside | u] ^= values & r
    total = 0
    groups = defaultdict(int)
    prices = Counter()
    ranks = {}
    for (g, s), arr in stops.items():
        cut = sum((nlabels - 1) << (w * i) for i in range(d) if s >> i & 1)
        pts = [b.bit_length() - 1 for b in bits(arr)]
        rk = cut_rank(pts, cut)
        charge = sum(nlabels ** j.bit_count() for j in touched[g, s])
        assert rk <= charge
        ranks[g, s] = (rk, charge)
        prices[s] += charge
        groups[s] ^= arr
        total ^= arr
    assert total == expected
    for s, arr in groups.items():
        cut = sum((nlabels - 1) << (w * i) for i in range(d) if s >> i & 1)
        assert cut_rank([b.bit_length() - 1 for b in bits(arr)], cut) <= prices[s]
    return ranks


def context_checks(factors, target):
    def grid_word(m):
        return sum((((m >> (4 * i)) & 15).bit_length() - 1) << (2 * i) for i in range(4))

    expected = sum(1 << grid_word(m) for m in target)
    for skew in [False, True]:
        gates = [("x", i, a) for i in range(4) for a in range(4)] + [("1", 0, 0)]

        def gate(op, a, b):
            gates.append((op, a, b))
            return len(gates) - 1

        def add(xs):
            z = xs[0]
            for x in xs[1:]:
                z = gate("+", z, x)
            return z

        last = 16
        for c, variables in factors:
            if skew:
                last = add(([last] if c else []) + [gate("*", last, i) for i in variables])
            else:
                last = gate("*", last, add(([16] if c else []) + variables))
        for _ in range(2):
            assert paid_cuts(gates, 4, 2, expected)
            last = gate("*", last, last)
    # A 2t-slot factor, followed by t two-slot overlaps. One stop saturates 2^t.
    for t in (1, 2, 3):
        d = 3 * t
        gates = [("x", i, a) for i in range(d) for a in range(2)]
        last = add([0, 1])
        for i in range(1, 2 * t):
            last = gate("*", last, add([2 * i, 2 * i + 1]))
        stop = last
        for i in range(t):
            pair = add([gate("*", 2 * i + j, 2 * (2 * t + i) + j) for j in range(2)])
            last = gate("*", last, pair)
        expected = sum(1 << x for x in range(1 << d)
                       if x >> (2 * t) == (x & ((1 << t) - 1)))
        assert paid_cuts(gates, d, 1, expected)[stop, (1 << (2 * t)) - 1] == (1 << t, 1 << t)
    print("Balanced contexts: two grid DAGs and their squares, tight charges 2,4,8 OK")


def price_checks():
    # Rational bounds for the union bound and the shared-label overhead.
    assert Fraction(9, 128) - (Fraction(1, 3) - Fraction(1, 128)) * Fraction(1, 2) < -Fraction(1, 16)
    assert 128 * 3 < 2 ** 9
    assert 2 * 2 ** 2 < 3 ** 2
    for d in [384, 768, 3840, 38400, 384000]:
        b, e = d // 128, 17 * d
        m = (34 * d - 1).bit_length()
        w = (1 << 20) * d * (isqrt(m - 1) + 1)
        assert Fraction(w * b, 16 * e) > 4 * d * (isqrt(m - 1) + 1)
        # lambda = sqrt(b)/(4e). Cancel sqrt(b) before doing arithmetic.
        assert Fraction(w * b, 4 * e) - Fraction(w * b, 8 * e) - Fraction(w * b, 16 * e) == Fraction(w * b, 16 * e)
    # Verify the rank-one cut summand price using squared lengths:
    # sqrt(1 - 2 dot + norm_sq) <= 1 - dot + norm_sq / 2.
    for e in range(1, 25):
        for b in range(1, e + 1):
            norm_sq = Fraction(b, 16 * e ** 2)
            for dot in [Fraction(k, 4 * e) for k in (-1, 0, 1)]:
                rhs = 1 - dot + norm_sq * Fraction(1, 2)
                assert rhs >= 0 and 1 - 2 * dot + norm_sq <= rhs ** 2
    # Check the conditional-expectation kernel for partial permutation completions.
    for d in range(2, 7):
        for h in range(d + 1):
            for a in range(d + 1):
                actual = Counter(sum(j >= h for j in p[:a]) for p in permutations(range(d)))
                for j in range(a + 1):
                    assert Fraction(actual[j], sum(actual.values())) == Fraction(
                        comb(d - h, j) * comb(h, a - j), comb(d, a))
    print("Price and expansion: rational margins and permutation counts OK")


def output_checks():
    # Apply products of (R_i - I), with R_i Boolean interpolation in variable i.
    for k in range(1, 5):
        for a in product(range(k + 1), repeat=4):
            if sum(a) + 2 <= k:
                for i in range(4):
                    for add in (1, 2):
                        perturbed = tuple(v + add * (i == j) for j, v in enumerate(a))
                        assert sum(perturbed) < k or max(perturbed) > 1
        raised = (2,) + (1,) * (k - 1)
        assert sum(raised) == k + 1 and tuple(int(x > 0) for x in raised) == (1,) * k
    for family in ({0}, downward([3, 5, 9]), downward([15])):
        pairs = sum((u | v) in family for u in family for v in family)
        assert sum(3 ** s.bit_count() for s in family) == pairs <= len(family) ** 2
    for mon in product(range(5), repeat=4):
        repeats = sum(1 << i for i, a in enumerate(mon) if a >= 2)
        expected = tuple(int(a > 0) for a in mon)
        for mask in (repeats, 15):
            result = set()
            for s in subsets(mask):
                for t in subsets(s):
                    toggle(result, tuple(int(a > 0) if t >> i & 1 else a
                                         for i, a in enumerate(mon)))
            assert result == {expected}
    # Degree-only protection cannot remove lower-support contamination.
    bad = set()
    for mon in [(2, 2, 1), (1, 1, 1)]:
        for s in (0, 1, 2, 4):
            for t in subsets(s):
                r = tuple(1 if t >> i & 1 else a for i, a in enumerate(mon))
                if sum(r) == 4:
                    toggle(bad, r)
    assert bad == {(1, 2, 1), (2, 1, 1)}
    # Slot projection. Each slot has two labels. A mixed slot contributes nothing.
    for mon in product(range(4), repeat=6):
        reduced = tuple(int(a > 0) for a in mon)
        eligible = all(sum(reduced[i:i + 2]) == 1 for i in (0, 2, 4))
        contributing = []
        for mask in range(8):
            good = True
            for i in range(3):
                a, b = mon[2 * i:2 * i + 2]
                linear = (a + b == 1)
                boolean = (bool(a) != bool(b))
                good &= (linear ^ boolean) if mask >> i & 1 else linear
            if good:
                contributing.append(mask)
        actual = sum(1 << i for i in range(3) if max(mon[2 * i:2 * i + 2]) >= 2)
        assert contributing == ([actual] if eligible else [])
    print("Output corrections: 625 exponent profiles, 4096 slot monomials OK")


def downward(ms):
    return {0} | {t for m in ms for t in subsets(m)}


def derivative(f, mask):
    return {m ^ mask for m in f if mask & m == mask}


def times_h(poly, b):
    # Terms are (variables of exponent one, variables of exponent two).
    result = set()
    for u, v in poly:
        assert not (u | v) & b
        toggle(result, (u | b, v))
        toggle(result, (u, v | b))
    return result


def lift(df, dg, qs):
    # Group derivative pairs by symmetric difference and intersection.
    blocks = defaultdict(lambda: defaultdict(set))
    for p, fp in df.items():
        for q, gq in dg.items():
            arr = blocks[p ^ q][p & q]
            for u in fp:
                for v in gq:
                    toggle(arr, (u ^ v, u & v))
    ans = {s: set() for s in qs}
    for d, block in blocks.items():
        assert downward(block) == set(block)
        # Weighted superset zeta, performed in-place.
        for b in sorted({b for s in block for b in bits(s)}):
            for s in block:
                if s & b:
                    block[s ^ b] ^= times_h(block[s], b)
        for s, poly in block.items():
            if d | s in ans:
                ans[d | s] ^= poly
    return ans


def check_lift(f, g, qs):
    df, dg = downward(f), downward(g)
    left = df & {q | t for q in qs for t in dg}
    right = dg & {q | t for q in qs for t in df}
    got = lift({p: derivative(f, p) for p in left}, {q: derivative(g, q) for q in right}, qs)
    fg = convolution(f, g)
    assert all(poly == {(m, 0) for m in derivative(fg, q)} for q, poly in got.items())
    return left, right


def dag_lift(n, gates):
    # Build the nonuniform request lists from independent value tables.
    truth = [[int(bool(x & b)) for x in range(1 << n)] for b in bits((1 << n) - 1)]
    for op, u, v in gates:
        truth.append([(a ^ b) if op == "+" else (a & b) for a, b in zip(truth[u], truth[v])])
    anf = [indices(zeta(t)) for t in truth]
    active = [downward(f) for f in anf]
    requests = [{0} for _ in truth]
    for i in reversed(range(n, len(truth))):
        op, u, v = gates[i - n]
        for child, other in [(u, v), (v, u)]:
            extras = {0} if op == "+" else active[other]
            requests[child] |= active[child] & {p | q for p in requests[i] for q in extras}
    # The compiler now uses just the wiring and these fixed request lists.
    arrays = []
    for i, req in enumerate(requests):
        assert req == downward(req)
        if i < n:
            arr = {p: derivative({1 << i}, p) for p in req}
        else:
            op, u, v = gates[i - n]
            if op == "+":
                arr = {p: arrays[u].get(p, set()) ^ arrays[v].get(p, set()) for p in req}
            else:
                formal = lift(arrays[u], arrays[v], req)
                assert all(not squared for poly in formal.values() for _, squared in poly)
                arr = {p: {x for x, _ in formal[p]} for p in req}
        assert arr == {p: derivative(anf[i], p) for p in req}
        arrays.append(arr)
    return arrays[-1][0], max(map(len, requests))


def hc_dags():
    for n in (3, 4):
        arcs = list(permutations(range(n), 2))
        m = len(arcs)
        tours = tour_support(n, arcs)
        for existence in (False, True):
            gates = []

            def node(op, u, v):
                gates.append((op, u, v))
                return m + len(gates) - 1

            def monomial(t):
                variables = [b.bit_length() - 1 for b in bits(t)]
                root = variables[0]
                for i in variables[1:]:
                    root = node("*", root, i)
                return root

            terms = [monomial(t) for t in sorted(tours)]
            root = terms[0]
            for other in terms[1:]:
                pair = node("+", root, other)
                root = node("+", pair, node("*", root, other)) if existence else pair
            result, size = dag_lift(m, gates)
            assert {x for x in result if x.bit_count() <= n} == tours
            assert (result == tours) == (not existence)
            assert size >= 1
            if n == 3:
                node("*", root, root)
                assert dag_lift(m, gates)[0] == result
    print("DAG compiler: all requested derivatives on shared HC circuits n=3,4 OK")


def derivative_checks():
    # Every three-bit pair, including semantic squares. Vary the requested family.
    fs = [{j for j in range(8) if enc >> j & 1} for enc in range(256)]
    requests = {tuple(sorted(downward(f))) for f in fs}
    assert len(requests) == 19
    families = sorted(requests)
    for i, f in enumerate(fs):
        for j, g in enumerate(fs):
            check_lift(f, g, set(families[(i + 13 * j) % len(families)]))
    # Exhaust all requests and pairs on two bits.
    for f, g in product(fs[:16], repeat=2):
        for q in families:
            if max(q) < 4:
                check_lift(f, g, set(q))
    # Single-variable products with large accumulated queries at a middle gate.
    for n in range(1, 9):
        m = (1 << n) - 1
        qs = {0}
        for b in bits(m):
            qs = downward([m]) & {q | s for q in qs for s in (0, b)}
        assert len(qs) == 1 << n
    print("Derivative lift: 65536 three-bit pairs, all two-bit requests, accumulation OK")


def schedule_checks():
    # Verify the collision-pair count and the averaging identity for block coloring.
    for n in (6, 7, 8):
        arcs = list(permutations(range(n), 2))
        for schedule in [arcs, arcs + arcs[::-1], arcs + arcs[1::2] + arcs[::2]]:
            for count in (4, 7, 9):
                seen = {e: 0 for e in arcs}
                for j, e in enumerate(schedule):
                    seen[e] |= 1 << (j * count // len(schedule))
                good = [(a, b) for a in arcs for b in arcs if not set(a) & set(b)
                        and not seen[a] & seen[b]]
                assert len(good) >= (len(arcs) * (n - 2) * (n - 3)
                                     - len(schedule) * ((len(schedule) + count - 1) // count))
                weighted = sum(Fraction(1, 1 << (seen[a] | seen[b]).bit_count()) for a, b in good)
                hits = sum(sum((seen[a] & ~red) == 0 and (seen[b] & red) == 0 for a, b in good)
                           for red in range(1 << count))
                assert weighted == Fraction(hits, 1 << count)
    print("Oblivious schedules: exact disjoint pairs and block coloring averages OK")


def main():
    algebra()
    context_checks(*easy_grid())
    matching_ghosts()
    xor_gadget()
    all_cuts()
    selector_checks()
    projection_checks()
    schedule_checks()
    price_checks()
    output_checks()
    derivative_checks()
    hc_dags()
    print("PASS Seam 39A")


if __name__ == "__main__":
    main()
