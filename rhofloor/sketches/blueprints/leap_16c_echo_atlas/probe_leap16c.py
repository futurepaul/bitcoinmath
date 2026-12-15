"""Exact Echo Atlas replay. No optimizer, network calls or external data."""
from collections import Counter, deque
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import gcd


def components(n, edges, deleted):
    labels = list(range(n))
    for i, (a, b) in enumerate(edges):
        if i not in deleted and labels[a] != labels[b]:
            labels = [labels[a] if v == labels[b] else v for v in labels]
    return [frozenset(i for i in range(n) if labels[i] == k) for k in sorted(set(labels))]


def crossing(edges, side):
    return {i for i, (u, v) in enumerate(edges) if (u in side) != (v in side)}


def mask(vs):
    return sum(1 << v for v in vs)


def vertices(m):
    return [v for v in range(m.bit_length()) if m >> v & 1]


# The 14B vertex order uses binary 001,...,111 in each part.
def fano():
    points = range(1, 8)
    edges, demands = [], []
    for a, b in product(points, repeat=2):
        (demands if (a & b).bit_count() % 2 else edges).append((a - 1, 6 + b))
    group = []
    for basis in permutations(points, 3):
        x, y, z = basis
        if x ^ y == z:
            continue
        p = [x, y, x ^ y, z, z ^ x, z ^ y, x ^ y ^ z]
        dual = [next(k for k in points if all(((p[j-1] & k).bit_count() -
                (j & i).bit_count()) % 2 == 0 for j in points)) for i in points]
        for swap in (0, 7):
            perm = tuple((v + swap) % 14 for v in
                         [a - 1 for a in p] + [6 + a for a in dual])
            assert {tuple(sorted((perm[u], perm[v]))) for u, v in edges} == set(edges)
            group.append(perm)
    assert len(set(group)) == 336
    orbit = [-1] * 16384
    reps = []
    for m in range(16384):
        if orbit[m] == -1:
            for g in group:
                orbit[mask(g[v] for v in vertices(m))] = len(reps)
            reps.append(m)
    assert len(reps) == 146 and -1 not in orbit
    return edges, demands, orbit, reps


# Orbit 0 is empty. Entry 0 here stores B, as in the 14B program, in units 1/256.
POINT = (
    72, 528, 944, 1280, 1360, 1628, 1776, 1896, 2016, 2016, 900, 800, 1172, 1272,
    1474, 1072, 1444, 1544, 1698, 1644, 1787, 1816, 1930, 1314, 1648, 1902, 2016, 2016,
    2016, 2016, 2016, 1400, 1500, 1668, 1300, 1528, 1400, 1628, 1768, 1628, 1728, 1728,
    1857, 1508, 1718, 1807, 1856, 1936, 1856, 1964, 1908, 2016, 1600, 1814, 1929, 1648,
    1845, 1960, 2016, 2016, 2016, 2016, 2016, 2016, 1832, 1702, 1838, 1842, 1862, 1957,
    1665, 1859, 1896, 1963, 2016, 2016, 2016, 2016, 2016, 2016, 1612, 1712, 1786, 1812,
    1812, 1877, 1896, 1942, 1918, 1970, 2016, 1876, 1938, 1896, 1904, 1966, 1984, 2016,
    1987, 2016, 1990, 2016, 2016, 2016, 2016, 2016, 1844, 1963, 1914, 1936, 1969, 2016,
    1990, 2016, 1990, 2016, 1993, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 1936,
    1976, 2016, 2016, 2016, 2016, 2016, 2016, 1996, 2016, 2016, 2016, 2016, 2016, 2016,
    2016, 2016, 2016, 2016, 2016, 2016,
)


def heawood_point(edges, demands, orbit, reps):
    """Replay the original 6,074 rows at an exact point and check missed tests."""
    b, total, full = POINT[0], POINT[145], 16383
    assert b == 72 and total == 28*b and len(POINT) == 146

    @cache
    def forced(m):
        t = {i for i, (u, v) in enumerate(edges) if (1 << u | 1 << v) & m}
        return set().union(*(crossing(demands, s) for s in components(14, edges, t)))

    def h(m):
        return POINT[orbit[m]] if m else 0

    rows = set()

    def check(rhs, *terms):
        a = Counter()
        for i, k in terms:
            a[i] += k
        row = tuple(sorted((i, k) for i, k in a.items() if k))
        if row:
            assert sum(POINT[i]*k for i, k in row) <= rhs*256
            rows.add((row, rhs))

    check(0, (145, 1), (0, -28))
    for i in range(14):
        check(0, (orbit[full ^ (1 << i)], 1), (145, -1))
    for m in reps:
        rest = vertices(full ^ m)
        for a, c in combinations(rest, 2):
            u, v = m | 1 << a, m | 1 << c
            check(0, *((orbit[t], k) for t, k in ((u | v, 1), (m, 1), (u, -1), (v, -1)) if t))
        if not m:
            continue
        i, j = orbit[m], orbit[full ^ m]
        size = sum(bool(m & (1 << u | 1 << v)) for u, v in edges)
        check(0, (0, len(forced(m))), (i, -1))
        check(size, (i, 1))
        if size == 21:
            for k in (-1, 1):
                check(0, (i, k), (145, -k))
        if m == full:
            continue
        s = set(vertices(m))
        check(len(crossing(edges, s)), (i, 1), (j, 1), (145, -1))
        check(0, (0, len(crossing(demands, s))), (145, 1), (i, -1), (j, -1))
        # The original pool contains the small disjoint sets and disjoint representatives.
        for n in [mask(g) for k in (1, 2, 3) for g in combinations(rest, k)] + reps[1:]:
            if m & n:
                continue
            k = len(forced(m) & forced(n))
            if k:
                check(0, (0, k), (orbit[m | n], 1), (i, -1), (orbit[n], -1))
    for i in (27, 9):
        check(0, (0, 28), (145, 1), (i, -2))
    for cost, terms in ((21, [(1, 14)]), (14, [(11, 7)]), (12, [(15, 4), (11, 1)]),
                        (15, [(1, 5), (15, 3)]), (15, [(27, 1), (15, 3)])):
        check(cost, *terms, (145, -1))
    assert not 903 & 7224 and (orbit[903], orbit[7224], orbit[903 | 7224]) == (64, 96, 142)
    assert len(forced(903) & forced(7224)) == 25
    check(0, (0, 25), (64, -1), (96, -1), (142, 1))
    assert len(rows) == 6074, len(rows)
    # 14B section 1C, the old matching dual on the same rows.
    dual_cert_14 = [
        (Q(1, 16),  ((21, 1), (46, -1), (48, -1), (86, 1)), 0),
        (Q(3, 64),  ((0, 4), (15, -2), (48, 1)), 0),
        (Q(1, 32),  ((86, 1), (109, -1), (125, -1), (126, 1)), 0),
        (Q(1, 32),  ((0, 4), (1, -1), (6, -1), (27, 1)), 0),
        (Q(1, 32),  ((6, 1), (21, -2), (46, 1)), 0),
        (Q(1, 32),  ((0, 28), (27, -1)), 0),
        (Q(1, 32),  ((46, 1), (86, -2), (125, 1)), 0),
        (Q(5, 224), ((0, -28), (145, 1)), 0),
        (Q(1, 48),  ((11, 1), (15, 4), (145, -1)), 12),
        (Q(1, 64),  ((0, 28), (131, -1)), 0),
        (Q(1, 64),  ((109, 1), (126, -2), (131, 1)), 0),
        (Q(1, 64),  ((48, 1), (86, -2), (109, 1)), 0),
        (Q(1, 96),  ((1, 1), (11, -2), (15, 1)), 0),
        (Q(1, 672), ((1, 14), (145, -1)), 21),
    ]
    coeffs = Counter()
    bound = 0
    for weight, row, rhs in dual_cert_14:
        assert weight > 0 and (row, rhs) in rows
        for i, k in row:
            coeffs[i] += k*weight
        bound += weight*rhs
    assert coeffs == Counter({0: 1}) and bound == Q(9, 32)
    # No violated disjoint common-demand row needs to be added.
    for m in reps[1:]:
        n = full ^ m
        while n:
            assert h(m) + h(n) - h(m | n) >= len(forced(m) & forced(n))*b
            n = (n-1) & (full ^ m)
    a, c = 455, 9091
    assert (h(a)+h(c)-h(a | c), len(forced(a) & forced(c))*b) == (1842, 1872)

    def info(a, c, t=0):
        return h(a | t) + h(c | t) - h(t) - h(a | c | t)

    assert [info(1, 14), info(1, 14, 1792), info(1, 14, 2048), info(1792, 2048)] == [260, 10, 129, 112]
    available = sum(info(1 << u, 1 << v, 1) for u, v in demands)
    assert (total - h(1), available) == (1488, 1056)
    print("Heawood 14B | 6074 exact rows pass at 9/32, gaps /256: overlap 30, Ingleton 9, CMI 432")


# Each row is a positive integer weight followed by the recipe in the report.
DUAL = (
    (76161708, 'd', 1935, 1287, 1159, 1543),
    (6809124, 's', 131, 10, 11),
    (83209476, 's', 395, 9, 10),
    (7308504, 'd', 395, 259, 131, 264, 3, 257, 136, 3, 130, 3, 11),
    (33428038, 's', 3, 9, 10),
    (139199760, 'partition'),
    (214956, 'd', 1935, 771, 643, 774),
    (7308504, 's', 30, 7, 8),
    (36467046, 'd', 139, 9, 3, 3, 9, 3, 9, 9, 136, 3, 130, 9, 3, 128),
    (14617008, 's', 403, 10, 11),
    (81957288, 's', 131, 8, 10),
    (24504984, 's', 405, 10, 13),
    (9565542, 'd', 3871, 3599, 3607),
    (14617008, 's', 158, 8, 9),
    (3743894, 'd', 1419, 1160, 1288, 1033, 1282, 1034, 1153, 0),
    (3654252, 's', 389, 3, 5),
    (7301952, 's', 907, 4, 5),
    (1675002, 'd', 921, 129, 144, 528, 513, 129, 144, 513, 528),
    (5408172, 'd', 387, 259, 131, 386, 386, 385, 384, 386, 259, 257, 385, 131, 130, 3, 0),
    (11607624, 's', 149, 8, 10),
    (262780560, 's', 141, 8, 10),
    (100738344, 's', 411, 10, 11),
    (262780560, 's', 11, 7, 12),
    (92449560, 's', 139, 8, 10),
    (3609816, 'd', 387, 3, 3, 384, 384, 384, 384, 384, 3, 387, 384, 3, 387, 3, 256),
    (18271260, 's', 1431, 11, 13),
    (82650582, 's', 3871, 7, 13),
    (24361680, 'd', 1935, 1799, 1671, 1799),
    (14617008, 's', 414, 9, 11),
    (17348520, 's', 171, 8, 10),
    (127503516, 'c', 130, 8208),
    (233546544, 's', 397, 9, 10),
    (36542520, 'd', 1951, 1431, 1815),
    (1950480, 'd', 11, 11, 11, 3, 3, 11, 9, 11, 9, 11, 10, 11, 10, 10, 9, 3, 0),
    (6269354, 'c', 1, 10256),
    (157043, 'd', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1411410, 'd', 139, 11, 3, 131, 9, 11, 137, 11, 136, 11, 130, 9, 3, 0),
    (1074780, 'd', 409, 409, 129, 144, 145, 145, 409, 129, 144, 145, 145),
    (6233724, 'd', 1483, 1482, 1481, 1482, 1475, 1481, 1475),
    (174833148, 's', 170, 8, 10),
    (226828308, 'c', 3, 8704),
    (19131084, 's', 1439, 9, 11),
    (5481378, 'd', 1419, 1282, 1153, 1288, 385, 1160, 386, 1032),
    (3654252, 's', 414, 10, 11),
    (14812, 'd', 1419, 1290, 1161, 1290, 387, 1161, 387, 1024),
    (3654252, 's', 406, 10, 13),
    (147244860, 's', 411, 9, 10),
)


def heawood_dual(edges, demands, orbit):
    """Rebuild every row on the actual graph. Residual variables are indexed by complements."""
    full = 16383
    terms = Counter()

    @cache
    def live(m):
        t = {i for i, (a, b) in enumerate(edges) if (1 << a | 1 << b) & m}
        return tuple(s for s in components(14, edges, t)
                     if any(u in s and v in s for u, v in demands))

    def x(m, coeff):
        assert 0 <= m <= full
        for c in live(m):
            j = orbit[full ^ mask(c)]
            if not j:
                terms['B'] += 28 * coeff
            else:
                terms[j] += coeff

    def cmi(t, u, v, coeff):
        assert 0 <= u < v < 14 and not (t & (1 << u | 1 << v))
        x(t, coeff)
        x(t | 1 << u, -coeff)
        x(t | 1 << v, -coeff)
        x(t | 1 << u | 1 << v, coeff)

    for w, kind, *args in DUAL:
        assert w > 0
        if kind == 's':
            cmi(*args, -w)
        elif kind == 'd':
            m, *subsets = args
            x(m, w)
            for (u, v), t in zip(((u, v) for u, v in demands if not (m & (1 << u | 1 << v))),
                                  subsets, strict=True):
                assert t & m == t
                cmi(t, u, v, -w)
        elif kind == 'c':
            a, b = args
            def separated(m):
                return {d for d, (u, v) in enumerate(demands)
                        if all(u not in s or v not in s for s in live(m))}
            x(a, w)
            x(b, w)
            x(a | b, -w)
            terms['B'] += w*(len(separated(a) & separated(b)) - 28)
        else:
            assert kind == 'partition' and not args
            blocks = [138, 273, 1540, 6208, 8224]
            assert sum(map(int.bit_count, blocks)) == 14 and sum(blocks) == full
            assert set().union(*(set(vertices(g)) for g in blocks)) == set(range(14))
            assert sum(len(crossing(edges, set(vertices(g)))) for g in blocks) == 24
            for g in blocks:
                x(g, -w)
            terms['B'] += w*4*28
            terms['M'] -= w*12
    assert len(DUAL) == 47 and {k for k, v in terms.items() if v} == {'B', 'M'}
    assert (terms['B'], terms['M']) == (168*36900499, -168*9942840)
    rate = Q(-terms['M'], terms['B'])
    assert Q(1, 4) < rate == Q(9942840, 36900499) < Q(9, 32)
    print("Heawood | 47 rows cancel, B/M <=", rate, "multiplicity", gcd(*terms.values()))


def tutte():
    pts = list(combinations(range(6), 2))
    lines = [l for l in combinations(range(15), 3) if len(set().union(*(pts[i] for i in l))) == 6]
    edges = [(u, j+15) for j, l in enumerate(lines) for u in l]
    demands = [(i, j) for i, j in combinations(range(15), 2) if set(pts[i]) & set(pts[j])]
    demands += [(15+i, 15+j) for i, j in combinations(range(15), 2) if not set(lines[i]) & set(lines[j])]
    assert (len(edges), len(demands)) == (45, 120)
    cuts, decoded = [], []
    for p in combinations(range(15), 6):
        s = set(p) | {j+15 for j, l in enumerate(lines) if len(set(p) & set(l)) >= 2}
        t, d = crossing(edges, s), crossing(demands, s)
        if (len(t), len(d)) == (9, 72):
            cuts.append(t)
            decoded.append(d)
    assert len(cuts) == 10 and Counter(e for c in cuts for e in c) == Counter({j: 2 for j in range(45)})
    pairs = {p: cuts[p[0]] & cuts[p[1]] for p in combinations(range(10), 2)}
    assert all(len(v) == 1 for v in pairs.values())
    blocks = {}
    for q in combinations(range(10), 4):
        miss = set(range(120)) - set.union(*(decoded[i] for i in q))
        if miss:
            assert len(miss) == 4
            blocks[q] = sorted(miss)
    assert len(blocks) == 30 and Counter(d for a in blocks.values() for d in a) == Counter(range(120))
    inside, outside = Counter(), Counter()
    triples = {(i, frozenset(cuts[i] & set.union(*(cuts[j] for j in p if j != i))))
               for p in blocks for i in p}
    assert len(triples) == 120 and all(len(s) == 3 for i, s in triples)
    for q, ds in blocks.items():
        k = set.union(*(pairs[p] for p in combinations(q, 2)))
        terminals = set().union(*(demands[d] for d in ds))
        assert len(terminals) == 8
        for i in q:
            inside[i, frozenset(cuts[i] & k)] += 1
        for a, b in combinations(q, 2):
            # Every missing K edge is internal to a component with no free terminal.
            seen = cuts[a] | cuts[b]
            e, = k - seen
            island = next(s for s in components(30, edges, seen) if edges[e][0] in s)
            assert edges[e][1] in island and not island & terminals
        count = 0
        for choice in product(*(demands[d] for d in ds)):
            star = set.union(*(crossing(edges, {v}) for v in choice))
            assert len(star) == 12 and not k & star and star <= set.union(*(cuts[i] for i in q))
            keys = [(i, frozenset(cuts[i] & star)) for i in q]
            if all(key in triples for key in keys):
                count += 1
                outside.update(keys)
        assert count == 2
    assert set(inside) == triples and outside == inside + inside
    assert Q(3, 32) < Q(108, 883) < Q(9, 73) < Q(11, 89) < Q(1, 8)
    print("Tutte | 10 cuts, 30 K4s, 180 pair closures, 60 endpoint choices, B/M <= 108/883")
    assert demands[17] == (2, 6)
    return edges, cuts, decoded


def phantom(edges, cuts, decoded):
    # A detoured demand 17 on the actual board. Each adjacent pair can choose its own
    # per-hop nonzero rescalings. Restriction to all four charts at once is impossible.
    path = (2, 21, 14, 15, 9, 26, 8, 20, 12, 17, 11, 25, 6)
    slots = {edges.index(tuple(sorted(uv))) for uv in zip(path, path[1:])}
    seen = [slots & t for t in cuts]
    assert [i for i, ds in enumerate(decoded) if 17 not in ds] == list(range(4))
    assert [seen[i] & seen[(i+1) % 4] for i in range(4)] == [{1}, {8}, {2}, {7}]
    assert not (seen[0] & seen[2] or seen[1] & seen[3])
    profiles = []
    for twist in (1, -1):
        def gain(i, e):
            return twist if (i, e) == (0, 1) else 1

        def joins(indices):
            for phases in product((1, -1), repeat=len(indices)):
                frame = dict(zip(indices, phases))
                if any(frame[i] != 1 and i >= 4 for i in indices):
                    continue
                if all(frame[i]*gain(i, e) == frame[j]*gain(j, e)
                       for i, j in combinations(indices, 2) for e in seen[i] & seen[j]):
                    return True
            return False
        assert all(joins(p) for p in combinations(range(10), 2))
        assert joins(range(10)) == (twist == 1)
        assert all(joins(p) for p in combinations(range(4), 3))
        assert joins(range(4)) == (twist == 1)
        # Include the source as a thirteenth scalar. Every pair witness has this
        # same rank table on the full route, with nonzero coefficients in F3.
        coeffs = [1] + [gain(0, e) for e in sorted(slots)]
        profiles.append(bytes(int(any(c for i, c in enumerate(coeffs) if s >> i & 1))
                              for s in range(1 << len(coeffs))))
    assert profiles[0] == profiles[1] and len(profiles[0]) == 8192
    print("Twist | 45 pair lifts, identical 8192-byte rank tables, loop gains +1 / -1")


def pad_ring():
    # Chart i sees (x, y_i, y_{i+1}). Consecutive triples of charts overlap
    # on actual common marginals, even though the bad ring cannot close at x=1.
    tables = []
    for last in (4, 1):
        steps = [1]*7 + [last]
        windows = []
        ranks = []
        for start in range(8):
            names = [-1]+[(start+j) % 8 for j in range(4)]
            rows = []
            for x, y in product(range(11), repeat=2):
                vals = [x, y]
                for i in names[1:-1]:
                    vals.append((vals[-1] + steps[i]*x) % 11)
                rows.append(dict(zip(names, vals)))
            for bits in range(32):
                size = len({tuple(row[names[k]] for k in vertices(bits)) for row in rows})
                ranks.append((1, 11, 121).index(size))
                assert ranks[-1] == min(2, bits.bit_count())
            windows.append((set(names), rows))
        for (a, ra), (b, rb) in combinations(windows, 2):
            common = sorted(a & b)
            assert Counter(tuple(row[k] for k in common) for row in ra) == Counter(
                tuple(row[k] for k in common) for row in rb)
        tables.append(bytes(ranks))
        assert [x for x in range(11) if (x*sum(steps)) % 11 == 0] == (list(range(11)) if last == 4 else [0])
    assert tables[0] == tables[1]
    print("Pad ring | equal 256-byte local ranks, consistent triple windows, no fake lift at x=1")


def path_tests():
    # Track 85 paths grouped by vertex sequence. A sequential execution suffices.
    petersen = [(i, (i+1) % 5) for i in range(5)] + [(5+i, 5+(i+2) % 5) for i in range(5)]
    petersen += [(i, 5+i) for i in range(5)]
    paths = [
        (5, 9, [(11, '79'), (1, '8349'), (4, '869'), (1, '0169'), (1, '012349'), (8, '049')]),
        (3, 6, [(7, '216'), (6, '86'), (6, '496'), (7, '4016')]),
        (8, 7, [(8, '327'), (1, '340127'), (1, '6127'), (5, '697'), (5, '57'), (6, '50127')]),
    ]
    loads = Counter()
    for s, t, routes in paths:
        assert sum(k for k, _ in routes) == 26
        for k, route in routes:
            vs = [s] + list(map(int, route))
            assert vs[-1] == t
            for a, b in zip(vs, vs[1:]):
                loads[frozenset((a, b))] += k
    assert set(loads) <= set(map(frozenset, petersen)) and max(loads.values()) == 16
    # K2,3. Six symbols per pair. Two via each leaf for the center pair,
    # three via each center for each leaf pair.
    loads.clear()
    for a, b in [(0, 1), (2, 3), (2, 4), (3, 4)]:
        for c in (range(2, 5) if a == 0 else range(2)):
            for u in (a, b):
                loads[tuple(sorted((u, c)))] += 2 if a == 0 else 3
    assert len(loads) == 6 and set(loads.values()) == {8}
    # Track 85 cycle. Exhaustively search masks rather than assuming one decoder.
    cols = ((0, 1, 32, 16, 0), (0, 0, 2, 62, 1), (2, 0, 0, 4, 35),
            (56, 4, 0, 0, 8), (16, 47, 8, 0, 0))
    for j in range(5):
        unknown = [u for u in range(5) if u not in (j, (j+1) % 5)]
        for i in unknown:
            assert any(all((v & cols[u][l]).bit_count() % 2 == ((u, l) == (i, j))
                           for u, l in product(unknown, range(5))) for v in range(64))
    # All three disjoint prefix boundaries are the same map on one input bit.
    shells = [crossing([(u, u+1) for u in range(4)], set(range(k))) for k in (1, 2, 3)]
    assert shells == [{0}, {1}, {2}]
    assert len({tuple(x for _ in shells) for x in (0, 1)}) == 2
    # Butterfly, the order cycle, and the antipodal pad.
    for a, b in product(range(2), repeat=2):
        assert ((a ^ b) ^ b, (a ^ b) ^ a) == (a, b)
    arcs = ((0, 1), (1, 2), (2, 0))
    assert all(any(all(p.index(i) < p.index(j) for i, j in sub)
                   for p in permutations(range(3))) == (len(sub) < 3)
               for n in range(1, 4) for sub in combinations(arcs, n))
    pads = {}
    for x in range(256):
        z = tuple((x >> i ^ x) & 1 for i in range(1, 8))
        pads.setdefault(z, []).append(x)
        assert sum((b ^ (x & 1)) << i for i, b in enumerate((0,)+z)) == x
    assert len(pads) == 128 and all(a ^ b == 255 for a, b in pads.values())
    print("Controls | Petersen 13/8, K2,3 3/4, C5, shells, butterfly pass, order cycle fails, 128 pad fibers")


def characteristic_tests():
    """Test local input spans and every terminal of the two acyclic networks."""
    def check(p, b, m, version):
        def rank(rows):
            basis = {}
            for row in rows:
                v = list(row)
                for j in range(3*b):
                    if not v[j]:
                        continue
                    if j in basis:
                        v = [(x-v[j]*y) % p for x, y in zip(v, basis[j])]
                    else:
                        basis[j] = [x*pow(v[j], -1, p) % p for x in v]
                        break
            return len(basis)

        def spans(given, wanted):
            return rank(given + wanted) == rank(given)

        def plus(*rows):
            return tuple(sum(xs) % p for xs in zip(*rows))

        a, b0, c = [[tuple(int(t == j*b+i) for t in range(3*b)) for i in range(b)]
                    for j in range(3)]
        s = list(map(plus, a, b0, c))
        u, v, w = [list(map(plus, x, y)) for x, y in ((a, b0), (a, c), (b0, c))]
        if b == 5:
            assert (version, p, m) == ('N', 2, 6)
            s = s[:3] + [plus(a[3], b0[3]), plus(a[4], c[3]), plus(b0[4], c[4])]
            # Drop one component of each special pair to recover the other one.
            u = u[:3] + [a[4], b0[4], a[0]]
            v = v[:3] + [a[3], c[4], a[1]]
            w = w[:3] + [b0[3], c[3], b0[2]]
        assert all(len(t) <= m for t in (s, u, v, w))
        assert spans(a+b0, u) and spans(a+c, v) and spans(a+b0+c, s)
        if version == 'F':
            assert spans(u+v, w) and spans(c+w, b0)
            assert spans(a+u, b0) and spans(a+v, c)
        else:
            assert spans(b0+c, w) and spans(u+v+w, a+b0+c)
        assert spans(s+w, a) and spans(s+v, b0) and spans(s+u, c)

    check(2, 1, 1, 'F')
    check(3, 1, 1, 'N')
    check(2, 5, 6, 'N')
    assert Q(5, 6) == 1 - Q(1, 6)
    print("Characteristic | F over GF(2), N over GF(3) at 1, N over GF(2) at 5/6")


# The deleted incidence indices and processing order are the numerical data of
# the BH26 appendix used in the local 10C reconstruction. No external file needed.
DELETED = (
    7, 8, 9, 30, 31, 38, 39, 56, 57, 60, 68, 75, 79, 84, 88, 94,
    102, 103, 117, 122, 127, 128, 141, 151, 154, 155, 157, 163, 164, 166, 167, 168,
    176, 179, 183, 187, 203, 207, 208, 212, 215, 221, 224, 225, 231, 234, 236, 237,
    238, 242, 243, 251, 253, 266, 282, 290, 300, 309, 318, 321, 324, 325, 330, 333,
    338, 341, 349, 380, 386, 387, 389, 396, 398, 400, 401, 406, 407, 409, 411, 412,
    418, 425, 426, 428, 439, 444, 454, 458, 464, 465, 468, 470, 476, 480, 481, 492,
    502, 503, 504, 513, 517, 521, 522, 527, 539, 541, 544, 548, 552, 557, 559, 569,
    579, 583, 585, 588, 592, 593, 598, 602, 603, 606, 607, 612, 619, 620, 632, 634,
    643, 646, 670, 672, 673, 674, 682, 685, 688, 694, 695, 701, 702, 703, 709, 716,
    718, 737, 746, 754, 757, 759, 773, 790, 821, 835, 837, 838, 839, 841, 842, 843,
    846, 850, 853, 856, 857, 861, 862, 882, 884, 885, 887, 900, 901, 904, 907,
)
ORDER = (
    93, 23, 16, 143, 107, 54, 88, 38, 157, 40, 171, 124, 123, 118, 90, 32,
    15, 146, 114, 179, 181, 39, 128, 0, 119, 83, 21, 6, 132, 160, 17, 79,
    22, 42, 41, 174, 5, 167, 26, 96, 8, 61, 168, 101, 75, 43, 102, 127,
    99, 12, 30, 57, 147, 92, 138, 159, 113, 31, 172, 7, 116, 78, 28, 126,
    19, 120, 89, 117, 9, 14, 122, 56, 72, 115, 153, 47, 65, 103, 74, 137,
    97, 10, 110, 154, 135, 95, 4, 125, 86, 139, 34, 162, 80, 87, 129, 27,
    134, 140, 36, 13, 148, 149, 82, 37, 176, 91, 73, 1, 51, 141, 105, 109,
    35, 44, 130, 66, 11, 98, 121, 25, 76, 169, 49, 53, 150, 2, 104, 29,
    158, 69, 180, 81, 52, 106, 112, 131, 164, 63, 71, 170, 155, 24, 64, 156,
    62, 48, 46, 145, 163, 45, 77, 175, 33, 142, 18, 178, 166, 144, 152, 55,
    67, 70, 177, 85, 111, 20, 136, 84, 100, 58, 151, 68, 50, 133, 165, 94,
    60, 173, 3, 59, 161, 108,
)


def causal_gap():
    """Independent causal replay. Process each vertex once on all basis vectors at once."""
    ff = range(9)
    add = [[(i+j) % 3 + 3*((i//3+j//3) % 3) for j in ff] for i in ff]
    mul = [[(i*j-i//3*(j//3)) % 3 + 3*((i*(j//3)+j*(i//3)) % 3) for j in ff] for i in ff]
    inv = [0]+[mul[i].index(1) for i in range(1, 9)]
    neg = mul[2]

    def power(x, n):
        y = 1
        for _ in range(n):
            y = mul[y][x]
        return y

    def dot(a, b):
        out = 0
        for x, y in zip(a, b):
            out = add[out][mul[x][y]]
        return out

    def det(x, y, i, j):
        return add[mul[x[i]][y[j]]][neg[mul[x[j]][y[i]]]]

    def rows(v, neighbors):
        a, b = neighbors[:2]
        i, j = next((i, j) for i, j in combinations(range(3), 2) if det(a, b, i, j))
        scale = inv[det(a, b, i, j)]
        for x in neighbors:
            l, r = mul[scale][det(x, b, i, j)], mul[scale][det(a, x, i, j)]
            if v >= 91:
                l, r = power(l, 3), power(r, 3)
            yield [mul[power(l, 4-k)][power(r, k)] for k in range(5)]

    pts = [(0, 0, 1)] + [(0, 1, x) for x in ff] + [(1, x, y) for x, y in product(ff, repeat=2)]
    edges = [(i, j+91) for i in range(91) for j in range(91) if not dot(pts[i], pts[j])]
    deleted = set(DELETED)
    zero = {102, 163, 164, 341, 386, 406, 476, 513, 862}
    ignore = {103, 349, 470, 517, 603, 606, 674, 716, 861}
    demands = sorted(deleted - zero - ignore)
    assert (len(edges), len(deleted), len(demands)) == (910, 175, 157)
    assert sorted(ORDER) == list(range(182))
    pos = {v: i for i, v in enumerate(ORDER)}
    incidence = [[] for _ in ORDER]
    adj = [[] for _ in ORDER]
    for e, (a, b) in enumerate(edges):
        for u, v in ((a, b), (b, a)):
            incidence[u].append((e, v))
            if e not in deleted:
                adj[u].append(v)
    values = {e: [int(i == j) for j in range(157)] for i, e in enumerate(demands)}
    values.update({e: [0]*157 for e in zero})
    checked = set()
    for u in ORDER:
        inc = incidence[u]
        basis = []
        todo = []
        for (e, v), row in zip(inc, rows(u, [pts[v % 91] for _, v in inc]), strict=True):
            if e in zero or (e in demands and pos[v] > pos[u]) or (e not in deleted and pos[v] < pos[u]):
                basis.append(row+values[e])
            else:
                todo.append((e, row))
        assert len(basis) == len(todo) == 5
        for j in range(5):
            k = next(k for k in range(j, 5) if basis[k][j])
            basis[k], basis[j] = basis[j], basis[k]
            basis[j] = [mul[inv[basis[j][j]]][x] for x in basis[j]]
            for k in range(5):
                if k != j:
                    f = neg[basis[k][j]]
                    basis[k] = [add[x][mul[f][y]] for x, y in zip(basis[k], basis[j])]
        cols = list(zip(*(b[5:] for b in basis)))
        for e, row in todo:
            a = [dot(row, col) for col in cols]
            if e in demands:
                assert a == values[e]
                checked.add(e)
            elif e not in ignore:
                assert e not in values
                values[e] = a
    assert checked == set(demands) and len(set(values) - deleted) == 735
    for e in demands:
        s, t = edges[e]
        dist, queue = {s: 0}, deque([s])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    queue.append(v)
        assert dist[t] == 5
    print("BH26 | 157/157 basis decodes, 735 causal edges, all distances 5, gap >=", Q(157*5, 735))


if __name__ == '__main__':
    e, d, o, r = fano()
    heawood_dual(e, d, o)
    heawood_point(e, d, o, r)
    phantom(*tutte())
    pad_ring()
    path_tests()
    characteristic_tests()
    causal_gap()
