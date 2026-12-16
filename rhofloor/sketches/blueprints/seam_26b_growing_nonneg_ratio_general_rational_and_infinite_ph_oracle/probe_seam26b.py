"""Seam 26B. Standalone proof searches, including mask utilities adapted from 25B."""

import math
import os
import resource
import sys
import warnings
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from itertools import combinations_with_replacement
from functools import reduce
from operator import or_

if not __debug__:
    raise RuntimeError("enable assertions")
assert sys.dont_write_bytecode and "error" in sys.warnoptions
assert warnings.filters[0][:3] == ("error", None, Warning)
assert os.nice(0) >= 10 and len(os.sched_getaffinity(0)) == 1
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30

B, R, T = range(2), range(4), range(16)


def words(n):
    return product(B, repeat=n)


def bit(x, i):
    return x >> i & 1


def mask(bits):
    return sum(b << i for i, b in enumerate(bits))


def mm(a, b):
    return mask(any(bit(a, 2 * i + k) and bit(b, 2 * k + j) for k in B) for i, j in words(2))


M = [[mm(a, b) for b in T] for a in T]
H = {(M[a][c], M[a][d], M[b][c], M[b][d]) for a, b, c, d in product(T, repeat=4)}
# Independently relabel the two endpoints of a chain.
G = sorted({min(tuple(M[M[s][x]][t] for x in h) for s, t in product((6, 9), repeat=2)) for h in H})
D = {h: tuple(mask(bool(x & m) for x in h) for m in T) for h in G}
assert (len(H), len(G)) == (8776, 2344)


@lru_cache(None)
def candidates(q):
    return [h for h in G if q.issubset(D[h])]


def path2(data, x, y, i, j):
    return sum(bit(data[x], 2 * i + t) * bit(data[2 + y], 2 * t + j) for t in B)


def flatten(f, p):
    return tuple(mask(f[sum(x << i for x, i in zip(u + v, p))] for u in words(2)) for v in words(3))


def outside(dt):
    # Third site at the first boundary index of the pair. The opposite network
    # is four arbitrary masks, one for each setting of the untouched two bits.
    for h in candidates(frozenset(dt)):
        for u, v in product(T, repeat=2):
            pre = [
                [m for m in T if D[h][M[u][m]] == i and D[h][M[v][m]] == j] for i, j in zip(dt[:4], dt[4:])
            ]
            yield from product(*pre)


def cycle4(m):
    # m[2*a+b] has bits 2*i+j. Each tuple describes the two ordered halves.
    for p in ((0, 2, 1, 3), (0, 3, 1, 2), (0, 2, 3, 1)):
        dt = [0] * 4
        for i, j, a, b in words(4):
            x, y, z, w = [(i, j, a, b)[k] for k in p]
            dt[2 * z + w] |= bit(m[2 * a + b], 2 * i + j) << (2 * x + y)
        for h in candidates(frozenset(dt)):
            if any(k in H for k in product(*[[u for u in T if D[h][u] == r] for r in dt])):
                return True
    return False


def outer(i, j):
    return sum(j << (4 * k) for k in R if bit(i, k))


def center_pairs():
    # A central mask on (i,k)|(j,l) is a union of four rectangles.
    # The two slices must use the SAME row and column generators.
    db = defaultdict(set)
    for (a, b), (c, d) in product(combinations(T, 2), repeat=2):
        sets = {0}
        for x, y in product((a, b), (c, d)):
            sets.update({z | outer(x, y) for z in sets})
        for z in sets:
            db[z].update(sets)
    assert len(db) == 8776
    return db


@lru_cache(None)
def contributions(h, k):
    return tuple(
        mask(bit(u, 2 * (i // 2) + j // 2) & bit(v, 2 * (i % 2) + j % 2) for u, v in product(h, k))
        for i, j in product(R, repeat=2)
    )


def matching(m, z, db):
    # Keep even positions contributing no exterior 1. Dropping them could
    # invalidate a common-generator representation.
    possible = {0: 0}
    for i, u in enumerate(m):
        if not u & ~z:
            possible.update({x | (1 << i): v | u for x, v in possible.items()})
    return [x for x, v in possible.items() if v == z and x in db]


def layouts():
    for e in range(5):
        a, *rest = [x for x in range(5) if x != e]
        for b in rest:
            c, d = [x for x in rest if x != b]
            yield a, b, c, d, e
            yield a, b, d, c, e


def views(m):
    for p in permutations(R):
        a = tuple(mask(bit(m, sum(b << i for i, b in zip(p, v + u))) for u in words(2)) for v in words(2))
        yield sum(x << (4 * i) for i, x in enumerate(a)), a, tuple(mask(bit(x, i) for x in a) for i in R)


def halves():
    # For a half with two sites, each middle value s gives a rectangle
    # on (x,i)|(y,j). The pair retains ALL contributing paths, with multiplicities.
    local = defaultdict(set)
    rect = {outer(a, b) for a, b in product(T, repeat=2)}
    for s, t in product(rect, repeat=2):
        if s <= t:
            h = tuple(mask(bit(s | t, 4 * (2 * x + i) + 2 * y + j) for i, j in words(2)) for x, y in words(2))
            local[h].add((s, t))
    assert set(local) == H
    return local


def monom(h, k):
    # Entry numbers in the four independent tables.
    return [
        [
            tuple(
                8 * d + 2 * a + b
                for d, (a, b) in enumerate(((2 * x + i, s), (2 * y + j, s), (2 * z + i, t), (2 * w + j, t)))
            )
            for i, j, s, t in words(4)
            if bit(h[s], 4 * (2 * x + i) + 2 * y + j) and bit(k[t], 4 * (2 * z + i) + 2 * w + j)
        ]
        for x, y, z, w in words(4)
    ]


def cancel(t, r, j):
    a, b = t[j], r[j]
    u = {k: x for k in t.keys() | r.keys() if (x := b * t.get(k, 0) - a * r.get(k, 0))}
    if not u:
        return u
    g = math.gcd(*u.values())
    return {k: v // g for k, v in u.items()}


def inconsistent(equations):
    # Every Laurent monomial is strictly positive. A one-sign row refutes it.
    d = {}
    for x, rr in sorted(equations):
        t = Counter(rr)
        t[x] -= 1
        while t:
            j = min(t)
            if j not in d:
                if min(t.values()) > 0 or max(t.values()) < 0:
                    return True
                d[j] = dict(t)
                break
            t = cancel(t, d[j], j)
    for j in sorted(d, reverse=True):
        t = d[j]
        for k in sorted(t):
            if k != j and k in d and k in t:
                t = cancel(t, d[k], k)
        if min(t.values()) > 0 or max(t.values()) < 0:
            return True
        d[j] = t
    return False


def cancel_frac(t, r, j):
    a = t[j]
    for k, u in r.items():
        t[k] = t.get(k, 0) - a * u
        if not t[k]:
            del t[k]


def reduce_terms(m):
    d = {}

    def red(p):
        assert len(set(p)) == len(p)
        t = {i: F(1) for i in p}
        for j, r in sorted(d.items()):
            if j in t:
                cancel_frac(t, r, j)
        return t

    for v in m:
        if len(v) == 1:
            t = red(v[0])
            if t:
                j = min(t)
                d[j] = {k: u / t[j] for k, u in t.items()}
    return [[red(p) for p in v] for v in m if len(v) > 1]


def obs(m):
    # Packed labels are only equality keys. Shifted terms use at most three summands.
    vs = reduce_terms(m)
    if any(not x for v in vs for x in v):
        return "unit-in-many"
    if not vs:
        return "pure"
    den = math.lcm(*(t.denominator for v in vs for x in v for t in x.values()))
    scale = 10 * (1 + max(abs(int(t * den)) for v in vs for x in v for t in x.values()))
    terms = [tuple(sum(int(t * den) * scale**i for i, t in x.items()) for x in v) for v in vs]
    s = {x for r in terms for x in r}
    if any(-x in s for x in s):
        return "opposite"
    s.add(0)
    eq = {(x, tuple(sorted(x + y for y in r))) for r in terms for x in {a - b for a in s for b in s}}
    if inconsistent({(x, rr) for x, rr in eq if all(t in s for t in rr)}):
        return "short"
    if inconsistent(eq):
        return "long"
    return "maybe"


LOCAL = halves()
assert len(LOCAL) == 8776
FIVE = 0x177E7EE8
FILLS = (FIVE, FIVE | 1, FIVE | 1 | (1 << 31))


def ff(g):
    return tuple(bit(g, i) for i in range(32))


def small(h):
    q = set(h) - {0}
    return len(q) <= 2 or (len(q) == 3 and any(a | b == c for a, b, c in permutations(q)))


def pair_splits(t):
    for a, b in combinations(range(5), 2):
        p = (a, b) + tuple(i for i in range(5) if i not in (a, b))
        yield small(flatten(t, p))


def cuts(f, holes, n, full):
    for s in range(1, 1 << (n - 1)):
        k = 1 + min(s.bit_count(), n - s.bit_count())

        def allowed(i, j):
            a, b = (i & s) | (j & ~s), (j & s) | (i & ~s)
            return (not full or not (bit(holes, a) or bit(holes, b))) and (
                not bit(f | holes, a) or not bit(f | holes, b)
            )

        assert any(
            all(allowed(i, j) for i, j in combinations(u, 2))
            for u in combinations([i for i in range(1 << n) if bit(f, i)], k)
        )


def signed():
    p = ((1, 0), (0, 1), (0, 1), (-1, 1))
    values = (-1, 0, 1, 1, 0, -1)
    for x, y, e in product(R, R, B):
        t = sum(p[x][i] * p[y][j] * values[e + i + j] for i, j in words(2))
        assert t in (-1, 0, 1)
        w = 8 * x + 2 * y + e
        assert t == values[w.bit_count()] and max(0, t) == bit(FIVE, w)
    cuts(FIVE, 0x80000001, 5, False)
    for f in FILLS:
        assert not list(outside(flatten(ff(f), tuple(range(5)))))
    print("Signed tree, all 32 cells, 15 cuts and no triple.")


def exact_half(h):
    l, r = next((l, r) for l, r in sorted(LOCAL[h]) if not l & r)
    return tuple(
        tuple(sum(bit(m, 4 * (2 * x + i) + 2 * y + j) for m in (l, r)) for i, j in words(2))
        for x, y in words(2)
    )


def upper30():
    # Inner theta followed by two independent two-site arms.
    h = exact_half((1, 2, 8, 4))
    k = exact_half((6, 9, 3, 3))
    a, b, e = (5, 6), (2, 4), (6, 9)
    core = []
    for r in range(32):
        j, x, y, z, w = [bit(r, i) for i in range(5)]
        core.append(
            sum(
                h[2 * x + y][2 * i + l]
                * k[2 * z + w][2 * m + t]
                * bit(a[u], 2 * i + m)
                * bit(b[v], 2 * l + t)
                * bit(e[j], 2 * u + v)
                for i, l, m, t, u, v in words(6)
            )
        )
    assert mask(core) == 0xDE1DDEE2 and max(core) == 1
    for expected in (0x7E177EE8, FIVE):
        core = [
            sum(h[2 * x + y][i] * core[8 * i + 4 * u + 2 * v + w] for i in R) for w, v, u, y, x in words(5)
        ]
        assert max(core) == 1 and mask(core) == expected
    print("Volume 30, exact unit upper.")


def outs(t):
    dt = flatten(t, tuple(range(5)))
    for h in candidates(frozenset(dt)):
        for s in product(*[[u for u in T if D[h][u] == z] for z in dt]):
            yield h, tuple(bit(s[i], k) for k in R for i in range(8))


def theta(t, db):
    for a, b, c, d, e in layouts():
        v = flatten(t, (a, b, c, d, e))
        w = flatten(t, (c, d, a, b, e))
        targets = [sum(w[2 * i + j] << (4 * i) for i in R) for j in B]
        for h, k in product(candidates(frozenset(v)), candidates(frozenset(w))):
            m = contributions(h, k)
            x = matching(m, targets[0], db)
            if not x:
                continue
            y = matching(m, targets[1], db)
            for j, l in product(x, y):
                if l in db[j]:
                    yield (a, b, c, d, e), h, k, (j, l)


def clean(f, h, q):
    y = []
    for i in R:
        for j in range(8):
            y.append(
                [(4 * i + s, 16 + 4 * j + s) for s in R if bit(h[i], s) and q[8 * s + j]]
                if 8 * i + j not in [0, 31]
                else []
            )
    assert mask(map(bool, y)) == f & ~0x80000001
    return obs(y)


def joined(f, pair, q, record):
    perm, h, k, z = record
    result = []
    for x, y in product(R, range(8)):
        r = []
        for i in R:
            if not bit(pair[x], i):
                continue
            a, b, c, d, e = [bit(8 * i + y, j) for j in perm]
            u, v = 2 * a + b, 2 * c + d
            s = []
            for j, l in product(R, repeat=2):
                w = 8 * (j // 2) + 4 * (l // 2) + 2 * (j % 2) + l % 2
                if bit(h[u], j) and bit(k[v], l) and bit(z[e], w):
                    s.append((4 * x + i, 16 + 4 * u + j, 32 + 4 * v + l, 48 + 16 * e + w))
            assert bool(s) == bool(q[8 * i + y])
            r.extend(s)
        assert bool(r) == bool(bit(f, 8 * x + y))
        result.append(r)
    return result


@lru_cache(None)
def triple4(dt):
    return any(cycle4(m) for m in outside(dt))


def pairs():
    db = center_pairs()
    tally = Counter()
    targets = set()
    for f in FILLS:
        for h, q in outs(ff(f)):
            result = clean(f, h, q)
            tally[result] += 1
            if result not in ("pure", "maybe"):
                continue
            targets.add(q)
            assert not any(pair_splits(q))
            for p in permutations(range(5)):
                if p[3] < p[4]:
                    assert not triple4(flatten(q, p))
            for layout in theta(q, db):
                assert f == FIVE
                result = obs(joined(f, h, q, layout))
                assert result in ("unit-in-many", "short")
                tally["theta " + result] += 1
    assert len(targets) == 17
    assert tally == {
        "pure": 17,
        "maybe": 6,
        "unit-in-many": 372,
        "opposite": 4,
        "theta unit-in-many": 168,
        "theta short": 24,
    }
    print("Pair and theta", dict(tally))


def reduce_or(t):
    return reduce(or_, t, 0)


ss = [(a, b) for a, b in product(T, repeat=2) if a & b not in (a, b)]
ss = sorted({min((M[M[s][a]][t], M[M[s][b]][t]) for s, t in product((6, 9), repeat=2)) for a, b in ss})
assert len(ss) == 29


def stars():
    seen = defaultdict(list)
    dirs = [
        tuple(sum(bit(a, 2 * i + j) << (2 * j + x) for x, a in enumerate(q) for j in B) for i in B)
        for q in ss
    ]
    g = [
        tuple([mask(bit(f, 8 * j + i) for i in range(8)) for j in R])
        for f in [0x177E7EE8, 0x177E7EE9, 0x977E7EE9]
    ]

    @lru_cache(None)
    def cub(a, b, c):
        return tuple(
            mask(bit(a, x + 2 * i) * bit(b, y + 2 * j) * bit(c, z + 2 * k) for x, y, z in words(3))
            for i, j, k in words(3)
        )

    for a, b, c in combinations_with_replacement(dirs, 3):
        v = [cub(*x) for x in product(a, b, c)]
        ls = [(0,) * 8]
        for u in v:
            ls += [tuple(x | y for x, y in zip(t, u)) for t in ls]
        for ci, h in enumerate(ls):
            hs = set(h)
            for ii, dt in enumerate(g):
                if not all(reduce_or([x for x in hs if not x & ~y]) == y for y in set(dt)):
                    continue
                d = tuple(reduce_or([1 << k for k, x in enumerate(h) if not x & ~y]) for y in dt)
                for u in product(
                    *[
                        [
                            r
                            for r in range(256)
                            if not r & ~s and reduce_or([h[i] for i in range(8) if bit(r, i)]) == z
                        ]
                        for s, z in zip(d, dt)
                    ]
                ):
                    seen[u, ii].append((a, b, c, ci, h))
    assert len(seen) == 5978
    return seen


@lru_cache(None)
def meet(h, k):
    p = (0,)
    for r, s in words(2):
        z = mask(any(bit(a, 2 * i + r) and bit(b, 2 * i + s) for i in B) for a, b in product(h, k))
        p += tuple(x | z for x in p)
    return p


def cyc(t):
    for a, b, c in permutations(range(3)):
        p = a, 3, b, 4, c
        z = flatten(t, p)
        y = flatten(t, (b, 4, a, 3, c))
        slices = [sum(y[2 * i + k] << (4 * i) for i in R) for k in B]
        for h, k in product(candidates(frozenset(z)), candidates(frozenset(y))):
            if all(x in meet(h, k) for x in slices) or all(
                x in meet(h, tuple(M[6][u] for u in k)) for x in slices
            ):
                return True
    return False


def paths(m, v):
    a, b, c, s, h = v
    for q in range(4):
        for x, y, z in words(3):
            yield [
                (
                    8 * i + 4 * bit(r, 2) + x,
                    16 + 8 * j + 4 * bit(r, 1) + y,
                    32 + 8 * k + 4 * bit(r, 0) + z,
                    48 + i + 2 * j + 4 * k,
                    56 + 8 * q + r,
                )
                for i, j, k in words(3)
                for r in range(8)
                if bit(m[q], r)
                and bit(s, 4 * i + 2 * j + k)
                and bit(a[i], x + 2 * bit(r, 2))
                and bit(b[j], y + 2 * bit(r, 1))
                and bit(c[k], z + 2 * bit(r, 0))
            ]


def four_cycles(bits):
    # Monomial lists indexed back in the original order of the external bits.
    for p in permutations(R):
        order = [sum(b << i for i, b in zip(p, v)) for v in words(4)]
        dt = tuple(mask(bits[order[4 * i + j]] for i in R) for j in R)
        for h in candidates(frozenset(dt)):
            for k in product(*[[u for u in T if D[h][u] == r] for r in dt]):
                if k not in H:
                    continue
                for l, r in product(LOCAL[h], LOCAL[k]):
                    terms = [None] * 16
                    for i, v in zip(order, monom(l, r)):
                        terms[i] = v
                    assert [int(bool(v)) for v in terms] == list(bits)
                    yield terms


def shared_cases(t):
    for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        dt = flatten(t, (a, b, c, 3, 4))
        if small(dt):
            assert (a, b, c) == (1, 2, 0) and set(dt) == {0, 1, 6}
            # The only unordered generators for these two disjoint supports.
            assert [(u, v) for u, v in combinations(T, 2) if set(dt) <= {0, u, v, u | v}] == [(1, 6)]
            yield dt


def star_test():
    counts = Counter()
    for (m, j), cases in stars().items():
        t = tuple(bit(m[i // 8], i % 8) for i in range(32))
        shared = list(shared_cases(t))
        cycle = cyc(t)
        if not shared and not cycle:
            continue
        assert j == 0
        counts["shared"] += bool(shared)
        counts["cycle"] += cycle
        for v in cases:
            terms = list(paths(m, v))
            assert mask(map(bool, terms)) == FIVE
            assert max(map(len, terms)) > 1
            counts["multiple"] += 1
    assert counts == {"shared": 2, "cycle": 40, "multiple": 136}
    print("Three-arm stars", dict(counts))


def rational25():
    m = (2, 41, 41, 20)
    arms = ((6, 1), (6, 1), (13, 11), 41, None)
    p, l, r, s = (1, 2, 0), (16, 24582), (1, 1632), (1, 6)
    t = tuple(bit(m[i // 8], i % 8) for i in range(32))
    assert p == (1, 2, 0)
    # Entries of the three sites are indexed as in paths().
    u = {1: F(1, 2), 4: F(1, 2), 8: F(1, 2), 32: F(2)}
    core = []
    for n in range(32):
        x, y, z, w, e = (bit(n, i) for i in (1, 3, 2, 4, 0))
        core.append(
            sum(
                bit(l[a], 4 * (2 * x + i) + 2 * y + j)
                * bit(r[b], 4 * (2 * z + i) + 2 * w + k)
                * bit(s[e], 2 * j + k)
                for i, j, k, a, b in words(5)
            )
        )
    assert tuple(map(bool, core)) == t
    for n, cell in enumerate(paths(m, arms)):
        val = sum(math.prod(u.get(i, 1) for i in p[:-1]) * core[p[-1] - 56] for p in cell)
        assert val == bit(FIVE, n)
    print("Dyadic volume 25, every entry including both holes.")


def no_seven():
    rectangles = {outer(i, j) for i, j in product(T, repeat=2)}
    unit = {a | b for a, b in product(rectangles, repeat=2) if not a & b}
    assert len(unit) == 6976
    f, z = 0xCA52, 0x3088
    for s in range(1, 8):
        assert any(bit(f, i) and bit(f, j) and bit(z, (i & s) | (j & ~s)) for i, j in product(T, repeat=2))
    for (a, _, _), (b, _, _) in zip(views(f), views(z)):
        assert all(v & a != a or v & b for v in unit)
    l, r = (1, 6, 5, 2), (1, 6, 10, 3)
    u, v = ((0, 1), (0, 2), (1, 1), (1, 0)), ((0, 2), (0, 4), (4, 2), (4, 0))
    for a, b, c, d in words(4):
        n = 8 * a + 4 * b + 2 * c + d
        rat = F(sum(u[2 * a + b][j] * v[2 * c + d][j] for j in B), 4)
        t = sum(path2(l, c, d, i, j) * path2(r, a, b, i, j) for i, j in words(2))
        assert t == bit(0xCA72, n)
        if bit(f | z, n):
            assert rat == t == bit(f, n)
    print("Rational tree 7 vs unit 12, no unit tree completion.")


def golden(vs):
    # Every edge is a two-term sum of one, with endpoints labeled by log vectors.
    assert len(vs) == 4 and all(len(row) == 2 for row in vs)
    edges = [frozenset(tuple(sorted(x.items())) for x in row) for row in vs]
    assert len(set().union(*edges)) == 5
    for a, b, c, d, e in permutations(set().union(*edges), 5):
        if all(frozenset(x) in edges for x in ((a, b), (a, d), (c, d), (e, d))):
            if all(dict(b).get(i, 0) == dict(c).get(i, 0) + dict(e).get(i, 0) for i in range(32)):
                return True
    return False


def field_gap():
    f = 0xB716
    cuts(f, 1 << 11, 4, True)
    m = monom((2457, 8194), (2816, 24672))
    for j, terms in enumerate(m):
        a, b = 0, 0
        for p in terms:
            i, k = 1, 0
            for t in p:
                for _ in range(2 if t == 23 else int(t in (1, 24, 26))):
                    i, k = k, i - k
            a += i
            b += k
        n = 4 * (j % 4) + j // 4
        assert (a, b) == ((0, 1) if n == 11 else (bit(f, n), 0))
    counts = Counter()
    for filling in (f, f | (1 << 11)):
        for m in four_cycles([bit(filling, i) for i in T]):
            m[11] = []
            v = reduce_terms(m)
            if any(not x for row in v for x in row):
                counts["unit-in-many"] += 1
            else:
                assert golden(v)
                counts["golden"] += 1
    assert counts == {"unit-in-many": 408, "golden": 8}

    # Three two-site pieces give the six-vertex unit realization.
    def entry(pair, x, y, i, j):
        return sum(bit(t, 4 * (2 * x + i) + 2 * y + j) for t in pair)

    for x, y, z, w in words(4):
        t = sum(
            entry((512, 36873), x, y, i, j) * entry((2560, 53261), z, w, k, l) * entry((6, 40960), i, j, k, l)
            for i, j, k, l in words(4)
        )
        assert t == bit(0x8B3E, 8 * x + 4 * y + 2 * z + w) == bit(f, 8 * w + 4 * z + 2 * y + x)
    print("Real 12 vs rational 17", dict(counts))


ASYM = 0x1EE7788E
ALLOW = 0x9EE7799E


def new_witness():
    u, v = ((1, 0), (0, 1), (0, 1), (1, -1)), ((1, 0), (0, 1), (0, 1), (-1, 1))
    c = ((0, 1, -1, 0), (1, 1, 0, 1))
    for e, x, y in product(B, R, R):
        t = sum(u[x][i] * c[e][2 * i + j] * v[y][j] for i, j in words(2))
        assert t in (-1, 0, 1)
        assert (t == 1) == bool(bit(ASYM, 16 * e + 4 * x + y))
        assert (t != 0) == bool(bit(ALLOW, 16 * e + 4 * x + y))
    cuts(ASYM, ASYM ^ ALLOW, 5, False)
    for f, g in ((ASYM, ALLOW), (FIVE, 0x977E7EE9)):
        for j, b in product(range(5), B):
            assert any(bit(i, j) == b and bit(f, i) and not bit(g, i ^ (1 << j)) for i in range(32))

    h, k = exact_half((1, 10, 5, 8)), exact_half((1, 2, 4, 9))
    a, b, d = (4, 6), (3, 9), (8, 1)
    core = []
    for r in range(32):
        x, y, z, w, e = [bit(r, i) for i in (1, 4, 2, 3, 0)]
        core.append(
            sum(
                h[2 * x + y][2 * i + l]
                * k[2 * z + w][2 * m + t]
                * bit(a[u], 2 * i + m)
                * bit(b[v], 2 * l + t)
                * bit(d[e], 2 * u + v)
                for i, l, m, t, u, v in words(6)
            )
        )
    assert max(core) == 1 and mask(core) == 0x1500C85C
    arm = exact_half((1, 2, 6, 8))
    for order, expected in (((1, 2, 0, 3, 4), 0x3D006BC2), ((0, 1, 2, 3, 4), ASYM)):
        next_core = []
        for r in range(32):
            x, y, j, l, m = [bit(r, i) for i in order]
            next_core.append(sum(arm[2 * x + y][i] * core[8 * i + 4 * j + 2 * l + m] for i in R))
        core = next_core
        assert max(core) == 1 and mask(core) == expected
    print("Asymmetric promise, 10 signed and 30 unit, both exclusive values at every site.")


def new_pairs():
    holes = [i for i in range(32) if bit(ASYM ^ ALLOW, i)]
    assert holes == [4, 8, 31]
    trials = set()
    triples = set()
    for bits in words(3):
        val = ASYM + sum(a << i for a, i in zip(bits, holes))
        for p in permutations(range(5)):
            if p[3] > p[4]:
                continue
            dt = flatten(ff(val), p)
            triples.add(dt)
            if p[0] < p[1] and p[2] < p[3]:
                trials.add((dt, flatten(ff(ASYM ^ ALLOW), p)))
    assert all(not any(True for _ in outside(dt)) for dt in triples)
    db = center_pairs()
    cnt = Counter()
    seen = set()
    for dt, dh in sorted(trials):
        f = mask(bit(col, x) for x in R for col in dt)
        hole = mask(bit(col, x) for x in R for col in dh)
        for h in candidates(frozenset(dt)):
            for cols in product(*[[u for u in T if D[h][u] == z] for z in dt]):
                q = tuple(bit(cols[j], i) for i in R for j in range(8))
                y = [
                    [(4 * x + i, 16 + 4 * j + i) for i in R if bit(h[x], i) and q[8 * i + j]]
                    for x, j in product(R, range(8))
                ]
                assert mask(map(bool, y)) == f
                for i in range(32):
                    if bit(hole, i):
                        y[i] = []
                cnt["before"] += 1
                if any(not x for v in reduce_terms(y) for x in v):
                    continue
                cnt["after"] += 1
                if q not in seen:
                    seen.add(q)
                    assert not any(pair_splits(q))
                    for p in permutations(range(5)):
                        if p[3] < p[4]:
                            assert not triple4(flatten(q, p))
                for rec in theta(q, db):
                    y = joined(f, h, q, rec)
                    for i in range(32):
                        if bit(hole, i):
                            y[i] = []
                    assert any(not x for v in reduce_terms(y) for x in v)
                    cnt["theta"] += 1
    print("Asymmetric triples, trials, residuals", len(triples), len(trials), len(seen), dict(cnt))
    assert (len(triples), len(trials), len(seen)) == (80, 40, 282)
    assert cnt == {"before": 1838, "after": 346, "theta": 40}


def star_cases(f, g):
    targets = set()
    for p in permutations(range(5)):
        if p[3] > p[4]:
            continue
        targets.add(
            tuple(
                tuple(
                    mask(bit(t, sum(b << i for b, i in zip(abc + de, p))) for abc in words(3))
                    for de in words(2)
                )
                for t in (f, g)
            )
        )
    targets = sorted(targets)
    assert len(targets) == 10
    # Independent 64-bit fields with a sentinel above each 32-bit target.
    marks = sum(1 << (64 * j + 32) for j in range(len(targets)))

    @lru_cache(None)
    def put(u):
        return sum(
            sum((x & u) << (8 * i) for i, (x, y) in enumerate(zip(a, b)) if not u & ~y) << (64 * j)
            for j, (a, b) in enumerate(targets)
        )

    goal = sum(sum(x << (8 * i) for i, x in enumerate(a)) << (64 * j) for j, (a, b) in enumerate(targets))
    dirs = [
        tuple(sum(bit(a, 2 * i + j) << (2 * j + x) for x, a in enumerate(q) for j in B) for i in B)
        for q in ss
    ]

    @lru_cache(None)
    def cub(a, b, c):
        return tuple(
            mask(bit(a, x + 2 * i) * bit(b, y + 2 * j) * bit(c, z + 2 * k) for x, y, z in words(3))
            for i, j, k in words(3)
        )

    for a, b, c in combinations_with_replacement(dirs, 3):
        v = [cub(*x) for x in product(a, b, c)]
        ls = [(0,) * 8]
        for u in v:
            ls += [tuple(x | y for x, y in zip(t, u)) for t in ls]
        for ci, h in enumerate(ls):
            d = reduce_or(map(put, h))
            flags = (marks - (d ^ goal)) & marks
            while flags:
                j = ((flags & -flags).bit_length() - 1) // 64
                flags &= flags - 1
                need, allow = targets[j]
                pre = []
                for x, y in zip(need, allow):
                    z = {0: 0}
                    for i, r in enumerate(h):
                        if not r & ~y:
                            z.update({w + (1 << i): q | r for w, q in z.items()})
                    pre.append([w for w, q in z.items() if q & x == x])
                for m in product(*pre):
                    yield m, (a, b, c, ci, h), need, allow


@lru_cache(None)
def ext(m):
    t = tuple(bit(m[i // 8], i % 8) for i in range(32))
    share = [p for p in ((0, 1, 2), (0, 2, 1), (1, 2, 0)) if small(flatten(t, p + (3, 4)))]
    return share, cyc(t)


def new_stars():
    total = 0
    hits = []
    for m, _, _, _ in star_cases(ASYM, ALLOW):
        total += 1
        shared, cycle = ext(m)
        if shared or cycle:
            assert not cycle and shared == [(1, 2, 0)]
            t = tuple(bit(m[i // 8], i % 8) for i in range(32))
            dt = next(shared_cases(t))
            assert m[1] == m[2]
            bits = [int(dt[4 * c + q] == (1, 6)[label]) for label, c, q in product(B, B, R)]
            assert not list(four_cycles(bits))
            hits.append((m, mask(bits)))
    assert sorted(hits) == [((22, 40, 40, 1), 0x6118), ((41, 2, 2, 20), 0x1861)]
    assert total == 1024850 and ext.cache_info().currsize == 23148
    print("Asymmetric stars", total, "cases, 23148 outside tables, 2 forks, both excluded.")


def prefixes():
    # All ordered positive compositions of 8, with three independent error levels.
    tests = 0
    for k in range(1, 6):
        eps = F(1, 2 ** (8 * k + 13))
        for dividers in combinations(range(1, 8), k - 1):
            endpoints = (0,) + dividers + (8,)
            w = [F(b - a, 8) for a, b in zip(endpoints, endpoints[1:])]
            b = next(
                i
                for i in range(1, k + 1)
                if 1 - sum(sorted(w, reverse=True)[:i]) <= sorted(w, reverse=True)[i - 1] / 8
            )
            for noise in product((-1, 0, 1), repeat=k):
                q = [a + e * eps for a, e in zip(w, noise)]
                order = sorted(range(k), key=lambda i: (-q[i], i))
                count = 0
                for length in range(1, b + 1):
                    for s in combinations(order, length):
                        if any(q[j] < F(1, 2 ** (8 * b + 1)) for j in s):
                            continue
                        stops = [1 - sum(q[j] for j in s[: i + 1]) <= q[s[i]] / 2 for i in range(length)]
                        if stops[-1] and not any(stops[:-1]):
                            assert list(s) == order[:length]
                            count += 1
                assert count == 1
                tests += 1
    assert tests == sum(math.comb(7, k - 1) * 3**k for k in range(1, 6))
    assert F(1, 16) <= F(15, 16) / 8 and sum(F(1, 16 * 32) for _ in range(32)) == F(1, 16)
    print("Unique prefixes", tests)


def finite_controls():
    # Distinguish all permutations by singleton messages.
    for n in range(1, 7):
        signatures = {
            tuple(tuple(int(j == p[i]) for i in range(n)) for j in range(n)) for p in permutations(range(n))
        }
        assert len(signatures) == math.factorial(n)
    for n in range(1, 6):
        # The squarefree evaluation matrix on all bit patterns.
        rows = [mask((i & j) == j for j in range(1 << n)) for i in range(1 << n)]
        assert all(r.bit_length() == i + 1 for i, r in enumerate(rows))
    # Prefix lengths 2,2,1. Tips occupy indices 1,3,4.
    colors = 0
    for pattern in product(range(5), repeat=5):
        multiplicity = Counter(pattern)
        peak = max(multiplicity.values())
        if peak == 5:
            continue
        colors += 1
        if peak <= 3:
            viable = []
            for tip in (1, 3, 4):
                left = Counter(pattern[:tip] + pattern[tip + 1 :])
                if max(left.values()) <= 2:
                    viable.append(math.prod(1 + j for j in left.values()))
            assert viable and min(viable) >= 9
        else:
            majority = next(i for i, j in multiplicity.items() if j == 4)
            foreign = next(i for i, x in enumerate(pattern) if x != majority)
            drop = foreign + 1 if foreign in (0, 2) else next(i for i in (1, 3, 4) if i != foreign)
            assert pattern[drop] == majority and (foreign in (1, 3, 4) or drop == foreign + 1)
    assert colors == 3120
    # Weighted local tip removal. At fixed outside data every permitted
    # inside vector must vanish on the positive opposite contraction.
    for opp in product(range(3), repeat=4):
        if not all(opp[j] or opp[j + 2] for j in B):
            continue
        for outside in product(range(3), repeat=2):
            if not any(outside):
                continue
            eligible = [i for i in B if not sum(opp[2 * i + j] * outside[j] for j in B)]
            assert len(eligible) <= 1
            for inside in product(range(3), repeat=2):
                if any(inside[i] and i not in eligible for i in B):
                    continue
                vals = [sum((1 + 2 * i + j) * outside[j] for j in B) for i in B]
                assert sum(inside[i] * vals[i] for i in B) == sum(inside) * sum(vals[i] for i in eligible)
    # Power cost and leg summation, even with a non-Boolean hole.
    for t in range(2, 5):
        assert 12 * t + 5 * (2 * t) // 2 == 17 * t
    for i in range(16):
        old = int(bit(0xB716, i)) if i != 11 else F(3, 7)
        assert sum(old * int(bit(i, 0) == b) for b in B) == old
    print("Counting, power accounting and leg extension controls.")


def switching():
    from random import Random

    RNG = Random(260026)
    # Three rows, four cells per row, allowed subsets of size three, width 2.
    # A literal is (row, cell, required cell value). None denotes an open row.
    formulas = 0
    encodings = Counter()
    for sample in range(50):
        buckets = [tuple(sorted(RNG.sample(list(R), 3))) for _ in range(3)]
        terms = [tuple((RNG.randrange(3), RNG.randrange(4), RNG.randrange(2)) for _ in B) for _ in range(7)]
        if not sample:
            buckets = [(0, 1, 2)] * 3
            terms = [((0, 3, 1), (1, 1, 1)), ((0, 0, 0), (1, 2, 0)), ((2, 2, 1),)]
        formulas += 1

        def passes(term, i, addr):
            return all((addr == z) == v for j, z, v in term if j == i)

        def current(state):
            for term in terms:
                opts = {}
                for i, _, _ in term:
                    domain = buckets[i] + (-1,) if state[i] is None else (state[i],)
                    good = tuple(t for t in domain if passes(term, i, t))
                    if not good:
                        break
                    if len(good) < len(domain):
                        opts[i] = next(t for t in good if t >= 0)
                else:
                    return term, opts
            return None, {}

        used = set()
        for addrs, live in product(product(range(3), repeat=3), words(3)):
            fixed = tuple(r if not f else None for r, f in zip(addrs, live))
            paths = []
            for bits in words(3):
                state = [buckets[i][v] if v is not None else None for i, v in enumerate(fixed)]
                trace = []
                while True:
                    term, opts = current(state)
                    if not opts:
                        got = term is not None
                        break
                    for j, (i, new) in enumerate(opts.items()):
                        addr = buckets[i][addrs[i]]
                        state[i] = addr if bits[i] else -1
                        pos = next(q for q, x in enumerate(term) if x[0] == i)
                        trace.append((i, new, (pos, addrs[i], bits[i], j + 1 == len(opts))))
                actual = [buckets[i][a] if not live[i] or bits[i] else -1 for i, a in enumerate(addrs)]
                assert got == any(all((actual[i] == z) == v for i, z, v in term) for term in terms)
                paths.append(trace)
            longest = max(paths, key=len)
            for t in range(1, len(longest) + 1):
                modified, flags, record = list(addrs), list(live), []
                for i, new, step in longest:
                    modified[i] = buckets[i].index(new)
                    flags[i] = 0
                    record.append(step)
                    if len(record) >= t and step[-1]:
                        break
                name = t, tuple(modified), tuple(flags), tuple(record)
                assert name not in used and t <= len(record) < t + 2
                used.add(name)
                encodings[t] += 1
                state = [buckets[i][a] if not flags[i] else None for i, a in enumerate(modified)]
                first = True
                for pos, old, ans, end in record:
                    if first:
                        term, _ = current(state)
                        assert term is not None
                    i = term[pos][0]
                    assert not flags[i]
                    flags[i] = 1
                    modified[i] = old
                    state[i] = buckets[i][old] if ans else -1
                    first = end
                assert first and tuple(modified) == addrs and tuple(flags) == live
                p = F(1, 128)
                old_weight = p ** sum(live) * (1 - p) ** (3 - sum(live))
                new_weight = p ** sum(name[2]) * (1 - p) ** (3 - sum(name[2]))
                assert old_weight == new_weight * (p / (1 - p)) ** len(record)
    assert encodings == {1: 7191, 2: 2976, 3: 570}
    print("switching:", formulas, "formulas x 216 restrictions x 8 assignments, decoded", dict(encodings))


def projections():
    # Three alternating levels, all choices of two live children in each block of three.
    # Leaf ORs have fixed singleton or variable singleton. Second stage is AND.
    total = 0
    for live in product(combinations(range(3), 2), repeat=2):
        for pick in words(2):
            for coins in words(2):
                table = []
                for i in B:
                    group = []
                    for j in range(3):
                        flag = int(j != live[i][pick[i]] or coins[i])
                        group.append((flag, 0) if (i + j) % 2 else (0, flag))
                    table.append(group)
                assert any(all(any(v) for v in group) for group in table) == any(coins)
                total += 1
    assert total == 144

    # The final row sees negative occurrences of lower code answers.
    fibers = defaultdict(set)
    # Use two distinct inactive copies for every free zero.
    worlds = 0
    for block, raw in product(words(2), words(5)):
        cells = list(block)
        for j in range(4):
            cells.extend(int(block[j // 2] and raw[j] == a) for a in B)
        truth = any(not cells[2 + 2 * j + (1 - j % 2)] and cells[j // 2] for j in range(4))
        cells.extend(int(truth and raw[4] == a) for a in B)

        def read(j, a):
            if raw[j] != a:
                return False
            if j < 4:
                return bool(block[j // 2])
            return any(not read(i, 1 - i % 2) and block[i // 2] for i in range(4))

        for j, a in product(range(5), B):
            assert read(j, a) == cells[2 + 2 * j + a]
        inactive = {(j, a) for j, a in product(range(4), B) if not block[j // 2] and a == raw[j]}
        assert len(inactive) == 2 * block.count(0)
        for j, a in inactive:
            assert not cells[2 + 2 * j + a]
        fibers[tuple(cells)].add(raw)
        worlds += 1
    for cells, raws in fibers.items():
        choices = []
        for j in range(5):
            row = cells[2 + 2 * j : 4 + 2 * j]
            assert sum(row) <= 1
            choices.append(B if not any(row) else (row.index(1),))
        assert raws == set(product(*choices))
    assert worlds == 128
    print("Two successive projections", total, "and recursive code worlds", worlds)


def batches():
    # Tiny simultaneous CNFs. Literal (i,a,b) asks whether cell (i,a) equals b.
    from random import Random

    rng = Random(260027)
    forms = [[[[(i, a, 0)] for a in B] for i in R], [[[(i, 0, 1), (i, 1, 1)]] for i in R]]
    for _ in range(8):
        forms.append(
            [
                [[(rng.randrange(4), rng.randrange(2), rng.randrange(2)) for _ in B] for _ in range(3)]
                for _ in R
            ]
        )
    tests = success = robust = 0
    for fs, addr, coins in product(forms, words(4), words(4)):

        def actual(i, a):
            return int(coins[i] and addr[i] == a)

        def false(clause, lookup):
            return all(lookup(i, a) != b for i, a, b in clause)

        failures = [[q for q in f if false(q, actual)] for f in fs]
        correct = all(bool(failures[i]) != bool(coins[i]) for i in R)
        for group in combinations(R, 2):
            tests += 1
            protected = {
                i
                for i in group
                if not coins[i]
                and failures[i]
                and all(j == i or j not in group for j, _, _ in failures[i][0])
            }
            hits = {}
            certified = set()
            active = set(group)

            def guess(i, a):
                if i not in group:
                    return actual(i, a)
                return int(hits.get(i) == a)

            while True:
                found = next(((i, q) for i in sorted(active) for q in fs[i] if false(q, guess)), None)
                if found is None:
                    break
                i, q = found
                new = [(j, a) for j, a, _ in q if guess(j, a) != actual(j, a)]
                if new:
                    j, a = new[0]
                    assert j in group and j not in hits
                    hits[j] = a
                else:
                    active.remove(i)
                    certified.add(i)
            assert protected <= certified
            if correct:
                assert all(not coins[i] for i in certified)
                success += 1
                robust += len(protected)
    assert (tests, success, robust) == (15360, 2292, 2114)
    for m in range(1, 9):
        for a in range(m + 1):
            consistent = [c for c, j in product(B, range(m)) if not c or j >= a]
            assert F(consistent.count(0), len(consistent)) == 1 / (2 - F(a, m))
    print("Batch tests", tests, "correct cases", success, "protected", robust)


if __name__ == "__main__":
    signed()
    upper30()
    rational25()
    new_witness()
    no_seven()
    field_gap()
    finite_controls()
    prefixes()
    switching()
    projections()
    batches()
    pairs()
    star_test()
    new_pairs()
    new_stars()
    print("All Seam 26B checks passed.")
