#!/usr/bin/env python3
"""Seam 30B. Standalone exact checks. No data files, randomness or floating point."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt, prod
from operator import or_
import math

if not __debug__:
    raise RuntimeError("enable assertions")

B = range(2)
R = range(4)
T = range(16)


def bit(x, i):
    return (x >> i) & 1


def mask(xs):
    return sum(x << i for i, x in enumerate(xs))


def pi_bounds():
    def series(q, n):
        return sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))
    lo = 16*series(5, 12)-4*series(239, 13)
    hi = 16*series(5, 13)-4*series(239, 12)
    assert F(3141592653589, 10**12) < lo < hi < F(3141592653590, 10**12)
    return lo, hi


PI0, PI1 = pi_bounds()
S = 10**18


def exp_lo(num, den):
    # Lower fixed-point bound on exp(-num/den) via Bernoulli and squaring.
    assert 0 <= num <= den << 30
    a = S - (num*S + (den << 30)-1)//(den << 30)
    for _ in range(30):
        a = a*a//S
    return a


def cherry():
    # z=-sqrt(2)u, child labels v,w. Full cubes including the axes.
    h = 144
    a, b = 64, 120
    e = 16
    norm = F(216)/(2*PI1)**3
    lower = isqrt((norm*S*S).__floor__())
    k = isqrt((F(12)*S*S/PI1).__floor__())
    erf = [0]
    acc = 0
    for j in range(1, (a+2*b)*e+1):
        acc += exp_lo(3*j*j, (h*e)**2)
        if j % e == 0:
            erf.append(k*acc//(S*h*e))
    # Q = 33u^2+24u(v+w)+6(v^2+vw+w^2).
    # At upper endpoints it gives a lower density. Jensen improves this
    # to exp(-mean Q), adding 45/(12*h^2) at the midpoint.
    @lru_cache(None)
    def exp_quadratic(q):
        return exp_lo(q, 4*h*h)
    mass = moment = 0
    for i in range(a):
        u = 2*i+1
        for j in range(b):
            v = 2*j+1
            base = 33*u*u + 24*u*v + 6*v*v + 15
            for l in range(j, b):
                w = 2*l+1
                q = base + (24*u+6*v+6*w)*w
                wt = (1+(j != l))*exp_quadratic(q)*erf[i+2*j]*erf[i+2*l]
                mass += wt
                moment += wt*(2*i+j+l+4)
    exp_quadratic.cache_clear()
    scale = F(lower, S**4*h**3)
    p = scale*mass
    slope = scale*moment*F(2122, 1000*h)
    print("Cherry integral and shift bounds (millionths)", p*10**6//1, slope*10**6//1+1)
    return p, slope


def constants():
    p, slope = cherry()
    assert F(2400, 10**6) < p < F(2403, 10**6) and slope < F(31, 10000)
    def cos(x, n):
        a = s = F(1)
        for j in range(1, n):
            a *= -x*x/((2*j-1)*(2*j))
            s += a
        return s
    lo, hi = F(139822, 10**6), F(139823, 10**6)
    assert cos(4*PI1*lo/3, 10) > F(5, 6) > cos(4*PI0*hi/3, 11)
    c = F(13880, 100000)
    root = F(2828, 1000)
    assert root**2 < 8 < F(282843, 100000)**2
    assert F(2122, 1000)**2 > F(9, 2)
    assert 3-root < F(1721, 10000) and (3-root)/root < F(61, 1000)
    assert F(282843,100000) + F(172,2000) < F(292,100)
    # Isolated centers, D <= 0.30, then D >= 0.30.
    d = F(3, 10)
    sin_min = F(359, 1000)
    assert 1-(F(5, 6)+d/3)**2 > sin_min**2
    assert F(61, 1000)*d < (F(38, 100)*sin_min)**2
    assert 2*F(61, 1000)*d/(1+F(5, 6)) < F(15, 100)**2
    assert 1-F(15, 100)-F(38, 100)**2 > F(7, 10)
    assert F(61, 1000)/(8*PI0*sin_min*F(7, 10)) < F(17, 1000)
    assert F(61, 1000)/d-1/F(292, 100)**2 < (2*PI0*root*F(17, 1000))**2
    # Conditional and angular comparison factors.
    assert F(18, 10)**2 * (1-F(5, 6)**2) < 1
    assert F(331, 100)**2 * (1-F(953, 1000)**2) > 1
    assert F(953, 1000)-F(1, 100) > F(282843, 300000)
    assert F(331, 10000)/(4*PI1) > F(24, 10000)
    assert F(2, 5)**2*2*PI0 > 1 and F(347, 100)**2 > 12
    assert F(1, 2)+F(2, 5)*F(13, 100)*F(1, 11)*F(347, 100)*2*F(11,10) < F(54, 100)
    assert 1-(F(5,6)+F(2,100))**2 > (1-F(5,6)**2)/F(11,10)**2
    assert F(2,100)*F(18,10)/(4*PI1)>F(24,10000)
    k = 8 + 4*F(331, 100)/(root*F(18, 10))
    assert k/2 < F(531, 100) and k*F(54, 100) < F(574, 100)
    assert 1-2*F(17, 1000)*4*PI1/F(18, 10) > F(762, 1000)
    assert hi-3*F(24, 10000)*F(762, 1000)/F(531, 100) < c
    def saving(t):
        return F(24, 10000)*(1-F(3, 4)*t*t) - F(31, 10000)*t
    def decay(t):
        return 1-t*t/2+t**4/8
    assert hi*decay(F(13, 100)) < c
    for j in range(130):
        x, y = F(j, 1000), F(j+1, 1000)
        assert saving(y) > 0
        assert hi*decay(x)-3*saving(y)*(1-y*y/2)/F(574, 100) < c
    assert 3+5/(2*c) > F(2101, 100) and 1+1/(2*c) > F(4602, 1000)
    print("Cut coefficient", c, "volume", 3+5/(2*c), "gates", 1+1/(2*c))


def gap_data(adj, L):
    V = set(range(len(adj)))
    W = V-L
    arcs = [[j for j in a if (i in L)!=(j in L)] for i,a in enumerate(adj)]
    k = list(map(len,arcs))
    cross = list(map(set,arcs))
    private = [{j for j in z if k[j] == 1} for z in cross]
    H = {i for i in V if len(private[i]) >= 2}
    D = {i for i in V if k[i] == 3}
    def budget(A):
        return (sum(k[i] in (1,2) for i in A)
                -sum((0,0,1,3)[len(private[i])] for i in V-A))
    def low(A):
        return {i for i in A if k[i] <= 1} | (H-A)
    def cost(K):
        return sum(j not in K for i in K for j in adj[i])
    start, finish = low(L), V-low(W)
    assert start <= finish
    assert cost(start) <= budget(L) and cost(finish) <= budget(W)
    return start,finish,budget,cost,cross,k,private,H,D


def connector(adj,L):
    V = set(range(len(adj)))
    W = V-L
    left,right,budget,cost,cross,k,priv,H,D = gap_data(adj,L)
    u,v = ({i for i in side if k[i]} for side in (L,W))
    def leaves(A):
        return {j for i in A & H for j in priv[i]}
    fixed = H | D
    old, new = u-leaves(W)-fixed, v-leaves(L)-fixed
    bags = [old | fixed]
    # Endpoints of an old item in new. Empty items can retire immediately.
    needs = {i:cross[i] & new for i in old if cross[i] & new}
    assert all(len(s)<=2 for s in needs.values())
    components = []
    remaining = new.copy()
    while remaining:
        seq = [min(remaining)]
        remaining.remove(seq[0])
        for j in seq:
            for i in sorted(cross[j] & set(needs)):
                for w in sorted(needs[i] & remaining):
                    seq.append(w)
                    remaining.remove(w)
        excess = len(seq)-sum(bool(z & set(seq)) for z in needs.values())
        components.append((excess,seq))
    added = set()
    for _, seq in sorted(components):
        for j in seq:
            active = {i for i,z in needs.items() if z-added}
            added.add(j)
            bags.append(active | added | fixed)
    bags.append(new | fixed)
    bags.append((new | fixed)-(D & L-H))
    bound = max(budget(L),budget(W)) + len(D)
    assert len(bags[0])<=budget(L)+len(D) and len(bags[-2])<=budget(W)+len(D)
    previous = left
    for bag in bags:
        assert all(i in bag or cross[i] <= bag for i in L)
        assert len(bag) <= max(len(bags[0]),len(bags[-2]))+2
        A = L-{i for i in bag if k[i]>=2}
        K = A | {i for i in bag if k[i]>=2 and sum(j in A for j in adj[i])>=2}
        assert previous <= K <= right
        if bag is bags[0]:
            assert K==left
        assert cost(K) <= len(bag) and cost(K) <= bound+2
        previous = K
    assert right-previous <= W
    for i in sorted(right-previous):
        previous.add(i)
        assert cost(previous) <= len(bags[-1])
    return len(D), len(H)


def lay_tests():
    # Simple cubic graphs at fixed labels, plus five larger cases.
    def graphs(n):
        a = [set() for i in range(n)]
        def gen(i):
            if i == n:
                yield [s.copy() for s in a]
                return
            for tail in combinations([j for j in range(i+1,n) if len(a[j])<3],3-len(a[i])):
                for j in tail:
                    a[i].add(j)
                    a[j].add(i)
                yield from gen(i+1)
                for j in tail:
                    a[i].remove(j)
                    a[j].remove(i)
        yield from gen(0)
    cases = list(graphs(4))+list(graphs(6))
    assert len(cases)==71
    for n in (8,10,12):
        cases.append([{(i-1)%n,(i+1)%n,(i+n//2)%n} for i in range(n)])
    cases.append([{j for j in range(8) if (i^j) in {1,2,4}} for i in range(8)])
    cases.append([{(i+1)%5,(i-1)%5,i+5} for i in range(5)]+
                 [{5+(i+2)%5,5+(i-2)%5,i} for i in range(5)])
    seen = set()
    tested = helpful = isolated = 0
    for a in cases:
        n = len(a)
        assert all(len(s)==3 and i not in s and all(i in a[j] for j in s) for i,s in enumerate(a))
        key = tuple(tuple(sorted(s)) for s in a)
        assert key not in seen
        seen.add(key)
        cuts = []
        for s in range(1<<n):
            L = {i for i in range(n) if bit(s,i)}
            d,h = connector(a,L)
            isolated += bool(d)
            helpful += bool(h)
            cuts.append(gap_data(a,L)[:2])
            for i in L:
                for x,y in zip(cuts[s^(1<<i)],cuts[s]):
                    assert x <= y and len(y-x)<=10
            tested += 1
    assert helpful and isolated and tested==11152
    # Add all nonsimple cubic multigraphs on two and four labeled vertices.
    for n in (2,4):
        for edges in combinations_with_replacement(list(combinations_with_replacement(range(n),2)),3*n//2):
            a = [[] for i in range(n)]
            for i,j in edges:
                a[i].append(j)
                a[j].append(i)
            if not all(len(z)==3 for z in a) or all(i not in z and len(set(z))==3 for i,z in enumerate(a)):
                continue
            key = tuple(tuple(sorted(z)) for z in a)
            assert key not in seen
            seen.add(key)
            cuts = []
            for s in range(1<<n):
                L = {i for i in range(n) if bit(s,i)}
                connector(a,L)
                cuts.append(gap_data(a,L)[:2])
                assert all(x<=y for i in L for x,y in zip(cuts[s^(1<<i)],cuts[s]))
                tested += 1
    print("Graph cuts",len(seen),tested,"simple shores with helpers or isolated centers",helpful,isolated)


# The next two local searches adapt the finite catalogs from Seams 26B and 29B.
# A two-site path is indexed in big-endian order in this part.
def words(n):
    return product(B, repeat=n)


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


def small(h):
    q = set(h) - {0}
    return len(q) <= 2 or (len(q) == 3 and any(a | b == c for a, b, c in permutations(q)))


def pair_splits(t):
    for a, b in combinations(range(5), 2):
        p = (a, b) + tuple(i for i in range(5) if i not in (a, b))
        yield small(flatten(t, p))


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


def reduce_or(t):
    return reduce(or_, t, 0)


ss = [(a, b) for a, b in product(T, repeat=2) if a & b not in (a, b)]
ss = sorted({min((M[M[s][a]][t], M[M[s][b]][t]) for s, t in product((6, 9), repeat=2)) for a, b in ss})
assert len(ss) == 29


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
    assert len(targets) == 60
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


# Index selected bits from the least significant end for the chain and four-site tests.
def rank(rows):
    a = [list(map(F, r)) for r in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        top = a[k][j]
        a[k] = [x / top for x in a[k]]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        k += 1
    return k


def subsets(n):
    return range(1 << n)


def bits(p):
    return [sum(bit(x, j) << i for j, i in enumerate(p)) for x in subsets(len(p))]


def cols(t, p):
    n = len(t).bit_length() - 1
    a = bits(p)
    return tuple(mask(t[u | v] for u in a) for v in bits([i for i in range(n) if i not in p]))


def flat_rank(t, p):
    return rank([[bit(c, i) for i in subsets(len(p))] for c in cols(t, p)])


def multiply2(a, b):
    return tuple(a[i]*b[j]+a[i+1]*b[j+2] for i in (0,2) for j in B)


def bool_mul(a, b):
    return mask(int(any(bit(a,2*i+k) and bit(b,2*k+j) for k in B))
                for i, j in product(B, repeat=2))


assert M == [[bool_mul(a, b) for b in T] for a in T]


def canon(h):
    return min(tuple(M[M[s][x]][t] for x in h) for s, t in product((6,9), repeat=2))


def catalog():
    hs = {(M[a][c], M[b][c], M[a][d], M[b][d]) for a,b,c,d in product(T, repeat=4)}
    rectangles = {tuple(mask(bit(a, 2*x+i) & bit(b, 2*y+j) for i,j in product(B, repeat=2))
                        for y,x in product(B, repeat=2)) for a,b in product(T, repeat=2)}
    assert hs == {tuple(x | y for x, y in zip(a,b)) for a,b in product(rectangles, repeat=2)}
    g = sorted({canon(h) for h in hs})
    assert (len(rectangles), len(hs), len(g)) == (226,8776,2344)
    return {h: tuple(mask(int(bool(x & m)) for x in h) for m in T) for h in g}


D29 = catalog()


@lru_cache(None)
def cand29(c):
    return [h for h, d in D29.items() if c.issubset(d)]


@lru_cache(None)
def chain(c):
    # Each element of c is a set of allowed three-bit masks for ONE outside input.
    # End order y - x - z. The masks have index x + 2z + 4y.
    need = {frozenset((v >> j) & 15 for v in w) for w in c for j in (0,4)}
    for h in cand29(frozenset(next(iter(x)) for x in need if len(x) == 1)):
        d = D29[h]
        if any(x.isdisjoint(d) for x in need):
            continue
        options = [[d[j] for j in m] for m in M]
        for u,v in product(options, repeat=2):
            got = {a + (b << 4) for a,b in zip(u,v)}
            if all(not x.isdisjoint(got) for x in c):
                return True
    return False


def plain(c):
    return chain(frozenset(frozenset([v]) for v in c))


@lru_cache(None)
def four(c, restrict=None):
    # First two bits along a double arm, from center outwards. For each
    # opposite-end label, read off all possible near-end entries, keeping
    # each entry independently. This relaxation can only ADD solutions.
    pairs = frozenset((u >> j) & 15 for u in c for j in (0,4,8,12))
    answers = set()
    for h in cand29(pairs):
        if restrict is not None and h != restrict:
            continue
        d = D29[h]
        for typ in B:
            def options(u, e):
                a = [{bit(m, e+2*z) for m in T if d[m] == ((u >> (4*xy)) & 15)}
                     for xy in R for z in B]
                if typ:
                    a = [a[i] for i in (0,2,1,3,4,6,5,7)]
                return frozenset(mask(v) for v in product(*a))
            allowed = frozenset(options(u,e) for u in c for e in B)
            if chain(allowed):
                answers.add((typ,h))
    return tuple(sorted(answers))


def fooling4(c):
    return any(all(not (bit(r[i], j) and bit(r[j], i)) for i,j in combinations(R,2))
               for r in product(*[[x for x in c if bit(x,k)] for k in R]))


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
        if t[x]==0:
            del t[x]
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


def reject(cells):
    residual = reduce_terms(cells)
    if any(not x for row in residual for x in row):
        return "unit"
    # Exact tuple keys for monomials modulo the singleton equations.
    if not residual:
        return None
    def key(d):
        return tuple(sorted(d.items()))
    def add(x,y,sign=1):
        d = dict(x)
        for i,a in y:
            d[i] = d.get(i,0) + sign*a
            if not d[i]:
                del d[i]
        return key(d)
    rows = [[key(x) for x in row] for row in residual]
    keys = {x for row in rows for x in row} | {()}
    shifts = {add(x,y,-1) for x,y in product(keys,repeat=2)}
    eq = {(x,tuple(sorted(add(x,y) for y in row))) for x in shifts for row in rows}
    if inconsistent({(x,r) for x,r in eq if all(t in keys for t in r)}):
        return "shift"
    return None


FIVE = 0xDFF29A8E
I = (1,0,0,1)
SEQ = ((0,0,-1,0),(0,-1,0,1),(1,1,-1,0),(1,0,-1,0))
END = ((-1,0,-1,1),(0,0,-1,0))


def signed_cycle(seq, end, literal=False):
    out = []
    for x in words(len(seq)+1):
        q = [a if b else I for a,b in zip(seq,x)]
        z = sum(a*b for a,b in zip(reduce(multiply2,q,I),end[x[-1]]))
        if literal:
            assert z == sum(end[x[-1]][2*r[0]+r[-1]]*
                            prod(a[2*i+j] for a,i,j in zip(q,r,r[1:])) for r in words(len(x)))
        out.append((mask(x),z))
    return tuple(v for i,v in sorted(out))


def unit_cycle_bound():
    # A pair of disjoint rectangles codes two unit sites with one shared wire.
    def arm(p,x,y,i,j):
        return sum(bit(a,4*(2*x+i)+2*y+j) for a in p)
    def check(q, h):
        assert not q[0]&q[1]
        for a in q:
            cells = [(i,j) for i,j in product(R,repeat=2) if bit(a,4*i+j)]
            assert set(cells)==set(product({i for i,j in cells},{j for i,j in cells}))
        assert tuple(mask(arm(q,x,y,i,j) for i,j in words(2)) for x,y in words(2))==h
    h,k,l,r = (4097,34944),(512,36873),(64,36873),(9,24576)
    for pair,w in zip((h,k,l,r),((1,8,4,10),(1,2,6,8),(1,6,4,8),(1,2,8,4))):
        check(pair,w)
    core = []
    for x in range(32):
        a,b,c,d,e = (bit(x,i) for i in (1,2,4,3,0))
        core.append(sum(arm(l,a,b,i,j)*arm(r,c,d,s,t)*bit((4,9)[u],2*i+s)
                        *bit((7,14)[v],2*j+t)*bit((2,4)[e],2*u+v)
                        for i,j,s,t,u,v in words(6)))
    assert max(core)==1 and mask(core)==0xA8285662
    for pair, order, expected in [(k,(0,3,1,2,4),0xA92F54E8),(h,range(5),FIVE)]:
        new = []
        for x in range(32):
            a,b,c,d,e = (bit(x,i) for i in order)
            new.append(sum(arm(pair,a,b,i,j)*core[16*i+8*j+4*c+2*d+e] for i,j in words(2)))
        assert max(new)==1 and mask(new)==expected
        core = new
    return tuple(core)


@lru_cache(None)
def triple4(dt):
    return any(cycle4(m) for m in outside(dt))


def double_arm(f):
    db = center_pairs()
    assert len(set(layouts()))==30
    assert next(theta(tuple(bit(0xA8285662,i) for i in range(32)),db),None)
    tally = Counter()
    targets = set()
    for i,j in combinations(range(5),2):
        p = (i,j)+tuple(k for k in range(5) if k not in (i,j))
        z = flatten(f,p)
        for h in candidates(frozenset(z)):
            for m in product(*[[u for u in T if D[h][u]==c] for c in z]):
                q = tuple(bit(m[y],s) for s in R for y in range(8))
                cells = [[(4*x+s,16+4*y+s) for s in R if bit(h[x],s) and q[8*s+y]]
                         for x in R for y in range(8)]
                assert all(bool(cells[8*x+y])==bit(z[y],x) for x in R for y in range(8))
                why = reject(cells)
                tally[why]+=1
                if not why:
                    targets.add(q)
    print("Double arm",dict(tally),len(targets),flush=True)
    assert tally == {"unit":254, "shift":12, None:68} and len(targets)==49
    for q in sorted(targets):
        assert not any(pair_splits(q))
        assert not next(theta(q,db),None)
        for p in permutations(range(5)):
            if p[3]<p[4]:
                assert not triple4(flatten(q,p))
    print("Residual supports excluded",len(targets),flush=True)


def total_test():
    f = signed_cycle(SEQ,END,True)
    assert f==unit_cycle_bound() and mask(f)==FIVE and sum(f)==20
    for i in range(5):
        assert {1,2}<=set(cols(f,(i,)))
    for p in combinations(range(5),2):
        assert flat_rank(f,p)==4 and fooling4(set(cols(f,p)))
    for p in permutations(range(5),3):
        assert not plain(frozenset(cols(f,p)))
        for i in R:
            def extend(u,v):
                return mask(int(bit(z,i)==v and bit(u,(z&((1<<i)-1))|((z>>(i+1))<<i))) for z in T)
            assert not four(frozenset(extend(u,v) for u in cols(f,p) for v in B))
    for p in permutations(range(5),4):
        assert not four(frozenset(cols(f,p)))
    print("Total",hex(mask(f)),"60 chains, 120 pure and 240 mixed orders excluded",flush=True)
    double_arm(f)
    total = 0
    for m,_,_,_ in star_cases(FIVE,FIVE):
        total+=1
        shared, cycle = ext(m)
        assert not shared and not cycle
    assert total==1150757 and ext.cache_info().currsize==46899
    print("Star preimages",total,"outside tables",ext.cache_info().currsize)


# Sparse edge-list reductions. The four index ranges in a record set are disjoint.
def collision_system(data,m):
    n = len(data)
    start = 2+n
    def key(k, side, symbol):
        return start+(2*k+side)*m+symbol
    sets = [(s,2+i,key(0,s,a),key(1,s,b))
            for i,(a,b) in enumerate(data) for s in B]
    sets += [(2+i,) for i in range(n)]
    sets += [(key(k,0,x),key(k,1,x)) for k in B for x in range(m)]
    return start+4*m,sets


def ncover(system):
    order, sets = system
    choices = [[] for _ in range(order)]
    for s in sets:
        value = sum(1 << a for a in s)
        assert value.bit_count()==len(s)
        for a in s:
            choices[a].append(value)

    @lru_cache(None)
    def count(left):
        if not left:
            return 1
        i = (left&-left).bit_length()-1
        return sum(count(left-s) for s in choices[i] if s&left==s)
    return count((1<<order)-1)


def tour_graph(system):
    n,sets = system
    graph = [set() for _ in range(n+len(sets))]
    for i,s in enumerate(sets):
        units = []
        for _ in range(len(s)+1):
            a = len(graph)
            graph.extend(({a+1},{a,a+2},{a+1}))
            units.append((a,a+2))
        graph[n+i].update((units[0][0],units[-1][1]))
        for a in (units[0][0],units[-1][1]):
            graph[a].add(n+(i+1)%len(sets))
        for (_,b),(a,_),x in zip(units,units[1:],s):
            graph[b].add(x)
            graph[x].add(a)
            graph[a].add(b)
    return graph


def tours(g):
    # Check the Hamiltonian condition independently, pruning abandoned vertices.
    back = [set() for _ in g]
    for i, row in enumerate(g):
        for j in row:
            back[j].add(i)
    def dfs(i,unseen):
        if not unseen:
            return int(0 in g[i])
        candidates = g[i]&unseen
        forced = [j for j in candidates if not (back[j]&unseen) or (back[j]==g[j] and len(g[j])==2)]
        if len(forced)>1:
            return 0
        return sum(dfs(j,unseen-{j}) for j in (forced or candidates)
                   if all(g[u] & (unseen-{j} | {0}) for u in back[j]&unseen))
    return dfs(0,set(range(1,len(g))))


XOR = ((0,0,-1,1),(0,0,1,1),(1,0,1,1),(0,1,1,-1))


def signed_permanent(system):
    n, sets = system
    g = [{} for _ in range(n)]
    for s in sets:
        base = len(g)
        g += [{base+i:1} for i in range(len(s))]
        for i,x in enumerate(s):
            a = len(g)
            g.extend({a+j:v for j,v in enumerate(row) if v} for row in XOR)
            g[base+i][a] = g[a][base+(i+1)%len(s)] = 1
            g[x][a+1] = g[a+1][x] = 1

    @lru_cache(None)
    def per(rows,cols):
        if not rows:
            return 1
        r = min(rows,key=lambda i:len(cols & g[i].keys()))
        return sum(g[r][j]*per(rows-{r},cols-{j}) for j in g[r].keys()&cols)
    all_ids = frozenset(range(len(g)))
    return per(all_ids,all_ids)


def transfers():
    for n in range(3):
        for deleted in combinations(B,n):
            for missing in combinations(B,n):
                a = sorted(set(R)-set(deleted))
                b = sorted(set(R)-set(missing))
                assert sum(prod(XOR[i][j] for i,j in zip(a,p))
                           for p in permutations(b))==2*int(n==1 and deleted==missing)
    cases = 0
    for n in (2,3,4):
        for data in product(list(words(2)),repeat=n):
            system = collision_system(data,2)
            z = ncover(system)
            assert z == sum(v*(v-1) for v in Counter(data).values())
            if n==2:
                assert tours(tour_graph(system))==z
            cases += 1
    tiny = [(m,list(sets)) for m in (1,2,3)
            for l in range(1,4) for sets in product(
                [tuple(i for i in range(m) if bit(a,i)) for a in range(1,1<<m)],repeat=l)]
    full = 0
    for system in tiny:
        z = ncover(system)
        assert tours(tour_graph(system))==z
        d = sum(map(len,system[1]))
        if d<=4:
            assert signed_permanent(system)==z<<d
            full+=1
    print("Collision systems",cases,"other tour systems",len(tiny),"whole signed matrices",full)


def pfaffian(g, vertices):
    if not vertices:
        return 1
    i,*rest = vertices
    return sum((-1)**k * int((i,j) in g)*pfaffian(g,rest[:k]+rest[k+1:])
               for k,j in enumerate(rest))


def spectral():
    # Coefficients of 1,z in Z[z]/(1+z+z^2).
    roots = [(1,0),(0,1),(-1,-1)]
    for n in range(3,11):
        for x in words(n):
            a = sum(x)
            q = [roots[(a*j)%3] for j in range(3)]
            assert tuple(map(sum,zip(*q)))==(3*int(a%3==0),0)
            state = 0
            for b in x:
                state = (state+b)%3
            assert (state==0)==(a%3==0)
            if n<=7:
                assert pfaffian(set(combinations(range(n),2)),[i for i in range(n) if x[i]])==int(a%2==0)
    graphs = list(combinations(R,2))
    tally = Counter()
    for s in range(64):
        edges = {e for i,e in enumerate(graphs) if bit(s,i)}
        z = pfaffian(edges,list(R))
        tally[z]+=1
        assert z%2==sum(all(tuple(sorted((i,p[i]))) in edges for i in R)
                        for p in permutations(R))%2
    assert pfaffian(set(graphs)-{(0,1)},list(R))==0
    assert pfaffian({(0,2),(1,3)},list(R))==-1
    assert pfaffian(set(graphs)-{(0,2)},list(R))==2
    # A separate contraction uses a bilinear form under a Walsh sum.
    for m in range(1,4):
        for a in product(range(1<<m),repeat=m):
            values = [mask((row&x).bit_count()%2 for row in a) for x in range(1<<m)]
            z = [sum((-1)**((t&u).bit_count()) for t in range(1<<m)) for u in range(1<<m)]
            for x,y in product(range(1<<m),repeat=2):
                assert z[values[x]^y]==(1<<m)*int(values[x]==y)
    for n in (6,7,8,9,10):
        t = signed_cycle(SEQ[:1]*(n-4)+SEQ[1:],END)
        assert set(t)=={0,1}
        assert max(flat_rank(t,tuple(range(i))) for i in range(1,n))<=4
        h = n-4
        for x in range(1<<n):
            a = (x&((1<<h)-1)).bit_count()
            assert t[x]==(bit(FIVE,2*(x>>h)+a) if a<2 else 0)
    print("Four-port Pfaffians",sorted(tally.items()))


def sign_support():
    # Empty, one or both witnesses, including an actual duplicate. Isolation
    # picks a singleton in each nonempty set. Support OR cannot count exactly.
    for m in range(1,4):
        for s in range(1<<(1<<m)):
            y = [x for x in range(1<<m) if bit(s,x)]
            counts = [len(y)]+[sum(x==t for x in y) for t in range(1<<m)]
            assert 1-prod(1-c for c in counts)==int(bool(y))
    # XOR followed by a second XOR with a copy of x produces y.
    for x,y in words(2):
        def count(relax):
            return sum(a==b==x and (z==(a^y) or (relax and z==1)) and (b^z)
                       for a,b,z in words(3))
        assert count(False)==y
        if x==y==0:
            assert count(True)
    for n in range(1,7):
        rows = [[int(x==y) for x in range(1<<n)] for y in range(1<<n)]
        assert rank(rows)==1<<n
    assert rank([[bit(a,j) for j in R] for a in (3,6,12,9)])==3 and fooling4((3,6,12,9))
    print("Sign, support, cut and monotonicity controls passed")

def check_positive_controls():
    # Actual positive kernels with known realizations. Include all singleton
    # end masks, so the checks cannot pass just by accepting constant data.
    def tr(a):
        return (a & 9) | (bit(a,1) << 2) | (bit(a,2) << 1)

    def path(a,b,d):
        return M[M[a][b]][d]
    distinct = {0:set(),1:set()}
    triples = set()
    for k in range(1000):
        # Reproducible candidate stream. Count only distinct images for each shape.
        a = k+1
        s = []
        for _ in range(5):
            a = (a*1103515245+12345) % (1<<31)
            s.append((1+(a>>8)%14,1+(a>>19)%14))
        h = [M[s[0][bit(x,0)]][s[1][bit(x,1)]] for x in R]
        triple = {mask(bit(M[s[4][bit(i,2)]][h[i & 3]], e) for i in range(8)) for e in R}
        triple = frozenset(triple)
        if len(triples)<32 and len(triple)>=3 and triple not in triples:
            assert plain(triple)
            triples.add(triple)
        for typ in B:
            c = []
            for r in T:
                m = h[r & 3]
                u, v = s[2][bit(r,2)], s[3][bit(r,3)]
                if typ:
                    w = sum(path(tr(m),z,M[u][v]) << (4*i) for i,z in enumerate(s[4]))
                else:
                    w = mask(any(bit(m,2*a+e) and bit(u,2*b+i) and bit(v,2*d+j)
                                 and bit(s[4][a], 2*b+d) for a,b,d in product(B, repeat=3))
                             for e,i,j in product(B, repeat=3))
                c.append(w)
            columns = frozenset(mask(bit(w,j) for w in c) for j in range(8))
            if len(distinct[typ])<32 and len(columns)>=5 and columns not in distinct[0] | distinct[1]:
                assert (typ,canon(h)) in four(columns, canon(h))
                distinct[typ].add(columns)
        if len(triples)==32 and all(len(z)==32 for z in distinct.values()):
            break
    assert len(triples)==32 and len(distinct[0]|distinct[1])==64
    # Independently generated outside cycles with a bare edge. Two legs
    # of the cycle are the actual untouched coordinates 3 and 4.
    checked = set()
    for seed in range(200):
        b = 7+seed
        mats = []
        for _ in range(5):
            b = (b*1664525+1013904223)%(1<<32)
            mats.append((1+(b>>9)%14,1+(b>>17)%14))
        t = tuple(int(bool(reduce(lambda a,c:M[a][c],
                                  (u[bit(x,i)] for i,u in zip((0,3,2,4,1),mats)),9)&9))
                  for x in range(32))
        if 6<=sum(t)<=26 and t not in checked:
            assert cyc(t)
            checked.add(t)
        if len(checked)==24:
            break
    assert len(checked)==24
    assert all(cycle4(tuple(mask(int(i==j) for i in R) for j in q))
               for q in [(0,1,2,3),(0,2,1,3)])
    print("Distinct positive controls",len(triples),64,len(checked))


def walk_checks():
    # In the rooted depth-m regular tree the projection to the first
    # d edges of a geodesic has the claimed length law at m=d.
    for d in range(1,10):
        rays = [(i,)+s for i in range(3) for s in words(d-1)]
        prefix = [next((k for k,i in enumerate(path) if i),d) for path in rays]
        assert F(sum(1<<j for j in prefix),len(prefix)) == 1+F(d,3)
    # Hellinger comparison by partitioning oriented paths according to
    # their projected endpoint. Arithmetic here concerns the measures,
    # before square roots. Reverse labels use the paired directed edge.
    for edges in [[(0,1)]*3,[(0,0),(0,1),(1,1)],list(combinations(R,2)),
                  [(i,(i+1)%6) for i in range(6)]+[(i,i+3) for i in range(3)]]:
        arcs = [p for i,j in edges for p in ((i,j),(j,i))]
        n = max(i for i,j in arcs)+1
        choices = [[k for k,(i,j) in enumerate(arcs) if i==v] for v in range(n)]
        for a in choices:
            assert len(a)==3
        for length in (2,4,7):
            law = [[F(0)]*n for i in range(n)]
            joint = [[F(0)]*n for a in arcs]
            for first,(root,v) in enumerate(arcs):
                states = [first]
                for depth in range(length):
                    mass = F(1,3*length*(1<<depth))
                    for a in states:
                        law[root][arcs[a][1]]+=mass
                        joint[first][arcs[a][1]]+=mass
                    states = [b for a in states for b in choices[arcs[a][1]] if b!=(a^1)]
            assert all(sum(r)==1 for r in law)
            for a,(u,v) in enumerate(arcs):
                approx = [(z+3*q)/2 for z,q in zip(law[u],joint[a])]
                assert sum(approx)==1
                assert sum(abs(z-q) for z,q in zip(approx,law[v]))<=F(4,length)
    # Check the arc inequality on a regular polygon, including tangencies.
    for n in (8,12,18):
        for size in range(1,n//2+1):
            arcs = [{(i+k)%n for i in range(size)} for k in range(n)]
            for a,b in combinations(arcs,2):
                assert all(2*len((a^b)&z)<=len(a^b) for z in arcs)
    print("Covering walks, projected laws and arc checks passed")


def more_controls():
    # Every two nonzero codewords intersect. All local projections survive
    # puncturing one message, even at the XOR and fanout tables.
    for n in range(3,8):
        pairs = tuple(combinations(range(n),2))
        traces = [x | (mask(bit(x,i)^bit(x,j) for i,j in pairs)<<n)
                  for x in range(1<<n)]
        assert all(x&y for x in traces[1:] for y in traces[1:])
        for idx,(i,j) in enumerate(pairs):
            local = lambda t:(bit(t,i),bit(t,j),bit(t,idx+n))
            assert set(map(local,traces[1:]))==set(map(local,traces))
        assert all(any(not bit(t,i) for t in traces[1:]) for i in range(n))
    # On a monotone layer, compatible tight traces of a rectangle have
    # identical left weights. All smaller instances, all splits and pairs.
    checks = 0
    for n in range(2,8):
        k = n//2
        layer = [x for x in range(1<<n) if x.bit_count()==k]
        for s in range(1,1<<(n-1)):
            for x,y in combinations(layer,2):
                a,b = (x&s)|(y&~s), (y&s)|(x&~s)
                if min(a.bit_count(),b.bit_count())>=k:
                    assert a.bit_count()==b.bit_count()==k and (x&s).bit_count()==(y&s).bit_count()
                    checks+=1
    # The proposed signs really do fail on support replacement.
    unsigned = signed_cycle(tuple(tuple(map(abs,u)) for u in SEQ),tuple(tuple(map(abs,u)) for u in END))
    assert any(v and not bit(FIVE,i) for i,v in enumerate(unsigned))
    # Three product terms at weights 0/1/2. Verify a two-witness identity
    # and the positive linear implementation for a direct OR.
    for c in range(3):
        assert F(3*c-c*c,2)==int(c>0)
    for x,y in words(2):
        assert sum(int(a==x and b==y and (a or b)) for a,b in words(2))==int(bool(x+y))
    print("Tight rectangle crosses",checks,"and simultaneous trace checks passed")


def main():
    constants()
    lay_tests()
    walk_checks()
    transfers()
    sign_support()
    more_controls()
    spectral()
    check_positive_controls()
    total_test()
    print("All Seam 30B finite checks passed.")


if __name__ == "__main__":
    main()
