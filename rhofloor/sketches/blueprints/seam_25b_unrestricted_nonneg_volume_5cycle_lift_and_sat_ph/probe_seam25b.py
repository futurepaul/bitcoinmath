"""Finite certificates and exact stress tests for Seam 25B. Python 3 stdlib."""
import math
import os
import resource
import sys
import warnings
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("enable assertions")
assert sys.dont_write_bytecode and "error" in sys.warnoptions
assert warnings.filters[0][:3] == ("error", None, Warning)
assert os.nice(0) >= 10 and len(os.sched_getaffinity(0)) == 1
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30

B, R, T = range(2), range(4), range(16)
RNG = Random(250325)


def words(n):
    return product(B, repeat=n)


def bit(x, i):
    return x >> i & 1


def mask(bits):
    return sum(b << i for i, b in enumerate(bits))


def mm(a, b):
    return mask(any(bit(a, 2*i+k) and bit(b, 2*k+j) for k in B) for i, j in words(2))


M = [[mm(a, b) for b in T] for a in T]
H = {(M[a][c], M[a][d], M[b][c], M[b][d]) for a, b, c, d in product(T, repeat=4)}
# Independently relabel the two endpoints of a chain.
G = sorted({min(tuple(M[M[s][x]][t] for x in h) for s, t in product((6, 9), repeat=2))
            for h in H})
D = {h: tuple(mask(bool(x & m) for x in h) for m in T) for h in G}
assert (len(H), len(G)) == (8776, 2344)


@lru_cache(None)
def candidates(q):
    return [h for h in G if q.issubset(D[h])]


def path2(data, x, y, i, j):
    return sum(bit(data[x], 2*i+t)*bit(data[2+y], 2*t+j) for t in B)


def table():
    f = []
    left, right = (1, 8, 9, 6), (6, 9, 12, 9)
    upper, lower, tip = (5, 9, 1, 12), (6, 9, 4, 9), (2, 4)
    vectors = ((1, 0), (0, 1), (0, 1), (1, 1))
    core = ((-1, 1, 1, 0), (1, -1, 0, 1))
    for w in range(32):
        a, b, c, d, e = [bit(w, j) for j in range(5)]
        t = sum(vectors[2*a+b][i]*core[e][2*j+i]*vectors[2*c+d][j] for i, j in words(2))
        u = sum(path2(left, b, c, i, j)*path2(right, d, e, k, l)
                * path2(upper, i, l, p, s)*path2(lower, j, k, q, s)*bit(tip[a], 2*p+q)
                for i, j, k, l, p, q, s in words(7))
        assert u == max(t, 0)
        f.append(t)
    assert (mask(x == 1 for x in f), mask(x < 0 for x in f)) == (0x9ee1e996, 0x60001)
    for k in (1, 2):
        for p in combinations(range(5), k):
            m = sum(1 << i for i in p)
            assert any(all(0 in (f[(i & m) | (j & ~m)], f[(j & m) | (i & ~m)])
                           for i, j in combinations(t, 2))
                       for t in combinations([i for i, x in enumerate(f) if x == 1], k+1))
    print("5 bits: 32 signed and unit contractions, 15 fooling tests")
    return f


def flatten(f, p):
    return tuple(mask(f[sum(x << i for x, i in zip(u+v, p))] for u in words(2))
                 for v in words(3))


def outside(dt):
    # Third site at the first boundary index of the pair. The opposite network
    # is four arbitrary masks, one for each setting of the untouched two bits.
    for h in candidates(frozenset(dt)):
        for u, v in product(T, repeat=2):
            pre = [[m for m in T if D[h][M[u][m]] == i and D[h][M[v][m]] == j]
                   for i, j in zip(dt[:4], dt[4:])]
            yield from product(*pre)


def cycle4(m):
    # m[2*a+b] has bits 2*i+j. Each tuple describes the two ordered halves.
    for p in ((0, 2, 1, 3), (0, 3, 1, 2), (0, 2, 3, 1)):
        dt = [0]*4
        for i, j, a, b in words(4):
            x, y, z, w = [(i, j, a, b)[k] for k in p]
            dt[2*z+w] |= bit(m[2*a+b], 2*i+j) << (2*x+y)
        for h in candidates(frozenset(dt)):
            if any(k in H for k in product(*[[u for u in T if D[h][u] == r] for r in dt])):
                return True
    return False


def outer(i, j):
    return sum(j << (4*k) for k in R if bit(i, k))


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
    return tuple(mask(bit(u, 2*(i//2)+j//2) & bit(v, 2*(i%2)+j%2)
                      for u, v in product(h, k)) for i, j in product(R, repeat=2))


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


def five():
    f = table()
    db = center_pairs()
    tails = Counter()
    tried = pairs = survivors = 0
    for s in words(f.count(-1)):
        it = iter(s)
        t = tuple(x if x != -1 else next(it) for x in f)
        for p in permutations(range(5)):
            if p[3] < p[4]:
                for m in outside(flatten(t, p)):
                    assert set(p[:3]) == {2, 3, 4} and not any(s)
                    tails[m] += 1
                    assert not cycle4(m)
        for a, b, c, d, e in layouts():
            v = flatten(t, (a, b, c, d, e))
            w = flatten(t, (c, d, a, b, e))
            targets = [sum(w[2*i+j] << (4*i) for i in R) for j in B]
            tried += 1
            for h, k in product(candidates(frozenset(v)), candidates(frozenset(w))):
                pairs += 1
                m = contributions(h, k)
                x = matching(m, targets[0], db)
                if not x:
                    continue
                y = matching(m, targets[1], db)
                if y:
                    survivors += 1
                    assert all(b2 not in db[a2] for a2, b2 in product(x, y))
    assert sum(tails.values()) == 16 and (tried, pairs, survivors) == (240, 9690, 588)
    print("three-site outside masks:", dict(tails))
    print("theta:", tried, "layouts with fillings,", pairs, "pairs,", survivors,
          "separate successes, 0 joint")


def symmetric(m):
    for p in permutations(R):
        f = mask(bit(m, sum(bit(i, j) << p[j] for j in R)) for i in T)
        for z in T:
            yield mask(bit(f, i ^ z) for i in T)


def views(m):
    for p in permutations(R):
        a = tuple(mask(bit(m, sum(b << i for i, b in zip(p, v+u))) for u in words(2))
                  for v in words(2))
        yield sum(x << (4*i) for i, x in enumerate(a)), a, tuple(mask(bit(x, i) for x in a) for i in R)


def halves():
    # For a half with two sites, each middle value s gives a rectangle
    # on (x,i)|(y,j). The pair retains ALL contributing paths, with multiplicities.
    local = defaultdict(set)
    rect = {outer(a, b) for a, b in product(T, repeat=2)}
    for s, t in product(rect, repeat=2):
        if s <= t:
            h = tuple(mask(bit(s | t, 4*(2*x+i)+2*y+j) for i, j in words(2)) for x, y in words(2))
            local[h].add((s, t))
    assert set(local) == H
    return local


def unitcycle(dt, pure):
    for h in candidates(frozenset(dt)):
        if h not in pure:
            continue
        opts = [[u for u in T if D[h][u] == r and all((x & u).bit_count() <= 1 for x in h)]
                for r in dt]
        if any(k in pure for k in product(*opts)):
            return True
    return False


def six(m, pure):
    if m == 0x6bbd:
        # Some internal pairs have multiple paths but are never used.
        l, r, c = (9, 24576), (2457, 28679), (8194, 16448)

        def at(h, x, y, i, j):
            return sum(bit(s, 4*(2*x+i)+2*y+j) for s in h)

        f = [sum(at(l, x, y, i, j)*at(r, z, t, k, q)*at(c, i, j, k, q)
                 for i, j, k, q in words(4)) for x, y, z, t in words(4)]
        return max(f) == 1 and mask(f) in set(symmetric(m))
    for z, a, b in views(m):
        for h, k in product(candidates(frozenset(b)), candidates(frozenset(a))):
            if h not in pure or k not in pure:
                continue
            # Subsets of middle positions giving disjoint exterior contributions.
            covers = {0: [0]}
            for i, u in enumerate(contributions(h, k)):
                if u and not u & ~z:
                    for v, opts in list(covers.items()):
                        if not v & u:
                            covers.setdefault(u | v, []).extend([x | (1 << i) for x in opts])
            if any(x in pure_centers for x in covers.get(z, [])):
                return True
    return False


def forced(h, k):
    # A singleton endpoint pair fixes the product of the two HALF values at 1.
    # Propagate that equality on the bipartite graph of singleton cells.
    for i in R:
        edges = [(x, y) for x in R for y in R if (h[x] & k[y]) == 1 << i]
        for x in R:
            rows, cols = {x}, set()
            for _ in R:
                cols.update(y for u, y in edges if u in rows)
                rows.update(u for u, y in edges if y in cols)
            if any((h[x] & k[y]).bit_count() > 1 for y in cols):
                return True
    return False


def monom(h, k):
    # Entry numbers in the four independent tables.
    return [[tuple(8*d+2*a+b for d, (a, b) in enumerate(
        ((2*x+i, s), (2*y+j, s), (2*z+i, t), (2*w+j, t))))
        for i, j, s, t in words(4)
        if bit(h[s], 4*(2*x+i)+2*y+j) and bit(k[t], 4*(2*z+i)+2*w+j)]
        for x, y, z, w in words(4)]


def cancel(t, r, j):
    a, b = t[j], r[j]
    u = {k: x for k in t.keys() | r.keys() if (x := b*t.get(k, 0)-a*r.get(k, 0))}
    if not u:
        return u
    g = math.gcd(*u.values())
    return {k: v//g for k, v in u.items()}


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


def obstruction(m):
    # Eliminate log identities from singleton paths, keeping exact exponents.
    d = {}
    for v in m:
        if len(v) != 1:
            continue
        t = {i: F(1) for i in v[0]}
        for j, r in sorted(d.items()):
            if j in t:
                a = t[j]
                for k, u in r.items():
                    t[k] = t.get(k, 0)-a*u
                    if not t[k]:
                        del t[k]
        if t:
            j = min(t)
            d[j] = {k: u/t[j] for k, u in t.items()}

    def code(v):
        x = [int(i in v) for i in range(32)]
        for i, r in sorted(d.items()):
            if x[i]:
                a = x[i]
                for j, t in r.items():
                    x[j] -= a*t
        assert all((2*a) % 1 == 0 and abs(2*a) <= 15 for a in x)
        return sum(int(2*a)*128**i for i, a in enumerate(x))

    terms = [tuple(map(code, v)) for v in m if len(v) > 1]
    assert terms
    s = {x for r in terms for x in r}
    if 0 in s or any(-x in s for x in s):
        return "logs"
    s.add(0)
    eq = {(x, tuple(sorted(x+y for y in r))) for r in terms for x in {a-b for a in s for b in s}}
    if inconsistent({(x, rr) for x, rr in eq if all(t in s for t in rr)}):
        return "short"
    assert inconsistent(eq)
    return "long"


def reject_cycle(t, local, counts):
    for dt in sorted({a for _, a, _ in views(t)}):
        for h in candidates(frozenset(dt)):
            for k in product(*[[u for u in T if D[h][u] == r] for r in dt]):
                if k not in H:
                    continue
                if forced(h, k):
                    counts["forced"] += 1
                    continue
                for a, b in product(local[h], local[k]):
                    counts[obstruction(monom(a, b))] += 1


rectangles = {outer(a, b) for a, b in product(T, repeat=2)}
pure_centers = {x | y for x in rectangles for y in rectangles if not x & y}


def four():
    local = halves()
    pure = {h for h, pairs in local.items() if any(not x & y for x, y in pairs)}
    assert len(pure) == 6976
    free, counts = set(range(65536)), Counter()
    while free:
        t = min(free)
        orbit = set(symmetric(t))
        assert orbit <= free
        free.difference_update(orbit)
        counts["orbits"] += 1
        if any(unitcycle(a, pure) for _, a, _ in views(t)):
            continue
        counts["hard"] += 1
        counts["tables"] += len(orbit)
        assert six(t, pure), hex(t)
        reject_cycle(t, local, counts)
    assert (counts["orbits"], counts["hard"], counts["tables"]) == (402, 87, 10920)
    assert tuple(counts[k] for k in ("forced", "logs", "short", "long")) == (3762, 1032, 278, 16)
    print("4-bit exact tests:", dict(counts))


def code_controls():
    # A trivalent instance of the pair test with three bits and all three pairs.
    edges = []

    def wire(u, v, label):
        edges.append((u, v, label))

    for i in range(3):
        wire(("leaf", i), ("copy", i), 1 << i)
        wire(("copy", i), ("sink", i), 1 << i)
        wire(("copy", i), ("split", i), 1 << i)
    for i, j in combinations(range(3), 2):
        for k in (i, j):
            wire(("split", k), ("xor", i, j), 1 << k)
        wire(("xor", i, j), ("cap", i, j), (1 << i) | (1 << j))
    assert max(Counter(x for u, v, _ in edges for x in (u, v)).values()) == 3
    supports = []
    for z in range(1, 8):
        s = {(u, v) for u, v, t in edges if (z & t).bit_count() % 2}
        supports.append(s)
        seen = {next(iter(s))[0]}
        for _ in edges:
            seen |= {x for e in s if seen.intersection(e) for x in e}
        assert seen == {x for e in s for x in e}
    assert all(a & b for a, b in combinations(supports, 2))
    assert 16**16 < 2**8*15**15
    # All systematic 3 by 3 matrices, all distinct on basis messages.
    seen = set()
    for rows in product(range(8), repeat=3):
        def encode(x):
            return mask((x & r).bit_count() % 2 for r in rows)
        signature = tuple(encode(1 << i) for i in range(3))
        for x in range(8):
            v = 0
            for i in range(3):
                if bit(x, i):
                    v ^= signature[i]
            assert encode(x) == v
        seen.add(signature)
    assert len(seen) == 512
    print("joint laws: 7 connected differences, 21 intersections, 512 systematic signatures")


def partial_core():
    # Enumerate every incidence graph on at most four columns and four rows.
    count = 0
    for r in range(2, 5):
        for c in range(2, 5):
            choices = [x for x in range(1 << c) if x.bit_count() >= 2]
            for rows in product(choices, repeat=r):
                if any(sum(bit(v, j) for v in rows) < 2 for j in range(c)):
                    continue
                if any((v & w).bit_count() > 1 for v, w in combinations(rows, 2)):
                    continue
                assert sum(v.bit_count() >= 3 for v in rows) <= 1
                count += 1
    print("partial matrix: C4-free cores of minimum degree two through 4 x 4:", count)


def tower(depth):
    # Represent an affine polynomial by (constant, slope). At level j the
    # unknown t has t**(2**(depth-j)) = 1/2. A basis is (t-lo, hi-t).
    def interval(j, bits):
        power = 1 << (depth-j)
        l, h = 0, 1 << bits
        while h-l > 1:
            a = (l+h)//2
            if 2*a**power < 1 << (bits*power):
                l = a
            else:
                h = a
        lo, hi = F(l, 1 << bits), F(h, 1 << bits)
        assert 2*lo**power < 1 < 2*hi**power
        return lo, hi

    def evaluate(v, x):
        return v[0]+x*v[1]

    def coefficients(v, seg):
        l, h = seg
        a, b = evaluate(v, h)/(h-l), evaluate(v, l)/(h-l)
        assert a > 0 and b > 0 and (-a*l+b*h, a-b) == v
        return a, b

    factors = ((0, 1), (1, -1), (1, 0))
    seg = interval(0, 5)
    start = coefficients((1, 0), seg)
    matrices = []
    for j in range(depth):
        l, h = seg
        for precision in range(6, 129):
            a, b = interval(j, precision)
            s = (a+b)/2
            dest = interval(j+1, precision) if j+1 < depth else (F(1, 2),)
            projections = [[(u*x+s*(u*y+v*x), v*y) for u, v in ((-l, 1), (h, -1))]
                           for x, y in factors]
            if all(evaluate(v, t) > 0 for p in projections for v in p for t in dest):
                break
        else:
            raise AssertionError("no positive cone in tested range")
        matrices.append([[coefficients(v, dest) if len(dest) == 2 else (evaluate(v, dest[0]),)
                          for v in p] for p in projections])
        seg = dest

    def weight(choice):
        a = start
        for j, k in enumerate(choice):
            a = tuple(sum(v*u for v, u in zip(a, col)) for col in zip(*matrices[j][k]))
        assert len(a) == 1 and a[0] > 0
        return a[0]

    for enabled in words(depth):
        choices = [(0, 1) if e else (2,) for e in enabled]
        assert sum(weight(x) for x in product(*choices)) == 1
    # A genuinely large rational scaling and its inverse in the same chain.
    scale = F(1, 2**(2**12))
    assert sum(weight(x)*scale/scale for x in words(depth)) == 1
    print("positive tower: degree", 2**depth, "all", 3**depth, "products, exact normalized subfamilies")


def ambiguity():
    # Logs proportional to (1,-1,-2,2). Test the unit span and a three-path sum.
    rows = list(words(4))
    logs = [a-b-2*c+2*d for a, b, c, d in rows]
    units = {x for x, v in zip(rows, logs) if v == 0}
    basis = [(1, 1, 0, 0), (0, 0, 1, 1)]
    assert units == {tuple(a*x+b*y for x, y in zip(*basis)) for a, b in words(2)}
    for i, j in product(range(16), repeat=2):
        if F(2)**logs[i]+F(2)**logs[j] == 1:
            assert rows[i] not in units and rows[j] not in units
    assert F(1, 2)+F(1, 4)+F(1, 4) == 1
    print("dyadics: 16 incidence rows, 256 two-path sums")


def switching():
    # Three rows, four cells per row, allowed subsets of size three, width 2.
    # A literal is (row, cell, required cell value). None denotes an open row.
    formulas = 0
    encodings = Counter()
    for sample in range(50):
        buckets = [tuple(sorted(RNG.sample(list(R), 3))) for _ in range(3)]
        terms = [tuple((RNG.randrange(3), RNG.randrange(4), RNG.randrange(2))
                       for _ in B) for _ in range(7)]
        if not sample:
            buckets = [(0, 1, 2)]*3
            terms = [((0, 3, 1), (1, 1, 1)), ((0, 0, 0), (1, 2, 0)), ((2, 2, 1),)]
        formulas += 1

        def passes(term, i, addr):
            return all((addr == z) == v for j, z, v in term if j == i)

        def current(state):
            for term in terms:
                opts = {}
                for i, _, _ in term:
                    domain = buckets[i]+(-1,) if state[i] is None else (state[i],)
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
                        trace.append((i, new, (pos, addrs[i], bits[i], j+1 == len(opts))))
                actual = [buckets[i][a] if not live[i] or bits[i] else -1
                          for i, a in enumerate(addrs)]
                assert got == any(all((actual[i] == z) == v for i, z, v in term) for term in terms)
                paths.append(trace)
            longest = max(paths, key=len)
            for t in range(1, len(longest)+1):
                modified, flags, record = list(addrs), list(live), []
                for i, new, step in longest:
                    modified[i] = buckets[i].index(new)
                    flags[i] = 0
                    record.append(step)
                    if len(record) >= t and step[-1]:
                        break
                name = t, tuple(modified), tuple(flags), tuple(record)
                assert name not in used and t <= len(record) < t+2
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
                old_weight = p**sum(live)*(1-p)**(3-sum(live))
                new_weight = p**sum(name[2])*(1-p)**(3-sum(name[2]))
                assert old_weight == new_weight*(p/(1-p))**len(record)
    assert all(encodings[t] for t in (1, 2, 3))
    print("switching:", formulas, "formulas x 216 restrictions x 8 assignments, decoded", dict(encodings))


def oracle():
    # Two free cells, three ordered code rows, two possible addresses each.
    # Each DNF represents the two or fewer existential guesses of a tiny circuit.
    circuits = (
        (((0, 1),), ((1, 1),)),
        (((2, 0), (1, 1)), ((3, 1),)),
        (((4, 1), (2, 0)), ((5, 0), (0, 1))),
        (((6, 0), (3, 1)), ((7, 1), (4, 0))),
        (((4, 0), (2, 1)), ((1, 0), (5, 1))),
        (((7, 0), (6, 0)), ((0, 1), (2, 1))),
    )

    def actual(block, raw):
        values = list(block)
        certs = []
        for j, circuit in enumerate(circuits):
            witness = next((r for r in circuit if all(values[i] == v for i, v in r)), None)
            certs.append(witness)
            if j < 3:
                values.extend(int(witness is not None and raw[j] == b) for b in B)
        return tuple(values), certs

    def simulated(block, raw, exceptions, j):
        def read(i):
            if i < 2:
                return block[i]
            row, b = divmod(i-2, 2)
            if raw[row] != b or row in exceptions:
                return 0
            return 1 if simulated(block, raw, exceptions, row) else None
        return any(all(read(i) == v for i, v in r) for r in circuits[j])

    fibers = defaultdict(list)
    matches = 0
    for block, raw in product(words(2), words(3)):
        values, certs = actual(block, raw)
        fibers[values].append(raw)
        first = certs[3] is not None
        jobs = (3, 4+int(first))
        exceptions = set()

        def expand(j):
            for i, v in certs[j] or ():
                if i >= 2:
                    row, b = divmod(i-2, 2)
                    if v:
                        expand(row)
                    elif raw[row] == b:
                        assert certs[row] is None
                        exceptions.add(row)

        for j in jobs:
            expand(j)
        matches += bool(exceptions)
        for j in jobs:
            assert simulated(block, raw, exceptions, j) == (certs[j] is not None)
        for j in range(6):
            assert not simulated(block, raw, exceptions, j) or certs[j] is not None
    for values, raws in fibers.items():
        expected = product(*[B if not any(values[2+2*j:4+2*j]) else (values[3+2*j],)
                             for j in range(3)])
        assert sorted(raws) == sorted(expected)
    assert matches
    print("adaptive trees: 32 worlds,", len(fibers), "actual fibers,", matches, "need lists")


def direct_product():
    # At each transcript leaf explicitly test the conditional independence of
    # the unhit addresses and coins, even with cross-input adaptivity.
    m, l = 3, 4
    totals = 0
    for _ in range(8):
        actions = {(t, hist): (RNG.randrange(m), RNG.randrange(l)) for t in range(5)
                   for hist in product(range(3), repeat=t)}
        fibers = defaultdict(list)
        for js, coins in product(product(range(l), repeat=m), words(m)):
            hist = ()
            for j in range(5):
                i, a = actions[j, hist]
                hist += (1+coins[i] if js[i] == a else 0,)
            fibers[hist].append((js, coins))
        for hist, choices in fibers.items():
            restricted = [set(product(range(l), B)) for _ in range(m)]
            for j, answer in enumerate(hist):
                i, a = actions[j, hist[:j]]
                restricted[i] = {(z, b) for z, b in restricted[i]
                                 if (1+b if z == a else 0) == answer}
            assert set(choices) == {(tuple(x for x, _ in p), tuple(y for _, y in p))
                                    for p in product(*restricted)}
            totals += 1
    print("direct product: 8 adaptive trees x 512 cases,", totals, "transcript fibers")


def advice_and_prediction():
    # Three one-bit books, degree < 3. Multilinear inversion over Q and F_2.
    for required in words(3):
        for value in (-3, -1, 1, 3):
            f = [value*int(all(bit(i, k) != v for k, v in enumerate(required))) for i in range(8)]
            top = sum(x*(-1)**(3-i.bit_count()) for i, x in enumerate(f))
            assert abs(top) == abs(value) and top % 2
    # All orientations with abstentions on five satisfiable vertices.
    trials = 0
    for choices in product(range(3), repeat=10):
        wins = [set() for _ in range(5)]
        for (i, j), q in zip(combinations(range(5), 2), choices):
            if q == 1:
                wins[i].add(j)
            if q == 2:
                wins[j].add(i)
        pool, chosen = set(range(5)), []
        while pool:
            x = min(pool, key=lambda v: len(wins[v] & pool))
            chosen.append(x)
            pool &= wins[x]
        assert len(chosen) <= 3
        assert all(y in chosen or any(y not in wins[x] for x in chosen) for y in range(5))
        trials += 1
    for j in range(1, 17):
        gamma = F(j, 32)
        threshold = F(1, 2)+gamma/2
        assert F(1, 2)+gamma-2*(gamma/16) > threshold
        assert 2*(threshold-2*(gamma/16)) > 1
    print("book polynomials: 32 cases; prediction:", trials, "orientations, 16 margins")


if __name__ == "__main__":
    five()
    four()
    code_controls()
    partial_core()
    tower(4)
    ambiguity()
    switching()
    oracle()
    direct_product()
    advice_and_prediction()
