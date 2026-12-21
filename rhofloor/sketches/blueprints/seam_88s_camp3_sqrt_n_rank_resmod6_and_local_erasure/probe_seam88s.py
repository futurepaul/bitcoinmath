"""Finite certificates and exhaustive small instances for Seam 88S."""
from itertools import combinations, product
from math import comb
from fractions import Fraction


def equal(a, b):
    if a != b:
        raise RuntimeError((a, b))


def rank(rows, p):
    pivot = {}
    for row in rows:
        v = [x % p for x in row]
        for i, x in enumerate(v):
            if x:
                if i not in pivot:
                    pivot[i] = [a * pow(x, -1, p) % p for a in v]
                    break
                v[:] = [(a - x*b) % p for a, b in zip(v, pivot[i])]
    return len(pivot)


def mul(a, b, poly):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == poly.bit_length():
            a ^= poly
    return c


def field(poly):
    return all({mul(i, j, poly) for j in range(128)} == set(range(128))
               for i in range(1, 128))


def cloud():
    equal(field(131), True)
    for a in range(128):
        equal(sum(1 - 2*(mul(a, s, 131) & 1) for s in range(128)),
              0 if a else 128)
    roots = list(range(7))
    co = [1]
    for x in roots:
        co = [mul(y, x, 131) ^ z for y, z in zip(co+[0], [0]+co)]
    def ev(x):
        t = 0
        for a in reversed(co):
            t = mul(x, t, 131) ^ a
        return t
    equal([x for x in range(128) if ev(x) == 0], roots)
    equal(Fraction(1, 4)+Fraction(14, 128) < Fraction(1, 2), True)


def gadget():
    sizes = []
    for v in range(5):
        weights = list(range(v, 181, 5))
        sizes.append(sum(comb(180, k) for k in weights))
        k = weights[1]
        equal(0 < k < 180, True)
        # Swap a chosen one and zero. Pair differences plus a weight-five move.
        rows = [[int(i == j)-int(j == 179) for j in range(180)]
                for i in range(179)]
        rows.append([int(j < 5) for j in range(180)])
        for p in (2, 3):
            equal(rank(rows, p), 180)
        for r in range(6):
            choices = [x for x in weights if x < 30 and x % 6 == r]
            equal(len(choices), 1)
            for c in range(6):
                equal(c*choices[0] % 6, c*r % 6)
    equal(sum(sizes), 1 << 180)
    equal(sizes, list(reversed(sizes[:1])) + sizes[:0:-1])
    equal(6*29 < 180, True)


def path(i, j, d):
    route = [(-1, i, i)]
    for level in range(d):
        z = i ^ ((i ^ j) & (1 << level))
        route.append((level, i, z))
        i = z
    route.append((d, i, i))
    return tuple(route)


def flow(route, i, j, d):
    balance = {}
    for t, x, y in route:
        a, b = (t, x), (t+1, y)
        balance[a] = balance.get(a, 0)+1
        balance[b] = balance.get(b, 0)-1
    return {v: x for v, x in balance.items() if x} == {(-1, i): 1, (d+1, j): -1}


def lifts():
    for d in range(1, 5):
        k = 1 << d
        freq = {}
        for i, j in product(range(k), repeat=2):
            route = path(i, j, d)
            equal(flow(route, i, j, d), True)
            for e in route:
                freq[e] = freq.get(e, 0)+1
            for a in range(k):
                equal(int(a == 0)+int(0 < a <= i)-int(a < i), int(a == i))
        equal((len(freq), max(freq.values())), (2*k*(d+1), k))
    # Every simultaneously live three-edge term on a triangle can freeze.
    count = 0
    for x in product(range(2), repeat=3):
        for tup in product(*(path(x[i], x[i-1], 1) for i in range(3))):
            for i, e in enumerate(tup):
                equal(e in path(1-x[i], 1-x[i-1], 1), False)
            count += 1
    equal(count, 216)


def words(p, n):
    return product(range(p), repeat=n)


def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b)) % p


def extension():
    cols = ((1, 0), (0, 1), (1, 2), (2, 1))
    for p in (2, 3):
        for mask in range(16):
            free = [c for i, c in enumerate(cols) if mask >> i & 1]
            annih = [v for v in words(p, 2) if all(not dot(v, c, p) for c in free)]
            expect = {v for v in words(p, 2) if all(not dot(v, a, p) for a in annih)}
            got = {tuple(dot(r, [c[i] for c in free], p) for i in range(2))
                   for r in words(p, len(free))}
            equal(got, expect)


def packing():
    # Two copies of the column matroid for each prime, one costly shared edge.
    a = [(1, 0), (0, 1), (1, 1), (1, 0), (0, 1), (1, 1), (1, 0), (0, 1)]
    b = [(0, 1), (1, 2), (1, 1), (0, 1), (1, 0), (1, 2), (1, 1), (1, 0)]
    matrices = [(2, a), (3, b)]
    def loss(mask):
        base = sum(2-rank((col for i, col in enumerate(mat)
                           if not (mask >> i & 1)), p) for p, mat in matrices)
        return base + 2*(mask >> 8)
    def score(mask):
        return 2*loss(mask)-mask.bit_count()
    best = max(range(512), key=score)
    equal((best, score(best)), (256, 3))
    for t in range(256):
        equal(2*(loss(t | best)-loss(best)) <= t.bit_count(), True)
    state = {0: 1}
    for p, mat in matrices:
        bases = [sum(1 << i for i in s) for s in combinations(range(8), 2)
                 if rank([mat[i] for i in s], p) == 2]
        for _ in range(2):
            nxt = {}
            for x, count in state.items():
                for y in bases:
                    if not x & y:
                        merged = x+y
                        equal(merged.bit_count(), x.bit_count()+2)
                        nxt[merged] = nxt.get(merged, 0)+count
            state = nxt
    reached = set()
    for v in words(2, 8):
        reached.add(tuple(dot(v, col, p) for p, mat in matrices for col in zip(*mat)))
    equal(len(reached), 36)
    return state[255]


def summands(t):
    # 0..4 = character exponent. 5..9 also carry the binary label monomial.
    for i in range(t+1):
        for sites in combinations(range(9), i):
            for symbols in product(range(1, 10), repeat=i):
                v = [0]*9
                for j, x in zip(sites, symbols):
                    v[j] = x
                yield tuple(v)


def reduce_term(v):
    # Two parallel edges from charged vertex, seven between the core pair.
    # Through degree two only gradients (a,a,0,...,0) can intervene.
    return ((v[0]-v[1]) % 5, tuple(x % 5 for x in v[2:]),
            sum(1 << i for i, x in enumerate(v) if x >= 5)), v[1] % 5


def times(v, u):
    return tuple((x+y) % 5 + 5*int(max(x, y) >= 5) for x, y in zip(v, u))


def quotient():
    # Evaluate y_1=1-y_0 independently of the class table.
    levels = []
    for t in range(3):
        reps = {}
        for f in summands(t):
            key, phase = reduce_term(f)
            g = reps.setdefault(key, f)
            delta = (phase-g[1]) % 5
            equal(tuple((x-y) % 5 for x, y in zip(f, g)), (delta, delta)+(0,)*7)
            for v in range(5):
                equal(((f[0]-g[0])*v+(f[1]-g[1])*(1-v)) % 5, delta)
            if t == 1:
                for h in summands(1):
                    a, b = reduce_term(times(f, h))
                    c, d = reduce_term(times(g, h))
                    equal((a, (b-d) % 5), (c, delta))
        levels.append(reps)
    for p in (2, 3):
        # Fourier coefficients of pins on the pair modulo the fifth cyclotomic.
        for x, y in words(5, 2):
            for j in range(5):
                bins = [0]*5
                for u, v in words(5, 2):
                    if (u-v) % 5 == j:
                        bins[(v-u*x-v*y) % 5] += 1
                scalar = [0]*5
                if (x+y) % 5 == 1:
                    scalar[(-j*x) % 5] = 5
                equal(len({(a-b) % p for a, b in zip(bins, scalar)}), 1)
    # Rank of pinning any one block, evaluated by removing the pinned variable.
    for i in range(9):
        images = set()
        for a, b, mask in levels[1]:
            val = 0 if i < 2 else a
            rest = tuple(0 if j+2 == i else x for j, x in enumerate(b))
            images.add((val, rest, mask & ~(1 << i)))
        equal(len(images)*10 >= len(levels[1]), True)
    for j in (0, 1):
        equal(len(levels[j])*(9-j) <= (j+1)*len(levels[j+1]), True)
    for i in range(1, 3):
        for s in combinations(range(9), i):
            mask = sum(1 << j for j in s)
            hits = sum(bits & mask == mask for _, _, bits in levels[2])
            equal(hits <= 5**i*len(levels[2-i]), True)
    # Injective deletion for lexicographic minimum degree representatives.
    def order(v):
        return sum(bool(x) for x in v), tuple(x % 5 for x in v)
    canonical = {}
    for f in summands(2):
        k = reduce_term(f)[0]
        canonical[k] = min(f, canonical.get(k, f), key=order)
    for f in canonical.values():
        for i, x in enumerate(f):
            if x:
                g = f[:i]+(0,)+f[i+1:]
                equal(canonical[reduce_term(g)[0]], g)
                equal(order(g)[0]+1, order(f)[0])

    # Two binary pivots z_0=z_2=z_1. Distinct surviving monomials give exact rank.
    cut = set()
    weights = [0, 0, 0]
    for a, b, mask in canonical:
        rem = mask & ~7
        cut.add((a, b, rem + 4*int(bool(mask & 7))))
        for i in range(3):
            h = (mask & ((1 << i)-1)).bit_count()
            weights[i] += 4**h * 5**(2-h)
    equal(len(cut)*25 <= weights[2] < weights[1] < weights[0], True)
    return tuple(map(len, levels)), len(cut), tuple(weights)


def kill_counts():
    out = []
    # All preserving functionals on one binary label. Test every distinct pair.
    for size in (3, 4):
        for u, v in words(size, 2):
            if u == v:
                continue
            if size == 3:
                vals = [(u+(v-u)*x) % 3 for x in range(3)]
            else:
                vals = [u ^ mul(v ^ u, x, 7) for x in range(4)]
            equal(sorted(vals), list(range(size)))
            out.append(vals.count(0))
    equal(2*7**31 < 8**31, True)
    return sum(out)


def fiber_ranks(p, q):
    # Two equations, each of weight six, sharing three coordinates.
    groups = {(i, j): [] for i, j in words(q, 2)}
    for x in words(2, 9):
        group = sum(x[:3]+x[6:]) % q, sum(x[3:]) % q
        groups[group].append((1,)+x)
    return [rank(rows, p) for rows in groups.values()]


def erasure():
    equal(kill_counts(), 18)
    for p, q in ((2, 3), (3, 2)):
        equal(fiber_ranks(p, q), [10]*(q*q))
        equal(fiber_ranks(p, p), [8]*(p*p))
    # One variable from each disjoint group, total degree larger than local.
    for p, q in ((2, 3), (3, 2)):
        for a in range(q):
            rows = [(1,)+x for x in words(2, 5) if sum(x) % q == a]
            equal(rank(rows, p), 6)
            equal(rank(([s*t for s in u for t in v] for u in rows for v in rows), p), 36)


def interpolation():
    for p in (2, 3):
        for z in words(p, 4):
            v = []
            for pair in combinations(range(4), 2):
                x = [z[j]+int(j in pair) for j in range(4)]
                v.append([1]+x+[x[i]*x[j] for i, j in combinations(range(4), 2)])
            equal(rank(v, p), 6)
        # Average over the distinguished hit's coefficients.
        grid = list(words(p, 3))
        count = 0
        for z in grid:
            for i, j in words(p, 2):
                if all((a+b) % p == 0 for a, b in zip(z, (i, j, i+j))):
                    count += 1
        equal(count, p*p)


def steering():
    # Dense sampling check and all shifted covers of a common pin.
    a = (1, 1, 1, 1, 1, 0)
    b = (0, 1, 2, 1, 2, 1)
    labels = list(words(2, 6))
    reserves = []
    for chosen in labels:
        if sum(chosen) == 5:
            if min(sum(int(bool(x*y)) for x, y in zip(chosen, row))
                   for row in (a, b)) >= 4:
                reserves.append(chosen)
    equal(len(reserves), 6)
    for chosen in reserves:
        shifts = [s for s in labels if all(i <= j for i, j in zip(s, chosen))]
        for x in labels:
            cover = {}
            for t in shifts:
                y = tuple(i ^ j for i, j in zip(x, t))
                key = dot(y, a, 2), dot(y, b, 3)
                cover.setdefault(key, t)
            equal(len(cover), 6)
            for (u, v), t in cover.items():
                equal(dot(x, a, 2) ^ dot(t, a, 2), u)
                delta = sum((1-2*i)*j*k for i, j, k in zip(x, t, b))
                equal((dot(x, b, 3)+delta) % 3, v)


def small_pin():
    # H pretrim, a queried path, then all maximizers on the residual system.
    p = (3, 12, 4095)
    layer = {0}
    for v in p:
        layer |= {v ^ x for x in layer}
    h = 15
    for row in layer:
        equal((row & ~h).bit_count() in (0, 8), True)
    for i in range(12):
        path_mask = 1 << i
        best = -1
        opts = []
        for mask in range(1 << 12):
            if mask & path_mask:
                continue
            size = sum(x & ~(mask | path_mask) == 0 for x in layer)
            score = 2*(size.bit_length()-1)-mask.bit_count()
            if score > best:
                opts = []
                best = score
            if score == best:
                opts.append(mask)
        equal(best, int(i < 4))
        for mask in opts:
            equal(mask & ~h, 0)
            for x in layer:
                if x & ~(mask | path_mask) == 0:
                    equal(x & ~h, 0)


def semantic():
    # Queries at the first and second levels are in different fields.
    # If u=1 the first hit alone suffices. Otherwise keep a ternary pair.
    totals = [0]*4
    for a, b, c, d in words(2, 4):
        u = a ^ b
        v = (a+b+c) % 3
        hits = (u, int(v == 1 and (d ^ u)), int(v == 1 and d))
        if u:
            keep = (0,)
            totals[0] += 1
        else:
            keep = (1,) if v == 1 else ()
            totals[v+1] += 1
        equal(any(hits), any(hits[i] for i in keep))
        # Resolve on a binary score, checking inherited and marked alternatives.
        for g, h in words(2, 2):
            left = (g, u)
            right = (1-g, h)
            end = (u, h)
            if any(left) and any(right):
                equal(any(end), True)
    return tuple(totals)


def obstruction():
    for n in (2, 4, 6, 8):
        full = (1 << n)-1
        rows = [full ^ (1 << i) for i in range(n)]
        reached = set()
        for x in range(1 << n):
            z = sum(((x & u).bit_count() % 2) << j for j, u in enumerate(rows))
            reached.add(z)
            equal(z ^ (full if z.bit_count() & 1 else 0), x)
            equal(x & (full ^ x), 0)
        equal(len(reached), 1 << n)
    # Invertible changes of both score bases on disjoint blocks.
    binary = ((1, 1, 0), (0, 1, 1), (1, 1, 1))
    ternary = ((1, 1, 1), (1, 2, 1), (1, 1, 2))
    xs = {tuple(dot(x, r, 2) for r in binary) for x in words(2, 3)}
    ys = {tuple(dot([i+j for i, j in zip(u, v)], r, 3) for r in ternary)
          for u in words(2, 3) for v in words(2, 3)}
    equal(xs, set(words(2, 3)))
    equal(ys, set(words(3, 3)))
    equal({tuple(1-i for i in x) for x in xs} <= ys, True)
    # Enumerate marginal covers of all mixed misses in three pairs.
    minimum = 16
    for a in range(256):
        need = {y for y in range(8) for x in range(8)
                if not (x & y) and not (a >> x & 1)}
        minimum = min(minimum, a.bit_count()+len(need))
    equal(minimum, 8)


def data_checks():
    points = tuple(combinations(range(4), 2))
    base = {
        "field": 131, "crt": tuple(range(30)), "route": path(5, 2, 3),
        "phase": (2, 3, 3), "packing": ((0, 1), (1, 1)),
        "extension": (1, 2, 0), "steering": (1, 1, 1, 1, 1),
        "erasure": (0, 1, 2, 3), "columns": points,
        "sparse": (3, 15, 31), "pivots": (3, 5), "trim": 15,
        "leaf": (1,), "marginals": tuple(reversed(range(8))),
        "dense": (14, 13, 11, 7)
    }
    def phase(d):
        x, y, z = d["phase"]
        return all((x*v+y*(1-v)-(x-y)*v-z) % 5 == 0 for v in range(5))

    def steer(d):
        return {dot(v, d["steering"], 6) for v in words(2, 5)} == set(range(6))

    def erase(d):
        return rank(([int(mask == 0 or x & (1 << (mask-1)) != 0)
                      for mask in d["erasure"]]
                     for x in range(8) if x.bit_count() % 2 == 0), 3) == 4

    def columns(d):
        return rank(([int(set(i) <= set(j)) for i in points]
                     for j in d["columns"]), 2) == 6

    def sparse(d):
        return all((mask & 224).bit_count() <= 1 for mask in d["sparse"])

    def leaf(d):
        return all(any((a, b)[i] for i in d["leaf"]) == bool(b)
                   for a, b in words(2, 2) if a <= b)

    def marginals(d):
        y = d["marginals"]
        return len(set(y)) == 8 and all(x & b == 0 for x, b in enumerate(y))

    def dense(d):
        return rank(([int(x >> i & 1) for i in range(4)]
                     for x in d["dense"]), 2) == 4

    tests = {
        "field": lambda d: field(d["field"]),
        "crt": lambda d: len({(i % 5, i % 6) for i in d["crt"]}) == 30,
        "route": lambda d: flow(d["route"], 5, 2, 3),
        "phase": phase,
        "packing": lambda d: rank(d["packing"], 3) == 2,
        "extension": lambda d: sum(d["extension"]) % 3 == 0,
        "steering": steer, "erasure": erase, "columns": columns, "sparse": sparse,
        "pivots": lambda d: rank(([x >> j & 1 for j in range(3)]
                                  for x in d["pivots"]), 2) == 2,
        "trim": lambda d: all((x & ~d["trim"]).bit_count() in (0, 8)
                              for x in (3, 12, 4095)),
        "leaf": leaf, "marginals": marginals, "dense": dense
    }
    damaged = {
        "field": 129, "crt": tuple(range(29)), "route": path(5, 2, 3)[1:],
        "phase": (2, 3, 4), "packing": ((0, 1), (0, 2)),
        "extension": (1, 2, 1), "steering": (0, 1, 1, 1, 1),
        "erasure": (0, 1, 2, 0), "columns": points[:-1]+(points[0],),
        "sparse": (3, 15, 127), "pivots": (3, 3), "trim": 7, "leaf": (0,),
        "marginals": tuple(range(8)), "dense": (14, 13, 11, 14)
    }
    changes = {k+"-edit": (k, dict(base, **{k: v})) for k, v in damaged.items()}
    return base, tests, changes


def main():
    cloud()
    gadget()
    lifts()
    print("field, edge fibers, butterfly and binary freeze checks passed")
    extension()
    equal(packing(), 1088)
    steering()
    small_pin()
    print("extension, disjoint bases, steering, shifted covers and small pins passed")
    equal(quotient(), ((1, 78, 2666), 2237, (66650, 65025, 63405)))
    erasure()
    interpolation()
    print("phases, quotient ranks, sparsity, erasure and interpolation passed")
    equal(semantic(), (8, 4, 2, 2))
    obstruction()
    print("pivot cuts, adaptive implication and both obstructions passed")
    base, tests, changes = data_checks()
    for k, check in tests.items():
        equal(check(base), True)
        equal(check(changes[k+"-edit"][1]), False)
    print("targeted controls", len(tests))


if __name__ == "__main__":
    main()
