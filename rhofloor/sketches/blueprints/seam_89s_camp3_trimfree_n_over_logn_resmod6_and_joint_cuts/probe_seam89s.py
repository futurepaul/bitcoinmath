"""Finite certificates and exhaustive small instances for Seam 89S."""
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
        weights = list(range(v, 271, 5))
        sizes.append(sum(comb(270, k) for k in weights))
        k = weights[1]
        equal(0 < k < 270, True)
        # Swap a chosen one and zero. Pair differences plus a weight-five move.
        rows = [[int(i == j)-int(j == 269) for j in range(270)]
                for i in range(269)]
        rows.append([int(j < 5) for j in range(270)])
        for p in (2, 3):
            equal(rank(rows, p), 270)
        for r in range(6):
            choices = [x for x in weights if x < 30 and x % 6 == r]
            equal(len(choices), 1)
            for c in range(6):
                equal(c*choices[0] % 6, c*r % 6)
    equal(sum(sizes), 1 << 270)
    equal(sizes, list(reversed(sizes[:1])) + sizes[:0:-1])
    equal(9*29 < 270, True)


def words(p, n):
    return product(range(p), repeat=n)


def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b)) % p


def extension():
    cols = ((1, 0), (0, 1), (1, 2), (2, 1))
    for p in (2, 3):
        for mask in range(16):
            free = [c for i, c in enumerate(cols) if mask >> i & 1]
            equal(free, [cols[j] for j in range(4) if (1 << j) & mask])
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
        image = rem + 4*int(bool(mask & 7))
        equal(image, rem | (4 if mask % 8 else 0))
        cut.add((a, b, image))
        for i in range(3):
            h = (mask & ((1 << i)-1)).bit_count()
            weights[i] += 4**h * 5**(2-h)
    equal(len(cut)*25 <= weights[2] < weights[1] < weights[0], True)
    return tuple(map(len, levels)), len(cut), tuple(weights)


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
    # Packed majorant for rank one in each prime. Test all shift covers.
    rho = Fraction(7, 8)
    equal((1+rho**12)*(1+2*rho**12) < 2, True)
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


def duals(q):
    # Two local values, each with a full two-bit label chart.
    # Test the simultaneous dual spaces, including y-dependent moments.
    f = 3 if q == 2 else 4
    add = lambda x, y: (x+y) % 3 if f == 3 else x ^ y
    times = lambda x, y: x*y % 3 if f == 3 else mul(x, y, 7)
    neg = lambda x: -x % 3 if f == 3 else x
    def orth(rows, n):
        piv = {}
        for row in rows:
            r = list(row)
            for i in sorted(piv):
                t = neg(r[i])
                r = [add(x, times(t, y)) for x, y in zip(r, piv[i])]
            if any(r):
                i = next(i for i, x in enumerate(r) if x)
                t = next(z for z in range(f) if times(z, r[i]) == 1)
                piv[i] = [times(t, x) for x in r]
        basis = []
        for i in range(n):
            if i in piv:
                continue
            r = [int(j == i) for j in range(n)]
            for j in sorted(piv, reverse=True):
                for x, y in zip(piv[j], r):
                    r[j] = add(r[j], neg(times(x, y)))
            basis.append(tuple(r))
        return basis

    roots = [1, 2, 3][:q]
    for a, b in words(q, 2):
        equal(times(roots[a], roots[b]), roots[(a+b) % q])
    bits = list(words(2, 2))
    chars = [tuple(roots[dot(x, a, q)] for x in bits) for a in words(q, 2)]
    one = chars[0]
    affine = [one, *zip(*bits)]
    for i, c in enumerate(chars):
        mixed = all(divmod(i, q))
        equal(len(orth(affine+[c], 4)), int(not mixed))
    zeros = (0,)*4
    kill = lambda c: [c+zeros, zeros+c]
    moments = [c+tuple(map(neg, c)) for c in affine]
    normal = orth(moments, 8)
    equal(len(normal), 5)
    dep = 0
    for a, b in combinations(chars, 2):
        equal(len(orth([a, b], 4)), 2)
        dep += int(one not in (a, b) and len(orth([one, a, b], 4)) == 2)
        generators = []
        for c in (a, b):
            generators.extend(orth(kill(c)+kill(one), 8))
            if c == one:
                continue
            v = orth(kill(c)+moments, 8)
            # Affine slice with nonzero anchor spans its linear hull.
            equal(len(orth(kill(c)+moments+kill(one), 8)), len(v)-1)
            equal(len(orth([row[:4] for row in v], 4)), 1)
            generators.extend(v)
        equal(orth(generators, 8), orth(generators+normal, 8))
    equal(dep, 2 if q == 3 else 0)
    if q == 2:
        for i in range(4):
            equal(len(orth([x for j, x in enumerate(chars) if j != i], 4)), 1)
            for y in range(4):
                others = [x[:y]+x[y+1:] for j, x in enumerate(chars) if j != i]
                equal(orth(others, 3), [])


def separated():
    # Binary Fourier tests on a complete cube. A local factor can shift one slot.
    centers = (0, 1, 254, 255)
    sizes = []
    for v in range(256):
        kills = {x: v ^ x for x in centers}
        for x, y in combinations(centers, 2):
            equal((x ^ y) & ~(kills[x] | kills[y]), 0)
        live = [x for x in centers if kills[x].bit_count() <= 2]
        equal(all((x ^ y).bit_count() <= 1 for x in live for y in live), True)
        for t in (1, 32, 128):
            for shift in (15, 63, 170):
                before = {x ^ shift for x in centers if (v ^ x ^ shift).bit_count() <= 1}
                after = {x ^ shift for x in centers if (v ^ t ^ x ^ shift).bit_count() <= 1}
                seen = before | after
                sizes.extend((v ^ x).bit_count() for x in seen)
    equal((max(sizes), len(sizes)), (2, 576))
    # Binomial lower tail using the stronger rational moment bound.
    for n in range(33):
        for a in (2, 4, 9):
            mass = sum(comb(n, i)*(a-1)**(n-i) for i in range(n//(2*a)+1))
            equal(mass*2**n <= (2*a-1)**n*2**(n//(2*a)), True)
    # Keep four kills of 2, add four kills chosen from 0,1. Each slot
    # also kills an extra symbol. Find one kill per slot separating all pairs.
    pairs = list(combinations(range(3), 2))
    for side in words(2, 4):
        primary = (2,)*4+side
        for j in (1, 2):
            profile = [(i, (i+j) % 3) for i in primary]
            equal(max(min(sum(c in ab for c in row) for ab in pairs)
                      for row in product(*profile)) >= 4, True)


def lifted():
    for n in (2, 4, 8):
        halves = list(combinations(range(n), n//2))
        for w in range(1, n//2+1):
            for hit in combinations(range(n), w):
                equal(sum(set(hit) <= set(h) for h in halves), comb(n-w, n//2-w))
        for values in words(2, n):
            for h in halves:
                x = sum(values[i] for i in h)
                equal(((1-x)+(0+x)) % 5, 1)
                equal((sum(values)-x) % 5, sum(v for i, v in enumerate(values)
                                               if i not in h) % 5)
    for length in (2, 3, 4):
        groups = [(2**length-1) << (length*i) for i in range(3)]
        ok = [m for m in range(1 << (length*3))
              if all((x & ~m).bit_count() in (0, length+1) for x in groups)]
        equal(ok, [sum(groups)])


def joint():
    # Two groups of two pivot labels with overlapping affine tails.
    for d in range(2, 6):
        subs = [s for i in range(d+1) for s in combinations(range(6), i)]
        rows = []
        for a, b, c, e, x, y in words(2, 6):
            facts = ((a ^ x ^ y)*b, (c ^ x)*e)
            z = (a, b, c, e, x, y)
            if not any(facts):
                rows.append([int(all(z[i] for i in s)) for s in subs])
        bound = [s for s in subs if not ({0, 1} <= set(s) or {2, 3} <= set(s))]
        equal(rank(rows, 2), len(bound))
        equal(len(bound) < len(subs), True)
    for a, b, c, d in words(2, 4):
        u = a ^ b
        v = (a+b+c) % 3
        hits = (u, int(v == 1 and (d ^ u)), int(v == 1 and d))
        keep = (0,) if u else (1,) if v == 1 else ()
        equal(any(hits), any(hits[i] for i in keep))
        equal((1-a)*(1-b)+(1-a)*b+a, 1)
        if (a or b) and (1-a or c):
            equal(bool(b or c), True)
    for y in range(5):
        equal({x for x in words(2, 2) if any((sum(x)+k) % 5 == y
                                            for k in range(6))}, set(words(2, 2)))

def data_checks():
    points = tuple(combinations(range(4), 2))
    base = {
        "field": 131, "crt": tuple(range(30)), "phase": (2, 3, 3),
        "bases": ((0, 1), (1, 1)), "extension": (1, 2, 0),
        "steering": (1, 1, 1, 1, 1), "dual": (1, 2, 3), "columns": points,
        "separation": (0, 1, 254, 255), "pivots": (3, 12),
        "pin": 256, "leaf": (1,), "fiber": (1, 5, 6), "parallel": (0, 2),
        "split": ((1, 0), (0, 1)), "deletion": 63, "packing": (1, 2, 4, 8)
    }
    def phase(d):
        x, y, z = d["phase"]
        return all((x*v+y*(1-v)-(x-y)*v-z) % 5 == 0 for v in range(5))

    def steer(d):
        return {dot(v, d["steering"], 6) for v in words(2, 5)} == set(range(6))

    def columns(d):
        return rank(([int(set(i) <= set(j)) for i in points]
                     for j in d["columns"]), 2) == 6

    def leaf(d):
        return all(any((a, b)[i] for i in d["leaf"]) == bool(b)
                   for a, b in words(2, 2) if a <= b)

    def roots(d):
        z = d["dual"]
        return len(set(z)) == 3 and all(mul(z[i], z[j], 7) == z[(i+j) % 3]
                                        for i, j in words(3, 2))

    def split(d):
        a, b = d["split"]
        return rank((a, b), 3) == 2 and a[1] == b[0] == 0

    tests = {
        "field": lambda d: field(d["field"]),
        "crt": lambda d: len({(i % 5, i % 6) for i in d["crt"]}) == 30,
        "phase": phase, "bases": lambda d: rank(d["bases"], 3) == 2,
        "extension": lambda d: sum(d["extension"]) % 3 == 0,
        "steering": steer, "dual": roots, "columns": columns, "leaf": leaf,
        "separation": lambda d: all((x ^ y).bit_count() >= 6
                                    for x in d["separation"][:2]
                                    for y in d["separation"][2:]),
        "pivots": lambda d: (d["pivots"][0] | d["pivots"][1]) == 15,
        "pin": lambda d: 2*int(bool(d["pin"] & 256)) > d["pin"].bit_count(),
        "fiber": lambda d: rank(([x >> j & 1 for j in range(3)]
                                 for x in d["fiber"]), 3) == 3,
        "parallel": lambda d: len(set(d["parallel"])) == 2,
        "split": split, "deletion": lambda d: all((m & ~d["deletion"]) == 0
                                                 for m in (3, 12, 48)),
        "packing": lambda d: all(x & y == 0 for x, y in combinations(d["packing"], 2))
    }
    damaged = {
        "field": 129, "crt": tuple(range(29)), "phase": (2, 3, 4),
        "bases": ((0, 1), (0, 2)), "extension": (1, 2, 1),
        "steering": (0, 1, 1, 1, 1), "dual": (2, 1, 3),
        "columns": points[:-1]+(points[0],), "separation": (0, 1, 31, 255),
        "pivots": (3, 10), "pin": 128, "leaf": (0,), "fiber": (1, 5, 4),
        "parallel": (0, 0), "split": ((1, 1), (0, 1)),
        "deletion": 31, "packing": (1, 2, 4, 5)
    }
    changes = {k+"-edit": (k, dict(base, **{k: v})) for k, v in damaged.items()}
    return base, tests, changes


def main():
    cloud()
    gadget()
    lifted()
    equal(quotient(), ((1, 78, 2666), 2237, (66650, 65025, 63405)))
    print("field, fibers, parallel restriction, phases and ranks passed")
    duals(2)
    duals(3)
    separated()
    interpolation()
    print("dual spaces, separation, obstruction and interpolation passed")
    extension()
    equal(packing(), 1088)
    steering()
    joint()
    print("steering, shifts, adaptive join and product cuts passed")
    base, tests, changes = data_checks()
    for k, check in tests.items():
        equal(check(base), True)
        equal(check(changes[k+"-edit"][1]), False)
    print("targeted controls", len(tests))


if __name__ == "__main__":
    main()
