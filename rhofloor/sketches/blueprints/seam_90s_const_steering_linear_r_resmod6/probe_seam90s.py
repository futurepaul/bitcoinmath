"""Finite certificates and exhaustive small instances for Seam 90S."""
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


def record(wins, k):
    groups = list(range(k))
    extra, totals = [], [0]*k
    for w in wins:
        totals[w[0]] += 1
        d = 0
        for i in w[1:]:
            a, b = groups[i], groups[w[0]]
            if a != b:
                groups = [b if j == a else j for j in groups]
                d += 2
                totals[i] += 1
                totals[w[0]] += 1
        extra.append(d)
    equal(sum(extra) <= 2*(k-1), True)
    equal(sum(totals), len(wins)+sum(extra))
    return tuple(extra), tuple(totals)


def flags():
    seen = {}
    for times in words(4, 4):
        wins = []
        for m in range(1, 16):
            j = [i for i in range(4) if m >> i & 1]
            wins.append(tuple(i for i in j if times[i] == min(times[h] for h in j)))
        equal(seen.setdefault(record(wins, 4), wins), wins)
    equal(len(seen), 75)
    for n in range(25):
        for a in (2, 4, 9):
            b = n//(2*a)
            mass = sum(comb(n, i)*(a-1)**(n-i) for i in range(b+1))
            equal(mass*2**n <= (2*a-1)**n*2**b, True)
    # Two binary forms plus one ternary form. Slot types a,b,a+b,
    # each paired with the ternary form. Compare with direct first symbols.
    seen = {}
    for seq in product(words(2, 2), repeat=3):
        for v in words(3, 3):
            a, b = zip(*seq)
            cols = [a, b, tuple(x ^ y for x, y in seq), v]
            t = [next((i for i, x in enumerate(c) if x), 3) for c in cols]
            basis = sorted(sorted(range(3), key=t.__getitem__, reverse=True)[:2])+[3]
            first = [next((x for x in cols[i] if x), 0) for i in basis]
            decoded, direct, wins = [], [], []
            for i in range(3):
                j = ([basis.index(i)] if i in basis else [0, 1])+[2]
                u = min(t[basis[h]] for h in j)
                w = tuple(h for h in j if t[basis[h]] == u)
                wins.append(w)
                decoded.append(sum(first[h]*(2 if h == 2 else 3) for h in w) % 6)
                direct.append(next(((3*x+2*y) % 6 for x, y in zip(cols[i], v)
                                    if x or y), 0))
            equal(decoded, direct)
            key = tuple(basis), tuple(first), record(wins, 3)
            equal(seen.setdefault(key, direct), direct)
    equal((27+4*1024)*6**270 < 2**1024, True)


def code(n):
    return [tuple((3*((x & c).bit_count() % 2)+2*y) % 6
                  for c in ((1, 2, 3)*3)[:n])
            for x, y in product(range(4), range(3)) if x+y]


def hits(h, rows):
    return all(any(x == y for x, y in zip(h, r)) for r in rows)


def steer():
    rows = code(3)
    # A minimal failure. Reassign only old slots and force a new one.
    for h in product(range(1, 6), repeat=3):
        used = set()
        while len(used) < 3:
            old = [r for r in rows if all(i in used or not x for i, x in enumerate(r))]
            equal(old, [r for r in rows if {i for i, x in enumerate(r) if x} <= used])
            g = next(z for z in product(range(1, 6), repeat=3)
                     if all(i in used or z[i] == h[i] for i in range(3)) and hits(z, old))
            r = next(r for r in reversed(rows) if not hits(g, [r]))
            new = {i for i, x in enumerate(r) if x}-used
            equal(bool(new) and all(r[i] != h[i] for i in new), True)
            used.update(new)
    # Seven available slots, joint rank three. Minimize at multiplicity two.
    rows = code(7)
    def enough(m):
        for s in range(128):
            if s & ~m:
                continue
            outside = [i for i in range(7) if (m ^ s) >> i & 1]
            losses = 3-rank(([(x >> j) & 1 for j in range(2)]
                             for x in [(1, 2, 3)[i % 3] for i in outside]), 2)-bool(outside)
            if 2*losses > s.bit_count():
                return False
        return True
    good = [m for m in range(128) if enough(m)]
    equal(good, [m for m in range(128) if m.bit_count() >= 6])
    # Add a crowded eighth edge carrying a new row of each prime.
    def score(m):
        free = [i for i in range(7) if not m >> i & 1]
        loss = 3-rank(([r[i] % 2 for i in free] for r in rows), 2)-bool(free)
        return 2*(loss+2*(m >> 7))-m.bit_count()
    equal(max((score(m), m) for m in range(256)), (3, 128))
    h = (1, 1, 2, 3, 3, 5, 4)
    equal(hits(h, rows), True)
    # Unnormalized factors (z^h,-1), z^2=z-1. Sum on each syndrome.
    def step(x, y):
        return -y, x+y
    masses, cover = {}, {}
    for v in words(2, 7):
        key = tuple(dot(v, rows[i], 6) for i in (2, 5, 0))
        cover[key] = v
        x, y = (-1)**sum(v), 0
        for _ in range(sum(c for b, c in zip(v, h) if not b) % 6):
            x, y = step(x, y)
        a, b = masses.get(key, (0, 0))
        masses[key] = a+x, b+y
    equal(len(masses), 12)
    equal(len(set(masses.values())), 1)
    equal((0, 0) in masses.values(), False)
    for x in words(2, 7):
        for key, y in cover.items():
            change = tuple((i ^ j)*(1-2*i) for i, j in zip(x, y))
            equal(tuple((dot(x, r, 6)+dot(change, r, 6)) % 6
                        for r in (rows[2], rows[5], rows[0])), key)


def obstruction():
    # All coupled weights detected by characters changing every block.
    bits = list(words(2, 2))
    fiber = list(product(bits[:3], repeat=3))
    rows = [[(-1)**sum(dot(a, x, 2) for a, x in zip(c, w)) for w in fiber]
            for c in product(bits[1:], repeat=3)]
    equal(rank(rows, 3), len(fiber))
    for p in (2, 3):
        q = 5-p
        base = list(words(p, 2))
        equal(min(sum(dot(v, x, p) != 0 for x in base) for v in base[1:]), p*(p-1))
        for mask in words(2, 3):
            # Miss when the foreign vector vanishes at every active index.
            for a in words(q, 3):
                bins = [0]*q
                for y in words(q, 3):
                    if not any(i*j for i, j in zip(mask, y)):
                        bins[dot(a, y, q)] += 1
                expected = all(i or not j for i, j in zip(mask, a))
                equal(len({v % p for v in bins}) > 1, expected)
                if expected:
                    equal(bins[0], q**(3-sum(mask)))


def data_checks():
    tied = [(0, 1), (1, 2), (0, 1, 2)]
    cases = {
        "field": (131, 129, field),
        "crt": (30, 29, lambda n: len({(x % 5, x % 6) for x in range(n)}) == 30),
        "dual": ((1, 2, 3), (1, 2, 1), lambda z: all(
            mul(z[i], z[j], 7) == z[(i+j) % 3] for i, j in words(3, 2))),
        "forest": (tied, tied[:1]+[(1,)]+tied[2:],
                   lambda v: record(v, 3) == ((2, 2, 0), (3, 3, 1))),
        "steering": ((1, 1, 2, 3, 3, 5, 4), (1, 1, 2, 3, 3, 5, 5),
                     lambda v: hits(v, code(7))),
        "cost": (1024, 700, lambda n: (27+4*n)*6**270 < 2**n),
        "phase": (3, 4, lambda s: all((2*x+3*(1-x)+x-s) % 5 == 0 for x in range(5))),
        "guard": ((1, 1, 0), (1, 1, 1), lambda a: sum(
            not any(i*j for i, j in zip(a, x)) for x in words(3, 3)) == 3),
        "parallel": ((0, 1), (1, 1), lambda v: len(set(v)) == 2),
        "pivots": ((3, 12), (3, 10), lambda v: v[0] & v[1] == 0),
        "columns": (((1, 0), (1, 1)), ((1, 0), (1, 0)), lambda v: rank(v, 2) == 2),
        "fiber": ((1, 5, 6), (1, 5, 4), lambda v: rank(
            ([x >> j & 1 for j in range(3)] for x in v), 3) == 3)
    }
    base = {k: x for k, (x, y, f) in cases.items()}
    tests = {k: (lambda d, k=k, f=f: f(d[k])) for k, (x, y, f) in cases.items()}
    edits = {k: (k, dict(base, **{k: y})) for k, (x, y, f) in cases.items()}
    return base, tests, edits


if __name__ == "__main__":
    cloud()
    gadget()
    lifted()
    equal(quotient(), ((1, 78, 2666), 2237, (66650, 65025, 63405)))
    extension()
    flags()
    steer()
    print("field, fibers, quotient, basis ties and joint steering passed")
    duals(2)
    duals(3)
    joint()
    interpolation()
    obstruction()
    print("dual spans, cuts, interpolation and both obstructions passed")
    base, tests, edits = data_checks()
    for k, f in tests.items():
        equal((f(base), f(edits[k][1])), (True, False))
    print("targeted controls", len(tests))
