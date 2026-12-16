"""Finite checks for Seam 23B. Run with assertions on a single pinned CPU."""
import itertools as it
import math
import os
import random
import resource
from fractions import Fraction as F

assert __debug__
assert len(os.sched_getaffinity(0)) == 1
assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= 1024**3
RNG = random.Random(230326)
BITS = range(2)


def bits(n):
    return it.product(BITS, repeat=n)


def matrix_rank(rows, binary=False):
    a = [[F(x) for x in row] for row in rows]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        a[r] = [v / a[r][col] for v in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][col]:
                a[i] = [v - a[i][col] * w for v, w in zip(a[i], a[r])]
                if binary:
                    a[i] = [v % 2 for v in a[i]]
        r += 1
    return r


def bit(mask, i):
    return (mask >> i) & 1


def encode(word):
    return sum(v << i for i, v in enumerate(reversed(word)))


def target(word):
    return bit(0x17A9, encode(word))


def flatten(f, n, left):
    right = sorted(set(range(n)) - set(left))
    perm = list(left) + right
    return [[f(tuple((x+y)[perm.index(i)] for i in range(n))) for y in bits(len(right))]
            for x in bits(len(left))]


def product_table(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in BITS)
                 for i, j in bits(2))


def verify_volumes():
    identity = (1, 0, 0, 1)
    a = (identity, (0, -1, 1, -1))
    b = (identity, (-1, -1, -1, 0))
    c = ((1, 0, 0, 0), (0, 1, F(1, 2), -1))
    d = ((1, -1, 0, F(-1, 2)), (0, -1, F(1, 2), -1))
    left = ((identity, (0, 0, 1, 0)), (identity, (0, 1, 0, 0)))
    bridge = (((0, 0, 1, 1), (1, 0, 0, 0)), ((0, 1, 0, 0), identity))
    right = (((1, 1, 0, 0), identity), ((0, 1, 1, 0), (0, 0, 0, 1)))
    for (u, v), check in zip((left, bridge, right), [(9, 2, 4, 8), (8, 12, 2, 1), (3, 2, 6, 8)]):
        for i, j in bits(2):
            assert product_table(u[i], v[j]) == tuple(bit(check[2*i+j], k) for k in range(4))
    for w in bits(4):
        x, y, z, t = w
        signed = [a[x][2*i+u] * b[y][2*u+j] * c[z][2*i+v] * d[t][2*v+j]
                  for i, j, u, v in bits(4)]
        assert sum(signed) == target(w)
        positive = [left[0][x][2*i+u] * left[1][y][2*u+j] *
                    bridge[0][i][2*k+v] * bridge[1][j][2*v+l] *
                    right[0][t][2*k+h] * right[1][z][2*h+l]
                    for i, j, k, l, u, v, h in bits(7)]
        assert all(value in BITS for value in positive)
        assert sum(positive) == target(w)
    assert all(matrix_rank(flatten(target, 4, [i])) == 2 for i in range(4))
    ranks = [matrix_rank(flatten(target, 4, [0, j])) for j in (1, 2, 3)]
    assert ranks == [4, 4, 3]
    for size in (2, 3):
        for take in it.combinations(range(8), size):
            if len({i // 4 for i in take}) == 1:
                continue
            table = flatten(lambda w: target(w[:4])*target(w[4:]), 8, take)
            assert matrix_rank(table) > (2 if size == 2 else 4)
    print("four-bit table: 16 signed and positive contractions, pair ranks", ranks)


def two_vertex_halves():
    # All 256 x 256 adjacent ternary support tables.
    table = tuple(bits(4))
    mul = {(i, j): sum(bool(x) << k for k, x in enumerate(product_table(i, j)))
           for i in table for j in table}
    halves = {tuple(mul[i, j] for i in u for j in v)
              for u in it.product(table, repeat=2) for v in it.product(table, repeat=2)}
    # Independent construction as unions of two rectangles.
    rect = {tuple(sum((bit(p, 2*x+i) & bit(q, 2*y+j)) << (2*i+j)
                      for i, j in bits(2)) for x, y in bits(2))
            for p in range(16) for q in range(16)}
    assert len(rect) == 226
    assert halves == {tuple(x | y for x, y in zip(r, s)) for r in rect for s in rect}
    assert len(halves) == 8776
    return halves


def verify_cycles():
    halves = two_vertex_halves()
    targets = {tuple(sum(target(tuple((x+y)[i] for i in p)) << encode(x)
                         for x in bits(2)) for y in bits(2))
               for p in it.permutations(range(4))}
    # Test all right column preimages. Right mask must come from a half.
    candidates = 0
    for left in halves:
        preimages = [[] for _ in range(16)]
        for u in range(16):
            image = sum(bool(u & z) << i for i, z in enumerate(left))
            preimages[image].append(u)
        for t in targets:
            for right in it.product(*(preimages[col] for col in t)):
                candidates += 1
                assert right not in halves, (left, right, t)
    # Independently enumerate the entire image of two halves. Flipping either
    # common boundary bit on both halves preserves the represented support.
    flip = [[sum(bit(u, j) << (j ^ f) for j in range(4)) for u in range(16)]
            for f in range(4)]
    reps = {min(tuple(ch[x] for x in l) for ch in flip) for l in halves}
    assert reps <= halves
    def compose(l):
        t = [sum(bool(v & u) << (4*i) for i, v in enumerate(l)) for u in range(16)]
        return {t[a] | t[b] << 1 | t[c] << 2 | t[d] << 3 for a, b, c, d in halves}
    image = set()
    for l in reps:
        image.update(compose(l))
    for p in it.permutations(range(4)):
        mask = sum(target(tuple(x[i] for i in p)) << encode(x) for x in bits(4))
        assert mask not in image
    print("cycle supports: halves, orbit reps, image, targets, candidates",
          len(halves), len(reps), len(image), len(targets), candidates)



def subsets(k, n):
    return [sum(1 << i for i in s) for s in it.combinations(range(n), k)]


def test_closure():
    # Every four-ary truth table has the advertised minor or is allowed.
    classes = [0, 0, 0]
    for f in range(1 << 16):
        down = next(((x, x | (1 << i)) for x in range(16) for i in range(4)
                     if bit(f, x) > bit(f, x | (1 << i))), None)
        if down:
            x, y = down
            assert (x ^ y).bit_count() == 1
            assert (bit(f, x), bit(f, y)) == (1, 0)
            classes[0] += 1
            continue
        mins = [x for x in range(16) if bit(f, x) and
                all(not bit(f, x ^ (1 << i)) for i in range(4) if bit(x, i))]
        if len(mins) > 1:
            a, b = mins[:2]
            assert [bit(f, z) for z in (a & b, a, b, a | b)] == [0, 1, 1, 1]
            classes[1] += 1
        else:
            assert all(bit(f, z) == int(bool(mins) and z & mins[0] == mins[0])
                       for z in range(16))
            classes[2] += 1
    assert classes == [65368, 151, 17]
    print("Boolean operations: NOT minor, OR minor, allowed", classes)


def test_queries():
    empty = singles = doubles = 0
    for n in range(2, 10):
        for k in range(1, n+1):
            marks = subsets(k, n)
            for transcript in range(1 << n):
                # Exact number of marked k-sets preserving a zero-only path.
                remaining = n - transcript.bit_count()
                survives = sum(not (transcript & m) for m in marks)
                assert survives == math.comb(remaining, k)
                assert (survives == 0) == (transcript.bit_count() >= n-k+1)
                empty += 1
        for banks in (False, True):
            q = 1 + (n+1)//2 if banks else (n+2)//2
            count = 2*n if banks else n
            all_pairs = ([(i, j) for i in range(n) for j in range(n, 2*n)]
                         if banks else list(it.combinations(range(n), 2)))
            universe = range(count)
            def neighbors(i):
                return [j for j in universe if i != j and
                        (not banks or (i//n != j//n))]
            payouts = {}
            for i in universe:
                choices = list(it.combinations(neighbors(i), q-1))
                assert choices
                assert sum((F(1, len(choices)) for _ in choices), F()) == 1
                singles += 1
                for j in neighbors(i):
                    payouts[i, j] = F(sum(j not in seq for seq in choices), len(choices))
            assert count * (n - q + 1 + int(banks)) > len(all_pairs)
            for i, j in all_pairs:
                extra = 1 - payouts[i, j] - payouts[j, i]
                assert extra >= 0 and payouts[i, j] + payouts[j, i] + extra == 1
                doubles += 1
        for row in range(1 << n):
            c = row.bit_count()
            if c <= 2:
                assert c - math.comb(c, 2) == bool(c)
    print("empty transcripts, uniform singleton rules, pair payments", empty, singles, doubles)


def test_triggers():
    # Exact product measure at p=1/4 and its uniform-slice deletion coupling.
    n = 8
    worlds = range(1 << n)
    mass = [3**(n-r.bit_count()) for r in worlds]
    total = sum(mass)
    assert total == 4**n
    selected = correlations = 0
    for _ in range(120):
        groups = []
        for _ in range(3):
            paths = []
            for _ in range(5):
                a, b, c = RNG.sample(range(n), 3)
                pos = (1 << a) | ((1 << b) if RNG.randrange(2) else 0)
                paths.append((pos, 1 << c))
            first = [next((i for i, (p, _) in enumerate(paths) if p & r == p), -1)
                     for r in worlds]
            groups.append({r for r in worlds if first[r] != -1})
            for i, (_, q) in enumerate(paths):
                seen = sum(mass[r] for r in worlds if first[r] == i)
                false = sum(mass[r] for r in worlds if first[r] == i and q & r)
                assert 4 * false <= seen
                selected += 1
        def prob(event):
            return F(sum(mass[r] for r in event), total)
        for events in (groups, [set(worlds)-g for g in groups]):
            assert prob(set.intersection(*events)) >= math.prod(map(prob, events))
            correlations += 1
    for D in range(1, n+1):
        for a in range(1, D+1):
            for r in range(D+1):
                survival = F(math.comb(D-a, r-a), math.comb(D, r)) if r >= a else F()
                assert survival >= 1 - F(a*(D-r), D)
    # Verify the grouping inequalities on the first-hit family.
    blocks = [set(r for r in worlds if r & (7 << j)) for j in (0, 3)]
    assert all(F(1, 2) <= prob(g) <= F(3, 4) for g in blocks)
    assert prob(blocks[0] & blocks[1]) >= F(1, 4)
    print("monotone group inequalities, first-trigger poison bounds", correlations, selected)


def test_counts():
    # Uniform even parity on k+1 bits is k-wise independent.
    for k in range(2, 12, 2):
        samples = [w for w in bits(k+1) if not (sum(w) % 2)]
        assert len(samples) == 1 << k
        for i in range(k+1):
            assert len({w[:i]+w[i+1:] for w in samples}) == 1 << k
        for j in range(k+1):
            even = F(sum((2*sum(w)-k-1)**j for w in samples), len(samples))
            full = F(sum(math.comb(k+1, c)*(2*c-k-1)**j for c in range(k+2)), 2**(k+1))
            assert even == full
    for k in range(2, 18, 2):
        for den in (1, 2, 4, 8):
            N = 2*k*den
            moment = F(sum(math.comb(N, j) * (den-1)**(N-j) * (j-2*k)**k
                           for j in range(N+1)), den**N)
            assert moment <= (6*k*2*k)**(k//2)
    weights = [0]
    for j in range(1, 101):
        old = sum(a*math.comb(j, i) for i, a in enumerate(weights))
        goal = 1 << max(0, (old-1).bit_length())
        weights.append(goal-old)
        assert weights[-1] >= 0 and weights[-1].bit_length() <= (j+1)**2
        assert sum(math.comb(j, i)*a for i, a in enumerate(weights)) == goal
    for _ in range(100):
        g = [RNG.randrange(2) for _ in range(17)]
        coeff = [sum((-1)**(j-i)*math.comb(j, i)*g[i] for i in range(j+1))
                 for j in range(17)]
        for c in range(17):
            assert sum(a*math.comb(c, i) for i, a in enumerate(coeff)) == g[c]
            queries = []
            for i in range(16, 0, -1):
                ways = math.comb(c, i)
                queries.append(ways)
                if ways:
                    break
            assert max(queries) <= 1 and bool(sum(queries)) == bool(c)
    print("thinning moments: 5 parity laws and 32 binomials, power-of-two targets through 100")


def test_tickets():
    # Use integer square roots for advised powers, enclosing the roots of 2
    # independently of floating point. Check opposing log scales by grid sums.
    cases = 0
    for p in (4, 8, 16, 32, 64):
        ell = p+8
        scale = 1 << (ell+(ell-1).bit_length())
        # Lower enclosures suffice for testing the chained product loss.
        lo, hi = 2*scale, 2*scale
        powers = []
        for _ in range(ell):
            lo = math.isqrt(lo*scale)
            hi = math.isqrt(hi*scale)+1
            assert lo >= scale and hi-lo <= 3
            powers.append((F(lo, scale), F(hi, scale)))
        for shift in (0, 1, 5, 10**50):
            for numer in (0, 1, 17, (1 << ell)-1):
                logval = (shift << ell) + numer - ((shift+2) << ell)
                whole, frac = divmod(logval, 1 << ell)
                low = high = F(2)**whole
                for j, (a, b) in enumerate(powers):
                    if bit(frac, ell-1-j):
                        low *= a
                        high *= b
                assert low <= high and high-low <= high * F(1, 1 << p)
                cases += 1
    for m in (1, 2, 3):
        p = 6
        eta = F(1, 1 << (p+m+3))
        den = eta.denominator**2
        for assignment in it.product((-1, 0, 1), repeat=1 << m):
            counts = [int(den*(1+2*eta)*(1+v*eta)) if v else 0 for v in assignment]
            labels = sum(map(bool, assignment))
            assert sum(counts)//den == labels
            assert (sum(counts) == 0) == (labels == 0)
            if labels:
                tv = sum(abs(F(c, sum(counts))-F(bool(c), labels)) for c in counts)/2
                assert tv <= 8*eta
    print("log products and distinct-output endpoint patterns", cases, 9+81+6561)


def test_game():
    games = 0
    for r in range(256):
        sat = sum(bool(r & (3 << (2*i))) << i for i in range(4))
        truth = any((sat >> (2*u)) & 3 == 3 for u in BITS)
        def win(u, advice):
            unsound = bool(sat & advice)
            alleged_bad = bool(advice & (3 << (2*u)))
            return unsound or not alleged_bad
        assert any(all(win(u, d) for d in range(16)) for u in BITS) == truth
        assert any(all(not win(u, d) for u in BITS) for d in range(16)) != truth
        assert truth or not any(win(u, 15 ^ sat) for u in BITS)
        games += 1
    print("symmetric games on all 2 x 2 x 2 matrices", games)


def test_hashes():
    laws = 0
    for j in range(1, 5):
        # A row of an affine hash on three bits vanishes on this subset.
        vanishes = [sum((((mask & x).bit_count() + shift) % 2 == 0) << x
                        for x in range(8)) for mask in range(8) for shift in BITS]
        law = {255: 1}
        for _ in range(j):
            new = {}
            for old, mult in law.items():
                for cell in vanishes:
                    new[old & cell] = new.get(old & cell, 0) + mult
            law = new
        total = sum(law.values())
        assert total == 16**j
        for support in range(1, 256):
            u = F(support.bit_count(), 2**j)
            p = F(sum(m for cell, m in law.items() if support & cell), total)
            assert max(u-u*u/2, u/(1+u)) <= p <= u
            for x in range(8):
                if bit(support, x):
                    isolated = F(sum(m for cell, m in law.items()
                                     if (support & cell) == (1 << x)), total)
                    assert (1-u)/2**j <= isolated <= F(1, 2**j)
            laws += 1
    print("affine nonempty and individual isolation laws", laws)


def test_matrices():
    cycle = [[int((j-i) % 4 in (0, 1)) for j in range(4)] for i in range(4)]
    for n in (1, 2):
        a = [[math.prod(cycle[x[k]][y[k]] for k in range(n))
              for y in it.product(range(4), repeat=n)]
             for x in it.product(range(4), repeat=n)]
        assert matrix_rank(a) == 3**n
        assert all(a[i][i] and all(not a[i][j]*a[j][i] for j in range(i))
                   for i in range(4**n))
    for n in range(1, 6):
        values = range(1 << n)
        ip = [[(x & y).bit_count() % 2 for y in values] for x in values]
        disj = [[int(not x & y) for y in values] for x in values]
        assert matrix_rank(ip) == 2**n-1 and matrix_rank(ip, True) == n
        assert matrix_rank(disj) == matrix_rank(disj, True) == 2**n
        for x, y in it.product(values, repeat=2):
            hits = [i for i in range(n) if bit(x & y, i)]
            if len(hits) <= 2:
                signed = sum(1 for _ in hits)-sum(1 for _ in it.combinations(hits, 2))
                assert signed == bool(hits)
    # Maximal allowed column family for each choice of rows.
    maxima = []
    for n in range(1, 5):
        values = range(1 << n)
        maximum = 0
        for mask in range(1 << (1 << n)):
            rows = [x for x in values if bit(mask, x)]
            allowed = [y for y in values if all((x & y).bit_count() != 1 for x in rows)]
            maximum = max(maximum, sum(not x & y for x in rows for y in allowed))
        assert maximum == 2**n
        maxima.append(maximum)
    print("cyclic matrix powers, IP/disjoint ranks through 5, UDISJ maxima", maxima)


def test_lift():
    # Conditional output laws of index rectangles, including fixed slices.
    q, d = 4, 3
    rows = list(it.product(range(q), repeat=d))
    columns = list(range(1 << (q*d)))
    checked = 0
    for _ in range(72):
        fixed = RNG.randrange(d+1)
        xs = [x for x in rows if not any(x[:fixed]) and RNG.randrange(4)]
        ys = [y for y in columns if not any(bit(y, q*i) for i in range(fixed))
              and RNG.randrange(3)]
        if not xs or not ys:
            continue
        output = [0]*(1 << d)
        for x, y in it.product(xs, ys):
            z = sum(bit(y, q*i+x[i]) << i for i in range(d))
            output[z] += 1
        total = len(xs)*len(ys)
        assert sum(output) == total
        bias = [sum((-1)**((z & s).bit_count()) * mass
                    for z, mass in enumerate(output)) for s in range(1 << d)]
        free = list(range(0, 1 << d, 1 << fixed))
        for z in free:
            assert (1 << (d-fixed))*output[z] == sum(
                (-1)**((s & z).bit_count()) * bias[s] for s in free)
        for s in free[1:]:
            # Cauchy on the full column cube, a k=1 moment test.
            counts = {}
            for x in xs:
                u = tuple(x[i] for i in range(d) if bit(s, i))
                counts[u] = counts.get(u, 0)+1
            assert bias[s]**2 <= len(ys) * (1 << (q*d-fixed)) * sum(
                c*c for c in counts.values())
        checked += 1
    # Exact payment under color collisions on exponent buckets. Large
    # opposing exponents matter even though only promised products are tested.
    for r in (1, 3, 10, 100):
        base = F(101, 100)
        T = math.ceil(math.log(1000*r, 1.01))+1
        tail = base**(-T)
        total = 101*(1-tail/base)
        assert tail < F(1, 1000*r)
        for i in (-10**40, 0, 10**40):
            for shift in (0, 2, T, T+1):
                j = -i-shift
                rounded = base**(i+j)
                true = rounded if -T <= i+j <= 0 else F()
                expected = true + (total-true)/(10**5*r)
                assert rounded-F(1, 1000*r) <= expected <= rounded+F(101, 10**5*r)
    for h in range(2, 13):
        full = range(2*h)
        for _ in range(50):
            read = RNG.sample(full, RNG.randint(1, h))
            values = [0] + [RNG.randrange(10) for _ in range((1 << len(read))-1)]
            def val(z):
                return values[sum(bit(z, j) << i for i, j in enumerate(read))]
            one = sum(val(1 << i) for i in full)
            two = sum(val((1 << i) | (1 << j)) for i in range(h) for j in range(h, 2*h))
            assert two >= (h-len(read))*one
    # The single-hit mass cutoff still contradicts the pair upper bound
    # with one percent multiplicative and one thousandth additive slack.
    retained = (F(3, 5) / F(101, 100)**2 - F(2, 1000)) / F(101, 100)
    assert F(18, 10)*retained > (1 + F(101, 100000)) / F(99, 100)
    print("index rectangle laws, exponent comparisons, two-bank junta payments", checked, 48, 550)


def test_layouts():
    # Crossings and induced matchings of simplified de Bruijn graphs.
    checks = 0
    for r in (2, 3, 4):
        n = 1 << r
        edges = {tuple(sorted((v, (2*v+i) % n))) for v in range(n) for i in BITS}
        edges = sorted((a, b) for a, b in edges if a != b)
        chosen = []
        for src, appended in it.product(range(n), BITS):
            dst = (2*src + appended) % n
            if src == dst:
                continue
            if src in ((2*dst) % n, (2*dst+1) % n) and dst < src:
                continue
            chosen.append(tuple(sorted((src, dst))))
        assert sorted(chosen) == edges
        shifted = [{tuple(sorted((a ^ shift, b ^ shift))) for a, b in edges}
                   for shift in range(n)]
        overlaps = [len(set(edges) & graph) for graph in shifted]
        assert sum(overlaps) <= 4*len(edges)
        adj = [{y if v == x else x for x, y in edges if v in (x, y)}
               for v in range(n)]
        loads = {}
        for x, y in it.product(range(n), repeat=2):
            a = x
            for j in reversed(range(r)):
                b = (2*a + bit(y, j)) % n
                e = tuple(sorted((a, b)))
                loads[e] = loads.get(e, 0)+1
                a = b
            assert a == y
        assert max(loads.values()) <= r*n
        cuts = range(1 << n) if r < 4 else [RNG.randrange(1 << n) for _ in range(250)]
        for mask in cuts:
            s = mask.bit_count()
            if not n//4 <= s <= n//2:
                continue
            crossing = [(a, b) for a, b in edges if bit(mask, a) != bit(mask, b)]
            assert len(crossing)*r*n >= 2*s*(n-s)
            blocked = set()
            matched = []
            for a, b in crossing:
                if a not in blocked and b not in blocked:
                    matched.append((a, b))
                    blocked |= {a, b} | adj[a] | adj[b]
            endpoints = {v for e in matched for v in e}
            assert [e for e in edges if set(e) <= endpoints] == matched
            assert len(crossing) <= 40*len(matched)
            checks += 1
    print("balanced layout checks", checks)


def entropy(weights):
    return -math.fsum(p*math.log2(p) for p in weights if p)


def divergence(p, q):
    if any(a and not b for a, b in zip(p, q)):
        return math.inf
    return math.fsum(a*math.log2(a/b) for a, b in zip(p, q) if a)


def normalized(values):
    return [F(v, sum(values)) for v in values]


def test_mrf():
    # Four actual trivalent sites arranged in a cycle. Group two consecutive
    # vertices per side. Unnormalized traces can have zeros and loops of choices.
    finite = strict = 0
    for _ in range(65):
        tables = [[tuple(RNG.randrange(5) for _ in range(4)) for _ in BITS]
                  for _ in range(4)]
        L = [product_table(tables[0][a], tables[1][b]) for a, b in bits(2)]
        R = [product_table(tables[2][c], tables[3][d]) for c, d in bits(2)]
        rows = range(4)
        left = [sum(row[z] for row in L) for z in rows]
        right = [sum(row[z] for row in R) for z in rows]
        joint = [[sum(L[x][z]*R[y][z] for z in rows) for y in rows] for x in rows]
        if not all(map(sum, joint)):
            continue
        total = sum(map(sum, joint))
        pz = normalized([left[z]*right[z] for z in rows])
        px = normalized(list(map(sum, joint)))
        py = normalized([sum(row[y] for row in joint) for y in rows])
        z_given = [normalized([L[x][z]*right[z] for z in rows]) for x in rows]
        y_given = [normalized(row) for row in joint]
        for z in rows:
            if left[z]*right[z] == 0:
                continue
            for x, y in it.product(rows, repeat=2):
                assert px[x]*z_given[x][z]*F(R[y][z], right[z]) == F(L[x][z]*R[y][z], total)
        h = entropy(pz)
        hz = sum(entropy([sum(pz[z] for z in rows if bit(z, i) == j)
                          for j in BITS]) for i in BITS)
        ixz = h - sum(px[x]*entropy(z_given[x]) for x in rows)
        ixy = entropy(py) - sum(px[x]*entropy(y_given[x]) for x in rows)
        assert -1e-10 <= ixy <= ixz + 1e-10 and ixz <= h + 1e-10
        assert h <= hz + 1e-10 and hz <= 2 + 1e-10
        for x, y in it.permutations(rows, 2):
            dz = divergence(z_given[x], z_given[y])
            dy = divergence(y_given[x], y_given[y])
            assert dy <= dz + 1e-10
            if math.isfinite(dz):
                finite += 1
                strict += int(dy < dz-1e-8)
    assert strict > 0 and divergence([1, 0], [0, 1]) == math.inf
    # An exact Boolean contraction with two conditional traces for every YES.
    # Two independent equality paths and a redundant unbiased bit.
    for x, y in it.product(range(4), repeat=2):
        law = [F((x == z == y), 2) for z in range(4) for _ in BITS]
        assert sum(law) == int(x == y)
        if x == y:
            assert entropy(law) == 1
    assert entropy([F(1, 4)]*4) == 2
    print("cut KL finite, strict, exact equality entropy", finite, strict, 2)


def test_hidden_rows():
    # Deterministic transcript compression under correlated code labels.
    # Each cell query carries a proposed label. The log records address
    # hits even if a proposed label mismatches.
    def execute(seed, locations=None, labels=None, record=None):
        rng = random.Random(seed)
        known, outputs, log = {}, [], []
        for time in range(28):
            state = sum(outputs[-3:])
            row = (rng.randrange(5)+state) % 5
            addr = (rng.randrange(4)+2*state) % 4
            tag = (rng.randrange(2)+state) % 2
            if row not in known:
                if record is None:
                    if locations[row] == addr:
                        known[row] = (addr, labels[row])
                        log.append((time, labels[row]))
                elif time in record:
                    known[row] = (addr, record[time])
            outputs.append(int(known.get(row) == (addr, tag)))
        return tuple(outputs), tuple(log)

    cases = 0
    for loc in it.product(range(4), repeat=5):
        x = (loc[0] ^ loc[2]) & 1
        y = (loc[1] ^ loc[3]) & 1
        labels = (x, y, int(x or y), int(loc[0] == loc[1]), int(loc[2] == loc[3]))
        for seed in range(3):
            answers, log = execute(seed, loc, labels)
            assert len(log) <= 5
            assert answers == execute(seed, record=dict(log))[0]
            cases += 1
    print("hidden-row transcript reconstructions", cases)


def test_mixtures():
    # Four equality pairs on eight terminals, different partitions in each term.
    n = 4
    all_x = range(1 << (2*n))
    valid = [x | (x << n) for x in range(1 << n)]
    P = [F(x in valid, 1 << n) for x in all_x]
    for _ in range(100):
        weights = normalized([RNG.randint(1, 10) for _ in range(6)])
        q = [F() for x in all_x]
        bound = weak = 0
        for w in weights:
            place = [RNG.randrange(4) for _ in range(2*n)]
            h = sum(place[i] != place[i+n] for i in range(n))
            blocks = [[i for i, j in enumerate(place) if j == b] for b in range(4)]
            term = [F(1) for x in all_x]
            for block in blocks:
                dist = normalized([RNG.randrange(1, 10) for _ in bits(len(block))])
                for x in all_x:
                    term[x] *= dist[encode(tuple(bit(x, i) for i in block))]
            assert sum(term) == 1
            fidelity = sum(math.sqrt(term[x]*P[x]) for x in valid)
            assert fidelity <= 2**(-h/2)+1e-10
            q = [a + w*b for a, b in zip(q, term)]
            bound += math.sqrt(w*2**(-h))
            weak += 2**(-h)
        fidelity = sum(math.sqrt(q[x]*P[x]) for x in valid)
        tv = sum(abs(p-a) for p, a in zip(P, q))/2
        assert 1-tv <= fidelity+1e-10 and fidelity <= bound+1e-10
        assert bound <= math.sqrt(weak)+1e-10
        assert divergence(P, q) >= -2*math.log2(fidelity)-1e-10
    # Exact adaptive partition. Reveal bit zero, then one or two more bits.
    groups = {}
    for x in range(1 << n):
        h = 2+bit(x, 0)
        key = (h, x % (1 << h))
        groups.setdefault(key, []).append(x)
    masses = [F(len(g), 1 << n) for g in groups.values()]
    assert all(F(len(g), 1 << n) == F(1, 1 << k[0]) for k, g in groups.items())
    assert entropy(masses) == 2.5 and len(groups) == 6
    print("product terms, varying mixtures, adaptive leaf entropy", 600, 100, entropy(masses))


if __name__ == "__main__":
    test_closure()
    test_queries()
    test_triggers()
    test_counts()
    test_tickets()
    test_game()
    test_hashes()
    test_hidden_rows()
    verify_volumes()
    verify_cycles()
    test_matrices()
    test_lift()
    test_layouts()
    test_mrf()
    test_mixtures()
    print("Seam 23B finite checks passed")
