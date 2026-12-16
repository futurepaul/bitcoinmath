"""Seam 24B. Exact finite certificates and separate stress tests, standard library only."""
import itertools as it
import math
import os
import random
import resource
from fractions import Fraction as F

assert __debug__
assert len(os.sched_getaffinity(0)) == 1
assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= 1024**3
B = range(2)
PAIRS = tuple(it.product(B, repeat=2))
POSITIONS = tuple(it.permutations(range(4), 2))
RNG = random.Random(240326)


def words(n):
    return it.product(B, repeat=n)


def code(w):
    return sum(x << i for i, x in enumerate(reversed(w)))


def table(mask, w):
    return -1 if mask == 0x1EE7 and code(w) == 15 else (mask >> code(w)) & 1


def combine(u, v):
    return -1 if min(u, v) < 0 else u*v


def flatten(mask, p):
    rest = tuple(i for i in range(4) if i not in p)
    order = p + rest
    return [[table(mask, tuple((x+y)[order.index(i)] for i in range(4)))
             for y in words(len(rest))] for x in words(len(p))]


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    k = 0
    for j in range(len(a[0])):
        s = next((i for i in range(k, len(a)) if a[i][j]), None)
        if s is None:
            continue
        a[s], a[k] = a[k], a[s]
        for i in range(k+1, len(a)):
            q = a[i][j]/a[k][j]
            a[i] = [x-q*y for x, y in zip(a[i], a[k])]
        k += 1
    return k


def fooling(t, size):
    def find(cells, k):
        if not k:
            return []
        for i, (x, y) in enumerate(cells):
            if len(cells)-i < k:
                break
            a = find([(u, v) for u, v in cells[i+1:] if 0 in (t[x][v], t[u][y])], k-1)
            if a is not None:
                return a + [(x, y)]
        return None
    cert = find([(i, j) for i, row in enumerate(t) for j, v in enumerate(row) if v == 1], size)
    assert cert is not None and len(cert) == size
    for (x, y), (u, v) in it.combinations(cert, 2):
        assert t[x][y] == t[u][v] == 1 and 0 in (t[x][v], t[u][y])


def mat(m):
    return tuple(m >> i & 1 for i in range(4))


def product(u, v):
    return tuple(sum(u[2*i+k]*v[2*k+j] for k in B) for i, j in PAIRS)


def networks():
    a, b = (mat(9), (0, -1, 1, -1)), (mat(9), (-1, -1, -1, 0))
    c, d = (mat(1), (0, 1, F(1, 2), -1)), ((1, -1, 0, F(-1, 2)), (0, -1, F(1, 2), -1))
    left, right = ((1, 1), (1, 0), (1, 0), (0, 1)), ((0, 1), (1, 0), (1, 0), (1, -1))
    for mask, blocks in [(0x17A9, [(9, 4, 9, 2), (12, 1, 2, 9), (3, 9, 6, 8)]),
                         (0x1EE7, [(2, 9, 9, 4), (2, 4, 9, 4), (9, 2, 13, 11)])]:
        l, k, r = [tuple(map(mat, q)) for q in blocks]
        for w in words(4):
            x, y, z, h = w
            if mask == 0x17A9:
                signed = sum(a[x][2*i+s]*b[y][2*s+j]*c[z][2*i+t]*d[h][2*t+j]
                             for i, j, s, t in words(4))
                u, v = h, z
            else:
                signed = sum(left[2*x+y][i]*right[2*z+h][i] for i in B)
                u, v = z, h
            count = sum(l[x][2*i+s]*l[2+y][2*s+j]*k[i][2*p+t]*k[2+j][2*t+q]
                        * r[u][2*p+m]*r[2+v][2*m+q] for i, j, p, q, s, t, m in words(7))
            assert signed == table(mask, w) and count == max(0, signed)
        for i in range(4):
            assert {(0, 1), (1, 0)} <= set(zip(*flatten(mask, (i,))))
        pairs = {p: flatten(mask, p) for p in POSITIONS}
        for rows in pairs.values():
            fooling(rows, 3)
        if mask == 0x17A9:
            assert [rank(pairs[0, i]) for i in range(1, 4)] == [4, 4, 3]
        for p, q, phi in it.product(POSITIONS, POSITIONS, PAIRS):
            t = [[combine(pairs[p][2*i+j][s], pairs[q][2*phi[i]+h][v])
                  for s, v in it.product(range(4), repeat=2)] for i, j, h in words(3)]
            fooling(t, 5)
        print(hex(mask), "16 signed and unit contractions, 12 ordered triples, 576 sliced tests")


def cycles():
    mult = {(u, v): sum(bool(x) << j for j, x in enumerate(product(mat(u), mat(v))))
            for u, v in it.product(range(16), repeat=2)}
    halves = {(mult[a, c], mult[a, d], mult[b, c], mult[b, d])
              for a, b, c, d in it.product(range(16), repeat=4)}
    rectangles = {tuple(sum(((p >> (2*x+i)) & (q >> (2*y+j)) & 1) << (2*i+j)
                            for i, j in PAIRS) for x, y in PAIRS)
                  for p, q in it.product(range(16), repeat=2)}
    assert len(halves) == 8776 and len(rectangles) == 226
    assert halves == {tuple(i | j for i, j in zip(a, b)) for a, b in it.product(rectangles, repeat=2)}
    targets = set()
    for m in (0x17A9, 0x1EE7, 0x9EE7):
        for p in it.permutations(range(4)):
            targets.add(tuple(sum((m >> code(tuple((x+y)[i] for i in p)) & 1) << code(x)
                                  for x in PAIRS) for y in PAIRS))
    checked = 0
    for l in halves:
        pre = [[] for _ in range(16)]
        for x in range(16):
            pre[sum(bool(s & x) << i for i, s in enumerate(l))].append(x)
        for t in targets:
            for r in it.product(*(pre[q] for q in t)):
                assert r not in halves
                checked += 1
    print("cycles:", len(halves), "halves,", len(targets), "orders/fillings,", checked, "preimages")


def local_checks():
    rect = {sum(((p >> i) & (q >> j) & 1) << (4*i+j) for i, j in it.product(range(4), repeat=2))
            for p, q in it.product(range(16), repeat=2)}
    two = {i | j for i, j in it.product(rect, repeat=2)}
    count = 0
    for p in it.permutations(range(4)):
        m = sum(1 << (4*(2*(e//2)+a)+2*b+e%2) for (a, b), e in zip(PAIRS, p))
        if m in two:
            count += 1
            for z, a in PAIRS:
                assert sum(p[2*a+b] % 2 == z for b in B) == 1
    assert count == 12
    def rule(a, b, c, e):
        return b == c == e or (a == b and c == e)
    for a, b, c, d, e in it.product(range(5), repeat=5):
        if rule(a, b, c, e) and rule(c, d, a, e):
            assert a == b == c == d == e
    # Pointwise relay elimination. A c is active if some promised prefix works.
    cases = 0
    for m0, m1 in it.product(range(16), repeat=2):
        if not all(any(mat(m)[2*i+j] for i in B) for j in B for m in (m0, m1)):
            continue
        for outside, active in it.product(range(4), repeat=2):
            def works(m, prefix):
                return any((outside >> w & 1) and (prefix >> i & 1) and mat(m)[2*i+w]
                           for i, w in PAIRS)
            if works(m1, active):
                continue
            for subset in range(4):
                u = subset & active
                assert works(m0, u) == (bool(u) and works(m0, active))
                cases += 1
    # A partial submatrix with fooling triple whose Cartesian square has an 8-cover.
    m = ((1, 1, 0), (0, 1, 1), (1, 0, -1))
    fooling(m, 3)
    cover = [([0, 1, 3, 4], [4]), ([0, 1, 6, 7], [1]), ([5, 7], [6, 2]),
             ([3], [3, 4, 6, 7]), ([0, 2, 3, 5], [3]), ([1], [1, 2, 4, 5]),
             ([0, 2, 6, 8], [0]), ([4], [4, 5, 7, 8])]
    for i, j in it.product(range(9), repeat=2):
        t = combine(m[i//3][j//3], m[i % 3][j % 3])
        assert t == -1 or t == any(i in x and j in y for x, y in cover)
    print("local:", count, "arm permutations, 3125 colorings,", cases, "relay tests, 8-cover")


def incompatible_law():
    required = {x for x in range(32) if x.bit_count() in (0, 3, 5)}
    assert len(required) == 12
    assert all((x ^ y).bit_count() > 1 for x, y in it.combinations(required, 2))
    # Wire i joins sites i-1 and i. A prefix can be pruned if a required
    # output prefix never occurs on any of the 32 wire strings.
    local = [[[((f >> (2*((z >> i) & 1) + ((z >> ((i+1) % 5)) & 1))) & 1) << i
               for z in range(32)] for f in range(1, 15)] for i in range(5)]
    cut = [((1 << ((i-1) % 5)) | (1 << ((i+1) % 5)), 1 << i) for i in range(5)]
    for s in range(32):
        assert sum(bool(s & j) != bool(s & (1 << ((i+1) % 5)))
                   for i, (_, j) in enumerate(cut)) >= min(s.bit_count(), 5-s.bit_count())
    prefixes = [{x % (1 << j) for x in required} for j in range(6)]
    def visit(y, i):
        if i == 5:
            forced = [z for z, x in enumerate(y) if x in required and y.count(x) == 1]
            assert any(not (a ^ b) & neighbors and (a ^ b) & bit and y[a ^ bit] not in required
                       for a, b in it.permutations(forced, 2) for neighbors, bit in cut)
            return 1
        count = 0
        for v in local[i]:
            z = [x+b for x, b in zip(y, v)]
            if prefixes[i+1] <= set(z):
                count += visit(z, i+1)
        return count
    assert visit([0]*32, 0) == 2624
    print("five-cycle: 32 cut sizes, 2624 covering maps, no compatible law")


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n-1):
        yield p + ((n-1,),)
        for j in range(len(p)):
            yield p[:j] + (p[j]+(n-1,),) + p[j+1:]


def support_pivots():
    # All product supports on one four-bit pivot pair, no off-pivot bits.
    # Bits 0,1 form i. Bits 2,3 form j.
    checked = unsafe = 0
    for pieces in partitions(4):
        allowed = []
        for piece in pieces:
            values = [code(tuple(x >> i & 1 for i in piece)) for x in range(16)]
            allowed.append([sum(((mask >> v) & 1) << x for x, v in enumerate(values))
                            for mask in range(1, 1 << (1 << len(piece)))])
        split_i = all(not {0, 1} <= set(p) for p in pieces)
        split_j = all(not {2, 3} <= set(p) for p in pieces)
        for factors in it.product(*allowed):
            m = 65535
            for a in factors:
                m &= a
            if any(m >> x & 1 for x in range(16) if (x & 3) != 3 and x < 12):
                continue
            abcd = [(m >> (3+4*t)) & 1 for t in range(4)]
            rev = [(m >> (12+t)) & 1 for t in range(4)]
            for s, v, u in [(split_i, rev, abcd), (split_j, abcd, rev)]:
                if s:
                    assert v[0]*v[3] == v[1]*v[2]
                    assert not (v[0] and any(u[:3]))
                    unsafe += bool(any(v[:3]) and any(u[:3]))
            checked += 1
    # Stress a nonbinary rank-one square as well.
    for r, s, u, v in it.product(range(10), repeat=4):
        a, b, c, d = r*u, s*u, r*v, s*v
        assert 4*d >= 2*a+b+c-5*(abs(b-a)+abs(c-a))
    print("pivots:", checked, "zero-avoiding supports, unfiltered overlaps", unsafe,
          "and 10000 weighted squares")


def robust_swaps():
    rng = random.Random(240327)
    # Positions 0,1 form one candidate pair, 2,3 the other. Extra fair
    # owner bits test that the swap remains exact after taking expectations.
    outcomes = set()
    checks = 0
    for parts in partitions(6):
        if any({0, 1} <= set(p) or {2, 3} <= set(p) for p in parts):
            continue
        region = next(p for p in parts if 0 in p)
        mask = sum(1 << j for j in region) & 15
        z, y = 3 ^ mask, 12 ^ mask
        assert (z & 3) != 3 and (z & 12) != 12
        outcomes.add((z, y))
        for _ in range(10):
            factors = [[rng.randrange(5) for _ in words(len(p))] for p in parts]
            def amount(x):
                return sum(math.prod(t[code(tuple(((x + (r << 4)) >> j) & 1 for j in p))]
                                     for t, p in zip(factors, parts)) for r in range(4))
            assert amount(3)*amount(12) == amount(z)*amount(y)
            checks += 1
    assert len(outcomes) == 3
    assert 8/5-4/50-3*math.sqrt(1/50) > 1
    print("robustness:", checks, "conditional swaps, 3 output pairs")


def entropy(law):
    return -sum(x*math.log2(x) for x in law if x)


def verify_information():
    # A mixture of nonnegative products on unrelated partitions, completed
    # by singleton assignments. Free off-promise entries are harmless.
    m = 2
    n = 4*m
    def hit(x, edge):
        return (x >> (2*edge)) & 3 == 3
    def yes(x):
        return any(hit(x, e) for e in range(2*m))
    pieces, terms = [], []
    for _ in range(16):
        tags = [RNG.randrange(3) for _ in range(n)]
        i = RNG.randrange(4)
        tags[2*i+1] = tags[2*i]
        pieces.append(tags)
        masks = [sum(1 << j for j in range(n) if tags[j] == k) for k in range(3)]
        values = [{x & z: RNG.randrange(1, 4) for x in range(256)} for z in masks]
        terms.append([int(hit(x, i))*math.prod(v[x & z] for v, z in zip(values, masks))
                      for x in range(256)])
    scale = len(terms)*27
    for x in range(256):
        if yes(x):
            r = scale-sum(t[x] for t in terms)
            assert r >= 0
            terms.append([int(x == y)*r for y in range(256)])
            pieces.append(list(range(n)))
    probs = [[v/scale for v in row] for row in zip(*terms)]
    assert all(sum(row) == scale*yes(x) for x, row in enumerate(zip(*terms)))
    def coords(hit_edge, owner, u):
        return (3 << (2*hit_edge)) + sum(t << (2*e+o) for e, o, t in
                                         zip([k for k in range(4) if k != hit_edge], owner, u))
    infos, splits = [], []
    for start in (0, m):
        targets = (m-start, m-start+1)
        points = [coords(i, o, u) for i in (start, start+1) for o in words(3) for u in words(3)]
        info = entropy([sum(t[x] for x in points)/(len(points)*scale) for t in terms])
        info -= sum(entropy(probs[x]) for x in points)/len(points)
        split = sum(sum(p for p, tags in zip(probs[x], pieces) if tags[2*j] != tags[2*j+1])
                    for x in points for j in targets)/(len(points)*m)
        l1 = bias = 0
        for i, j in it.product((start, start+1), targets):
            rest = [e for e in range(4) if e not in (i, j)]
            for o in words(2):
                xs = [(3 << (2*i))+sum(t << (2*e+r) for t, e, r in zip(u, rest, o))
                      for u in words(2)]
                for t, tags in zip(terms, pieces):
                    a, b, c, d = [sum(t[x | (v << (2*j))] for x in xs) for v in range(4)]
                    if tags[2*j] != tags[2*j+1]:
                        assert a*d == b*c
                    l1 += abs(b-a)+abs(c-a)
                    for v in (b, c):
                        if v+a:
                            bias += (a+v)*abs(F(2*v, a+v)-1)
        assert l1 == bias
        assert l1/(scale*4*4*4) <= 4*math.sqrt(2*math.log(2)*info/m)+1e-12
        infos.append(info)
        splits.append(split)
    assert sum(splits)-5*math.sqrt(2*math.log(2)/m)*sum(map(math.sqrt, infos)) <= 1
    print("adaptive products:", len(terms), "terms, singleton information", [round(x, 4) for x in infos])


def fidelity():
    # Positive product laws, changing the placement at every leaf.
    def product_law(n, pieces):
        q = [1.]*(1 << n)
        for p in pieces:
            w = [RNG.randrange(8)+1 for _ in range(1 << len(p))]
            z = sum(w)
            for x in range(len(q)):
                q[x] *= w[code(tuple((x >> j) & 1 for j in p))]/z
        return q
    n = 10
    valid = [x for x in range(1 << n) if (x & 31) == (x >> 5)]
    for _ in range(60):
        qs = []
        bound = 0
        for _ in range(6):
            labels = [RNG.randrange(4) for i in range(n)]
            pieces = [tuple(i for i, a in enumerate(labels) if a == j) for j in range(4)]
            h = sum(labels[i] != labels[i+5] for i in range(5))
            q = product_law(n, pieces)
            qs.append(q)
            assert sum(math.sqrt(q[x]/32) for x in valid) <= 2**(-h/2)+1e-12
            bound += 2**(-h)
        q = [sum(z)/6 for z in zip(*qs)]
        overlap = sum(min(1/32, q[x]) for x in valid)
        f = sum(math.sqrt(q[x]/32) for x in valid)
        assert overlap <= f+1e-12 and f <= math.sqrt(bound)+1e-12
    # Systematic code. Check the distance, densest union, projections and row norms.
    k, n = 16, 64
    basis = [(1 << i) | (RNG.getrandbits(n-k) << k) for i in range(k)]
    codewords = [0]
    for row in basis:
        codewords += [x ^ row for x in codewords]
    dist = min(x.bit_count() for x in codewords[1:])
    assert dist > n//8
    for _ in range(20):
        perm = RNG.sample(range(n), n)
        parts = [perm[i:i+2] for i in range(0, n, 2)]
        parts.sort(key=lambda p: -sum(i < k for i in p))
        mask = sum(1 << i for p in parts[:2] for i in p)
        assert len({x & ~mask for x in codewords}) == len(codewords)
        assert len({x & mask for x in codewords}) >= 2**(k//16)
        # Maximal row norm via linearity, full rank of complementary projection.
        cols = {x & mask for x in codewords}
        row_norm2 = sum(x & mask == 0 for x in codewords)/len(codewords)
        assert row_norm2 == 1/len(cols) <= 2**(-k/16)
    print("fidelity: 360 product laws, 60 mixtures, code distance", dist, "20 changing partitions")


def planar():
    for a, b in PAIRS:
        x, y = a, b
        y ^= x
        x ^= y
        y ^= x
        assert (x, y) == (b, a)
    for height in range(1, 21):
        assert sum((j+1)**2*(1 << (height-j)) for j in range(height+1)) < 12*(1 << height)
    # An ordinary planar grid with a central row and column exposed.
    for r in range(1, 10):
        side = 2*r+1
        points = set(it.product(range(side), repeat=2))
        cross = {(x, y) for x, y in points if r in (x, y)}
        q = [(x, y) for x, y in points if (x, y) not in cross]
        assert len(cross) == 2*side-1
        assert all(sum((x > r, y > r) == z for x, y in q) == r*r for z in PAIRS)
        assert not any(abs(x-a)+abs(y-b) == 1 and (x > r, y > r) != (a > r, b > r)
                       for x, y in q for a, b in q)
    # Toy two banks from complete walk on 3 labels times a 5-cycle.
    v = range(15)
    banks = [{(a, b) for a, b in it.combinations(v, 2) if (a-b) % 5 in (i, 5-i)} for i in (1, 2)]
    assert not banks[0] & banks[1]
    assert all(sum(a in e for e in bank) == 6 for bank in banks for a in v)
    tests = 0
    for mask in range(1 << 15):
        a, b = [sum((mask >> i & 1)*(mask >> j & 1) for i, j in bank) for bank in banks]
        if max(a, b) <= 1:
            assert a+b-a*b == bool(a or b)
            tests += 1
    print("planar: 4 crossover pairs, 9 grids, 20 tree costs,", tests, "two-bank inputs")


def coefficient_tests():
    # Arithmetic in Q[x] modulo x^2+x-1, with nonnegative values at the
    # positive root. Coordinates are constant and linear coefficients.
    one, zero, x, c = (1, 0), (0, 0), (0, 1), (1, -1)
    def mul(a, b):
        i, j = a
        k, l = b
        return i*k+j*l, i*l+j*k-j*l
    def add(a, b):
        return tuple(u+v for u, v in zip(a, b))
    assert mul(x, x) == c
    assert all(t*t != 5 for t in range(6))
    boxes = [({0: one, 1: x}, {0: one, 1: x}),
             ({0: c, 2: one}, {1: one, 2: one, 3: one}),
             ({0: one, 1: one}, {2: x, 4: one}),
             ({1: c, 3: one}, {2: one, 0: one}),
             ({0: x, 4: one}, {3: one, 5: one}),
             ({0: one, 1: one}, {5: c, 6: one}),
             ({1: x, 5: one}, {5: one, 1: one})]
    overlaps = set()
    total = 0
    for i, j in it.product(range(8), repeat=2):
        terms = [mul(a.get(i, zero), b.get(j, zero)) for a, b in boxes]
        support = [t for t in terms if t != zero]
        w = zero
        for t in support:
            w = add(w, t)
        assert w == (one if support else zero)
        assert len(support) <= 2
        if len(support) == 2:
            overlaps.add((i, j))
        total += bool(support)
        # Rationalize full path products by linear evaluation x -> 1/2.
        assert all(t[0]+F(t[1], 2) >= 0 for t in terms)
        assert sum(t[0]+F(t[1], 2) for t in terms) == bool(support)
    assert overlaps == {(0, 1), (0, 2), (1, 2), (1, 0), (0, 3), (0, 5), (1, 5), (1, 1)}
    # Evaluating before multiplication instead gives the wrong 11 entry.
    assert F(1, 2)**2+F(1, 2) != 1
    # Rational path characters from irrational factors sqrt(2), sqrt(8),
    # sqrt(18). Used rows are the even-weight lattice in three dimensions.
    den = (2, 8, 18)
    triangular = [(1, 0, 1), (0, 1, 1), (0, 0, 2)]
    rho = (6, 12, 18)
    for i, j, k in words(3):
        if (i+j+k) % 2 == 0:
            coeff = (i, j, (k-i-j)//2)
            assert tuple(sum(t*q for t, q in zip(col, coeff)) for col in zip(*triangular)) == (i, j, k)
            w = math.prod(F(t)**q for t, q in zip(rho, coeff))
            assert w**2 == math.prod(t**q for t, q in zip(den, (i, j, k)))
    print("algebraic: 64 cells,", total, "ones, 8 forced overlaps, 4 rational lattice products")


def power_boxes():
    # Values as Q-linear forms in 1,t_0,...,t_k. Each t_i^2 is represented
    # by t_{i+1}, so every multiplication box has the declared rank one.
    for k in range(1, 13):
        one = (1,)+(0,)*(k+1)
        half = (F(1, 2),)+(0,)*(k+1)
        def complement(a):
            return tuple(x-y for x, y in zip(one, a))
        for pin in (0, k):
            variables = [tuple(int(u == j+1) for u in range(k+2)) if j != pin else half
                         for j in range(k+1)]
            rows, cols = it.count(), it.count()
            occurrences = [[] for _ in variables]
            cells = {}
            def box(r, c, entries):
                assert len(entries) == len(r)*len(c)
                for pos, val in zip(it.product(r, c), entries):
                    cells.setdefault(pos, []).append(val)
            def h(r, a, b, w):
                box([r, next(rows)], [a, b], [w, w, one, one])
            def v(c, a, b, w):
                box([a, b], [c, next(cols)], [w, one, w, one])
            for j in range(k):
                a, b = next(rows), next(rows)
                u, z = next(cols), next(cols)
                box([a, b], [u, z], [one, variables[j], variables[j], variables[j+1]])
                occurrences[j].extend([(a, z), (b, u)])
                occurrences[j+1].append((b, z))
            for j, entry in enumerate(occurrences):
                t = variables[j]
                s = complement(t)
                R = next(rows)
                slots = [next(cols) for _ in range(len(entry)+2*(j == pin))]
                box([R, next(rows)], slots, [s]*len(slots)+[one]*len(slots))
                for (r, c), e in zip(entry, slots):
                    h(r, c, e, s)
                    v(e, r, R, t)
                if j == pin:
                    u, z = next(rows), next(cols)
                    for e in slots[-2:]:
                        v(e, R, u, t)
                        h(u, e, z, s)
            assert all(tuple(map(sum, zip(*terms))) == one for terms in cells.values())
            assert all(len(terms) <= 2 for terms in cells.values())
            assert sum(len(terms) == 2 for terms in cells.values()) == 9*k+5
        assert (2**(2**k)).bit_length() == (1 << k)+1
    print("power boxes: 24 forced degree/height layouts through 12 squarings")


def counting_tests():
    cases = 0
    for q in range(4):
        for answers in range(1 << q):
            c = answers.bit_count()
            subsets = [a for a in range(1 << q) if a & answers == a]
            for truth in range(1 << (1 << q)):
                b = (truth >> answers) & 1
                by_size = [any(a.bit_count() == j and (truth >> a) & 1 for a in subsets)
                           for j in range(q+1)]
                tally = sum(c >= j for j in range(1, q+1)) + sum(by_size[j] or c > j for j in range(q+1))
                assert tally == 2*c+b
                for sign in (-1, 1):
                    r = tally*(1+F(sign, 10*(2*q+1)))
                    assert round(r) == tally
                cases += 1
    for p in range(256):
        for count in range(8):
            terms = [math.comb(count, j)*sum((-1)**(j-i)*math.comb(j, i)*((p >> i) & 1)
                                                for i in range(j+1)) for j in range(count+1)]
            assert sum(terms) == (p >> count) & 1
    print("census:", cases, "answer/postprocessor pairs, 2048 finite differences")


def hidden_address_tests():
    # Three tiny code rows. Row C accepts iff a mark exists in one free row.
    # D asks a negative query of C. E needs an affirmative D and a negative C.
    # We enumerate raw addresses even on inactive rows and never read a hidden
    # address in choosing the canonical ordinary witness.
    trials = collisions = changed = 0
    distributions = {}
    for free in (-1, 0, 1):
        for addresses in words(3):
            for probe in B:
                actual = []
                proof = []
                for i in range(3):
                    if i == 0:
                        choices = [[(-1, j, 1)] for j in B]
                    elif i == 1:
                        choices = [[(0, probe, 0)]]
                    else:
                        choices = [[(1, j, 1), (0, 1-probe, 0)] for j in B]
                    cert = next((p for p in choices if all(
                        ((free if k == -1 else actual[k]) == z) == a for k, z, a in p)), None)
                    proof.append(cert)
                    actual.append(addresses[i] if cert is not None else -1)
                # Record each inactive address vector conditional on actual data.
                key = (free, probe, tuple(actual))
                distributions.setdefault(key, []).append(tuple(a for a, v in zip(addresses, actual) if v == -1))
                def expand(queries):
                    used = []
                    for k, z, a in queries:
                        if k >= 0 and a:
                            used += expand(proof[k])
                        elif k >= 0 and z == addresses[k]:
                            assert actual[k] == -1
                            used.append(k)
                    return used
                def simulate(i, z, exceptions):
                    if i < 0:
                        return z == free
                    if z != addresses[i] or i in exceptions:
                        return False
                    if i == 0:
                        ok = any(simulate(-1, u, exceptions) for u in B)
                    elif i == 1:
                        ok = simulate(0, probe, exceptions) is False
                    else:
                        ok = any(simulate(1, u, exceptions) is True for u in B) and (
                            simulate(0, 1-probe, exceptions) is False)
                    return True if ok else None  # path aborts, never a zero answer
                for i, z in it.product(range(3), B):
                    expected = actual[i] == z
                    exceptions = set(expand([(i, z, expected)]))
                    assert simulate(i, z, exceptions) == expected
                    if exceptions:
                        collisions += 1
                    if simulate(i, z, set()) != expected:
                        changed += 1
                    trials += 1
    for (_, _, state), offsets in distributions.items():
        assert sorted(offsets) == list(words(state.count(-1)))
    assert changed > 0
    print("hidden addresses:", trials, "computations,", len(distributions), "conditional fibers,",
          collisions, "with exceptions,", changed, "affected")


if __name__ == "__main__":
    networks()
    cycles()
    local_checks()
    incompatible_law()
    support_pivots()
    robust_swaps()
    verify_information()
    fidelity()
    planar()
    coefficient_tests()
    power_boxes()
    counting_tests()
    hidden_address_tests()
