#!/usr/bin/env python3
"""Exact finite controls for Seam 55F. No imported project state."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


def bit(x, i):
    return (x >> i) & 1


def sign(x, i):
    return 1 - 2 * bit(x, i)


def mean(xs):
    data = tuple(xs)
    return F(sum(data), len(data))


def floor_ok(x, n, d):
    return d > 0 and d*x <= n < d*(x+1)


def prices(rows, point, dual):
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True))
    return (len(rows) == len(dual) and min(dual) >= 0 and
            all(dot(row[:-1], point) <= row[-1] for row in rows) and
            tuple(dot(col, dual) for col in zip(*rows, strict=True)) ==
            (1,) + (0,)*(len(point)-1) + (point[0],))


@cache
def panels():
    # A two-bit address multiplexes four positive independent variables.
    def mux(x, p):
        a, b = bit(x, 0), bit(x, 1)
        u = (a and bit(p, 1)) or (not a and bit(p, 0))
        v = (a and bit(p, 3)) or (not a and bit(p, 2))
        return (b and v) or (not b and u)
    return tuple(tuple(j for j in range(4) if mux(x, 1 << j) and
                       not mux(x, 15 ^ (1 << j))) for x in range(4))


def trees(t):
    collisions = [sum(a == b for a in x[:2] for b in x[2:])
                  for x in product(range(4), repeat=4)]
    t('A1', 'count', sum(c > 0 for c in collisions), 172, sum(collisions))
    t('A2', 'collision_mean', mean(collisions), 1, F(1, 2))
    t('A3', 'collision_square', mean(x*x for x in collisions), F(7, 4), 1)
    t('A4', 'shared_end', mean((x-1)**2 for x in collisions), F(3, 4), F(1, 2))
    t('A5', 'squeeze', panels(), tuple((j,) for j in range(4)), panels()[::-1])
    cuts = [(0, 1), (1, 4), (2, 8), (32, 128)]
    t('A6', 'slice', [max(1, 4*a) for a, _ in cuts], [v for _, v in cuts],
      [4*a for a, _ in cuts])
    # True/false graph witnesses on (a AND b) OR (c AND d).
    # The 2-edge branches end with unit conductances. Add alpha=1/8.
    t('A7', 'flow', 1+F(2, 8), F(5, 4), 1+F(2, 4))
    t('A8', 'potential', 1+2*8, 17, 1+8)
    bounds = []
    for b in range(2, 16):
        for i in range(16):
            z = F(i, 16)
            x = 2*z-1
            a, c = F(1), x
            for _ in range(1, b):
                a, c = c, 2*x*c-a
            val = (1-c)/(2*b*b*(1-z))
            bounds.append(0 <= val <= 1 and val* b*b*(1-z) <= 1)
    t('A9', 'filter', sum(bounds), 224, len(bounds)-1)
    tails = tuple(sum(comb(n, i)*4**(n-i) for i in range(n//2+1, n+1))
                  for n in (5, 9, 13))
    t('A10', 'majority5', tails, (181, 38245, 8549269), tails[::-1])
    # Resampling identity (2) on every three-variable truth table, all orders.
    ok = []
    for f in range(256):
        coeff = [F(sum(bit(f, x)*(-1)**((x & u).bit_count()) for x in range(8)), 8)
                 for u in range(8)]
        for mask in range(1, 8):
            h = mask.bit_count()
            sub = [u for u in range(8) if u & mask == u]
            # Only complements on every marked bit contribute, with chance 2^-h.
            lhs = F(sum(sum((-1)**u.bit_count()*bit(f, x ^ u)
                            for u in sub)**2 for x in range(8)), 8 << h)
            rhs = (1 << h)*sum(c*c for u, c in enumerate(coeff) if u & mask == mask)
            ok.append(lhs == rhs)
    t('A11', 'energy', sum(ok), 1792, len(ok)-1)
    return len(collisions), str(mean(x*x for x in collisions)), sum(ok)


@cache
def legacy():
    # The three-row tilted/reference check from 54F, independently normalized.
    g = [sign(856, x) for x in range(16)]
    masks = (0, 1, 2, 4, 8)
    h = [sum(mean(g[y]*(-1)**(((x ^ y) & m).bit_count()) for y in range(16))
             for m in masks) for x in range(16)]
    w = [1-a*b for a, b in zip(g, h)]
    nu = [a/mean(w) for a in w]
    def project(vec, size):
        return [mean(vec[j::size]) for j in range(size)]
    laws = []
    for c in (-1, 1):
        raw = [1+c*z for z in g]
        tilt = [a*b for a, b in zip(raw, nu)]
        laws.append(((tilt, project(tilt, 4), project(tilt, 2)),
                     ([x/mean(raw) for x in raw], project(nu, 4), project(nu, 2))))
    pairs, moments, norms = [], [], []
    for labels in product(range(2), repeat=3):
        sq = F(0)
        mats = [[F(0)]*4 for _ in range(2)]
        for words in product(range(16), range(4), range(2)):
            a, b = [prod(laws[z][j][i][words[i]] for i, z in enumerate(labels))
                    for j in (0, 1)]
            if b:
                sq += a*a/(128*b)
            else:
                require(a == 0, 'reference support')
            x, y, u = words
            for row, val in zip(mats, (a, b)):
                row[(x ^ y ^ (u << 1)) & 3] += val/128
        norms.extend(map(sum, mats))
        moments.append(sq)
        pairs.append(mats)
    maxima = tuple(sum(map(max, zip(*mat))) for mat in zip(*pairs))
    return mean(a*a for a in h), tuple(norms), tuple(moments), maxima


@cache
def raw_mixture():
    tables = range(1, 15)
    def row(g, i, x):
        c = sign(g, i)
        return F(1+c*sign(g, x), 1+c*mean(sign(g, y) for y in range(4)))
    return mean(mean(row(g, 0, x)*row(g, 1, y) for g in tables)**2
                for x, y in product(range(4), repeat=2))


@cache
def balanced():
    gs = [g for g in range(16) if g.bit_count() == 2]
    z = [mean(prod(1+sign(g, i)*sign(g, x) for i, x in enumerate(y)) for g in gs)
         for y in product(range(4), repeat=3)]
    return tuple(mean(x**p for x in z) for p in range(1, 5))


def tables(t):
    for i, (x, y) in enumerate(zip(balanced(), (1, F(10, 3), F(128, 9), F(2176, 27)))):
        t('B'+str(i+1), 'moment'+str(i+1), x, y, x+1)
    t('B5', 'adaptive_square', raw_mixture(), F(7106, 3969), 1)
    delta, norms, seconds, maxima = legacy()
    t('B6', 'tilt', delta, F(13, 64), F(1, 4))
    t('B7', 'masses', norms, (1,)*16, norms[1:])
    t('B8', 'ratio_minus', seconds[:4], (F(21420875, 20693556),)*4, (1,)*4)
    t('B9', 'ratio_plus', seconds[4:], (F(26121227, 20693556),)*4, seconds[:4])
    t('B10', 'actualK', maxima[0], F(14795, 14739), maxima[1])
    t('B11', 'baseK', maxima[1], F(2861, 2805), 1)
    t('B12', 'holder', maxima[0]**2 <= 4*max(seconds)*maxima[1], True,
      maxima[0]**2 <= max(seconds)*maxima[1]/4)
    # Exact tight integer boundaries for the 54F dictionary and medium budgets.
    k, w = 256, 216
    def dictionary(a):
        return 2*a*(1 << w)*(k*a+k+3) <= 1 << (k-1)
    a = 32767
    t('B13', 'dictionary', (dictionary(a), dictionary(a+1)), (True, False), (dictionary(a+1), False))
    budgets, gains = [], []
    for k, cut, logh in ((900, 90, 300), (1600, 160, 600)):
        n, p, h = 1 << k, isqrt(k), 1 << logh
        rank = sum(comb(k, i) for i in range(cut+1))
        j = (1 << p)-p-1
        r = n//(j*h)
        s = r//(256*k)
        ell = 1 << (4*s).bit_length()
        unit = 1024*p*p*k
        room = n//unit-h*rank
        budgets.append((floor_ok(r, n, j*h), floor_ok(s, r, 256*k),
                        ell//2 < 4*s+1 <= ell, 576*p*p*h*h*k <= n,
                        (j*h)**2 <= n, (1 << (k//3+k//2)) <= room,
                        unit*(room+h*rank) <= n < unit*(room+1+h*rank)))
        def pays(gain):
            return s**p >= (48 << gain)**p*256*ell**2
        g = 509 if k == 900 else 888
        gains.append(g if pays(g) and not pays(g+1) else -1)
    t('B14', 'medium', budgets, [(True,)*7]*2, [row[:-1] for row in budgets])
    t('B15', 'next_bit', gains, [509, 888], [510, 889])
    pinned = [g for g in range(256) if g.bit_count() == 4 and g & 15 == 3]
    overlap = [1-F((g ^ h).bit_count(),4) for g,h in product(pinned,repeat=2)]
    t('B16', 'overlap', mean(overlap), F(1,2), 0)
    t('B17', 'pinned2', mean((1+x)**3 for x in overlap), F(15,4),
      (1+mean(overlap))**3)
    t('B18', 'projected2', mean(prod(1+x for x in z)**2
      for z in product((F(-1,2),F(1,2)), repeat=5)), F(3125,1024), F(5,4))
    cube = [g for g in range(256) if g.bit_count() == 4]
    variances = [mean(mean(sign(g,x) for x in range(8) if not x & m)**2
                      for g in cube) for m in range(8)]
    t('B19', 'marginal', variances, [F((1<<m.bit_count())-1,7) for m in range(8)],
      [F((1<<m.bit_count())-1,8) for m in range(8)])
    return tuple(map(str, balanced())), tuple(map(str, maxima)), gains


@cache
def coefficients():
    # Independent paths to the same derivative. A general four-row predicate.
    def fn(x):
        return int(x[0] == x[1] or (x[2] == x[3] and x[0] == 0))
    labels = (1, 1, 1, -1)
    values, blocks = [F(0)]*5, Counter()
    for y in product(range(4), repeat=4):
        for m in range(16):
            marked = [i for i in range(4) if bit(m, i)]
            x = F(fn(y)*prod(labels[i]*sign(3, y[i]) for i in marked), 256)
            values[len(marked)] += x
            blocks[tuple(sorted(Counter(y[i] for i in marked).values()))] += x
    direct = []
    for z in (F(0), F(1, 3), F(3, 4), F(1)):
        prob = mean(fn(y)*prod(1+z*labels[i]*sign(3, y[i]) for i in range(4))
                    for y in product(range(4), repeat=4))
        direct.append(prob == sum(v*z**i for i, v in enumerate(values)))
    return tuple(values), blocks, direct


@cache
def pattern_rates(v, h):
    rates = [[], []]
    for a in range(1, 33):
        for u in range(a+1):
            for l in range((a-u)//2+1):
                b = a-u-2*l
                for e in range(int(b > 0), b//3+1):
                    base = a*(v-F(1, 2))-F(b, 2)+e
                    if a < 32:
                        extra = (F(u+1, 2)*h-v*u/4 if u else
                                 (0 if b else 2*h-v/2))
                    elif u >= 5 or b:
                        extra = v+u*h/2-v*u/4
                    else:
                        extra = v+u*h/2-(v-2*h)*l/8
                    rates[int(a == 32)].append((base+extra, a, u, l, b, e))
    return tuple((len(r), max(r)) for r in rates)


@cache
def centered():
    # Directly evaluate (4) at t=1/3. Keep the equality classes separate.
    ys = list(product(range(4), repeat=4))
    z = (1, 1, 1, -1)
    weights = {x: prod(3+a*sign(3,b) for a,b in zip(z,x)) for x in ys}
    values = {x: int(x[0] == x[1] or (x[2] == x[3] and x[0] == 0)) for x in ys}
    parts = Counter()
    sums = [0]*5
    for y in ys:
        label = tuple(a*sign(3,b) for a,b in zip(z,y))
        for m in range(16):
            sums[m.bit_count()] += values[y]*prod(v if bit(m,i) else 3+v
                                                 for i,v in enumerate(label))
        shape = tuple(sorted(Counter(y).values()))
        for x in ys:
            if any(a == b for a,b in zip(x,y)):
                continue
            delta = sum((-1)**m.bit_count()*values[tuple(y[i] if bit(m,i) else x[i]
                                                           for i in range(4))]
                        for m in range(16))
            parts[shape] += weights[x]*delta*prod(label)
    return (tuple(F(s*3**i,12**4) for i,s in enumerate(sums)),
            tuple(F(parts[key],256*12**4) for key in sorted(parts)))


@cache
def pools():
    # Each pool gets one anchor. Diagonal choices are excluded by the colors.
    words = tuple(product(range(2), repeat=4))
    colors = tuple(product(range(2), repeat=4))
    def value(x, u, v):
        return int((u, v) == x[:2])
    raw = mean(sum(value(x, x[i], x[j]) for i,j in permutations(range(4),2))
               for x in words)
    split = mean(sum(value(x, x[i], x[j]) for i,j in permutations(range(4),2)
                     if color[i] == 0 and color[j] == 1)
                 for x,color in product(words,colors))
    return raw, split


def repeats(t):
    co, blocks, direct = coefficients()
    t('C1', 'polynomial', co, (F(19,64), -F(1,32), F(3,16), F(1,32), F(1,64)), co[::-1])
    t('C2', 'evaluate', direct, [True]*4, direct[1:])
    t('C3', 'diagonal', blocks[2,], F(9,64), blocks[1,1])
    t('C4', 'two_pairs', blocks[2,2], -F(3,64), 0)
    t('C5', 'triple', blocks[1,3], F(5,128), blocks[4,])
    t('C6', 'quad', blocks[4,], -F(1,64), F(1,64))
    # Centered empirical pools. Test kernel 1[x=y] minus its two projections.
    vals = [mean(int(i == j) for i in x for j in y)-F(1, 2)
            for x, y in product(product(range(2), repeat=2), repeat=2)]
    t('C7', 'pool_mean', mean(vals), 0, mean(map(abs, vals)))
    t('C8', 'pool_square', mean(x*x for x in vals), F(1,16), F(1,4))
    t('C9', 'pool_fourth', mean(x**4 for x in vals), F(1,64), F(1,256))
    # Singleton chaos norm and the failure of applying it to a diagonal.
    vals = [F(sum(sign(g,x)*sign(g,y) for x, y in permutations(range(4), 2)), 16)
            for g in range(16)]
    t('C10', 'chaos2', mean(x*x for x in vals), F(3,32), F(3,64))
    t('C11', 'chaos4', mean(x**4 for x in vals), F(21,512), F(9,1024))
    k = 4000000
    p = isqrt(k)
    se, he = k*251//500, k//200
    r_exp = se-he
    j = (1 << p)-p-1
    # Compare exact powers by shifts. Division comes after removing 2^r_exp.
    width = k-1-r_exp
    r0 = (1 << width)//j
    t('C12', 'rows', (se, he, r_exp), (2008000, 20000, 1988000),
      (se, he, r_exp+1))
    t('C13', 'heavy_floor', floor_ok(r0, 1 << width, j), True,
      floor_ok(r0+1, 1 << width, j))
    t('C14', 'replicas', (j*j).bit_length()+2*r_exp <= k-1, True,
      (j*j).bit_length()+2*se <= k-1)
    t('C15', 'union', r0 > (1024*k << se), True, r0 > (1024*k << (se+he)))
    low, high = pattern_rates(F(251,500), F(1,200))
    t('C16', 'low_order', low[1], (-F(117,2000),31,1,15,0,0), high[1])
    t('C17', 'remainder', high[1], (-F(57,1000),32,1,14,3,1), low[1])
    t('C18', 'weight', F(1, 32-16)/factorial(31), F(2, factorial(32)), F(1, factorial(32)))
    t('C19', 'patterns', (low[0], high[0]), (7496,967), (low[0]-1,high[0]))
    t('C20', 'chaos_markov', F(1, 2**(2*13)), F(1, 67108864), F(1, 8192))
    t('C21', 'pool_cost', 3**3, 27, 9)
    hm = isqrt((1 << 900)//(576*30*30*900))
    t('C22', 'row_boundary', (hm*21600 <= 1 << 450 < (hm+1)*21600), True,
      (hm*21600 < 1 << 450 <= hm*21600))
    t('C23', 'gamma', (2*se-he, 2*r_exp), (3996000,3976000),
      (2*se+he, 2*r_exp))
    shift, part = centered()
    t('C24', 'interpolate', shift, (F(25,81), F(23,216), F(11,48), F(5,96), F(1,64)), co)
    t('C25', 'centered', part, (F(5,3456), F(7,6912), F(61,20736), F(37,4608),
                                F(91,41472)), part[::-1])
    t('C26', 'cancel', sum(part), shift[-1], sum(part[:-1]))
    t('C27', 'split', pools()[0], 4*pools()[1], 2*pools()[1])
    return str(blocks[2,2]), (low[0], high[0]), (str(low[1][0]), str(high[1][0]))



@cache
def certs():
    parts = [(m, x, [z for z in range(8) if (x ^ z) & m == 0])
             for m in range(8) for x in range(8) if (m & x) == x]
    histogram, forcing, cases = Counter(), 0, 0
    for f in range(256):
        valid = [(m, x, bit(f, x)) for m, x, zs in parts
                 if all(bit(f, z) == bit(f, x) for z in zs)]
        conflicts = [m & n & (x ^ y) for m, x, a in valid for n, y, b in valid if a < b]
        histogram.update(c.bit_count() for c in conflicts)
        # Restrict certificates to the even parity fiber and delete every safe set.
        fiber = (0, 3, 5, 6)
        cert = [(m, p, bit(f, p)) for m, x, v in valid for p in fiber if p & m == x]
        for mask in range(8):
            if any(not ((p ^ r) & m & n & ~mask) for m, p, v in cert
                   for n, r, w in cert if v < w):
                continue
            for m, p, v in cert:
                cases += 1
                forcing += all(bit(f, q) == v for q in fiber if not (p ^ q) & m & ~mask)
    return tuple(histogram[j] for j in (0, 1, 2, 3)), forcing, cases


def sub(m):
    return [u for u in range(8) if u & m == u]


@cache
def spectrum():
    theta = F(1, 12)
    good, total = 0, F(0)
    for f in range(256):
        hat = [F(sum(bit(f, x)*(-1)**((x & v).bit_count()) for x in range(8)), 8)
               for v in range(8)]
        for a in range(1, 8):
            outside = 7 ^ a
            lhs = F(0)
            # Freeze exactly the complement of a and live. Average moments
            # by enumerating both independent assignments within a.
            for live in sub(outside):
                fixed = outside ^ live
                weight = theta**live.bit_count()*(1-theta)**fixed.bit_count()
                sq = 0
                for x in sub(fixed):
                    sums = [sum(bit(f, x | y | z) for z in sub(live)) for y in sub(a)]
                    sq += sum((u-v)**2 for u in sums for v in sums)
                lhs += weight*F(sq, 1 << (fixed.bit_count()+2*(a|live).bit_count()))
            rhs = 2*sum(c*c*(1-theta)**(v & outside).bit_count()
                        for v, c in enumerate(hat) if v & a)
            good += lhs == rhs
            total += lhs
    return good, total


def detector(t):
    hist, forced, cases = certs()
    t('D1', 'certpairs', hist, (0, 6342, 3264, 512), hist[::-1])
    t('D2', 'pairtotal', sum(hist), 10118, sum(hist[:3]))
    t('D3', 'transversal', (forced, cases), (6856, 6856), (forced-1, cases))
    good, total = spectrum()
    t('D4', 'fourier', good, 1792, good-1)
    t('D5', 'spectral_sum', total, F(1693,3), total/2)
    def guards(x):
        return (int((x & 3) == 3) if (x & 3) in (0, 3) else (x >> 2).bit_count() % 2)
    bad = [mean(int((guards(x), guards(x ^ (b << j))) == (0, 1))
                for x, b in product(range(32), range(2))) for j in (2, 3, 4)]
    t('D6', 'off_fiber', bad, [F(1,8)]*3, [0]*3)
    # False positive budget optimized over all means of denominator 32.
    bound = max((1-F(i,32))*F(j,32) for i,j in product(range(33), repeat=2)
                if j-i <= 16)
    t('D7', 'gap', bound, F(9,16), F(1,4))
    t('D8', 'repetitions', 2*bound**4 < 1, True, 2*bound < 1)
    t('D9', 'gap_markov', 4*F(1,2)**2, 1, 2*F(1,2)**2)
    d = 16
    theta = F(1, 4*d)
    t('D10', 'freeze', (1-theta)**(2*d) >= F(1,2), True, (1-2*theta)**(2*d) >= F(1,2))
    t('D11', 'cost2', F(1, 2**(2*d)), F(1, 1 << 32), F(1, 1 << d))
    t('D12', 'cost8k', F(1, 2**(2*d+1)), F(1, 1 << 33), F(1, 1 << 32))
    t('D13', 'bessel', 4*2/theta+d, 33*d, 4/theta+d)
    # Exact old median failure numerators, independent of its union estimate.
    tails = tuple(sum(comb(m,i)*7**(m-i) for i in range(m//2+1,m+1))
                  for m in (5,9,13,17))
    t('D14', 'majority8', tails, (526,333166,225335020,157724556718), tails[1:])
    t('D15', 'median_union', all((1 << (k+1))*n <= 8**(4*k+1)
                                for k,n in enumerate(tails,1)), True,
      all((1 << (5*k))*n <= 8**(4*k+1) for k,n in enumerate(tails,1)))
    return hist, cases, str(total)


@cache
def orders():
    hist = Counter()
    for order in permutations(range(1, 8)):
        earlier, forced = set(), 0
        for c in order:
            forced += any((c ^ x) in earlier for x in earlier)
            earlier.add(c)
        hist[forced] += 1
    return tuple(hist[i] for i in range(8))


def repairs(t):
    def mask(x, p):
        return x ^ ((p & (7 if not x else 15)).bit_count() % 2)
    families = {}
    for p in range(16):
        key = tuple(mask(x, p) for x in (0, 1))
        families.setdefault(key, []).append(p)
    t('E1', 'joint', sorted(map(len, families.values())), [4]*4, [8]*2)
    f = next(iter(families.values()))
    t('E2', 'retain_query', sum(mask(x, p) == mask(x, f[0]) for p in f for x in (0, 1)), 8,
      sum(mask(x, p) == mask(1-x, f[0]) for p in f for x in (0, 1)))
    ports = [(copy, j) for copy in range(2) for j in range(4)]
    t('E3', 'charge', len(set(ports))//2, 4, (len(ports)+len(ports[:4]))//2)
    hist = orders()
    t('E4', 'orders', hist, (0,0,0,1008,4032,0,0,0), hist[::-1])
    before = sum(F((-1)**(j+1)*comb(3,j),2*j+1) for j in range(1,4))
    t('E5', 'conditional', before, F(19,35), 1-F(2,3)**3)
    forced = F(sum(i*n for i,n in enumerate(hist)), factorial(7))
    t('E6', 'entropy', (forced, forced <= 4), (7*before, True), (forced, forced <= 3))
    # A maximal disjoint family with a nontrivial overlapping third set.
    danger = (3, 6, 24, 26, 65)
    used = 0
    for a in danger:
        if a.bit_count() <= 2 and not a & used:
            used |= a
    left = [a for a in range(1, 128) if a.bit_count() <= 2 and not a & used]
    t('E7', 'maximal', (used, len(left), set(left).isdisjoint(danger)), (27,6,True),
      (3, len(left), True))
    k, a = 128, 128
    eta = min(F(1,2), F(k,64*a))
    chance = F(1, 1 << (k//32))
    b = 1 << (k//16)
    t('E8', 'priority', eta, F(1,64), F(k,32*a))
    t('E9', 'priority_cap', min(F(1,2), F(k,64)), F(1,2), F(k,64))
    t('E10', 'one_repair', (2*eta*a, (1-eta)**a >= chance), (F(k,32), True),
      (eta*a, True))
    t('E11', 'many_repairs', (b, 1-(1-chance)**b >= F(1,2)), (256, True), (16, True))
    t('E12', 'chain', (1024-128)*eta/2, 7, (1024-128)*eta)
    return len(families), hist[3:5], str(before)


def cut(tree, cap):
    weights = {}
    def visit(node, path):
        w = node if isinstance(node, int) else sum(visit(ch, path+(i,))
                                                  for i, ch in enumerate(node))
        weights[path] = w
        return w
    cost = visit(tree, ())
    groups = []
    def subtree(p):
        return {u for u in weights if u[:len(p)] == p}
    def chain(p):
        batch, load = set(), 0
        while True:
            children = [p+(i,) for i in (0,1)]
            heavy = [u for u in children if weights[u] > cap]
            if len(heavy) != 1:
                if batch:
                    groups.append(batch)
                groups.append({p})
                for u in children:
                    if u in heavy:
                        chain(u)
                    else:
                        groups.append(subtree(u))
                break
            side = next(u for u in children if u not in heavy)
            if load+weights[side] > cap:
                groups.append(batch)
                batch, load = set(), 0
            batch.update(subtree(side) | {p})
            load += weights[side]
            p = heavy[0]
    if cost <= cap:
        groups.append(set(weights))
    else:
        chain(())
    valid = sorted(p for group in groups for p in group) == sorted(weights)
    for group in groups:
        holes = [p+(i,) for p in group for i in (0,1)
                 if p+(i,) in weights and p+(i,) not in group]
        roots = [p for p in group if not p or p[:-1] not in group]
        load = sum(weights[p] for p in group if p+(0,) not in weights)
        valid &= len(roots) == 1 and len(holes) <= 2 and load <= cap
    return valid and (cost <= cap or len(groups)*cap <= 12*cost)


@cache
def cut_suite():
    ok = []
    for x, y, z in product(range(1, 5), repeat=3):
        tree = 0
        for w in (0,x,y,0,z)*4:
            tree = (w, tree)
        ok.extend((cut(tree, 5), cut(((tree,tree),(tree,tree)), 7)))
    return sum(ok)


def budgets(t):
    k = 8192
    n = 1 << k
    limit = n*n*(1 << (k//32))
    w = n//(k*k)
    p, d = 32, k//8
    j = (1 << p)-p-1
    r = n//(64*j)
    s = r//128
    lam = (2*k*k+15).bit_length()
    live = limit//w
    b = 1 << (k//16)
    t('F1', 'shapes', cut_suite(), 128, 127)
    t('F2', 'width', floor_ok(w,n,k*k), True, floor_ok(w,n,k))
    t('F3', 'cap', floor_ok(live,limit,w), True, floor_ok(live,n*n,w))
    t('F4', 'arity', (lam, 2**(lam-1)<2*k*k+16<=2**lam), (28,True), (lam-1,True))
    t('F5', 'subsets', j, 4294967263, (1 << p)-1)
    t('F6', 'table', floor_ok(r,n,64*j), True, floor_ok(r,n,63*j))
    t('F7', 'budget', floor_ok(s,r,128), True, floor_ok(s,r,127))
    t('F8', 'description', 64*s <= r//2, True, 65*s <= r//2)
    t('F9', 'tail', (j*k)**2 <= n and 2*r*j*k*32 <= n*k, True, 2*r*j*k*33 <= n*k)
    t('F10', 'list', 4*b*n <= b**p, True, 4*b*n <= b**16)
    t('F11', 'union_bound', (n+1)*n < 1 << min(4*k,r-64*s), True,
      (n+1)*n < 1 << min(4*k,r-128*s))
    summaries = []
    for i, q in enumerate((2, 8*k)):
        qtot = 12*(lam+q)*live//s
        a = qtot*d
        m = 4*qtot*(1 << (2*d+2))*33*d*b
        used = m*(1+b*a)
        summaries.append(tuple(x.bit_length() for x in (w,live,s,qtot,a,m,used)))
        h = str(i)
        offset = 12+9*i
        t('F'+str(offset), 'tests'+h, q, (2,65536)[i], q+1)
        t('F'+str(offset+1), 'groups'+h, floor_ok(qtot,12*(lam+q)*live,s), True,
          floor_ok(qtot,11*(lam+q)*live,s))
        t('F'+str(offset+2), 'local'+h, a, qtot*(k//8), a+d)
        t('F'+str(offset+3), 'holes'+h, m//(qtot*(1 << (2*d+2))*33*d*b), 4, 2)
        t('F'+str(offset+4), 'danger'+h, m//(4*qtot*33*d*b), 4*(1 << (2*d)), 2 << (2*d))
        t('F'+str(offset+5), 'packing'+h, m//(4*qtot*(4 << (2*d))*d*b), 33, 32)
        t('F'+str(offset+6), 'leakage'+h, (m//(4*qtot*(4 << (2*d))*33*d))**16, n, b**15)
        t('F'+str(offset+7), 'forbidden'+h, (used//m, 2*used<n), (1+b*a,True), (b*a,True))
        t('F'+str(offset+8), 'eta'+h, 32*a>k and lam+q<=s, True, 32*a<k)
    t('F30', 'sizes', summaries, [(8167,8475,8148,336,346,2915,3773),
                                  (8167,8475,8148,347,357,2926,3795)], summaries[::-1])
    rates, right = [], []
    for alpha, beta, charge in product((0,1,2), (0,F(1,3),F(1,2),1), (1,2)):
        rhs = alpha-charge-beta
        right.append(rhs)
        z = F(rhs, 2)
        rows = [(1,-1,0),(1,1,rhs)]
        rates.append(prices(rows,(z,z),(F(1,2),F(1,2))) and
                     not prices(rows,(z,z),(F(1,2),F(1,3))))
        rates.append(prices(rows+[(1,0,alpha)], (min(alpha,z),z),
                            (F(1,2),F(1,2),0) if z<=alpha else (0,0,1)))
    t('F31', 'lp', sum(rates), 48, len(rates)-1)
    t('F32', 'product', (F(1,2)*(-1), F(1,2)*(-2)), (-F(1,2),-1), (-1,-1))
    t('F33', 'game_factor', 12*4, 48, 12)
    expected = [-6,-12,-8,-14,-9,-15,-12,-18,0,-6,-2,-8,-3,-9,-6,-12,
                6,0,4,-2,3,-3,0,-6]
    t('F34', 'rhs', [6*r for r in right], expected, [6*r+1 for r in right])
    t('F35', 'bracket', (2*r*j*k, (j*k)**2), (2*(n//(64*4294967263))*4294967263*k,
      4294967263**2*k*k), (r*j*k, (j*k)**2))
    t('F36', 'threshold', (F(1,2)*F(1,2**(2*d+1)))*(4 << (2*d)), 1, F(1,2))
    return summaries, sum(rates)



# The name-to-ID oracle is independent of the ordered calls in the six blocks.
INVENTORY = (
    'count collision_mean collision_square shared_end squeeze slice flow potential '
    'filter majority5 energy',
    'moment1 moment2 moment3 moment4 adaptive_square tilt masses ratio_minus '
    'ratio_plus actualK baseK holder dictionary medium next_bit overlap pinned2 '
    'projected2 marginal',
    'polynomial evaluate diagonal two_pairs triple quad pool_mean pool_square '
    'pool_fourth chaos2 chaos4 rows heavy_floor replicas union low_order remainder '
    'weight patterns chaos_markov pool_cost row_boundary gamma interpolate centered cancel split',
    'certpairs pairtotal transversal fourier spectral_sum off_fiber gap repetitions '
    'gap_markov freeze cost2 cost8k bessel majority8 median_union',
    'joint retain_query charge orders conditional entropy maximal priority priority_cap '
    'one_repair many_repairs chain',
    'shapes width cap arity subsets table budget description tail list union_bound '
    'tests0 groups0 local0 holes0 danger0 packing0 leakage0 forbidden0 eta0 '
    'tests1 groups1 local1 holes1 danger1 packing1 leakage1 forbidden1 eta1 '
    'sizes lp product game_factor rhs bracket threshold',
)
ORACLE = {name: letter+str(i) for letter, names in zip('ABCDEF', INVENTORY, strict=True)
          for i, name in enumerate(names.split(), 1)}
IDS = tuple(c+str(i+1) for c,n in zip('ABCDEF', (11,19,27,15,12,36), strict=True)
            for i in range(n))
BLOCKS = (trees, tables, repeats, detector, repairs, budgets)


def run(fault):
    trace, edits = [], []
    def test(key, name, value, expected, alternative):
        if name == fault:
            edits.append(key)
            value = alternative
        trace.append((key, name, value == expected))
    summary = [block(test) for block in BLOCKS]
    return (summary, tuple(k for k,_,_ in trace), tuple(n for _,n,_ in trace),
            tuple(k for k,_,ok in trace if not ok), tuple(edits))


def accepts(fault, visited, names, failures, edits):
    wanted = () if fault is None else (ORACLE[fault],)
    return (visited == IDS and names == tuple(ORACLE) and
            failures == wanted and edits == wanted)


def main():
    require(len(ORACLE) == len(IDS) == len(set(IDS)) and tuple(ORACLE.values()) == IDS,
            'inventory')
    report, *trace = run(None)
    require(accepts(None, *trace), ('baseline', trace[3:], trace[2]))
    names = tuple(ORACLE)
    for fault in reversed(names):
        _, *trial = run(fault)
        require(accepts(fault, *trial), ('mutant', fault, trial[2:]))
    target = ('A2',)
    fake = [(IDS[:-1],names,target,target), (IDS+IDS[:1],names,target,target),
            (IDS[::-1],names,target,target), (IDS,names,(),target),
            (IDS,names,('A1','A2'),target), (IDS,names,('A2','A3'),target),
            (IDS,names,target,()), (IDS,names[::-1],target,target)]
    require(not any(accepts('collision_mean', *v) for v in fake), 'negative controls')
    for block, result in zip(BLOCKS, report, strict=True):
        print(block.__name__, result)
    print(len(IDS), 'predicates', len(ORACLE), 'mutants', len(ORACLE)+1,
          'complete traces', len(fake), 'negative controls')


if __name__ == '__main__':
    main()
