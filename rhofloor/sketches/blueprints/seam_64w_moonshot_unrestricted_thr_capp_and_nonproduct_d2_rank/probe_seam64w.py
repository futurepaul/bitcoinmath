"""Finite rational checks for Seam 64W. Only Python's standard library is used."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod


def check(got, want):
    if got != want:
        raise ArithmeticError((str(got)[:200], str(want)[:200]))


def require(value):
    if not value:
        raise ArithmeticError("failed finite check")


def chi(a, b):
    return (-1)**((a & b).bit_count())


def fwht(values):
    v = list(values)
    stride = 1
    while stride < len(v):
        for base in range(0, len(v), 2*stride):
            for j in range(base, base+stride):
                a, b = v[j], v[j+stride]
                v[j], v[j+stride] = a+b, a-b
        stride *= 2
    return v


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def features(x):
    b = [(x >> j) & 1 for j in range(5)]
    return (b[0], int(sum(b) >= 3), int(23*b[2]-7*b[4]+sum(b) >= 19),
            int(5*b[1]+2*b[4]-b[0] >= 2), b[0], int(sum(b) >= 5))


def event_law():
    # Two colors of disjoint events within colors, overlapping between colors.
    def events(x):
        return (int(x & 3 == 3), int(x & 12 == 12),
                int(x & 5 == 5), int(x & 10 == 10))
    return Counter(events(x) for x in range(16))


def tails(hist, n):
    return [sum(m for bits, m in hist.items() if sum(bits) >= k)
            for k in range(n+2)]


def masks(probs):
    for mask in range(1 << len(probs)):
        mass = prod(p if mask >> i & 1 else 1-p for i, p in enumerate(probs))
        if mass:
            yield mask, mass


def project(bits, mask):
    return tuple(t for i, t in enumerate(bits) if mask >> i & 1)


def dist(a, b, scales):
    return sum((s*(u-v))**2 for s, u, v in zip(scales, a, b, strict=True))


def majority(pop):
    return tuple(int(sum(col)*2 >= len(pop)) for col in zip(*pop, strict=True))


def collision():
    law = event_law()
    check(tails(law, 4), [16, 9, 5, 1, 1, 0])
    for i, j in ((0, 1), (2, 3), (0, 2), (1, 3)):
        joint = sum(m for b, m in law.items() if b[i] and b[j])
        check(joint, 1 if j == i+1 else 2)
    mgf = F(sum(m * 4**sum(b) for b, m in law.items()), 16)
    require((1+F(3, 4))**4 < mgf <= (1+F(15, 4))**2)
    bank = list(map(features, range(32)))
    check([sum(b << i for i, b in enumerate(h)) for h in bank],
          [0, 17, 8, 25, 4, 21, 12, 31, 0, 17, 8, 27, 4, 23, 14, 31,
           8, 17, 8, 27, 8, 23, 14, 31, 8, 19, 10, 27, 14, 23, 14, 63])
    scales = (1, 2, 1, 2, 1, 4)
    for r in (1, 2, 4, 8):
        ps = [min(1, F(s*s, r*r)) for s in scales]
        check(ps, [min(1, F(w, r**2)) for w in (1, 4, 1, 4, 1, 16)])
        bad = F()
        for mask, mass in masks(ps):
            groups = defaultdict(list)
            for a in bank:
                groups[project(a, mask)].append(a)
            for pop in groups.values():
                c = majority(pop)
                cost = sum(dist(a, c, scales) for a in pop)
                require(cost*len(pop) <= sum(dist(a, b, scales)
                                              for a, b in product(pop, repeat=2)))
                # Find an actual center using prefix conditional minimization.
                prices = [sum(dist(y, b, scales) for b in pop) for y in pop]
                live = list(range(len(pop)))
                for bit in range(len(pop).bit_length()-1, -1, -1):
                    children = [[i for i in live if (i >> bit) & 1 == z] for z in range(2)]
                    live = min((u for u in children if u),
                               key=lambda u: F(sum(prices[i] for i in u), len(u)))
                check(len(live), 1)
                require(prices[live[0]]*len(pop) <= sum(prices))
                if 4*len(pop) >= len(bank):
                    bad += mass*cost/len(bank)
        require(bad <= 4*r*r)
    # Exact probability of a disagreement between two sampled-reference tests.
    for c in ((0,)*6, (1,)*6):
        for a, b in product(set(bank), repeat=2):
            r = 8
            ps = [F(s*s, 4*r*r) for s in scales]
            match = lambda x: prod(1-p for p, i, j in zip(ps, x, c, strict=True) if i != j)
            both = prod(1-p for p, i, j, k in zip(ps, a, b, c, strict=True)
                        if i != k or j != k)
            mismatch = match(a)+match(b)-2*both
            require(mismatch >= F(dist(a, b, scales), 8*r*r))
            if a == bank[0]:
                direct = sum(m for u, m in masks(ps)
                             if (project(a, u) == project(c, u)) !=
                             (project(b, u) == project(c, u)))
                check(mismatch, direct)
    for k in (1, 3, 9):
        hist = Counter({v: 3**(k-sum(v)) for v in product(range(2), repeat=k)})
        check(tails(hist, k), [sum(comb(k, i)*3**(k-i) for i in range(j, k+1))
                               for j in range(k+2)])
        require(2*tails(hist, k)[k//2+1] < 4**k)


def cut_band():
    # Realized adversarial cut after the random projection is known.
    pop = [v[:3] for v in map(features, range(32))]
    for w in product(range(-2, 3), repeat=3):
        s = [dot(a, w) for a in pop]
        best = max(sum(abs(t-z) <= 1 for z in s) for t in range(-7, 8))
        pairs = sum(abs(a-b) <= 2 for a, b in product(s, repeat=2))
        require(best**2 <= pairs)
    # Integer multiplier makes cuts on the boundary exact.
    for d in (1, 2, 3):
        coeff = (3, 1, -4)[:d]
        h = Counter(dot(coeff, x) for x in product((-1, 1), repeat=d))
        law = Counter({0: 1})
        for _ in range(4):
            nxt = Counter()
            for a, ma in law.items():
                for b, mb in h.items():
                    nxt[a+b] += ma*mb
            law = nxt
        direct = Counter(dot(coeff*4, z) for z in product((-1, 1), repeat=4*d))
        check(law, direct)
        check(sum(z*z*m for z, m in law.items()), 4*dot(coeff, coeff)*2**(4*d))


def step_poly(k):
    a, b = [1], [0, 1]
    for _ in range(1, k):
        a, b = b, [x-y for x, y in zip([0]+[2*v for v in b], a+[0, 0], strict=True)]
    c = [F(0)]*(2*k)
    for i in range(1, k+1):
        for j in range(1, k+1):
            c[i+j-1] += F(b[i]*b[j], i+j-1)
    z = 2*sum(c)
    c[0] = z/2
    return [x/z for x in c]


def at(poly, x):
    return sum(a*x**j for j, a in enumerate(poly))


def step_oracle(k, x):
    terms = [(k-2*j-1, F(k*(-1)**j*comb(k-j, j)*2**(k-2*j-1), k-j))
             for j in range((k+1)//2)]
    def integral(y):
        return sum(a*b*(y**(i+j+1)-(-1)**(i+j+1))/(i+j+1)
                   for i, a in terms for j, b in terms)
    return integral(x)/integral(1)


def sandwich(poly, x, t, h, box):
    k = len(poly)//2
    u = max(-box/2, min(t, box/2))
    step = lambda z: at(poly, (z-u)/(2*box))
    q = step(x) if abs(t) <= box/2 else F(t < 0)
    extra = (16*x/box)**(2*k) if abs(t) <= box/2 else (2*x/box)**(2*k)
    if abs(t) > box/2:
        return q, extra
    return q, step(x+2*h)-step(x-2*h)+4*box/(k*h)+extra


def approximants():
    for k in (1, 3, 5, 11):
        poly = step_poly(k)
        for i in range(-22, 23):
            check(at(poly, F(i, 16)), step_oracle(k, F(i, 16)))
    # Nontrivial charge near the cut, at the cut, beyond both box faces and at infinity.
    poly = step_poly(51)
    for j, i in product((-18, -9, -8, -1, 0, 5, 8, 9, 30), range(-21, 22)):
        x, t = F(i, 16), F(j, 16)
        q, err = sandwich(poly, x, t, F(1, 4), F(1))
        require(abs(q-int(x >= t)) <= err)
        if abs(t) > F(1, 2):
            check((q, err), (F(t < 0), prod([2*x]*102)))
        else:
            unit = (x-t)/2
            check(q, at(poly, unit))
            check(err, at(poly, unit+F(1, 4))-at(poly, unit-F(1, 4))
                  + F(16, 51) + prod([16*x]*102))
    bank = list(map(features, range(32)))
    scores = [dot(x, (2, 1, -3, 1, -1, 1)) for x in bank]
    cuts = [int(v >= 1) for v in scores]
    polys = [step_poly(3), step_poly(5)]
    vals = [[at(p, F(s-1, 6)) for s in scores] for p in polys]
    # Rebuild joint moments from conjunction counts, keeping both observables on the same input.
    for j, k in product(range(3), repeat=2):
        raw = sum((a-1)**j*(a-1)**k for a in scores)
        w = (-1, 2, 1, -3, 1, -1, 1)
        rebuilt = sum(prod(w[i] for i in indices)
                      * sum(all(([1]+list(v))[i] for i in indices) for v in bank)
                      for indices in product(range(len(w)), repeat=j+k))
        check(raw, rebuilt)
    require(32*sum(cuts) != sum(cuts)**2)
    for v in vals:
        f = fwht(v)
        check(sum(z*z for z in f), 32*dot(v, v))
        for d in (0, 2, 4):
            tail = sum(a*a for i, a in enumerate(f) if i.bit_count() > d)
            lo = [sum(f[i]*chi(i, x) for i in range(32) if i.bit_count() <= d)
                  for x in range(32)]
            check(32*tail, sum((32*x-y)**2 for x, y in zip(v, lo, strict=True)))
    a, b = vals
    check(sum((x-y)**2 for x, y in zip(a, b, strict=True)), dot(a, a)+dot(b, b)-2*dot(a, b))


def gf_rank(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def hard_bit():
    # Holes matter: the cross matrix uses i+j, not the positions within A and B.
    for left, right in (((0, 1), (2, 3)), ((0, 2, 5), (1, 3, 4))):
        q = len(left)
        n = max(left)+max(right)+1
        hist = Counter()
        for seed in range(1 << n):
            rows = [sum(((seed >> (i+j)) & 1) << k for k, j in enumerate(right))
                    for i in left]
            rank = gf_rank(rows)
            hist[rank] += 1
            kernel = [v for v in range(1 << q) if all(chi(r, v) == 1 for r in rows)]
            check(len(kernel), 1 << (q-rank))
            aa = [sum(((x >> k) & 1) << i for k, i in enumerate(left)) for x in range(1 << q)]
            bb = [sum(((y >> k) & 1) << i for k, i in enumerate(right)) for y in range(1 << q)]
            def phase(w):
                return (-1)**sum((seed >> (i+j)) & 1
                                  for i, j in combinations(range(w.bit_length()), 2)
                                  if (w >> i) & (w >> j) & 1)
            cols = [tuple(phase(x | y)*phase(x)*phase(y) for x in aa) for y in bb]
            for j, v in enumerate(cols):
                check(v, tuple(prod(chi(rows[k], j) for k in range(q) if x >> k & 1)
                               for x in range(1 << q)))
            check(len(set(cols)), 1 << rank)
            check(set(Counter(cols).values()), {1 << (q-rank)})
            for v, u in combinations(set(cols), 2):
                check(dot(v, u), 0)
        check(sum(count * (1 << (q-r)) for r, count in hist.items()),
              (1 << (n+1))-(1 << (n-q)))
    check(hist, {0: 8, 1: 88, 2: 576, 3: 352})


def diagonal():
    for b in (2, 3, 5):
        n = 1 << b
        nu = [(-1)**z.bit_count() for z in range(n)]
        mu = [F(int(z != 0), n-1) for z in range(n)]
        g, j = Counter(), Counter()
        for u, a in product(range(n//2), (0, 1)):
            x = 2*u+a
            for c in (0, 1):
                j[x, 2*u+c] += (-1)**(u.bit_count()+a+c)
            for h in range(n//2):
                g[x, 2*(u ^ h)+1] += F(nu[x], n//2)
        for x in range(n):
            check(sum(g[x, y] for y in range(n)), nu[x])
            check(sum(j[x, y] for y in range(n)), 0)
            check(sum(g[y, x] for y in range(n)), 0)
            check(sum(j[y, x] for y in range(n)), 0)
            check(g[x, 0]-nu[x]*mu[0], 0)
        check(j[0, 0], nu[0]**2)
        check(sum(nu[x]*(-1)**int(x == 0) for x in range(n)), -2)


def shear(u, m, d):
    high = 1 << (d-1)
    for i in range(m):
        nxt = (i+1) % m
        if not (u >> (nxt*d)) & (high-1):
            u ^= high << (i*d)
    return u


def phase_matrix(m, d, mapping=shear):
    width = 1 << (m*d)
    return [[chi(mapping(x, m, d), y) for y in range(width)] for x in range(width)]


def gram(a):
    return [[dot(x, y) for y in a] for x in a]


def orthogonal(a):
    n = len(a)
    return gram(a) == [[n*int(i == j) for i in range(n)] for j in range(n)]


def walsh():
    for d in range(8):
        n = 1 << d
        v = [3*i*i-11*i+7 if i % 3 else 1-i for i in range(n)]
        if d == 7:
            check(v, [1-j if j % 3 == 0 else (3*j-11)*j+7 for j in range(128)])
        check(fwht(v), [sum(a*chi(i, j) for i, a in enumerate(v)) for j in range(n)])
        check(fwht(fwht(v)), [n*z for z in v])
    for m, d in ((3, 2), (2, 3)):
        size = 1 << (m*d)
        a = phase_matrix(m, d)
        require(orthogonal(a))
        collapsed = phase_matrix(m, d, lambda u, m, d: u >> 1)
        require(not orthogonal(collapsed))
        # First transform the right index, then the left. The sign requires the inverse map.
        cols = list(zip(*[fwht(row) for row in a], strict=True))
        for v, col in enumerate(cols):
            u = shear(v, m, d)
            check(shear(u, m, d), v)
            check(fwht(col), [size*chi(u, j) for j in range(size)])
        for active in (1, 3):
            mask = sum(((1 << d)-1) << (i*d) for i in range(m) if active >> i & 1)
            sub = [[chi(shear(x, m, d) & mask, y) for y in range(size)] for x in range(size)]
            check(len(set(map(tuple, sub))), 1 << (d*active.bit_count()))
            check(sum(w != 0 for col in zip(*[fwht(row) for row in sub], strict=True)
                      for w in fwht(col)), (1 << (2*d*active.bit_count())) *
                  (F(5, 2) if d == 3 and active == 1 else 1))


def twist(t):
    return (-1)**(t//2)


def jump(n, b, x, orientation=1, trace=None):
    distance = (x ^ b).bit_count()
    if orientation == 1:
        if trace is not None:
            trace.extend(range(1, distance+1))
        total = 1+sum((twist(j)-twist(j-1))*int(distance >= j) for j in range(1, n+1))
    else:
        if trace is not None:
            trace.extend(range(distance+1, n+1))
        total = twist(n)+sum((twist(j-1)-twist(j))*int(distance < j)
                             for j in range(1, n+1))
    return total*twist(b.bit_count())


def score(t, lo, hi):
    return (-1)**hi*prod(2*t-2*j-1 for j in range(lo, hi))


def kernel(word, m, d):
    mask = (1 << (m*d))-1
    u, v = word & mask, (word >> (m*d)) & mask
    a = (word >> (2*m*d)) & ((1 << m)-1)
    b = word >> (2*m*d+m)
    signs = []
    for i in range(m):
        ptr = (i+1) % m
        flag = all(not (u >> (d*ptr+k)) & 1 for k in range(d-1))
        e = (a ^ b) >> i & 1
        for j in range(d):
            k = d*i+j
            e ^= ((v >> k) & 1) & (((u >> k) & 1) ^ int(flag and j == d-1))
        signs.append(1-2*e)
    return signs


def compile_score():
    for n in range(2, 8):
        for b, x in product(range(1 << n), repeat=2):
            if b.bit_count() % 2 == 0:
                for orientation in (-1, 1):
                    trace = []
                    check(jump(n, b, x, orientation, trace), twist(x.bit_count())*chi(b, x))
                    check(trace, [j for j in range(1, n+1)
                                  if ((b ^ x).bit_count() >= j) == (orientation > 0)])
    for m in (4, 8, 10):
        lo, hi = 1, m-1
        for t in range(m+1):
            check(int(score(t, lo, hi) > 0), int(max(lo, min(hi, t)) % 2 == 0))
    m, d = 2, 2
    bits = 2*m*(d+1)
    size = 1 << bits
    table = []
    for w in range(size):
        signs = kernel(w, m, d)
        u = shear(w & 15, m, d)
        z = chi(u, (w >> 4) & 15)*chi(3, (w >> 8) ^ (w >> 10))
        check(prod(signs), z)
        table.append(score(signs.count(-1), 0, 2))
    coeff = fwht(table)
    check(fwht(coeff), [size*t for t in table])
    def pad(b):
        return b | (((b % size).bit_count() & 1) << bits)
    sparse = [(pad(b), v) for b, v in enumerate(coeff) if v]
    for b in range(size):
        check(pad(pad(b)), pad(b))
        check(pad(b).bit_count() % 2, 0)
        check(pad(b) % size, b)
    # Encode a feature as x_i xor x_bits. Every compiled mask has even weight.
    for x in list(range(0, size*2, 73))+[size-1, size, 2*size-1]:
        label = (x & (size-1)) ^ ((size-1) if x >> bits else 0)
        target = size*twist(x.bit_count())*table[label]
        for orient in (1, -1):
            check(sum(v*jump(bits+1, b, x, orient) for b, v in sparse), target)
    # Direct estimate of actual missed mass vs binomial tail, including endpoints.
    for m in (6, 8, 12):
        lo, hi = m//2-2, m//2+2
        distn = Counter(x.bit_count() for x in range(1 << m))
        check([distn[t] for t in range(m+1)], [comb(m, t) for t in range(m+1)])
        miss = sum(distn[t] for t in range(m+1) if score(t, lo, hi)*(-1)**t < 0)
        check(miss, sum(comb(m, j) for j in range(m+1)
                        if (j < lo and (lo-j) % 2) or (j > hi and (j-hi) % 2)))
        check(miss, {6: 2, 8: 16, 12: 464}[m])
        # A multiplicative 2 by 2 minor across any nontrivial letter cut.
        require(score(lo-1, lo, hi)*score(lo+1, lo, hi) < 0)


def partitions():
    pop = list(map(features, range(32)))
    for queries in ((63, 39, 6, 0), (63, 54, 43, 0), (63, 1, 32, 0)):
        hist = [Counter(project(v, mask) for v in pop) for mask in queries]
        cells = defaultdict(list)
        for x, v in enumerate(pop):
            level = next(j for j, m in enumerate(queries) if hist[j][project(v, m)] >= 8)
            cells[level, project(v, queries[level])].append(x)
        for level, mask in enumerate(queries):
            for code, count in hist[level].items():
                expected = [x for x, v in enumerate(pop)
                            if count >= 8 and project(v, mask) == code and
                            all(hist[i][project(v, queries[i])] < 8 for i in range(level))]
                check(cells.get((level, code), []), expected)
        for w, t in (((7, -5, 11, 2, -7, 17), 0), ((3, 1, -4, 0, 5, -2), 8)):
            for (j, _), xs in cells.items():
                c = majority([pop[x] for x in xs])
                if j == 0:
                    check({pop[x] for x in xs}, {c})
                for x in xs:
                    check(dot(w, c)-t+dot(w, [a-b for a, b in zip(pop[x], c, strict=True)]),
                          dot(w, pop[x])-t)
    # Alias the two separate modular histograms, with opposite threshold answers.
    a, b = range(5), range(7, 12)
    for p in (5, 7):
        check(Counter(x % p for x in a), Counter(x % p for x in b))
    check([sum(x >= 5 for x in part) for part in (a, b)], [0, 5])
    for n in range(3, 8):
        score_table = [1+2*sum((-1)**k * int(x.bit_count() >= k) for k in range(1, n+1))
                       for x in range(1 << n)]
        check(score_table, [chi(x, (1 << n)-1) for x in range(1 << n)])
        check(fwht(score_table), [0]*((1 << n)-1)+[1 << n])


def data_checks():
    h = event_law()
    bank = [features(x) for x in range(32)]
    w = (1, -2, 3, 4, 0, 2)
    s = [dot(v, w) for v in bank]
    v = [i*i-7*i+1 for i in range(16)]
    x = F(3, 7)
    check(v, [1, -5, -9, -11, -11, -9, -5, 1, 9, 19, 31, 45, 61, 79, 99, 121])
    raw = phase_matrix(2, 2)
    seed = 0b1010101
    ranks = [gf_rank([(z >> i) & 7 for i in range(3)]) for z in range(32)]
    witness = dict(cross=sum(m for a, m in h.items() if a[0] and a[2]),
                   histogram=tails(h, 4), spectral=fwht(v),
                   signs=raw, jump=jump(5, 3, 0), reflected=jump(5, 3, 0, -1),
                   integration=at(step_poly(7), x), ranks=ranks,
                   derivative=score(0, 1, 5), kernel=gf_rank([seed & 7, seed >> 2 & 7]),
                   ties=sum(a >= 1 for a in s), shear=[shear(z, 2, 3) for z in range(64)],
                   diagonal=sum((-1)**z.bit_count()*(-1)**int(z == 0) for z in range(8)),
                   energy=dot(fwht(s), fwht(s)), pair=sum(a >= 1 and a < 1 for a in s))
    obligations = {
        "cross": lambda w: w["cross"] == 2,
        "histogram": lambda w: w["histogram"] == [16, 9, 5, 1, 1, 0],
        "spectral": lambda w: w["spectral"] == [sum(t*chi(i, j) for j, t in enumerate(v))
                                                  for i in range(16)],
        "signs": lambda w: orthogonal(w["signs"]),
        "jump": lambda w: w["jump"] == 1,
        "reflected": lambda w: w["reflected"] == 1,
        "integration": lambda w: w["integration"] == step_oracle(7, x),
        "ranks": lambda w: all((1 << (3-r)) == sum(all(chi(y, (z >> i) & 7) == 1
                                                        for i in range(3)) for y in range(8))
                                for z, r in enumerate(w["ranks"])),
        "derivative": lambda w: w["derivative"] == -945,
        "kernel": lambda w: w["kernel"] == 1,
        "ties": lambda w: w["ties"] == 32-sum(a <= 0 for a in s),
        "shear": lambda w: w["shear"] == [z ^ (4 if z & 24 == 0 else 0)
                                           ^ (32 if z & 3 == 0 else 0) for z in range(64)],
        "diagonal": lambda w: w["diagonal"] == -2,
        "energy": lambda w: w["energy"] == 32*dot(s, s),
        "pair": lambda w: w["pair"] == 0}
    damaged = {
        "cross color independent": ("cross", 1),
        "truncate histogram at two": ("histogram", [16, 9, 5, 0, 0, 0]),
        "wrong Walsh stride": ("spectral", fwht(v[::2])+fwht(v[1::2])),
        "collapsed code": ("signs", phase_matrix(2, 2, lambda v, m, d: v >> 1)),
        "double jump": ("jump", 3), "reversed jump orientation": ("reflected", -1),
        "lost normalizer": ("integration", 2*witness["integration"]),
        "forced full rank": ("ranks", [3]*32), "sign only": ("derivative", -1),
        "wrong kernel dimension": ("kernel", 2),
        "strict comparison": ("ties", sum(a > 1 for a in s)),
        "no puncture shift": ("shear", list(range(64))),
        "removed null-site contribution": ("diagonal", -1),
        "missing normalization": ("energy", dot(s, s)),
        "independent copies of same output": ("pair", F(sum(a >= 1 for a in s)
                                                         *sum(a < 1 for a in s), 32))}
    return witness, obligations, {k: (label, {**witness, label: val})
                                   for k, (label, val) in damaged.items()}


def audit():
    w, checks, mutations = data_checks()
    check([k for k, test in checks.items() if not test(w)], [])
    for label, case in mutations.values():
        if isinstance(w[label], list):
            check(len(case[label]), len(w[label]))
        check([k for k, test in checks.items() if not test(case)], [label])
    print("targeted controls", len(mutations))


if __name__ == "__main__":
    for suite in (collision, partitions, cut_band, approximants, hard_bit, diagonal,
                  walsh, compile_score, audit):
        suite()
        print(suite.__name__, "ok")
