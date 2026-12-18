"""Finite, exact checks for 55W. Run directly in either Python mode."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial
from sys import set_int_max_str_digits

set_int_max_str_digits(0)
trace = sha256()
faults = set()
counts = Counter()


def require(label, value):
    if not value:
        raise RuntimeError(label)


def equal(label, actual, expected):
    require(label, actual == expected)
    counts[label.split('.')[0]] += 1
    trace.update((label + " " + repr(actual) + "\n").encode("ascii"))


def reject(label, bad, oracle):
    """Require this particular wrong evaluation to fail its named comparison."""
    require("duplicate mutation", label not in faults)
    try:
        equal(label, bad, oracle)
    except RuntimeError as exc:
        if exc.args != (label,):
            raise
        faults.add(label)
        trace.update((label + " mutant " + repr(bad) + "\n").encode("ascii"))
        return
    raise RuntimeError("surviving mutation " + label)


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * (x & 1)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def dot(a, b):
    require("length", len(a) == len(b))
    return sum(x*y for x, y in zip(a, b))


def fracmean(v):
    return F(sum(v), len(v))


def poly_mul(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c


def evaluate(p, x):
    y = 0
    for a in reversed(p):
        y = y*x + a
    return y


def forward(n, unit, cap):
    # Store actual transition maps, then check the propagated law on all prefixes.
    mass = Counter({(0, 0): 1})
    hist = {(0, 0): [(0, 0)]}
    prefixes = [(0, 0, 0)]
    maps = []
    for i in range(n):
        raw, edges = Counter(), {}
        for (q, a), count in sorted(mass.items()):
            for x in range(2):
                p, w = unit(i, q, x)
                edges[q, a, x] = p, a+w
                raw[p, a+w] += count
        rep = {}
        for p in sorted({q for q, _ in raw}):
            first, used = None, 0
            for a, c in sorted((a, c) for (q, a), c in raw.items() if p == q):
                if used == 0 or used+c > cap*2**(i+1):
                    first, used = a, 0
                rep[p, a] = p, first
                used += c
        table = {k: rep[v] for k, v in edges.items()}
        maps.append(table)
        mass = Counter()
        for k, c in raw.items():
            mass[rep[k]] += c
        nxt = []
        for q, a, true in prefixes:
            for x in range(2):
                p, w = unit(i, q, x)
                j, low = table[q, a, x]
                equal("program.state", j, p)
                require("rounded up", low <= true+w)
                nxt.append((p, low, true+w))
        prefixes = nxt
        equal("program.masses", sorted(mass.items()),
              sorted(Counter((q, a) for q, a, _ in prefixes).items()))
        loss = 0
        for p in sorted({q for q, _ in mass}):
            pairs = [(a, t) for q, a, t in prefixes if q == p]
            gap = max(sum(a < cut <= t for a, t in pairs)
                      for cut in {t for a, t in pairs})
            loss += gap
            hist[p, i+1] = pairs
        equal("program.tail", F(loss, len(prefixes)) <= (i+1)*2*cap, True)
    return maps, prefixes, hist


def programs():
    n = 9
    coeff = (11, -7, 4, -5, 17, 1, 6, -9, 4)

    def unit(i, q, x):
        return q ^ x, coeff[i]*x + (2*q-1)*(i % 3)

    cap = F(1, 64)
    maps, rows, hist = forward(n, unit, cap)
    totals = []
    for a in product(range(2), repeat=n):
        q = low = 0
        for i, x in enumerate(a):
            q, low = maps[i][q, low, x]
        t = dot(a, coeff) - sum(sign(sum(a[:i]))*(i % 3) for i in range(n))
        totals.append((sum(a) % 2, low, t))
    equal("program.prefix", rows, totals)
    equal("program.history", sum(len(v) for k, v in hist.items() if k[1]), 1022)
    errors = []
    for cut in range(-40, 61):
        low = [int(a+7*q >= cut) for q, a, t in rows]
        real = [int(t+7*q >= cut) for q, a, t in rows]
        diff = sum(a != b for a, b in zip(low, real))
        equal("program.oneSided", diff, sum(real)-sum(low))
        equal("program.bound", F(diff, 2**n) <= n*2*cap, True)
        errors.append(diff)
    require("no rounding", max(errors) > 0)
    reject("program.drop", totals[:-1], rows)
    reject("program.edge", sum(t+7*q > 0 for q, a, t in rows),
           sum(t+7*q >= 0 for q, a, t in rows))
    reject("program.overwrite", [t for _, _, t in rows], [a for _, a, _ in rows])
    return max(errors)


def kernel(b, r):
    # Chebyshev recurrence against the real-part binomial expansion.
    a, p = [1], [0, 1]
    for _ in range(1, b):
        c = [0] + [2*x for x in p]
        for i, x in enumerate(a):
            c[i] -= x
        a, p = p, c
    alt = [0]*(b+1)
    for j in range(b//2+1):
        for i in range(j+1):
            alt[b-2*j+2*i] += sign(j+i)*comb(b, 2*j)*comb(j, i)
    equal("kernel.chebyshev", p, alt)
    equal("kernel.zero", p[0], 0)
    # b^(-2r) cancels from the normalized integral.
    k = [1]
    for _ in range(2*r):
        k = poly_mul(k, p[1:])
    a = [0] + [F(v, i+1) for i, v in enumerate(k)]
    z = evaluate(a, 1) - evaluate(a, -1)
    h = [F(1, 2)] + [v/z for v in a[1:]]
    equal("kernel.d", len(h)-1, 2*r*(b-1)+1)
    equal("kernel.endpoints", [evaluate(h, x) for x in (-1, 0, 1)], [0, F(1, 2), 1])
    equal("kernel.mass", z/b**(2*r) >= F(1, b*4**r), True)
    for i in range(-32, 33):
        x = F(i, 32)
        v = evaluate(h, x)
        equal("kernel.reflect", v+evaluate(h, -x), 1)
        ratio = evaluate(alt, x)/x if i else alt[1]
        equal("kernel.derivative", sum(j*h[j]*x**(j-1) for j in range(1, len(h))),
              ratio**(2*r)/z)
        if abs(x) <= F(1, 2*b):
            equal("kernel.center", abs(ratio)*2 >= b, True)
        if F(4, b) <= x <= 1:
            equal("kernel.tail", 1-v <= F(b, 4**r), True)
    return h


def bands():
    b, r = 33, 4
    h = kernel(b, r)
    g, rho = F(16, b), F(b, 4**r)
    a = 2*rho

    def bracket(l, u):
        return ((1+a)*evaluate(h, (l-g/2)/2)-a,
                (1+a)*evaluate(h, (u+g/2)/2))

    def score(w, v, cut):
        return F(dot(w, v)-cut, sum(map(abs, w)))

    def endpoints(w, boxes, cut):
        lo = score(w, [p[int(t < 0)] for t, p in zip(w, boxes)], cut)
        hi = score(w, [p[int(t >= 0)] for t, p in zip(w, boxes)], cut)
        all_s = [score(w, v, cut) for v in product(*boxes)]
        equal("kernel.corner", (lo, hi), (min(all_s), max(all_s)))
        return lo, hi

    for i in range(-16, 17):
        s = F(i, 16)
        l, u = bracket(s, s)
        equal("kernel.bracket", l <= int(s >= 0) <= u, True)
        equal("kernel.range", -a <= l <= u <= 1+a, True)
        if abs(s) >= 2*g:
            equal("kernel.narrow", u-l <= 4*rho, True)
    # Check both corners, including the effect of a negative weight.
    boxes = [(F(-1, 50), F(1, 10)), (F(9, 10), F(101, 100)), (0, 1)]
    w = (2, -3, 5)
    lo, hi = endpoints(w, boxes, 1)
    for v in product((0, 1), repeat=3):
        boxes2 = [(t-F(1, 100), t+F(1, 100)) for t in v]
        l, u = endpoints(w, boxes2, 1)
        left, right = bracket(l, u)
        equal("kernel.signed", left <= int(dot(w, v) >= 1) <= right, True)
        equal("kernel.recurrence", right-left <=
              4*rho+2*int(abs(score(w, v, 1)) < 2*g)+2*(u-l)/g, True)
    reject("kernel.swap", score(w, [p[0] for p in boxes], 1), lo)
    reject("kernel.scale", score(w, [p[1] for p in boxes], 1), hi)
    reject("kernel.shift", (1+a)*evaluate(h, -g/4) >= 1, True)
    reject("kernel.truncation", evaluate(h[:-1], 1), 1)
    reject("kernel.bias", int(score(w, (0, 1, 1), 2) > 0), 1)
    for x in range(2):
        bank = (x, 1-x)*7 + (x,)
        equal("kernel.tiny", dot(bank, (19,)*14+(1,)), 133+x)
    # Counting pivotal settings from scratch, both sides of the central step.
    for n, k in ((7, 3), (9, 5), (11, 5)):
        subsets = list(combinations(range(n), k))
        for p in range(n):
            changes = sum((sum(i <= p for i in s) > k//2) !=
                          (sum(i < p for i in s) > k//2) for s in subsets)
            equal("kernel.pivot", changes, comb(p, k//2)*comb(n-1-p, k//2))
            values = [2*sum(i < p for i in s)-k for s in subsets]
            mu = F(k*(2*p-n), n)
            equal("kernel.mean", fracmean(values), mu)
            equal("kernel.sampling", fracmean([(x-mu)**2 for x in values]),
                  F(k*(n-k), n-1)*(1-F(2*p-n, n)**2))
    reject("kernel.omitPivotal", comb(4, 2)**2, comb(4, 2)*comb(5, 2))
    # A genuine two-layer interval calculation with different middle votes.
    small = kernel(17, 4)
    tol, step = F(17, 4**4), F(16, 17)

    def passed(l, u):
        return ((1+2*tol)*evaluate(small, (l-step/2)/2)-2*tol,
                (1+2*tol)*evaluate(small, (u+step/2)/2))

    widths, uncertain, fees = [], [], []
    for v in product((0, 1), repeat=3):
        mid = [score(weights, v, cut) for weights, cut in ((w, 2), ((-1, 1, 1), 1))]
        intervals = [passed(x, x) for x in mid]
        features = [int(x >= 0) for x in mid]
        true = score((3, -2), features, 1)
        ll, uu = endpoints((3, -2), intervals, 1)
        equal("kernel.contain", ll <= true <= uu, True)
        l, u = passed(ll, uu)
        equal("kernel.layer", l <= int(true >= 0) <= u, True)
        widths.append(u-l)
        uncertain.append(int(abs(true) < 2*step))
        fees.append(sum(t*(y-x) for (x, y), t in zip(intervals, (3, 2)))/5)
        equal("kernel.cost", fees[-1], uu-ll)
    equal("kernel.average", fracmean(widths) <=
          4*tol + 2*fracmean(uncertain)+2*fracmean(fees)/step, True)
    reject("kernel.layerSign", dot((3, 2), (1, 1)), dot((3, -2), (1, 1)))
    reject("kernel.fee", sum(fees[:-1]), sum(fees))
    return len(h)-1


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for k in range(start, start+step):
                a[k], a[k+step] = a[k]+a[k+step], a[k]-a[k+step]
        step *= 2
    return a


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    p = 0
    for j in range(len(a[0])):
        for k in range(p, len(a)):
            if a[k][j]:
                a[p], a[k] = a[k], a[p]
                for i in range(p+1, len(a)):
                    if a[i][j]:
                        t = a[i][j]/a[p][j]
                        a[i] = [u-t*v for u, v in zip(a[i], a[p])]
                p += 1
                break
    return p


def bank():
    n = 12
    size = 1 << n
    grid = range(size)
    central = comb(n, n//2)
    h = [int(2*x.bit_count() <= n) for x in grid]
    coeff = walsh(h)
    for i in grid:
        k = i.bit_count()
        j = k//2
        predicted = F(sign(j)*central*comb(n//2, j), 2*comb(n, 2*j))
        equal("bank.level", coeff[i], predicted if i else (size+central)//2)
    equal("bank.parseval", sum(v*v for v in coeff), sum(h)*size)
    for j in range(n//2):
        r = F(comb(n//2, j), comb(n, 2*j))
        nxt = F(comb(n//2, j+1), comb(n, 2*j+2))
        equal("bank.ratio", nxt/r, F(2*j+1, n-2*j-1))
    tail = [v if 6 <= i.bit_count() <= n-5 else 0 for i, v in enumerate(coeff)]
    residual = walsh(tail)
    gram = walsh([v*v for v in tail])
    equal("bank.fourth", sum(v*v for v in gram), size*sum(v**4 for v in tail))
    equal("bank.orbit", sum(gram), 0)
    rows = [0, 61, 259, 841, 1625, 3944, 1101]
    weights = [n+1-2*i.bit_count() for i in rows]
    mask = 63
    for i, j in product(rows, repeat=2):
        g = dot([residual[x ^ i] for x in grid], [residual[x ^ j] for x in grid])
        equal("bank.gram", g, size*gram[i ^ j])
        m = (i ^ j).bit_count()
        both = sum(comb(m, a)*comb(n-m, c)
                   for a in range(m+1) for c in range(n-m+1)
                   if 2*(a+c) <= n and 2*(m-a+c) <= n)
        equal("bank.binomial", both, sum(h[x ^ i]*h[x ^ j] for x in grid))
        keep = sum(v*v*sign(parity(k & (i ^ j))) for k, v in enumerate(coeff)
                   if tail[k] == 0)
        equal("bank.subtract", both*size-keep, gram[i ^ j])
    off = sum(gram[i ^ j]**2 for i in rows for j in rows if i != j)
    equal("bank.frobenius", off <= size**4, True)
    raw = [dot(weights, [h[x ^ i] for i in rows]) for x in grid]
    low = [raw[x]*size-dot(weights, [residual[x ^ i] for i in rows]) for x in grid]
    spectra = walsh(raw)
    equal("bank.projection", low, walsh([v if not tail[i] else 0
                                        for i, v in enumerate(spectra)]))
    energy = sum((a*size-b)**2 for a, b in zip(raw, low))
    equal("bank.quadratic", energy, size*sum(w*v*gram[i ^ j] for i, w in zip(rows, weights)
                                             for j, v in zip(rows, weights)))
    equal("bank.op", energy <= 2*dot(weights, weights)*size**3, True)
    mean = walsh([n+1-2*i.bit_count() for i in grid])
    signal = walsh([a*b for a, b in zip(mean, coeff)])
    # Group low levels by a small left or right mask after stripping full parity.
    take = Counter()
    for i in grid:
        if 6 <= i.bit_count() <= n-5:
            continue
        flip = i.bit_count() > 5
        j = i ^ ((size-1)*flip)
        left, right = j & mask, j >> 6
        side = int(left.bit_count() > 2)
        address = right if side else left
        require("group width", address.bit_count() <= 2)
        take[flip, side, address] += 1
    equal("bank.groupCount", sum(take.values()), size-sum(t != 0 for t in tail))
    equal("bank.groupBound", len(take) <= 4*sum(comb(n, j) for j in range(3)), True)
    equal("bank.linearRank", rank([[n+1-2*(x.bit_count()+y.bit_count())
                                    for x in range(64)] for y in range(64)]), 2)
    for a, b in product((1, 3, 7, 21), (64, 192, 320)):
        for x in grid:
            j = (x, x ^ a, x ^ b, x ^ a ^ b)
            direct = [dot(weights, [h[y ^ i] for i in rows]) for y in j]
            corner = dot((1, -1, -1, 1), direct)
            mixed = sum(w*((h[x ^ i]-h[x ^ a ^ i]) -
                           (h[x ^ b ^ i]-h[x ^ a ^ b ^ i])) for i, w in zip(rows, weights))
            equal("bank.corner", corner, mixed)
            equal("bank.flat", dot((1, -1, -1, 1), [signal[y] for y in j]), 0)
    reject("bank.cornerSign", dot((1, -1, 1, 1), [signal[y] for y in j]), 0)
    movement = 0
    for theta in (0, 6, 9, 14):
        diff = sum((a >= theta) != (b >= theta*size) for a, b in zip(raw, low))
        movement += diff
        for delta in (1, 3, 8, 20):
            close = sum(abs(a-theta) <= delta for a in raw)
            equal("bank.band", (diff-close)*(delta*size)**2 <= energy, True)
    require("vacuous boundary", movement > 0)
    for x in grid:
        s = n - 2*x.bit_count()
        equal("bank.signal", signal[x], size*(coeff[0]+coeff[1]*s))
    equal("bank.w2", sum((n+1-2*i.bit_count())**2 for i in grid), size*(n+1))
    for c in range(1, n, 2):
        for d in range(-c, c+1, 2):
            equal("bank.straddle", int(-1+d >= 0)+int(-1-d >= 0), 1)
    reject("bank.oldTie", int(1+1 >= 0)+int(1-1 >= 0), 1)
    reject("bank.halfTie", coeff[0], sum(2*x.bit_count() < n for x in grid))
    reject("bank.walshSign", -coeff[mask], coeff[mask])
    reject("bank.highLevel", gram[0], sum(t*t for i, t in enumerate(tail) if i.bit_count() == 6))
    reject("bank.orientation", gram[0], gram[rows[1]])
    reject("bank.meanOffset", signal[0]-size*coeff[0], signal[0])
    return movement


def placement():
    # Each selected equality is represented by two reversed comparisons at cuts 0,1.
    # Three slots, paired tests of opposite signs, two bits in each test string.
    def decide(z, a, reverse, delta=1, power=2):
        total = 1-2*reverse
        for address in range(2):
            for neg in range(2):
                penalty = 5*((a != address)+(reverse != neg))
                for j, value in enumerate(z[address], 1):
                    d = value-penalty
                    total += sign(neg+j)*power**j*(int(d >= 0)-int(d >= delta))
        return total

    for v in product((-2, 0, 1), repeat=6):
        for a, reverse in product(range(2), repeat=2):
            z = (v, v[::-1])
            wanted = next((sign(i+1+reverse) for i in reversed(range(6))
                           if z[a][i] == 0), sign(reverse))
            equal("placement.decision", 1 if decide(z, a, reverse) > 0 else -1, wanted)
    for slots in combinations(range(3), 2):
        for left, right in product(range(16), repeat=2):
            v = [1]*6
            winner = 0
            for i, slot in enumerate(slots):
                u, w = (left >> (2*i)) & 3, (right >> (2*i)) & 3
                # Swap endpoints on the high bit only.
                v[2*slot+i] = ((u & 1)-(w & 1))+((w & 2)-(u & 2))
                if u == w:
                    winner = i+1
            equal("placement.crossing", decide((v, (0,)*6), 0, 0) > 0, winner % 2 == 0)
    z = ((0, 1, 1, 1, 1, 1), (1,)*6)
    reject("placement.threshold", decide(z, 0, 0, 0) > 0, False)
    reject("placement.dominance", decide(z, 0, 0, power=1) < 0, True)
    reject("placement.select", decide(z, 1, 0) > 0, False)
    reject("placement.negate", decide(z, 0, 1) > 0, False)
    for a in range(4):
        for b in range(4):
            equal("placement.penalty", int(a-b-5 >= 0), 0)
    return 3*16**2


def moments():
    for w in ((1, -1, 2, 3), (2, -3, 5, 6, -7), (3,)*8):
        vals = [dot(w, x) for x in product((-1, 1), repeat=len(w))]
        v = dot(w, w)
        equal("moment.variance", fracmean([a*a for a in vals]), v)
        m4 = fracmean([a**4 for a in vals])
        equal("moment.fourth", m4, 3*v*v-2*sum(x**4 for x in w))
        equal("moment.paley", 12*sum(2*a*a >= v for a in vals) >= len(vals), True)
        for d in range(1, 9):
            exact = fracmean([a**(2*d) for a in vals])
            independent = [F(1)]
            for a in w:
                f = [F(a**(2*j), factorial(2*j)) for j in range(d+1)]
                independent = poly_mul(independent, f)[:d+1]
            equal("moment.multinomial", factorial(2*d)*independent[-1], exact)
            equal("moment.pairings", exact <= v**d*factorial(2*d)//(2**d*factorial(d)), True)
            equal("moment.penalty", 8**(2*d)*exact*128**d <= (128**2*d*v)**d, True)
        for t in range(-20, 21):
            equal("moment.chain", sum(abs(2*(x-t)) <= 1 for x in vals)
                  <= comb(len(w), len(w)//2), True)
    reject("moment.kurtosis", 3*v*v, m4)
    reject("moment.omitTail", exact-1, exact)
    for w, t, expected in (((5, 1, 1, 1, 1), 2, 1), ((9, 4, 2, 1), 2, 4),
                            ((3, 3, 3, 3), 2, 0)):
        p = 0
        while p < len(w) and (t*w[p])**2 > dot(w[p:], w[p:]):
            equal("moment.contraction", t*t*dot(w[p+1:], w[p+1:]) <
                  (t*t-1)*dot(w[p:], w[p:]), True)
            p += 1
        equal("moment.peel", p, expected)
    reject("moment.regularTie", (2*3)**2 >= 4*3**2, False)
    tri = [(a, b, a*b) for a, b in product((-1, 1), repeat=2)]
    for i, j in combinations(range(3), 2):
        equal("moment.pairwise", sum(x[i]*x[j] for x in tri), 0)
    reject("moment.triple", fracmean([int(min(x) == 1) for x in tri]), F(1, 8))
    # Scaled interval instance. Use g=1 and R=1, with 16R/g <= b.
    h = kernel(17, 3)
    rho = F(17, 4**3)
    d = 98
    for z, c in product([F(x, 4) for x in range(-8, 9)], (-2, -1, 0, 1, 2)):
        if abs(c) > 1:
            q, diff = int(c < 0), F(0)
        else:
            q = evaluate(h, (z-c)/4)
            diff = evaluate(h, (z-c+1)/4) - evaluate(h, (z-c-1)/4) + rho
        majorant = diff + 2*(8*z)**d
        equal("moment.majorant", abs(q-int(z >= c)) <= majorant, True)
        if abs(z) > 1:
            equal("moment.outside", majorant <= 6*(8*z)**d, True)
    reject("moment.penaltySign", 2*(-8)**(d-1) >= 0, True)
    reject("moment.headTie", int(F(0) > F(0)), 1)
    # Lagrange absolute basis sum and coefficient bound on the scaled interval.
    for d in range(1, 10):
        nodes = [F(2*i-d, d) for i in range(d+1)]
        basis = []
        for j, x in enumerate(nodes):
            p = [1]
            for y in nodes:
                if x != y:
                    p = poly_mul(p, [-y/(x-y), 1/(x-y)])
            equal("moment.interpolation", [evaluate(p, y) for y in nodes],
                  [int(i == j) for i in range(d+1)])
            basis.append(p)
        equal("moment.coeff", sum(sum(map(abs, p)) for p in basis) <= F((2*d)**d, factorial(d)), True)
        for x in (-3, 2):
            equal("moment.growth", sum(abs(evaluate(p, x)) for p in basis)
                  <= F((2*d*abs(x))**d, factorial(d)), True)


MASKS = (3419, 3693, 3736, 476, 3429, 1942, 1234, 158, 1900, 237, 757,
         729, 557, 2117, 2790, 3240, 3385, 4066, 2984, 1557, 3056, 3087, 999, 2354)


def chain():
    # A smaller analogue with enough units to survive any single deletion.
    weights = (1,)*16 + (10, 13, 10, 13) + (16, 19, 16, 19)
    B = sum(weights)
    g = (1, -1, 1)

    def f(t):
        return int(sign(t)*g[t % 3] == 1)

    jumps = [(s, f(s)-f(s-1)) for s in range(1, B+1) if f(s) != f(s-1)]
    for i, w in enumerate(weights):
        possible = 1
        for j, v in enumerate(weights):
            if i != j:
                possible |= possible << v
        equal("phase.cover", possible, (1 << (B-w+1))-1)
        for s, _ in jumps:
            t = max(0, s-w)
            equal("phase.essential", t < s <= t+w and ((possible >> t) & 1) == 1, True)
    for t in range(B+1):
        score = f(0)+sum(v for s, v in jumps if t >= s)
        equal("phase.prefix", score, f(t))
        for s, v in jumps:
            if t == s:
                equal("phase.deletion", int(score-v >= 1), 1-f(t))
    reject("phase.cut", int(f(0)+sum(v for s, v in jumps if s < jumps[0][0]) >= 1),
           f(jumps[0][0]))
    reject("phase.jump", f(0)-jumps[0][1], f(jumps[0][0]))
    reject("phase.mask", (1 << B)-1, (1 << (B+1))-1)
    return len(jumps)


def phases():
    n = 12
    N = 1 << n
    g = (1, -1, 1)
    masks = MASKS
    code = [sum(parity(x & b) << j for j, b in enumerate(masks)) for x in range(N)]
    margin = min(min(v.bit_count(), len(masks)-v.bit_count()) for v in code[1:])
    equal("phase.code", margin, 5)
    require("zero word", code[0] == 0)
    require("duplicate code", len(set(code)) == N)
    trits = [x.bit_count() % 3 for x in range(N)]
    packed = [0]*N
    votes = []
    for j, b in enumerate(masks):
        weights = [1 if bit else 4 for bit in bits(b, n)]
        table = [dot(weights, bits(x, n)) for x in range(N)]
        signs = [sign(t)*g[t % 3] for t in table]
        expected = [sign(parity(b & x))*g[trits[x]] for x in range(N)]
        equal("phase.crt", signs, expected)
        votes.append(signs)
        for x, v in enumerate(signs):
            packed[x] |= int(v < 0) << j
        anf = [int(t < 0) for t in signs]
        for i in range(n):
            for x in range(N):
                if x & (1 << i):
                    anf[x] ^= anf[x ^ (1 << i)]
        degree = max(x.bit_count() for x in range(N) if anf[x])
        equal("phase.degree", degree >= n-2, True)
        for keep in combinations(range(n), 2):
            exclude = sum(1 << i for i in keep)
            deriv = [0]*4
            for x in range(N):
                k = ((x >> keep[0]) & 1) + 2*((x >> keep[1]) & 1)
                deriv[k] ^= int(signs[x] < 0)
            equal("phase.tritDifference", len(set(deriv)), 2)
            equal("phase.mobius", deriv[0], anf[(N-1) ^ exclude])
        influences = []
        for order in (1, 2):
            total = 0
            for sub in combinations(range(n), order):
                v = sum(1 << k for k in sub)
                moved = sum(t != signs[x ^ v] for x, t in enumerate(signs))
                predicted = 0
                for a in range(order+1):
                    for c in range(n-order+1):
                        if g[(c+a) % 3] != sign(parity(v & b))*g[(c+order-a) % 3]:
                            predicted += comb(order, a)*comb(n-order, c)
                equal("phase.flip", moved, predicted)
                total += moved
            influences.append(F(n*total, comb(n, order)*N))
        equal("phase.linear", min(influences) >= n//6, True)
    equal("phase.pack", packed, [v ^ ((1 << len(masks))-1 if g[trits[x]] < 0 else 0)
                                    for x, v in enumerate(code)])
    least = min((v ^ u).bit_count() for i, v in enumerate(packed) for u in packed[:i])
    equal("phase.move", least, margin)
    # Exact Fourier arithmetic: a+b*w with w*w=-1-w. Each g-transform has denominator 3.
    roots = ((1, 0), (0, 1), (-1, -1))

    def mul(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c-b*d

    def plus(values):
        values = list(values)
        return tuple(map(sum, zip(*values)))

    def norm(x):
        a, b = x
        return a*a-a*b+b*b

    transform = [plus((g[t]*u, g[t]*v) for t in range(3)
                      for u, v in [roots[-j*t % 3]]) for j in range(3)]
    for t in range(3):
        equal("phase.inverse", plus(mul(c, roots[j*t % 3]) for j, c in enumerate(transform)),
              (3*g[t], 0))
    for w in roots:
        equal("phase.atom", norm((1-w[0], -w[1])) <= 3, True)
    for k in (1, 2):
        for subset in combinations(range(len(masks)), k):
            xor = 0
            for i in subset:
                xor ^= masks[i]
            equal("phase.distance", xor.bit_count() >= n//4, True)
            terms = []
            for js in product(range(3), repeat=k):
                u = (1, 0)
                for j in js:
                    u = mul(u, transform[j])
                c, e = roots[sum(js) % 3]
                for t in bits(xor, n):
                    u = mul(u, (1+sign(t)*c, sign(t)*e))
                terms.append(u)
            truth = sum(sign(parity(x & xor))*g[trits[x]]**k for x in range(N))
            equal("phase.characters", plus(terms), (3**k*truth, 0))
            equal("phase.moment", F(truth, N)**2 <= 9**k*F(3, 4)**xor.bit_count(), True)
    # Orthogonality gives the exact second moment for the central majority.
    equal("phase.central", sum((len(masks)-2*v.bit_count())**2 for v in packed),
          N*len(masks))
    equal("phase.majority", sum(2*v.bit_count() <= len(masks) for v in packed),
          sum(sum(col[x] for col in votes) >= 0 for x in range(N)))
    reject("phase.centralTie", sum(2*v.bit_count() < len(masks) for v in packed),
           sum(2*v.bit_count() <= len(masks) for v in packed))
    occupied = [sum(int(v < 0) << x for x, v in enumerate(col)) for col in votes]
    whole = (1 << N)-1
    for subset in combinations(range(len(masks)), 3):
        hist = []
        for pattern in range(8):
            b = whole
            for i, m in enumerate(subset):
                b &= occupied[m] if (pattern >> i) & 1 else whole ^ occupied[m]
            hist.append(b.bit_count())
        equal("phase.surjective", min(hist) > 0 and sum(hist) == N, True)
        for p in range(8):
            k = sum(masks[i] for j, i in enumerate(subset) if p == 1 << j)
            xor = 0
            for j, i in enumerate(subset):
                if p >> j & 1:
                    xor ^= masks[i]
            if k:
                equal("phase.singleton", k, xor)
            # Evaluate the same moment via the mask weight and two binomial laws.
            m = xor.bit_count()
            check = sum(sign(a)*g[(a+c) % 3]**p.bit_count()*comb(m, a)*comb(n-m, c)
                        for a in range(m+1) for c in range(n-m+1))
            equal("phase.pattern", walsh(hist)[p], check)
    clash = (1, 8, 14, 22)
    equal("phase.dependence", len({x & sum(1 << j for j in clash) for x in packed}), 8)
    reject("phase.fourth", 1 << len(clash), 8)
    reject("phase.address", len(set(x & 7 for x in packed)), 1 << 2)
    reject("phase.shift", votes[0], [sign(parity(x & (masks[0] ^ 1)))*g[trits[x]] for x in range(N)])
    reject("phase.duplicate", (masks[0] ^ masks[0]).bit_count() >= n//4, True)
    reject("phase.root", mul(roots[1], roots[1]), roots[1])
    reject("phase.zeroMove", min(v.bit_count() for v in code), margin)
    return least, len(packed)*(len(packed)-1)//2


def slopes():
    n = 12
    triples = [sum(1 << j for j in group) for group in combinations(range(n), 3)][:len(MASKS)]
    grid = range(1 << n)
    g = (1, -1, 1)
    support = []
    for b, v in zip(MASKS, triples):
        weights = [next(t for t in range(1, 7) if t % 3 == 1+z and t % 2 == y)
                   for y, z in zip(bits(b, n), bits(v, n))]
        row = []
        for x in grid:
            t = dot(weights, bits(x, n))
            y = sign(parity(b & x))*g[(x.bit_count()+(x & v).bit_count()) % 3]
            equal("varied.crt", sign(t)*g[t % 3], y)
            row.append(int(y < 0))
        anf = row.copy()
        for j in range(n):
            for x in grid:
                if x & (1 << j):
                    anf[x] ^= anf[x ^ (1 << j)]
        equal("varied.single", max(x.bit_count() for x in grid if anf[x]) >= n-2, True)
        support.append((row, anf))
    for i, j in combinations(range(len(MASKS)), 2):
        a, b = triples[i], triples[j]
        left = [k for k in range(n) if ((a ^ b) >> k) & 1][:2]
        right = [k for k in range(n) if not ((a ^ b) >> k) & 1][:2]
        free = sum(1 << k for k in left+right)
        allowed = [x for x in grid if x & free == x]
        trits = {((x.bit_count()+(x & a).bit_count()) % 3,
                  (x.bit_count()+(x & b).bit_count()) % 3) for x in allowed}
        equal("varied.trits", sorted(trits), list(product(range(3), repeat=2)))
        lut = {x: 0 for x in allowed}
        ri, ai = support[i]
        rj, aj = support[j]
        for x in grid:
            lut[x & free] ^= ri[x] ^ rj[x]
        equal("varied.nonconstant", sorted(set(lut.values())), [0, 1])
        fixed = (1 << n)-1-free
        for x in allowed:
            equal("varied.derivative", lut[x], (sum(ai[fixed | u] ^ aj[fixed | u]
                                                        for u in allowed if x & u == u) % 2))
        equal("varied.degree", max(x.bit_count() for x in grid if ai[x] != aj[x]) >= n-4, True)
    reject("varied.shared", len({(x % 3, x % 3) for x in range(16)}), 9)
    reject("varied.missingBit", len(allowed[:-1]), 1 << 4)
    reject("varied.mask", len({r for r in triples[:-1]}), len(MASKS))
    return comb(len(triples), 2)


def steering():
    masks = (3, 5, 9)
    rows = ((1, -3, 1, 1), (-1, 3, 2, -4), (2, 1, -3, 2))
    failures = ties = 0
    columns = []
    for b, weights in zip(masks, rows):
        bank = []
        for x in range(16):
            a, c, u, v = bits(x, 4)
            scores = (a+c-1, 2*u+v-2, -3*a+2*c, u-v)
            vote = dot(weights, [int(t >= 0) for t in scores])-1
            ties += int(vote == 0)
            for z in range(16):
                p = sum((2+y)*s for y, s in zip(bits(b, 4), bits(z, 4)))
                s = 0
                for t in range(11):
                    loc = int(p >= t)-int(p >= t+1)
                    equal("switch.level", loc, int(t == p))
                    s -= sign(t)*loc
                    for value, w in zip(scores, weights):
                        f = int(4*(p-t)+value >= 0)-int(p >= t+1)
                        equal("switch.window", f, int(t == p and value >= 0))
                        s += 2*w*sign(t)*f
                expected = sign(parity(b & z))*(2*vote+1)
                equal("switch.vote", s, expected)
                bank.append(int(s >= 0))
                failures += int((s >= 0) != (sign(parity(b & z))*2*vote >= 0))
        columns.append(bank)
    require("no switched ties", ties > 0 and failures > 0)
    for l in range(1, len(masks)+1):
        for group in combinations(columns, l):
            for start in range(0, 256, 16):
                vals = Counter(tuple(col[j] for col in group) for j in range(start, start+16))
                equal("switch.condition", sorted(vals.values()), [16 >> l]*(1 << l))
    reject("switch.tie", failures, 0)
    reject("switch.C", int(3*(0-1)+3 >= 0), 0)
    reject("switch.levelEdge", int(2 >= 2)-int(2 >= 2), 1)
    reject("switch.offset", 2*0-1 >= 0, True)
    return failures


def pair_test():
    # Three sign coordinates per bank. No independence across the two banks.
    n = 8
    masksets = ((53, 103, 206), (103, 166, 127))
    weights = ((4, -3, 1), (2, -5, 2))
    cuts = (0, -1)
    h = kernel(9, 3)
    rho = F(9, 4**3)
    polys, data = [], []
    for w, cut in zip(weights, cuts):
        table, gap, true = [], [], []
        for i in range(8):
            v = [sign(x) for x in bits(i, 3)]
            exact = int(dot(v, w) >= cut)
            s = F(dot(v, w)-cut, 4*sum(map(abs, w)))
            l = (1+2*rho)*evaluate(h, s-F(4, 9))-2*rho
            u = (1+2*rho)*evaluate(h, s+F(4, 9))
            q = (l+u)/2
            equal("pair.sandwich", l <= exact <= u, True)
            table.append(q)
            gap.append((u-l)/2)
            true.append(exact)
        for values in (table, gap):
            p = [F(x, 8) for x in walsh(values)]
            for i in range(8):
                equal("pair.expand", sum(c*sign(parity(i & j)) for j, c in enumerate(p)), values[i])
            polys.append(p)
        data.append((table, gap, true))

    def address(x, masks):
        return sum((parity(x & b) ^ int(x.bit_count() % 3 == 1)) << j
                   for j, b in enumerate(masks))

    # Product of sign programs with two parity selectors, compressed by equal states.
    state = Counter({(0, 0, 0, 0): 1})
    for i in range(n):
        nxt = Counter()
        for (t, a, b, c), mass in state.items():
            nxt[t, a, b, c] += mass
            aa, bb = [sum(((v >> i) & 1) << j for j, v in enumerate(ls)) for ls in masksets]
            nxt[(t+1) % 3, a ^ aa, b ^ bb, c ^ ((85 >> i) & 1) ^ (((60 >> i) & 1) << 1)] += mass
        state = nxt
    actual = Counter()
    for (t, a, b, cell), mass in state.items():
        flip = 7*int(t == 1)
        actual[a ^ flip, b ^ flip, cell] += mass
    direct = [(address(x, masksets[0]), address(x, masksets[1]), parity(x & 85)+2*parity(x & 60))
              for x in range(1 << n)]
    equal("pair.product", sorted(actual.items()), sorted(Counter(direct).items()))
    sums = []
    for cell in range(4):
        joint = [[sum(v*sign(parity(i & a)+parity(j & b)) for (a, b, c), v in actual.items()
                      if c == cell) for j in range(8)] for i in range(8)]
        for i, j in product(range(8), repeat=2):
            equal("pair.mask", joint[i][j], sum(sign((i & a).bit_count()+(j & b).bit_count())
                                                for a, b, c in direct if c == cell))

        def moment(p, q):
            return sum(p[i]*q[j]*joint[i][j] for i, j in product(range(8), repeat=2))

        one = [1]+[0]*7
        p, d, q, e = polys
        moments = (joint[0][0], moment(p, one), moment(one, q), moment(p, q),
                   moment(walsh([v*v/8 for v in data[0][1]]), one),
                   moment(one, walsh([v*v/8 for v in data[1][1]])), moment(d, e))
        samples = [(data[0][0][i], data[1][0][j], data[0][1][i], data[1][1][j],
                    data[0][2][i], data[1][2][j]) for i, j, c in direct if c == cell]
        direct_sums = tuple(map(sum, zip(*[(1, a, b, a*b, l*l, u*u, l*u)
                                           for a, b, l, u, _, _ in samples])))
        equal("pair.moments", moments, direct_sums)
        mass, x, y, xy, xx, yy, de = moments
        equal("pair.cs", de*de <= xx*yy, True)
        for table in range(16):
            f0, f1, f2, f3 = bits(table, 4)
            mixed = f3-f2-f1+f0
            guess = f0*mass+(f1-f0)*x+(f2-f0)*y+mixed*xy
            exact = sum((table >> (u+2*v)) & 1 for _, _, _, _, u, v in samples)
            alt = sum(f0*(1-a)*(1-b)+f1*a*(1-b)+f2*b*(1-a)+f3*a*b
                      for a, b, _, _, _, _ in samples)
            equal("pair.truth", guess, alt)
            bound = sum(l+u+2*l*u for a, b, l, u, _, _ in samples)
            equal("pair.error", abs(guess-exact) <= bound, True)
            sums.append((exact, guess))
        reject("pair.independent"+str(cell), x*y, mass*xy)
    reject("pair.bitOrder", sums[2], sums[4])
    reject("pair.crossTerm", sums[8][1], 0)
    reject("pair.filter", sums[15][0], 1 << n)
    return len(sums)


def transfer():
    n = 16
    w = [[sign(parity(x & y)) for y in range(n)] for x in range(n)]
    for i, j in product(range(n), repeat=2):
        equal("hard.orthogonal", dot(w[i], w[j]), n*int(i == j))
    for k in range(1, n+1):
        # Equality in (24) for the projection onto k coordinate rows.
        a = [row if i < k else [0]*n for i, row in enumerate(w)]
        r = rank(a)
        equal("hard.rank", r, k)
        for dup in (1, 2):
            inner = sum(dot(v, u) for v, u in zip(w, a))*dup
            sq = sum(dot(v, v) for v in a)*dup
            equal("hard.spectral", inner**2, r*n*dup*sq)
    reject("hard.normalization", inner**2, r*n*sq)
    reject("hard.rankLoss", rank(w[:-1]), n)
    for literals in product(range(2), repeat=3):
        opts = []
        for t in range(2):
            a = list(literals)+[t]+[1-x*y for x, y in combinations(literals, 2)]
            a += [max(x, 1-t) for x in literals]
            z = sum(literals)
            equal("hard.gadget", sum(a), z+t+3-comb(z, 2)+3*(1-t)+z*t)
            equal("hard.slots", len(a[:4])+2*len(a[4:]), 16)
            opts.append(sum(a))
        equal("hard.max", max(opts), 6+int(any(literals)))
    reject("hard.gap", max(opts), 6)
    for k in (1, 2, 3):
        ell = 2**(3*k)
        m = 2**k+3*k
        eta = F(1, 4)
        B = 16*m*16
        equal("slack.layout", B*eta**2/4, 4*m)
        equal("slack.tiling", 8*ell*B, (2*ell)*2*2*B)
    reject("slack.slot", 4*ell*B, 8*ell*B)
    # Exponents are compared as rationals or after clearing powers.
    delta = F(1, 20)
    for top, mid in ((F(3, 5), F(1, 4)), (F(3, 4), 0), (0, F(1, 4))):
        equal("slack.product", top+mid <= 1-delta, True)
    equal("slack.tiles", 1-F(11, 4)+F(1, 4)+F(2, 8), -F(5, 4))
    equal("slack.frobenius", 2*F(11, 4)-7, -F(3, 2))
    equal("slack.band", F(3, 4) > F(1, 2)+F(1, 8), True)
    equal("slack.core", F(1, 3) < F(2, 5) < F(1, 2)-delta, True)
    equal("slack.logNorm", 2*F(1, 8) < F(1, 2), True)
    for t in (2, 3, 4, 7, 8, 31, 64, 257):
        j = (2*t-1).bit_length()
        k = 2**20*t*j
        d = k*k
        r = 32*j
        b = 16*128*k*t+1
        equal("slack.ceil", 2**(j-1) < 2*t <= 2**j, True)
        equal("slack.d", 2*r*(b-1)+1 <= d, True)
        equal("slack.r", b*t**4 <= 4**r, True)
        equal("slack.penalty", (128*k)**2, 128**2*d)
        equal("slack.b", b % 2 == 1 and b-2 < 16*128*k*t <= b, True)
    reject("slack.power", F(3, 4)+F(1, 4) <= 1-delta, True)
    reject("slack.round", (2*t).bit_length()-1, j)
    reject("slack.log", 2*F(1, 4) < F(1, 2), True)


def main():
    errors = programs()
    degree = bands()
    disagreements = bank()
    placements = placement()
    moments()
    jumps = chain()
    distance, pairs = phases()
    distinct = slopes()
    switched = steering()
    predicates = pair_test()
    transfer()
    require("manifest", len(faults) == 59 and sum(counts.values()) == 292035)
    require("unexpected finite transcript", trace.hexdigest() ==
            "9926892fd024bbf021c148b2458c3b9c9144ffb54686dcd37e7602d9ae0d86be")
    print("55W ordered losses=%d kernel degree=%d projected disagreements=%d placements=%d" %
          (errors, degree, disagreements, placements))
    print("trit jumps=%d pairs=%d minimum=%d varied pairs=%d switched ties=%d joint cells=%d" %
          (jumps, pairs, distance, distinct, switched, predicates))
    print("checks", sum(counts.values()), "mutations", len(faults))
    print("trace", trace.hexdigest())


if __name__ == "__main__":
    main()
