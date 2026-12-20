"""Seam 69X. Finite tests of the six arguments. Run with Python 3.11+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def check(name, observed, expected):
    if observed != expected:
        raise ValueError((name, observed, expected))


def vectors(p, n):
    return tuple(product(range(p), repeat=n))


def rank(rows, p):
    base = {}
    for row in rows:
        v = [u % p for u in row]
        for j in range(len(v)):
            u = v[j]
            if u:
                if j not in base:
                    base[j] = [x * pow(u, -1, p) % p for x in v]
                    break
                v = [(x - u*y) % p for x, y in zip(v, base[j], strict=True)]
    return len(base)


def histogram(c):
    return tuple(sorted(c.items()))


def lookup_test():
    # Three independent blocks. Two of eight labels are positive per table.
    counts = []
    for depth in range(4):
        misses = sum(not any(v < 2 for v in z[:depth]) and any(v < 2 for v in z)
                     for z in vectors(8, 3))
        check("observed lookup risk", Q(misses, 512), Q(3, 4)**depth - Q(3, 4)**3)
        counts.append(misses)
    # A posterior distribution on two blocks. Delete labels with atom > 1/3.
    weights = ((3, 1, 1), (1, 2, 0), (0, 0, 2))
    a = tuple(map(sum, weights))
    b = tuple(map(sum, zip(*weights, strict=True)))
    check("marginals", (a, b), ((5, 3, 2), (4, 3, 3)))
    risk = {}
    for table in vectors(2, 6):
        risk[table] = Q(sum(weights[i][j] for i, j in vectors(3, 2)
                            if (3*a[i] <= 10 and table[i]) or
                            (3*b[j] <= 10 and table[j+3])), 10)
    # Independent calculation by the number of light coordinates at each point.
    expected = sum(Q(weights[i][j], 10)*(1-Q(2, 3)**((i != 0)+(j != 0)))
                   for i, j in vectors(3, 2))
    mean = sum(z*Q(2, 3)**(6-sum(u))*Q(1, 3)**sum(u) for u, z in risk.items())
    check("clipped first moment", mean, expected)
    delta = tuple(max(abs(f-risk[u[:i]+(1-u[i],)+u[i+1:]]) for u, f in risk.items())
                  for i in range(6))
    check("square sum", sum(x*x for x in delta) <= Q(2, 3), True)
    return tuple(counts), mean, delta, len(risk)


def budget_test():
    # One product cell, testing heavy coordinates on the entire surrounding cube.
    domains = tuple(z for z in vectors(4, 3) if z[0] < 2 and z[1] != 2)
    profiles = Counter(sum(sum(v[j] == z[j] for v in domains)*4 > len(domains)
                           for j in range(3)) for z in vectors(4, 3))
    # Strict budget slack in bits. Also check a tight integer threshold.
    slack = tuple((s, 32*64 - s*64 - (32-s)*4 - 32) for s in (30, 31, 32))
    check("strict count margin", tuple(g > 0 for _, g in slack), (True, True, False))
    check("budget boundary", tuple(g > 28 for _, g in slack), (True, False, False))
    return len(domains), histogram(profiles), slack


def graph_samples(p):
    # K = {(Z v,v)}. Reconstruct Z on every spanning triple, without any table access.
    args = vectors(p, 2)
    full = 0
    tried = 0
    for a, b, c in product(args, repeat=3):
        rows = (a, b, c)
        if rank(rows, p) == 2:
            full += 1
            u, v = next((x, y) for x, y in combinations(rows, 2)
                        if (x[0]*y[1]-x[1]*y[0]) % p)
            det = pow(u[0]*v[1]-v[0]*u[1], -1, p)
            for x, y in args:
                r, s = (u[0]*x+u[1]*y) % p, (v[0]*x+v[1]*y) % p
                check("graph recovery",
                      ((r*v[1]-s*u[1])*det % p, (s*u[0]-r*v[0])*det % p), (x, y))
                tried += 1
    check("span probability", full, (p**3-1)*(p**3-p))
    return full, tried, Q(p**6-full, p**6)


def adaptive():
    # First sample a uniform scalar over F_3. On answer c use c+1 diagonal bits.
    answers = []
    for c in range(3):
        a = c+1
        dictionary = tuple(range(a+1))
        truth = Counter()
        cases = 0
        for z in vectors(2, 3):
            members = tuple(v for v in vectors(3, a)
                            if all(x*y == 0 for x, y in zip(z[:a], v, strict=True)))
            k = a-sum(z[:a])
            truth[k] += 1
            for j in dictionary:
                weight = prod(Q(len(members) - 3**i, 3**j - 3**i)
                              for i in dictionary if i != j)
                check("coalesced second sample", weight*len(members)/3**j, Q(j == k))
                cases += 1
        check("true support", dictionary, tuple(sorted(truth)))
        answers.append((dictionary, len(dictionary), tuple(truth[i] for i in dictionary), cases))
    return tuple(answers)


def gaussian(p, k, s):
    return prod(p**k-p**j for j in range(s)) // prod(p**s-p**j for j in range(s))


def row_mass(p, k, h):
    masses = tuple(gaussian(p, k, s) * prod(Q(p**j-p**k, p**j-p**s)
                                           for j in range(s+1, h)) for s in range(h))
    if k < h:
        check("exact row", masses, tuple(Q(s == k) for s in range(h)))
    else:
        for s, val in enumerate(masses):
            expo = s*(k-s)+sum(k-j for j in range(s+1, h))
            check("exponent identity", expo, (h-1)*k-h*(h-1)//2-s*(s-1)//2)
            check("row inequality", abs(val) <= 16*p**expo, True)
    return sum(map(abs, masses))


def menu_test():
    trials = 0
    totals = []
    for p in (2, 3, 5):
        acc = 0
        for h in range(1, 11):
            for k in range(13):
                val = row_mass(p, k, h)
                check("integral row norm", val.denominator, 1)
                acc += val.numerator
                trials += 1
        totals.append(acc)
    # One vertex changes its entire diagonal entry by a nonlinear function.
    law = Counter()
    for v in vectors(2, 9):
        M = (v[:3], v[3:6], v[6:])
        N = ((v[0] ^ (v[1] & v[3]), v[1], v[2]), M[1], M[2])
        k, l = 3-rank(M, 2), 3-rank(N, 2)
        check("rank edit", abs(k-l) <= 1, True)
        law[k, l] += 1
    for j in range(4):
        check("square moment", sum(n*gaussian(2, k, j) for (k, _), n in law.items()),
              gaussian(2, 3, j)*2**(9-3*j))
    return trials, tuple(totals), histogram(law)


def envelope():
    # Compare both supporting lines including the exact crossing and slope thereafter.
    a, b, c = Q(99, 100), Q(4, 3), Q(1, 100)
    slopes = b-a, b-b
    peak = (b+c)*b-Q(1, 2)-a*b
    check("strict first slope", slopes[0] > 0, True)
    check("strict decay", peak < 0, True)
    largest = []
    for h in (300, 1200):
        vals = []
        for k in range(h, 2*h+1):
            l = a*h if k < (b+c)*h else b*h
            check("integral tier", l.denominator, 1)
            check("moment available", l <= k-c*h, True)
            vals.append((b*h*k-h*h*Q(1, 2)-l*(k-c*h))/(h*h))
        check("below left limit", max(vals) < peak, True)
        largest.append((len(vals), max(vals), vals[-1]))
    return (a, b, c, slopes, peak, tuple(largest))


def lifts():
    # All binary 4-by-4 alternating bases with a rank-one update u v^T.
    # Try D = 0 even on overflow and every exact declaration D = K.
    outcomes = Counter()
    counts = Counter()
    for entries in vectors(2, 6):
        rows = [0]*4
        for bit, (i, j) in zip(entries, combinations(range(4), 2), strict=True):
            rows[i] |= bit << j
            rows[j] |= bit << i
        images = tuple(sum(((r & x).bit_count() % 2) << j for j, r in enumerate(rows))
                       for x in range(16))
        K = tuple(x for x, y in enumerate(images) if not y)
        k = len(K).bit_length()-1
        for u in range(16):
            for D in dict.fromkeys(((0,), K)):
                s = len(D).bit_length()-1
                rank_h = int(any((x & u).bit_count() % 2 for x in D))
                # One representative per coset of D in the solution fiber.
                reps = tuple(x for x, y in enumerate(images) if y == u and
                             x == min(x ^ z for z in D))
                choices = (None,) if rank_h else reps
                check("lift bound", len(choices) <= 2**((k-s)*(1-rank_h)), True)
                counts[k, s, rank_h, len(choices)] += 1
                if D == K:
                    check("unique true declaration", len(choices), 1)
                    w = choices[0]
                    stack = tuple((x, 0) for x in D)
                    if w is not None:
                        stack += tuple((w ^ x, 1) for x in D)
                    for v in range(16):
                        recovered = sorted(x for x, a in stack if (v & x).bit_count() % 2 == a)
                        actual = [x for x in range(16) if images[x] == u*((v & x).bit_count() % 2)]
                        check("updated kernel", recovered, actual)
                        outcomes[len(actual)] += 1
    return histogram(counts), histogram(outcomes)


def alt_envelope():
    rho, cutoff = Q(1, 1000), Q(23, 20)
    extra = rho + (1+rho)/7
    check("strict slope after second moment", 1+extra < cutoff, True)
    peak = extra*cutoff-Q(1, 6)
    check("strict negative", peak < 0, True)
    check("faster depth", 1/(2+Q(1, 2)+3*Q(1, 16)), Q(16, 43))
    trials = 0
    for h in range(2, 42, 2):
        for k in range(h, 3*h+1, 2):
            for s in range(0, h, 2):
                exponent = s*(k-s)+sum(k-j for j in range(s+2, h, 2))
                deficit = Q((3*s-h)**2, 12)+Q(h-s, 2)+(Q(h-s, 2)+1)*(k-h)
                check("spaced roots", exponent+deficit, Q(h*h, 3)+h*(k-h))
                trials += 1
    return rho, cutoff, extra, peak, trials


def stars():
    # Three centers, path vertices numbered 0,1,2. Include paths in the local views.
    edges = tuple(combinations(range(3), 2))
    beta = (1, 0, 0)
    local = []
    for i in range(3):
        rows = []
        for u, v in vectors(5, 2):
            z = iter((u, v))
            signed = tuple(0 if j == i else (1 if j > i else -1)*next(z) for j in range(3))
            p0 = (beta[i]-signed[0]) % 5
            p1 = (p0-signed[1]) % 5
            if (signed[2]-p1) % 5 == 0:
                check("path incidence", ((signed[0]+p0) % 5, (signed[1]-p0+p1) % 5,
                                         (signed[2]-p1) % 5), (beta[i], 0, 0))
                rows.append((u, v, p0, p1))
        local.append(tuple(rows))
    for i, j in edges:
        for index, other in ((i, j), (j, i)):
            col = tuple(x for x in range(3) if x != index).index(other)
            check("one-edge overlap", tuple(sorted(row[col] for row in local[index])), tuple(range(5)))
    hits = Counter()
    for x, y, z in vectors(5, 3):
        sums = (x+y, z-x, -y-z)
        hits[sum((u-v) % 5 == 0 for u, v in zip(sums, beta, strict=True))] += 1
    check("incompatible stars", hits[3], 0)
    # The zero minor is shared. Its one-center completion can gain two ranks.
    changes = Counter()
    for x, y, z in vectors(2, 3):
        changes[rank(((x, y), (z, 0)), 2)] += 1
    return tuple(local), histogram(hits), histogram(changes)


def switches():
    # Retest the strict binary dominance premise of the earlier bridge.
    hist = Counter()
    values = []
    for a, b, c, d, u, v in vectors(2, 6):
        bit = a ^ u ^ v
        values.append(bit)
        hist[bit, (a+b-c-d) % 3] += 1
    S = tuple(values[1 << j] for j in (5, 4, 3, 2))
    R = tuple(values[1 << j] for j in (1, 0))
    check("both extra switches counted", sum(R) > sum(S), True)
    check("strict, ties rejected", tuple(n > sum(S) for n in range(3)), (False, False, True))
    check("all switches active", tuple(values[32*a+2*u+v] for a, u, v in vectors(2, 3)),
          (0, 1, 1, 0, 1, 0, 0, 1))
    return S, R, sum(R)-sum(S), histogram(hist)


QUADRATIC = (3, 17, 129, 10, 34, 66, 130, 12, 20, 36, 132, 40, 136, 48, 80, 96)
CUBIC = (35, 13, 21, 25, 41, 49, 14, 38, 26, 50, 44, 52)


def signs(n, terms):
    return tuple(1-2*(sum(v & m == m for m in terms) % 2) for v in range(1 << n))


def subsets(n, size):
    return tuple(sum(1 << i for i in I) for I in combinations(range(n), size))


def bits(s):
    return tuple(1 << i for i in range(s.bit_length()) if s >> i & 1)


def cube(s):
    return tuple(v for v in range(s+1) if v & s == v)


def derivatives(n, h, terms, degree):
    sigma = signs(n, terms)
    hist = Counter()
    checks = 0
    for x, y in combinations(subsets(n, h), 2):
        if x & y:
            continue
        rest = ((1 << n)-1) ^ x ^ y
        for w in ((0,) if degree == 2 else cube(rest)[1:]):
            # Mixed difference in the extra block, followed by two coordinate derivatives.
            def at(z):
                return sigma[z] if degree == 2 else sigma[z]*sigma[z ^ w]
            mat = tuple(tuple(int(at(0)*at(i)*at(j)*at(i+j) < 0) for j in bits(y))
                        for i in bits(x))
            q = rank(mat, 2)
            check("half rank", 2*q >= h, True)
            hist[q] += 1
            for a in cube(rest):
                # Direct field rank of the entire masked Walsh slice.
                check("Walsh slice", rank([[at(a+i+j) for j in cube(y)]
                                           for i in cube(x)], 3), 2**q)
                checks += 1
    return histogram(hist), checks, sum(sigma)


def cuts():
    # All ordered bisection pairs of 8 bits. Then an incompatible triple.
    both = Counter()
    partitions = subsets(8, 4)
    for a, b in product(partitions, repeat=2):
        n = (a & b).bit_count()
        check("complementary signature", n, (255 ^ (a | b)).bit_count())
        check("other pair", 4-n, (a & ~b).bit_count())
        both[max(n, 4-n)] += 1
    sig = Counter(tuple((a >> i) & 1 for a in (15, 51, 195)) for i in range(8))
    check("no opposite cells", all(tuple(1-x for x in s) not in sig for s in sig), True)
    return histogram(both), histogram(sig)


def multiplex():
    # Seven perfect matchings on 8 payload bits, padded by 4 selection bits.
    pairs = tuple(tuple((x, x ^ j) for x in range(8) if x < (x ^ j)) for j in range(1, 8))
    check("complete graph", sorted(sum(pairs, ())), list(combinations(range(8), 2)))
    worst = Counter()
    for cut in subsets(12, 6):
        m = cut & 255
        crossing = tuple(sum(((m >> x) ^ (m >> y)) & 1 for x, y in group) for group in pairs)
        check("cut sum", sum(crossing), m.bit_count()*(8-m.bit_count()))
        worst[max(crossing)] += 1
    private = []
    for group in pairs:
        m = sum((1 << x)+(1 << y) for x, y in group[:2])
        sig = signs(8, tuple((1 << x)+(1 << y) for x, y in group))
        private.append(rank([[(1-sig[a+b])//2 for a in cube(m)] for b in cube(255 ^ m)], 3))
    # Two genuinely different bisections of the payload and two extra selector wires.
    margin = Counter()
    for cut in subsets(10, 5):
        sizes = [(cut & mask).bit_count() for mask in (15, 240, 51, 204)]
        margin[max(min(k, 4-k) for k in sizes)] += 1
    return tuple(private), histogram(worst), histogram(margin)


def compression():
    levels = Counter()
    for v in vectors(2, 4):
        n = sum(sum(x*y for x, y in zip(v, c, strict=True))**2 % 3 for c in vectors(3, 4))
        check("ternary square", Q(3*n, 2*81), int(any(v)))
        levels[n] += 1
    return histogram(levels)


def one_box():
    # X,Y,W have two bits each. Bad bucket sees one bit of W. Good bucket varies freely with W.
    chi = signs(6, CUBIC)
    good = {}
    bad = {}
    for i, j, k in vectors(4, 3):
        good[i, j, k] = int((i == k and j != k) or (j ^ k) == 1)
        bad[i, j, k] = int((i+j+k) % 2 == 0 and i != j)
    for k in range(4):
        check("message", tuple(bad[i, j, k] for i, j in vectors(4, 2)),
              tuple(bad[i, j, k % 2] for i, j in vectors(4, 2)))

    stats = []
    for color in range(2):
        values = (color, color+2)
        f = {(i, j, k): chi[i+4*j+16*k]*(1-good[i, j, k]) for i, j, k in vectors(4, 3)}
        lhs = Q(sum(f[i, j, k]*(1-bad[i, j, k]) for i, j in vectors(4, 2) for k in values), 32)
        rhs = Q(sum(sum(f[i, j, k] for k in values)**2 for i, j in vectors(4, 2)), 64)
        corners = tuple(sum(chi[i+4*j+16*u]*chi[i+4*j+16*v] *
                            (1-int(good[i, j, u] or good[i, j, v])) for i, j in vectors(4, 2))
                        for u, v in product(values, repeat=2))
        check("corner identity", rhs, Q(sum(corners), 64))
        square = lhs*lhs
        check("Cauchy cost", square, (Q(25, 256), Q(1, 64))[color])
        check("Cauchy bound", square <= rhs, True)
        stats.append((lhs, rhs, corners))
    return tuple(stats)


def thinning():
    n, h = 8, 3
    edges = tuple((1 << i) | (1 << ((i+1) % n)) for i in range(n))
    sig = signs(n, edges)
    hist = Counter()
    for x, y in combinations(subsets(n, h), 2):
        live = x | y
        check("union size", live.bit_count()+(x & y).bit_count(), 2*h)
        if x & y:
            continue
        cross = tuple(e for e in edges if e & live == e and e & x and e & y)
        matches = tuple(C for k in range(4) for C in combinations(cross, k)
                        if len({u for e in C for u in bits(e)}) == 2*k)
        a = max(map(len, matches))
        cover = next(sum(C) for C in matches if len(C) == a)
        check("cover", all(e & cover for e in cross), True)
        r = rank([[(1-sig[i+j])//2 for j in cube(y)] for i in cube(x)], 3)
        check("pinned rank", r <= 2*2**(2*a), True)
        hist[a] += 1
    # Actual inclusion probability for two prescribed disjoint edges, counting both orders.
    pairs = tuple((x, y) for x, y in product(subsets(n, h), repeat=2) if not (x & y))
    exact = Q(sum(all((e & x).bit_count() == (e & y).bit_count() == 1 for e in (3, 12))
                  for x, y in pairs), len(pairs))
    check("ordered matching probability", exact, Q(4*6**2, 8*7*6*5))
    return histogram(hist), exact, len(pairs)


def overlays():
    # Full width-three tail, then the actual density prescribed in the report.
    theta = []
    for rho in (Q(1, 16), Q(1, 48)):
        ratio = 2*rho/(1-rho)
        tail = sum(comb(3, i)*ratio**i for i in range(2, 4))
        check("exact tail", tail, (1+ratio)**3-1-3*ratio)
        check("width hypothesis", tail < 1, True)
        theta.append((rho, ratio, tail, 1/(1-tail)))
    hits = Counter()
    for x, y, z, w in vectors(2, 4):
        cross = (x & z) | (y & w)
        hits[x+y+z+w, cross] += 1
        check("planar crossing", bool(x or y or z or w or cross), bool(x or y or z or w))
    return tuple(theta), histogram(hits)


def powers():
    # Rates at epsilon = 1/2, and the bounded-width example with kappa = 0.
    delta = Q(1, 200)
    out = []
    for d, h in ((0, Q(1)), (1, Q(1)), (2, Q(1)), (0, Q(4, 5)), (0, Q(4, 7))):
        a = h/(2*(1+2**d))
        check("correlation boundary", (h/2-a)/(2**d), a)
        out.append((a, delta*a/(1+2*delta+delta*a)))
    check("matching boundary", 2*Q(4, 7)-1, Q(1, 7))
    check("matrix exponent", 1/(2+Q(1, 2)+2*Q(1, 8)), Q(4, 11))
    return tuple(out)


def compute():
    return {
        "lookup": lookup_test(), "budget": budget_test(),
        "graph": tuple(graph_samples(p) for p in (2, 3)),
        "adaptive": adaptive(), "menu": menu_test(), "tail": envelope(),
        "lifts": lifts(), "alternating": alt_envelope(),
        "stars": stars(), "dominance": switches(),
        "quadratic": derivatives(8, 3, QUADRATIC, 2), "cuts": cuts(),
        "multiplex": multiplex(), "ternary": compression(),
        "cubic": derivatives(6, 2, CUBIC, 3), "box": one_box(),
        "matching": thinning(), "overlay": overlays(), "powers": powers()
    }


EXPECTED = {
    "lookup": ((296, 168, 72, 0), Q(29, 90), (0, Q(3, 10), Q(1, 5), 0, Q(3, 10), Q(3, 10)), 64),
    "budget": (24, ((0, 8), (1, 32), (2, 24)), ((30, 88), (31, 28), (32, -32))),
    "graph": ((42, 168, Q(11, 32)), (624, 5616, Q(35, 243))),
    "adaptive": (((0, 1), 2, (4, 4), 16), ((0, 1, 2), 3, (2, 4, 2), 24),
                 ((0, 1, 2, 3), 4, (1, 3, 3, 1), 32)),
    "menu": (390, (134651881925969848766, 6280273617641006791507312925758,
                   358769868712887848375334693179428556302714310),
             (((0, 0), 144), ((0, 1), 24), ((1, 0), 24), ((1, 1), 266),
              ((1, 2), 4), ((2, 1), 4), ((2, 2), 45), ((3, 3), 1))),
    "tail": (Q(99, 100), Q(4, 3), Q(1, 100), (Q(103, 300), 0), Q(-13, 450),
             ((301, Q(-901, 30000), Q(-73, 150)), (1201, Q(-1167, 40000), Q(-73, 150)))),
    "lifts": ((((0, 0, 0, 1), 448), ((2, 0, 0, 0), 420), ((2, 0, 0, 4), 140),
               ((2, 2, 0, 1), 140), ((2, 2, 1, 1), 420), ((4, 0, 0, 0), 15),
               ((4, 0, 0, 16), 1), ((4, 4, 0, 1), 1), ((4, 4, 1, 1), 15)),
              ((1, 3808), (2, 8400), (4, 3710), (8, 435), (16, 31))),
    "alternating": (Q(1, 1000), Q(23, 20), Q(18, 125), Q(-2, 1875), 5950),
    "stars": ((((0, 1, 1, 1), (1, 0, 1, 0), (2, 4, 1, 4), (3, 3, 1, 3), (4, 2, 1, 2)),
               ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3), (4, 4, 4, 4)),
               ((0, 0, 0, 0), (1, 4, 1, 0), (2, 3, 2, 0), (3, 2, 3, 0), (4, 1, 4, 0))),
              ((0, 65), (1, 45), (2, 15)), ((0, 1), (1, 5), (2, 2))),
    "dominance": ((1, 0, 0, 0), (1, 1), 1,
                  (((0, 0), 12), ((0, 1), 10), ((0, 2), 10),
                   ((1, 0), 12), ((1, 1), 10), ((1, 2), 10))),
    "quadratic": (((2, 120), (3, 160)), 1120, 0),
    "cuts": (((2, 2520), (3, 2240), (4, 140)),
             (((0, 0, 1), 2), ((0, 1, 0), 2), ((1, 0, 0), 2), ((1, 1, 1), 2))),
    "multiplex": ((2,)*7, ((2, 56), (3, 448), (4, 420)), ((1, 32), (2, 220))),
    "ternary": ((0, 1), (54, 15)),
    "cubic": (((1, 63), (2, 72)), 540, 20),
    "box": ((Q(5, 16), Q(3, 8), (10, 2, 2, 10)), (Q(-1, 8), Q(5, 16), (10, 0, 0, 10))),
    "matching": (((0, 4), (1, 56), (2, 156), (3, 64)), Q(3, 35), 560),
    "overlay": (((Q(1, 16), Q(2, 15), Q(188, 3375), Q(3375, 3187)),
                 (Q(1, 48), Q(2, 47), Q(572, 103823), Q(103823, 103251))),
                (((0, 0), 1), ((1, 0), 4), ((2, 0), 4), ((2, 1), 2), ((3, 1), 4), ((4, 1), 1))),
    "powers": ((Q(1, 4), Q(1, 809)), (Q(1, 6), Q(1, 1213)), (Q(1, 10), Q(1, 2021)),
               (Q(1, 5), Q(1, 1011)), (Q(1, 7), Q(1, 1415))),
}


def changes(record, path=()):
    if isinstance(record, tuple):
        for i, value in enumerate(record):
            for loc, other in changes(value, path+(i,)):
                yield loc, record[:i]+(other,)+record[i+1:]
    else:
        yield path, record+1


def data_checks():
    witness = compute()
    obligations = {k: (lambda w, key=k: w[key] == EXPECTED[key]) for k in EXPECTED}
    mutations = {}
    for k, record in witness.items():
        for where, damaged in changes(record):
            label = k + "." + ".".join(map(str, where))
            mutations[label] = (k, {**witness, k: damaged})
    return witness, obligations, mutations


def main():
    w, tests, mutations = data_checks()
    check("obligation names", tuple(w), tuple(tests))
    for k, test in tests.items():
        check(k, test(w), True)
    for label, (name, candidate) in mutations.items():
        check(label, tests[name](candidate), False)
    print("69X | exact finite checks |", len(tests), "records |", len(mutations), "coordinates")
    print("1 lookup misses", w["lookup"][0], "graph samples", w["graph"])
    print("2 dictionary sizes", tuple(z[1] for z in w["adaptive"]), "rows", w["menu"][0],
          "tail exponent", w["tail"][4])
    print("2 updated kernel sizes", w["lifts"][1], "tail exponent", w["alternating"][3])
    print("3 satisfied centers", w["stars"][1], "binary margin", w["dominance"][2])
    print("4 quadratic ranks", w["quadratic"][0], "selector worst cuts", w["multiplex"][1])
    print("5 cubic ranks", w["cubic"][0], "corner sums", tuple(z[2] for z in w["box"]))
    print("6 cycle matchings", w["matching"][0], "width tails", tuple(str(z[2]) for z in w["overlay"][0]))


if __name__ == "__main__":
    main()
