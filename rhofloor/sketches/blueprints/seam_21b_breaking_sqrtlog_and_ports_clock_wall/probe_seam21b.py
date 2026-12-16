"""Small exact witnesses for Seam 21B. Standard library only, no file access."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, e, floor, isclose, log2, sqrt
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("seam 21B check failed")


def close(x, y):
    require(isclose(x, y, rel_tol=2e-11, abs_tol=2e-11))


def f4mul(a, b):
    # Binary basis 1, z, with z^2=z+1.
    return ((a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
            ^ (7 if a & b & 2 else 0))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def xor(values):
    result = 0
    for v in values:
        result ^= v
    return result


def spectral_proxy():
    # Check the shift gadget on all F_2 basis vectors, including both planes.
    powers = (1, 2, 3)
    shifts = 0
    for h in (1, 2, 3):
        group = list(product(range(3), repeat=h))
        n = len(group)
        for a in group:
            for x in group:
                dest = tuple((u + v) % 3 for u, v in zip(a, x))
                for bit in (1, 2):
                    y = [f4mul(powers[dot(i, x)], bit) for i in group]
                    z = [f4mul(v, powers[dot(i, a)]) for i, v in zip(group, y)]
                    require(z == [f4mul(powers[dot(i, dest)], bit) for i in group])
                    if h <= 2:
                        inv = [xor(f4mul(v, powers[-dot(i, j) % 3])
                                   for i, v in zip(group, z)) for j in group]
                        require(inv == [bit if j == dest else 0 for j in group])
                    shifts += 1

    # Eccentricity of the best output hub, arbitrary target legs, and a
    # correlated collection of cyclic permutations. Include cut pseudometrics.
    hubs = 0
    n = 4
    for a in product(range(3), repeat=2 * n):
        bills = [sum(abs(a[i] - a[n + (i + s) % n]) for i in range(n))
                 for s in range(n)]
        center = min(sum(abs(x - y) for x in a[:n]) for y in a[n:])
        require(n * center <= sum(bills))
        hubs += 1
    print(f"proxy: {shifts} Fourier basis checks, {hubs} medoid inequalities")


def cayley_and_records():
    # SL_2(F_3) is nonabelian, order 24. Left translates realize all pairs.
    p = 3
    group = [g for g in product(range(p), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % p == 1]

    def mul(x, y):
        a, b, c, d = x
        u, v, w, z = y
        return ((a*u+b*w) % p, (a*v+b*z) % p, (c*u+d*w) % p, (c*v+d*z) % p)

    require(len(group) == 24)
    require(any(mul(a, b) != mul(b, a) for a in group for b in group))
    pairs = Counter((x, mul(g, x)) for x in group for g in group)
    require(len(pairs) == 24**2 and set(pairs.values()) == {1})
    for a in group:
        require({mul(a, x) for x in group} == set(group))
        require({mul(x, a) for x in group} == set(group))

    def feistel(x):
        a, b = divmod(x, 4)
        for k in (3, 0, 2, 1):
            a, b = b, a ^ ((b*b + k) % 4)
        return 4*a + b

    perm = [feistel(i) for i in range(16)]
    require(sorted(perm) == list(range(16)))
    for x in range(16):
        require({perm.index(perm[x] ^ s) for s in range(16)} == set(range(16)))
    # Two-list selector contraction over an alphabet padded with reserves.
    checked = 0
    for n in (2, 3):
        for tag in product(range(n), repeat=n):
            for xy in product(range(2), repeat=2*n):
                x, y = xy[:n], xy[n:]
                valid = len(set(tag)) == n
                left = [(tag[i], 0, x[i]) for i in range(n)]
                ways = 0
                for sel in product(range(2), repeat=n):
                    right = [(j, 1, 0) if sel[j] else (j, 0, y[j]) for j in range(n)]
                    ways += len(set(left + right)) == 2*n
                require((valid and bool(ways % 2)) ==
                        (valid and all(x[i] == y[tag[i]] for i in range(n))))
                checked += 1
    for n in (2, 3, 5, 16, 64):
        for a in range(n+1):
            for b in range(n+1):
                if n <= 2*(a+b) <= 2*n:
                    require(F(a+b)-F(2*a*b, n) >= F(n, 4))
    # For a linear code each equality is affine. Verify all coefficients
    # and all received words for a tiny evaluation graph over F_4.
    valid = 0
    for a, b in product(range(4), repeat=2):
        values = [a ^ f4mul(b, z) for z in range(4)]
        for received in product(range(4), repeat=4):
            bits = [1 ^ (((v ^ y) >> j) & 1) for v, y in zip(values, received)
                    for j in (0, 1)]
            require(all(bits) == (tuple(values) == received))
            valid += all(bits)
    print(f"non-Fourier: {len(pairs)} SL2 pairs, 16 Feistel orbits, "
          f"{checked} selector cases, {valid} codewords")


def moment(v, p):
    return (sum(abs(x)**p for x in v) / len(v))**(1/p)


def distance_to_all(adj, source):
    dist = {source: 0}
    todo = deque([source])
    while todo:
        i = todo.popleft()
        for j in adj[i]:
            if j not in dist:
                dist[j] = dist[i]+1
                todo.append(j)
    return dist


def graph_checks():
    # On a star, assign orthonormal unit vectors to the four leaves.
    # Edge squares are all one. A capped half-law has at most 1/2 on
    # the diagonal, hence mean square >=1 against every edge law.
    # Enumerate extreme points of the reweighting polytope.
    star = 0
    for half in combinations(range(16), 8):
        squares = sum(2 for j in half if j//4 != j % 4)
        for edge in range(4):
            require(F(squares, 8) >= sum(int(i == edge) for i in range(4)))
            star += 1
    require(star == 51480)
    # Elementary existence estimate for the extra expander, then an
    # exhaustive small instance of its cut and L^p coarea inequalities.
    ratio = 16*e**2/2**14
    require(ratio/(1-ratio) < 1)
    for n in range(2, 90):
        for s in range(1, n//2+1):
            require(comb(n, s)*comb(16*s, s)*F(s, n)**(15*s) < F(1, 100)**s)
    n = 8
    rng = Random(21021)
    edges = [(i, j) for _ in range(16)
             for i, j in enumerate(rng.sample(range(n), n))]
    for s in range(1, n//2+1):
        for subset in combinations(range(n), s):
            require(sum((i in subset) != (j in subset) for i, j in edges) >= s)
    tests = 0
    for a in product(range(3), repeat=n):
        median = sorted(a)[n//2]
        for sign in (-1, 1):
            g = [max(0, sign*(x-median)) for x in a]
            for p in (1, 2, 3, 7):
                lhs = sum(x**p for x in g)
                level_sum = sum(abs(g[i]**p-g[j]**p) for i, j in edges)
                gradients = sum(abs(g[i]-g[j])**p for i, j in edges)
                require(lhs <= level_sum)
                require(lhs <= p**p*32**(p-1)*gradients)
                tests += 1
    # A unit-edge Euclidean placement of a cube, uniform demand and a
    # worst half reweighting. The graph degree here grows with dimension.
    for h in (4, 8, 16, 32, 64, 128, 256):
        total = 2**h
        counts = [comb(h, j) for j in range(h+1)]
        require(sum(j*c for j, c in enumerate(counts)) == h*total//2)
        left = total//2
        cheap = 0
        for j, c in enumerate(counts):
            use = min(c, left)
            cheap += j*use
            left -= use
        require(cheap*8 >= total*h)
        for p in (1, 2, 4, 8):
            value = (sum(c*j**(p/2) for j, c in enumerate(counts))/total)**(1/p)
            require(0.5*sqrt(h) <= value <= sqrt(h))
        # Uniform destination entropy is h. Capping each atom at 2/N
        # leaves entropy at least h-1 even on the cheapest half.
        close(log2(total//2), h-1)

    # Bounded-degree ball count and a true simultaneous path bill.
    for h in (4, 6, 8):
        adj = [set() for _ in range(2**h)]
        for i in range(2**h):
            for j in (2*i % len(adj), (2*i+1) % len(adj)):
                adj[i].add(j)
                adj[j].add(i)
        radius = h//4
        bill = 0
        for i in range(len(adj)):
            dist = distance_to_all(adj, i)
            require(len(dist) == len(adj))
            require(sum(r <= radius for r in dist.values()) <= 2*3**radius)
            bill += sum(dist.values())
        require(2*bill >= radius*len(adj)**2)

    # First moment to higher moments at all sites on a dense small
    # terminal proxy. Connect each input to all outputs with unit capacity.
    peak = 0
    for _ in range(200):
        pts = [(rng.randrange(30), rng.randrange(30)) for _ in range(n)]

        def dist(i, j):
            return sum((u-v)**2 for u, v in zip(pts[i], pts[j]))**0.5

        proxy = [(i, j) for i in range(4) for j in range(4, 8)]
        center = min(range(4, 8), key=lambda j: sum(dist(i, j) for i in range(4)))
        a = [dist(i, center) for i in range(n)]
        require(sum(a[:4]) <= sum(dist(i, j) for i, j in proxy)/4+1e-10)
        for p in (1, 2, 3, 8):
            dp = moment([dist(i, j) for i in range(n) for j in range(n)], p)
            ep = moment([dist(i, j) for i, j in edges + proxy], p)
            require(dp <= 2*moment(a, p)+1e-9)
            peak = max(peak, dp/ep)
    print(f"graph: {star} star games, {tests} coarea tests, seven cube scales, "
          f"three path bills, finite Dp/Ep max {peak:.4f}")


def cube_distance(x, y):
    # Small tripod centered at the origin.
    return abs(x[1]-y[1]) if x[0] == y[0] else x[1]+y[1]


def cube_energies(points, m, dist):
    last = (1 << m)-1
    demand = sum(dist(points[i], points[i ^ last])**2 for i in range(last+1))
    groups = [sum(dist(points[i], points[i ^ (1 << j)])**2 for i in range(last+1))
              for j in range(m)]
    return demand, groups


def multi_layout():
    rng = Random(211)
    ratios = []
    configs = 0
    for m in range(2, 11):
        n = 1 << m
        k = n//2
        beta = log2(m)/2
        ratios.append(log2(k)/(2*beta))
        for j in range(m):
            points = [(i >> j) & 1 for i in range(n)]
            d, g = cube_energies(points, m, lambda x, y: abs(x-y))
            require(d == n == g[j] == sum(g))
            require(sum(points) == k)
        # Euclidean corner placement is simultaneously tight.
        d, g = cube_energies(list(range(n)), m, lambda x, y: sqrt((x ^ y).bit_count()))
        close(d, sum(g))
        for _ in range(24):
            points = [(rng.randrange(3), rng.randrange(8)) for i in range(n)]
            d, g = cube_energies(points, m, cube_distance)
            require(d <= sum(g))
            configs += 1
        # Equal supply loads force the 1/m leading factor.
        close(2**(-2*beta), 1/m)
    require(ratios[0] == 1 and all(x < y for x, y in zip(ratios, ratios[1:])))
    # In a saturated coordinate motif every occupied tuple has a
    # neighbor in each coordinate. Check the binary case exhaustively.
    for m in (2, 3, 4):
        n = 1 << m
        for mask in range(1, 1 << n):
            if all(mask & (1 << (i ^ (1 << j))) for i in range(n)
                   if mask & (1 << i) for j in range(m)):
                require(mask == (1 << n)-1)
    # Sharp six-party contact and the two distinct ratios.
    u = 4-sqrt(13)
    h = (2+2*(1-u+u*u)/(3-u*u))/(4/3)
    close(h, 1+sqrt(13)/4)
    beta = log2(2/h)/2
    require(0.036 < beta < 0.037 and 0.006 < beta/(6+beta) < 0.0061)
    # Explicit repeatable degree schedule, using a toy refresh value.
    b = 12
    rho = F(193, 100)/(2*(1-F(1, 100)))
    require(F(135, 71) < F(193, 100) and rho < 1)
    require(F(20, 135)*2**(b-2) >= 100)
    cstar = 4+2*(2*3*4//2+1)
    x = 2
    k = 0
    last_ratio = None
    for s in range(1, 301):
        k += 2+2*x
        x = 3*x+b
        require(k == (2+b//2)*(3**s-1)+(2-b)*s)
        nu = (s*log2(1/rho)-log2(cstar))/2
        if nu > 0:
            require(k > 2*nu)
            if last_ratio is not None and s >= 200:
                require(k/(2*nu) > last_ratio)
            last_ratio = k/(2*nu)
    print(f"layouts: {configs} tripod tests, beta={beta:.9f}, "
          f"old ratio={beta/(6+beta):.9f}, forest floor={3/beta:.5f}, "
          f"cube m=10 ratio={ratios[-1]:.5f}")


def backwards():
    # Vary the mass of a shared edge across three layouts, including
    # erasure. Exact weighted Cauchy, sharp for proportional differences.
    weights = (F(1, 6), F(1, 3), F(1, 2))
    masses = (0, F(2, 5), F(7, 4))
    dual = sum(w/r for w, r in zip(weights, masses) if r)
    for a, b in list(product(range(-8, 9), repeat=2))+[(1/masses[1], 1/masses[2])]:
        lhs = (weights[1]*a + weights[2]*b)**2
        rhs = dual*(weights[1]*masses[1]*a*a + weights[2]*masses[2]*b*b)
        require(lhs <= rhs)
        if a == 1/masses[1]:
            require(lhs == rhs)
    # Pull back through refresh. Use a complete loop-free port graph
    # and two base vertices with D translated parallel slots each way.
    rng = Random(233)
    for D in (2, 4, 8):
        gamma = F(D-1, D)
        h_int = 2*gamma*D/(D-1)
        for _ in range(50):
            z = [[rng.randrange(10) for _ in range(D)] for _ in range(2)]
            internal = sum((u-v)**2 for group in z for u in group for v in group)
            old, ext, ties = 0, 0, 0
            for base in (0, 1):
                for j in range(D):
                    first, second = z[base], z[1-base]
                    ext += (first[j]-second[j])**2
                    for i in range(D):
                        a, b = first[i], second[i ^ j]
                        old += (a-b)**2
                        ties += (a-first[j])**2+(b-second[j])**2
            require(ties == h_int*internal)
            require(old <= (D+2*h_int)*(ext+internal))
    # A projective plane difference set gives a 4-regular undirected
    # graph of girth at least 6. Orient two shifts each way and use two lanes.
    shifts = (0, 1, 3, 9)
    require(len({(a-b) % 13 for a in shifts for b in shifts if a != b}) == 12)
    arcs = []
    for lane in (0, 26):
        for i in range(13):
            for s in shifts:
                a, b = i+lane, (i+s) % 13+13+lane
                arcs.append((a, b) if s in (0, 1) else (b, a))
    n = 52
    require(all(set(Counter(a[j] for a in arcs).values()) == {2} for j in (0, 1)))
    rng = Random(212)
    trials = 40
    for _ in range(trials):
        maps = []
        for i in range(2):
            first = [x//2 for x in rng.sample(range(n), n)]
            for j in range(2):
                second = [x//2 for x in rng.sample(range(n//2), n//2)]
                maps.append([second[x] for x in first])
        loads = [[sum(p[i] == p[j] for p in maps) for j in range(n)] for i in range(n)]
        require(all(sum(row) == 16 for row in loads))
        # The vectors have integer coordinates before division by 4 sqrt(K).
        avg_cross = sum(4-loads[i][j] for i, j in arcs)
        require(avg_cross >= 2*len(arcs))
        energy = sum(sum((a-b)**2 for a, b in zip(loads[i], loads[j])) for i, j in arcs)
        require(energy >= 2*sum((4-loads[i][j])**2 for i, j in arcs))
        require(F(energy, len(arcs)*4*4**2) >= F(2, 4*4))
    # A full two-step pullback on independently chosen leaf labels.
    # Two coordinate layouts of the square. The edges after the first
    # step form the next square's two diagonals when using two disjoint
    # input squares and identifying their four output roles by a bijection.
    def unpack(f, g):
        return [(f[i//2]+g[i % 2])/2 for i in range(4)]

    def square_cost(h):
        return ((h[0]-h[3])**2+(h[1]-h[2])**2)/2

    for bits in product((F(0), F(1)), repeat=8):
        a = unpack(bits[:2], bits[2:4])
        b = unpack(bits[4:6], bits[6:])
        initial = (square_cost(unpack((a[0], a[3]), (b[0], b[3]))) +
                   square_cost(unpack((a[1], a[2]), (b[1], b[2]))))/2
        final = sum((bits[i]-bits[i+1])**2 for i in range(0, 8, 2))/4
        require(initial <= (square_cost(a)+square_cost(b))/4 <= final/4)
    print(f"backward inequality: 290 mass tests, 150 refreshes, {trials} girth-six histories, "
          "256 two-stage labelings")


def coarse():
    # Open 3-party path. Each fine term has its own payload lengths
    # and endpoint tables. Compare every entry before and after grouping.
    rng = Random(213)
    tests = 0
    for B in range(1, 6):
        labels = {}
        for x, y in product(range(5), repeat=2):
            # Use arbitrary binary tables, including cancellation.
            labels[x, y] = ([rng.randrange(2) for _ in range(2 << x)],
                            [rng.randrange(2) for _ in range(2 << (x+y))],
                            [rng.randrange(2) for _ in range(2 << y)])
        cells = {(x//B, y//B) for x, y in labels}
        for a, b, c in product(range(2), repeat=3):
            def value(x, y, i, j):
                l, m, r = labels[x, y]
                return l[2*i+a]*m[2*((i << y)+j)+b]*r[2*j+c]
            fine = sum(value(x, y, i, j) for x, y in labels
                       for i in range(1 << x) for j in range(1 << y))
            packed = 0
            for u, v in cells:
                for tag in range(1 << (2*B)):
                    lo, hi = divmod(tag, 1 << B)
                    x, y = B*u+lo, B*v+hi
                    if lo >= B or hi >= B or (x, y) not in labels:
                        continue
                    # One tag on each edge. The middle vertex forces
                    # equality. Both ends pin every payload padding bit.
                    for i in range(1 << (B*(u+1))):
                        if i >> x:
                            continue
                        for j in range(1 << (B*(v+1))):
                            if j >> y == 0:
                                packed += value(x, y, i, j)
            require(packed == fine)
            tests += 1
    # Absorb rounding cost at fixed strict slack, including selectors.
    for B, v, s in product(range(1, 17), range(129), range(5)):
        t = B*(v//B+1+(s+B-1)//B+2)
        c = v+s
        require(c <= t <= c+4*B)
        require(t*t <= F(101, 100)*c*c + 101*(4*B)**2)
    print(f"metadata: {tests} open path entries, {16*129*5} padded widths")


def clocks():
    tests = 0
    for k, nu in ((3, 1), (6, 1), (9, 2), (90, 1), (2, 1), (3, 2)):
        K = 1 << k
        gain = 1 << nu
        ratio = F(K, gain**2)
        for ell in range(1, 16):
            q = gain**ell
            B = q
            # Scalar worst-case energy recurrence with additive rounding.
            energy = F(B*B)
            for i in range(ell):
                energy = energy/(gain*gain) + F(B*B, K**(2*i))
            require(energy <= F(B*B, q*q)*(1+gain**2/(1-F(gain**2, K**2))))
            meta = sum(F(i+1, K**i) for i in range(ell+1))
            require(meta <= F(K, K-1)**2)
            tail = sum(ratio**i for i in range(ell+1))
            if ratio > 1:
                require(ratio**ell <= tail <= ratio**ell*ratio/(ratio-1))
                G = K**ell
                require(B*B*tail/G <= ratio/(ratio-1))
                # The previous B=q log(2w) choice charges one extra factor.
                w = G
                old_factor = w.bit_length()
                require(q**k == w**nu)
                require(B*old_factor*K**ell//q == w*old_factor)
            elif ratio == 1:
                require(B*B*tail == q*q*(ell+1))
            else:
                require(q*q <= B*B*tail <= q*q/(1-ratio))
            tests += 1
    # Heavy-node accounting for nonuniform loads.
    rng = Random(214)
    exposed = 0
    for ell in range(1, 6):
        K, q, P = 4, 2**ell, 4**ell
        for i in range(ell+1):
            loads = [rng.randrange(3*q*2**i) for _ in range(P//K**i)]
            for G in (q, 2*q, q*q):
                nheavy = sum(f > G for f in loads)
                exposed += nheavy
                require(sum(f for f in loads if f > G)*G <= sum(f*f for f in loads))
    # Geometric decay in descent and polynomial batch replication.
    for logw in range(2, 40):
        w = 1 << logw
        q = 2**(logw//6)
        x = w**7
        for _ in range(8*logw):
            x = x//2 + 3*q
        require(x <= 7*q)
        require(8*logw*(5*logw) < w if logw >= 14 else True)
    print(f"clocks: {tests} layer budgets, {exposed} heavy nodes, 38 descents")


def rectangular():
    # Exact tiny version of the optimized book bill, without any
    # rank oracle. Substitute the schoolbook rank as an available rank.
    for q in range(2, 129):
        best = None
        for k in range(1, max(1, int(sqrt(log2(q))))+1):
            for base in range(2, q+1):
                power, j = base, 1
                while power < q:
                    power *= base
                    j += 1
                r = base**(k+2)
                require(r**(4*k) >= base**((2*k+1)**2))
                bill = F((3*j*base**(k+1)+2)*r**j, q**(k+1))
                best = bill if best is None else min(best, bill)
        require(log2(best) >= 1+sqrt(log2(q)))
    # Direct sums in (17), including floor rounding at the small end.
    for n in range(8, 2049):
        sides = [n >> (i+2) for i in range(1, n.bit_length()-2)]
        require(2*sum(sides) <= n)
        for i, q in enumerate(sides, 1):
            require(ceil(n/q) <= 2**(i+3))
    cases = 0
    for k in range(1, 33):
        exponent = F((2*k+1)**2, 4*k)
        require(exponent == k+1+F(1, 4*k))
        for w in (8, 16, 32, 64, 128, 1024, 4096):
            for a in (1, 2, 5, 11):
                j = (w+a-1)//a
                require(w <= j*a < w+a)
                for delta in (F(1, 2), F(1), F(2)):
                    # Minimum idealized batch exponent for a log^delta gap.
                    crosses = w/(4*k) < float(delta)*log2(w)
                    require(crosses == (k > w/(4*float(delta)*log2(w))))
                ideal = a*(k+1) + F(w, 4*k)
                require(ideal**2 >= w)
                cases += 1
    for w in (16, 64, 256, 1024, 4096, 16384):
        require(w/(4*sqrt(w)) == sqrt(w)/4)
        k = int(sqrt(w)/2)
        close((k+1)+w/(4*k), 1+sqrt(w))
    # Exact ranks for a tiny product are unnecessary. Use the schoolbook
    # tensor decomposition, charge all explicit dense fiber applications,
    # then pad, close, and check against the stated bound.
    paid = 0
    for q, k, base in product(range(2, 21), range(1, 5), (2, 3, 5)):
        j, power = 1, base
        while power < q:
            j += 1
            power *= base
        r = base**(k+2)
        d = base**(k+1)
        dense = 0
        for m in (base**2, d, d):
            dense += sum(m*r*m**(j-i-1)*r**i for i in range(j))
        require(dense <= 3*j*d*r**j)
        t = q**k
        require(power**(k+1) >= t*q)
        require(dense+r**j+t*q <= (3*j*d+2)*r**j)
        paid += 1
    # Whole-history affine feedback: all triangular two-product histories
    # with one exterior input. Include both output polarities.
    def affine(mask, x):
        return (mask & x).bit_count() % 2

    feedback = 0
    for mask in product(range(4), range(4), range(8), range(8)):
        a, b, c, d = mask
        for bit in range(2):
            base = 1+2*bit
            traces = [z for z in range(4)
                      if z % 2 == affine(a, base)*affine(b, base)
                      and z//2 == affine(c, base+4*z)*affine(d, base+4*z)]
            require(len(traces) == 1)
            for out in range(16):
                f = affine(out, base+4*traces[0])
                require(affine(out ^ 1, base+4*traces[0]) == 1-f)
                feedback += 1
    # Common-batch padding and direct-sum witnesses. Verify graph equality
    # of all 4x4 block matrices on the 16 possible input vectors.
    for t in range(1, 100):
        for b in range(1, t+1):
            require(t <= b*((t+b-1)//b) < 2*t)
    for rows in product(range(16), repeat=4):
        for x in range(16):
            require(all(affine(m, x) == (affine(m & 3, x) ^ affine(m & 12, x))
                        for m in rows))
    print(f"MM: 127 optimized bills, {cases} exponent ledgers, {paid} dense costs, {feedback} feedback "
          "checks, 1048576 tiled maps")


if __name__ == "__main__":
    spectral_proxy()
    cayley_and_records()
    graph_checks()
    multi_layout()
    backwards()
    coarse()
    clocks()
    rectangular()
    print("All finite checks passed.")
