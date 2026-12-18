#!/usr/bin/env python3
"""Finite exact checks for Seam 52W. No external modules or input files."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, prod


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


negatives = []


def reject(why, fn, *args):
    try:
        fn(*args)
    except RuntimeError as exc:
        need(str(exc) == why, "unexpected negative-control failure")
        negatives.append(why)
        return
    raise RuntimeError("accepted mutation " + why)


def has_cycle(p, q, length, cut):
    # A positive record goes from the q side to the p side.
    edges = [set() for _ in range(p + q)]
    for i in range(length):
        a, b = i % p, p + i % q
        if i < cut:
            a, b = b, a
        edges[b].add(a)
    live = set(range(p + q))
    while live:
        nxt = {u for u in live if edges[u] & live}
        if nxt == live:
            return True
        live = nxt
    return False


def first_width(p, q, cut):
    def small(t):
        need(1 <= t <= p, "small tail")
        ends = []
        for s in range(t):
            gap = next(k for k in range(1, p + 1) if (s + k * q) % p < t)
            ends.append(s + gap * q)
        return 1 + max(ends)

    if cut <= p:
        return small(cut)
    choices = [max(p + q, cut + p)]
    choices.extend(cut + r for r in range(1, p) if cut + r >= small(r))
    return min(choices)


def marginals(a, b, ps):
    for p in ps:
        need(Counter(i % p for i in a) == Counter(i % p for i in b), "marginal")


def cycle_dual(t, rate, potential):
    # Potential inequalities for the equal-prior minimum mean cycle.
    for i in range(12):
        u, v = i % 5, 5 + i % 7
        z = int(i >= t)
        need(1 - z + potential[u] - potential[v] >= rate, "cycle cost")
        need(z + potential[v] - potential[u] >= rate, "cycle cost")


def cycles():
    count = 0
    for p in range(2, 10):
        for q in range(p + 1, 15):
            if gcd(p, q) != 1:
                continue
            pos, neg = tuple(range(q, q + p)), tuple(range(p))
            marginals(pos, neg, (p, q))
            color = lambda i: (i % p, i % q == 0)
            need(Counter(map(color, pos)) != Counter(map(color, neg)), "mixed color")
            for t in range(1, 2 * (p + q) + 1):
                w = first_width(p, q, t)
                need(has_cycle(p, q, w, t) and not has_cycle(p, q, w - 1, t),
                     "first width")
                if t <= p + q:
                    gap = sum(i >= t for i in pos) - sum(i >= t for i in neg)
                    need(gap == min(t, p, p + q - t), "threshold profile")
                count += 1
    a, b = [10, 8, 11, 9, 7], [3, 1, 4, 2, 0]
    marginals(a, b, (5, 7))
    need(F(sum(i < 2 for i in a) + sum(i >= 2 for i in b), 10) == F(3, 10),
         "cycle primal")
    rate = F(3, 10)
    h = [F(0)] * 12
    for _ in range(12):
        for i in range(12):
            u, v = i % 5, 5 + i % 7
            z = int(i >= 2)
            h[v] = min(h[v], h[u] + 1 - z - rate)
            h[u] = min(h[u], h[v] + z - rate)
    cycle_dual(2, rate, h)
    reject("cycle cost", cycle_dual, 2, rate + F(1, 100), h)
    reject("marginal", marginals, a, b[:-1] + [1], (5, 7))
    print("cycles", count, "first widths, (5,7) cost", rate,
          "widths", *(first_width(5, 7, t) for t in range(1, 8)))


def dot(a, b):
    need(len(a) == len(b), "dot shape")
    return sum(x * y for x, y in zip(a, b))


def verify_lp(rows, x, dual, conflict):
    need(all(dot(row[:-1], x) <= row[-1] for row in rows), "primal")
    need(min(dual) >= 0, "dual sign")
    need(tuple(dot(dual, col) for col in zip(*rows)) == (1, 0, 0, x[0]),
         "dual value")
    strict = rows + [(-1, 0, 0, -x[0])]
    need(min(conflict) >= 0 and conflict[-1] > 0, "strict sign")
    need(all(dot(conflict, col) == 0 for col in zip(*strict)), "Farkas")


def budget():
    peaks = []
    for d in (1, 2, 3, 4, 6, 10):
        rows = [(2, -1, -2, 0), (0, 1, 0, 2), (0, 0, d, d + 1)]
        x = (2 + F(1, d), 2, 1 + F(1, d))
        w = (F(1, 2), F(1, 2), F(1, d))
        z = w + (1,)
        verify_lp(rows, x, w, z)
        peaks.append(str(x[0]))
    reject("primal", verify_lp, [(2, 1, -2, 0)] + rows[1:], x, w, z)
    reject("dual sign", verify_lp, rows, x, (-w[0], *w[1:]), z)
    reject("dual value", verify_lp, rows, x, (1, *w[1:]), z)
    reject("strict sign", verify_lp, rows, x, w, w + (0,))
    reject("Farkas", verify_lp, rows, x, w, w + (2,))
    print("LP primal/dual and strict Farkas", *peaks)


def residue_rows(primes, d, b):
    points = list(product(range(b), repeat=d))
    for p in sorted(primes, reverse=True):
        bins = defaultdict(dict)
        for j, x in enumerate(points):
            bins[tuple(a % p for a in x)][j] = 1
        yield from bins.values()


def modular_rank(rows, p):
    basis = {}
    for row in rows:
        v = row.copy()
        while v:
            k = min(v)
            c = v[k]
            if k not in basis:
                inv = pow(c, -1, p)
                basis[k] = {j: a * inv % p for j, a in v.items()}
                break
            for j, a in basis[k].items():
                t = (v.get(j, 0) - c * a) % p
                if t:
                    v[j] = t
                else:
                    v.pop(j, None)
    return len(basis)


def rational_rank(rows):
    basis = {}
    for row in rows:
        v = row.copy()
        while v:
            j = min(v)
            if j not in basis:
                basis[j] = v
                break
            w = basis[j]
            a, c = w[j], v[j]
            v = {k: a*v.get(k, 0) - c*w.get(k, 0) for k in v.keys() | w.keys()}
            g = gcd(*v.values()) or 1
            v = {k: val // g for k, val in v.items() if val}
    return len(basis)


def signed_box(cells, primes):
    for p in primes:
        bins = Counter()
        for x, c in cells.items():
            bins[tuple(a % p for a in x)] += c
        need(all(t == 0 for t in bins.values()), "box kernel")


def tomography():
    ps = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    need(all(all(p % j for j in range(2, p)) for p in (*ps, 1009)), "primes")
    # Full column rank over a finite field certifies full rational column rank.
    # For side 6 check the extra ten dependencies by integer elimination.
    tests = [(ps[:3], 3, 6, 148), (ps[:6], 2, 14, 196), (ps, 3, 30, 27000)]
    for primes, d, b, expected in tests:
        observed = modular_rank(residue_rows(primes, d, b), 1009)
        upper = min(b**d, 1 + sum(p**d - 1 for p in primes))
        if b == 6:
            need(upper == 158, "common total")
            upper = rational_rank(residue_rows(primes, d, b))
        need(observed == expected == upper, "rank versus bound")
    cells = {tuple(i * p for i, p in zip(bits, ps)): (-1)**sum(bits)
             for bits in product((0, 1), repeat=3)}
    signed_box(cells, ps[:3])
    need(sum(c for x, c in cells.items() if x[0] + 6*x[1] + 36*x[2] >= 1) == -1,
         "packed threshold")
    reject("box kernel", signed_box, {**cells, (0, 0, 0): -1}, ps[:3])
    # Independent normal, two perpendicular rows, and pushforward on bins.
    v = (6, 10, 15)
    u, w = (5, -3, 0), (0, 3, -2)
    cross = (u[1]*w[2] - u[2]*w[1], u[2]*w[0] - u[0]*w[2], u[0]*w[1] - u[1]*w[0])
    need(cross == v and gcd(*v) == 1, "primitive normal")
    projected = Counter()
    for x, c in cells.items():
        projected[dot(x, u), dot(x, w)] += c
    signed_box(projected, ps[:3])
    big = prod(ps)
    need(all(big % p == 0 for p in ps) and 0 < big, "invisible coefficient")
    print("rational ranks 148/216 196/196 27000/27000, signed corners", len(cells))


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def correction(actual, baseline, weights, cap, sign=1):
    need((actual ^ baseline).bit_count() <= cap, "error cap")
    extra = sum(weights[i] for i in positions(actual & ~baseline))
    missing = sum(weights[i] for i in positions(baseline & ~actual))
    answer = sum(weights[i] for i in positions(baseline)) + extra - sign * missing
    need(answer == sum(weights[i] for i in positions(actual)), "correction direction")
    return answer


def local_bank():
    # Two small blocks suffice to check the truth table identities.
    # Large partitions in the theorem are needed for arbitrary paired pinnings.
    n, m, h, r = 12, 6, 4, 3
    words = range(1 << m)
    size = 1 << n
    bases, ties, exts = [[[0] * len(words) for _ in range(2)] for _ in range(3)]
    truth = set()
    gates = 0
    for side, pair, j, orient, s in product(range(2), range(32), range(r),
                                             range(2), (-2, 0, 2)):
        c = (pair * r + j) % h
        sigma = pair ^ (63 * orient)
        tau = (sigma * 17 + 5 * c + 3 * s + side) % 64
        mask = 1 << gates
        gates += 1
        ext = [m - 2*(x ^ tau).bit_count() for x in words]
        for x, e in enumerate(ext):
            if e >= 0:
                exts[side][x] |= mask
        tt = 0
        for x in words:
            d = m - 2*(x ^ sigma).bit_count()
            tag = x % h
            high = (d, tag) > (s, c)
            tied = (d, tag) == (s, c)
            if high:
                bases[side][x] |= mask
            if tied:
                ties[side][x] |= mask
            core = 4*n*h*(d - s) + 2*n*(tag - c)
            for y, e in enumerate(ext):
                yes = core + e >= 0
                need(yes == (high or (tied and e >= 0)), "lexicographic weights")
                if yes:
                    tt |= 1 << ((x << m | y) if side else (y << m | x))
        truth.add(tt)
    need(gates == len(truth) == 1152, "distinct dense gates")
    for j in range(n):
        low = sum(1 << x for x in range(size) if not x >> j & 1)
        need(all((f ^ (f >> (1 << j))) & low for f in truth), "essential input")
    weights = [
        [(-1 if (i + j) % 5 == 1 else 1) * ((1 << (90 + (i * (11 + 2*j)) % 157))
          + 2*(i + 11)**(3 + j) + 1) for i in range(gates)] for j in range(2)
    ]
    need(all(len(set(map(abs, w))) == gates and all(x % 2 for x in w)
             for w in weights), "dense odd weights")
    local = [[[sum(w[i] for i in positions(x)) for x in side]
              for side in bases] for w in weights]
    bias = [sum(w) // 2 for w in weights]
    actuals, error_counts, outputs = [], [], Counter()
    cap = 2 * 2 * (32 * r // h)
    for y, x in product(words, repeat=2):
        predicted = bases[0][x] | bases[1][y]
        positive = (ties[0][x] & exts[0][y]) | (ties[1][y] & exts[1][x])
        actual = predicted | positive
        actuals.append(actual)
        error_counts.append((predicted ^ actual).bit_count())
        bits = []
        for j, w in enumerate(weights):
            corrected = local[j][0][x] + local[j][1][y] + sum(w[i] for i in positions(positive))
            need(corrected == sum(w[i] for i in positions(actual)), "local words")
            bits.append(int(corrected >= bias[j]))
        outputs[tuple(bits)] += 1
    need(0 < max(error_counts) <= cap and len(outputs) == 4, "joint bank")
    lo = min((a ^ b).bit_count() for a, b in combinations(actuals, 2))
    need((lo, max(error_counts)) == (137, 68), "point separation")
    need([outputs[k] for k in sorted(outputs)] == [344, 1146, 923, 1683], "pair counts")
    for a, b in product(range(16), repeat=2):
        correction(a, b, [7, -5, 31, -41], 4)
    reject("error cap", correction, 5, 2, [2, 3, 7], 2)
    reject("correction direction", correction, 5, 2, [2, 3, 7], 3, -1)
    print("local bank", gates, "gates", comb(size, 2), "pairs min", lo,
          "max corrections", max(error_counts), "joint", *(outputs[k] for k in sorted(outputs)))


def clipped_decode(value, low, high, cap):
    # Use integer forward differences and the shifted elementary symmetric basis.
    result = {}
    for target in range(cap + 2):
        level = [int(min(s, cap + 1) == target) for s in range(low, high + 1)]
        total = 0
        for i in range(high - low + 1):
            shifted = 0
            for j in range(i + 1):
                k = i - j
                coeff = (-1)**k * comb(low + k - 1, k) if low else int(k == 0)
                shifted += coeff * comb(value, j)
            total += level[0] * shifted
            level = [b - a for a, b in zip(level, level[1:])]
        result[target] = total
    return result


def lift(v, t):
    return sum(comb(2*t-1, i) * v**i * (1-v)**(2*t-1-i) for i in range(t, 2*t))


def check_lift(fn):
    for p in (2, 3, 5, 7):
        for v, bit, t in product(range(-4, 5), (0, 1), range(2, 6)):
            need(fn(v*p + bit, t) % p**t == bit, "lift")


def primitive():
    intervals = 0
    for cap in (1, 3, 5):
        for lo in range(8):
            for hi in range(lo, 11):
                for s in range(lo, hi + 1):
                    out = clipped_decode(s, lo, hi, cap)
                    need(all(bit == int(j == min(s, cap + 1)) for j, bit in out.items()),
                         "clipping interval")
                    intervals += 1
    fake = clipped_decode(2, 0, 1, 1)[1]
    need(fake == 2 and lift(fake, 3) % 27 not in (0, 1), "odd prime fault")
    check_lift(lift)
    reject("lift", check_lift, lambda v, t: v)
    # A binary-plane product, reduced after recombination.
    rows = [[(i - 2*j)**3 % 125 for j in range(13)] for i in range(7)]
    cols = [[int((i*i + j) % 7 < 3) for j in range(13)] for i in range(8)]
    for row, col in product(rows, cols):
        y = sum((1 << t)*dot([c >> t & 1 for c in row], col) for t in range(7))
        need(y == dot(row, col), "bit planes")
    print("clipped intervals", intervals, "bad seed mod 27", lift(fake, 3) % 27)


def moments(signs, mask, scale, m0, r):
    a = sum(map(abs, signs))
    y = sum(signs)
    sample = [v for i, v in enumerate(signs) if mask >> i & 1]
    z, x = sum(map(abs, sample)), sum(sample)
    damp = F(2*m0-a, 2*m0)**(r*((m0+scale-1)//scale))
    value = damp * F((2*z-a)**(2*r) + (2*x-y)**(2*r), (2*scale)**r)
    return value, (a, y, z, x)


def decode_1d(ps, hist, low, side):
    # Sparse elimination over Q, with an augmented right column.
    basis = {}
    for p in ps:
        for r in range(p):
            v = [F(int((low+i) % p == r)) for i in range(side)] + [F(hist[p][r])]
            for i in range(side):
                if not v[i]:
                    continue
                if i in basis:
                    v = [a - v[i]*b for a, b in zip(v, basis[i])]
                else:
                    basis[i] = [x/v[i] for x in v]
                    break
            else:
                need(v[-1] == 0, "inconsistent slices")
    need(len(basis) == side, "unique slice")
    x = [F(0)] * side
    for i in reversed(range(side)):
        x[i] = basis[i][-1] - dot(basis[i][:-1], x)
    need(all(a >= 0 and a.denominator == 1 for a in x), "histogram signs")
    return x


def thinning():
    ps = (2, 3, 5)
    values = [tuple(((x >> (i % 4)) ^ (x >> ((i + 1) % 4)) ^ (i // 3)) % 2
                    * (-1 if i % 3 == 0 else 1) for i in range(8)) for x in range(16)]
    scores = []
    for mask in range(256):
        scores.append(sum(moments(v, mask, L, 8, 2)[0] for L in (2, 4, 8) for v in values))
    choice = min(range(256), key=scores.__getitem__)
    need(scores[choice] < sum(scores)/256 and scores[choice] > 0, "weighted seed")
    need((choice, scores[choice]) == (35, F(6832146315, 2147483648)), "moment minimum")
    stats = [moments(v, choice, 2, 8, 2)[1] for v in values]
    need(all(abs(2*x-y) <= 3 for a, y, z, x in stats), "sample window")
    # Filter by a genuinely varying independent word. A wrong prime slice
    # changes a total and must be rejected even for a consistent other prime.
    word = [(13*i % 23)-11 for i in range(16)]
    direct = sum(3*y + w >= 4 for (_, y, _, _), w in zip(stats, word))
    total = 0
    for sample in sorted({t[3] for t in stats}):
        low = 2*sample - 3
        for guess in range(low, low + 7):
            true = Counter(y for (_, y, _, x), w in zip(stats, word)
                           if x == sample and 3*guess + w >= 4)
            hist = {p: Counter({r: sum(c for y, c in true.items() if y % p == r)
                                for r in range(p)}) for p in ps}
            recovered = decode_1d(ps, hist, low, 7)
            need(recovered == [true[i] for i in range(low, low + 7)], "decoded slice")
            total += recovered[guess - low]
    need(total == direct and 0 < total < 16, "filtered hybrid")
    hist[3][0] += 1
    reject("inconsistent slices", decode_1d, ps, hist, low, 7)
    reject("unique slice", decode_1d, (2, 3), {2: Counter(), 3: Counter()}, 0, 5)
    print("thinning seed", choice, "objective", scores[choice], "filtered hybrid", total, "/16")


def two_moves():
    n = 8
    cube = range(1 << n)
    pairs = list(combinations(range(n), 2))
    f = [int(2 <= x.bit_count() < 6 and x.bit_count() % 2 == 0) for x in cube]
    g = [int(x.bit_count() % 4 >= 2) for x in cube]
    edge = lambda mask: sum(f[x] ^ f[x ^ mask] for x in cube)
    singles = F(sum(edge(1 << i) for i in range(n)), len(cube))
    diffs = {(i, j): edge((1 << i) | (1 << j)) for i, j in pairs}
    double = F(n * sum(diffs.values()), len(cube)*len(pairs))
    need(singles > double > 0, "alternation gain")
    for v in range(1, 1 << n):
        need(sum(g[x] ^ g[x ^ v] for x in cube) * 2 == len(cube), "translation")
    # Disjoint two-pair groupings with all four anchors.
    counts = []
    for p, q in combinations(pairs, 2):
        if set(p) & set(q):
            continue
        for anchor in range(4):
            lost = 0
            touched = Counter()
            for x in cube:
                y = x
                for k, (i, j) in enumerate((p, q)):
                    if (x >> i ^ anchor >> k) & 1:
                        y ^= 1 << i | 1 << j
                touched[y] += 1
                lost += f[y] ^ f[x]
            need(len(touched) == 64 and set(touched.values()) == {4}, "bijection")
            counts.append(lost)
    need(F(sum(counts), len(counts)*len(cube)) <= double/n, "pair resampling")
    need(min(counts) < max(counts), "anchor choice")
    need((singles, double) == (F(49, 8), 1), "exact band profile")
    cofs = 0
    bad = [int((x & 15) == 15 and (x >> 4).bit_count() % 4 >= 2) for x in cube]
    for free in cube:
        size = free.bit_count()
        if size < 2:
            continue
        inside = [(i, j) for i, j in pairs if free >> i & 1 and free >> j & 1]
        sums = Counter()
        for x in cube:
            sums[x & ~free] += sum(f[x] ^ f[x ^ (1 << i) ^ (1 << j)] for i, j in inside)
        from_pins = F(size * sum(sums.values()), comb(size, 2)*len(cube))
        from_edges = F(2 * sum(diffs[z] for z in inside), (size-1)*len(cube))
        need(from_pins == from_edges <= F(n-1, size-1)*double, "cofactor averaging")
        cofs += 1
    before = F(n*sum(bad[x] ^ bad[x ^ (1 << i) ^ (1 << j)] for i, j in pairs
                     for x in cube), len(pairs)*len(cube))
    after = F(4*sum(bad[x] ^ bad[x ^ (1 << i) ^ (1 << j)] for i, j in pairs if i >= 4
                    for x in cube if x & 15 == 15), 6*16)
    need(after > before and after == 2, "bad pin")
    print("band I", singles, "J2", double, "anchors", len(counts),
          "cofactor sets", cofs, "bad pin", before, "to", after)


def score_distribution(weights):
    dist = [1]
    for w in weights:
        old = len(dist)
        dist.extend([0] * w)
        for i in reversed(range(old)):
            dist[i + w] += dist[i]
    need(sum(dist) == 1 << len(weights), "sum distribution")
    return dist


def dense_band(even=False):
    # Group edges by the weights of the moving coordinates. The histogram
    # of all the fixed coordinates is exact, including repeated weights.
    k, m, radius = 5, 144, 24
    big = (1 << k) - 1
    tags = [(1 << j) - 1 for j in range(1, k) for _ in range(4)]
    if even:
        tags[0] += 1
    weights = [big]*m + tags
    n = len(weights)
    lo, stop = big*(m//2-radius), big*(m//2+radius)
    need(all(w % 2 for w in weights), "odd literal")
    for i in range(len(tags)):
        hist = score_distribution(tags[:i] + tags[i+1:])
        need(len(hist) >= big and all(hist[:big]), "tag deletion")
    out = [int(lo <= s < stop and (s-lo) % 2 == 0) for s in range(sum(weights)+1)]
    prefix = 0
    for s, bit in enumerate(out):
        inc = (1 if (s-lo) % 2 == 0 else -1) if lo <= s < stop else 0
        prefix += inc
        need(prefix == bit, "alternating increments")
        if inc:
            need(int(prefix - inc >= 1) != bit, "relevant cutoff")
    sums = []
    for size in (1, 2):
        total = 0
        for moving, count in Counter(combinations(weights, size)).items():
            rest = weights.copy()
            for w in moving:
                rest.remove(w)
            dist = score_distribution(rest)
            if size == 1:
                need(all(dist[lo-1:stop-1]) and len(dist) >= stop, "all literals pivotal")
            for bits in product((0, 1), repeat=size):
                a = dot(moving, bits)
                b = sum(moving) - a
                total += count * sum(freq for s, freq in enumerate(dist)
                                     if out[s+a] != out[s+b])
        sums.append(F(n*total, (1 << n)*comb(n, size)))
    first, second = sums
    need(first > n//2 and 0 < second < n//4, "dense influence separation")
    print("dense chain", n, "bits", stop-lo, "cuts, floor I,J2", first//1, second//1)


def field_mul(x, y):
    # The polynomial x^4+x+1 over F_2.
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 19
    return out


def prefix(a, b, point, full=True):
    h, score = 0, 0
    for i in (3, 2, 1, 0):
        x, y = a >> i & 1, b >> i & 1
        score += x * (1-y) * (h == 0)
        h = field_mul(h, point) ^ x ^ y
    return score + int(full and h == 0)


def fingerprint_identity(full):
    for v in range(16):
        need(prefix(v, v, 0, full) == 1, "equality term")


def residuals():
    # Check the omitted-centered-sum median for all signs and biases here.
    tests = 0
    for w in product(range(-2, 3), repeat=3):
        for t, x in product(range(-5, 6), (0, 1)):
            count = sum(dot(w, (x, y, z)) >= t for y, z in product((0, 1), repeat=2))
            guess = 2*w[0]*x + sum(w[1:]) >= 2*t
            need((4 - count if guess else count) == min(count, 4-count), "median")
            tests += 1
    for g, h, prev_g, prev_h in product((0, 1), repeat=4):
        delta = (h-g) - (prev_h-prev_g)
        need(g + delta + (prev_h-prev_g) == h and abs(delta) <= 2, "residual")
    for x in range(1, 16):
        need({field_mul(x, y) for y in range(16)} == set(range(16)), "field")
    fingerprint_identity(True)
    reject("equality term", fingerprint_identity, False)
    # Deliberately small field to expose non-Boolean products on collisions.
    peak, largest = 0, 0
    for a, b in product(range(16), repeat=2):
        c, d = (3*a+1) % 16, (7*b+2) % 16
        true = int((a >= b) != (c >= d))
        errs = 0
        for point in range(16):
            left, right = prefix(a, b, point), prefix(c, d, point)
            largest = max(largest, left, right)
            errs += abs(left + right - 2*left*right - true)
        peak = max(peak, errs)
    need(largest > 1 and 0 < peak <= 4*2*25*4, "signed fingerprint bound")
    need((largest, peak) == (3, 16), "tiny field profile")
    print("median tests", tests, "tiny-field peak XOR error", F(peak, 16),
          "largest prefix value", largest)


def gadget(flip=False):
    for a in product((0, 1), repeat=3):
        best = 0
        for t in (0, 1):
            clauses = [*a, t, *(int(not (u and v)) for u, v in combinations(a, 2)),
                       *(int(u or (t if flip else not t)) for u in a)]
            s = sum(a)
            formula = s + t + 3 - comb(s, 2) + 3*(1-t) + t*s
            need(sum(clauses) == formula, "gadget signs")
            best = max(best, sum(clauses))
        need(best == 6 + int(any(a)), "gadget gap")


def transfer():
    gadget()
    reject("gadget signs", gadget, True)
    gamma = F(1, 100)
    need(16*gamma/128 + gamma/32 < gamma/4 < gamma/2 - gamma/32, "transfer gap")
    # Check the decoder estimates after clearing all probabilities.
    for q in range(1, 41):
        r = 2*q
        need(2**r * F(16, 1000)**(r//2) < F(1, 2**q), "advice union")
    # Verify relative distance one half of the small Hadamard tables.
    for size in (4, 8, 16):
        for v in range(1, size):
            need(sum((x & v).bit_count() % 2 for x in range(size)) * 2 == size,
                 "Hadamard")
    print("MAX-2SAT verified, decoder union through 40 address bits")


if __name__ == "__main__":
    cycles()
    budget()
    tomography()
    local_bank()
    primitive()
    thinning()
    two_moves()
    dense_band()
    reject("odd literal", dense_band, True)
    residuals()
    transfer()
    print("rejected negative controls", len(negatives))
