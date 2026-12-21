"""Finite witnesses for Seam 81X. All arithmetic is integral or rational."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def check(value, expected, name):
    if value != expected:
        raise RuntimeError((name, value, expected))


def dot(a, b):
    return (a & b).bit_count() % 2


def sign(bit):
    return 1 - 2 * bit


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    return len(pivots)


def latin(out):
    # The intercalate trade has identical pair sets but different coupled vectors.
    vectors = []
    for flip in range(2):
        table = [(x, y, x ^ y ^ flip) for x, y in product(range(2), repeat=2)]
        terms = []
        for labels in product(range(2), repeat=4):
            terms.append(tuple(sorted((j, t[j], t[(j+1) % 3], bit)
                                      for t, bit in zip(table, labels, strict=True)
                                      for j in range(3))))
        vectors.append(set(terms))
    out["coupling"] = tuple(map(len, vectors)) + (len(vectors[0] & vectors[1]),)
    counts = Counter()
    for tab in combinations(product(range(3), repeat=3), 4):
        proj = tuple(tuple(sorted((x[j], x[(j+1) % 3]) for x in tab)) for j in range(3))
        if all(len(set(p)) == 4 for p in proj):
            counts[proj] += 1
    out["supports"] = (sum(counts.values()), len(counts), max(counts.values()))
    # Recompute the normalized color count, including the two zero flags.
    classes = set()
    for record in product([None, ()] + list(product((1, 2), repeat=2)), repeat=4):
        both = [pair for pair in record if pair]
        if both:
            a, b = both[0]
            classes.add(tuple((t[0]*a % 3, t[1]*b % 3) if t else t for t in record))
    check(len(classes), (6**4 - 2**4)//4, "record")
    out["colors"] = (len(classes), sum(None in r for r in classes))


def groups(out):
    elements = list(permutations(range(3)))

    def mul(a, b):
        return elements.index(tuple(elements[a][i] for i in elements[b]))

    at = set()
    guess = set()
    direct = set()
    for x, y in product(range(6), repeat=2):
        for g in range(1, 6):
            at.add((x, y, mul(x, g), mul(g, y)))
        for u, v in product(range(6), repeat=2):
            if u == x or v == y:
                continue
            if mul(u, y) == mul(x, v):
                direct.add((x, y, u, v))
            if mul(u, v) == mul(x, y):
                guess.add((x, y, u, v))
    check(direct, at, "corner direction")
    inverse = {(a, b) for a, b in product(range(6), repeat=2) if not mul(a, b)}
    out["corners"] = (len(at), len(at - guess), sum(
        {(x, y), (u, y), (x, v)} <= inverse for x, y, u, v in direct))
    special = {m for m in product(range(5), repeat=4)
               if (m[0]*m[3] - m[1]*m[2]) % 5 == 1}
    reached = {(1, 0, 0, 1)}
    frontier = list(reached)
    while frontier:
        a, b, c, d = frontier.pop()
        for t in (((a+c) % 5, (b+d) % 5, c, d), (a, b, (c+a) % 5, (d+b) % 5)):
            if t not in reached:
                reached.add(t)
                frontier.append(t)
    check(reached, special, "elementary generation")
    out["SL2"] = (len(special), len({(a*a) % 5 for a in range(1, 5)}))


def grids(out):
    # Selected triples of Z/5, an actual triangle-free projection example.
    side = range(5)
    triples = [(x, y, (-x-y) % 5) for x, y in product(side, repeat=2)
               if (x-y) % 5 in (0, 1)]
    f, g, k = [{(t[a], t[b]) for t in triples} for a, b in ((0, 1), (0, 2), (1, 2))]
    tri = sum((x, y) in f and (x, z) in g and (y, z) in k
              for x, y, z in product(side, repeat=3))
    check(tri, len(triples), "projection triangles")
    out["density"] = (tri, F(tri*125, len(triples)**3))
    def code(a, b, v, w):
        return sum((5*((x, v) in a)-2)*(5*((x, w) in b)-2) for x in side)

    def moment(a, b, p):
        return sum(code(a, b, v, w)**p for v, w in product(side, repeat=2))

    out["centered"] = tuple(moment(f, f, p) for p in range(1, 6))
    for p in (2, 4):
        cross = moment(f, g, p)
        if cross**2 > moment(f, f, p)*moment(g, g, p):
            raise RuntimeError("Cauchy")
    grid = []
    for j in range(6):
        left = sum(sum(all((x, y) in f for y in ys) for x in side)**5
                   for ys in product(side, repeat=j))
        right = sum(sum(all((x, y) in f for x in xs) for y in side)**j
                    for xs in product(side, repeat=5))
        check(left, right, "grid exchange")
        grid.append(left)
    out["sifting"] = tuple(grid)
    # Disjoint large rows give negative shifted centered kernel.
    a = (4, 4, 0, 0)
    b = a[::-1]
    inner = sum((u-1)*(v-1) for u, v in zip(a, b, strict=True))
    shift = F(4, 5) + F(inner, 4)
    out["odd"] = (shift, shift**3, shift**2)
    p = 16
    gain = F(19, 20)**2 * F(4, 5) * comb(2*p+1, p) * F(2, 5)**p
    if gain <= F(33, 32)**(2*p+1):
        raise RuntimeError("odd moment")
    out["growth"] = (comb(2*p+1, p), gain.numerator, gain.denominator)
    for ell in (2, 3, 20, 127):
        p = 8*ell
        b = 4*p*(ell+2)
        h = 2**18 * ell**3
        a = 2**24 * ell**4
        t = 2**36 * ell**5
        slacks = [h - 2048*ell*b, t-2048*ell*(a+2*b),
                  2**44*ell**5 - t - 4*p*p*(h+ell+4) - 4*(a+b+ell),
                  a-(2*p+1)*(h+ell), b-(ell+1)*(2*p+1)]
        if min(slacks) < 100:
            raise RuntimeError("sifting budget")


def norm3(terms):
    # Squared norm of sum of coefficients times cube roots.
    a, b, c = (sum(w for w, t in terms if t % 3 == k) for k in range(3))
    return a*a+b*b+c*c-a*b-b*c-c*a


def moments(out):
    rows = range(8)
    labels = [(x % 3, x//3, dot(x, 3)) for x in rows]
    freqs = list(product(range(3), repeat=3))
    table = {}
    for v in freqs:
        phases = [sum(u*t for u, t in zip(v, a, strict=True)) for a in labels]
        table[v] = tuple(norm3([(sign(dot(x, y)), phases[x]) for x in rows]) for y in rows)
        check(sum(table[v]), 64, "Parseval")
    vals = []
    for j in range(1, 5):
        hits = Counter(tuple(sum(a) % 3 for a in zip(*terms, strict=True))
                       for terms in product(labels, repeat=j))
        total = sum(row[0]**j for row in table.values())
        check(total, 27*sum(t*t for t in hits.values()), "collision")
        # One error per row, modulus squared three. Sum over all columns.
        error = sum(row[0]**(j-1)*24 for row in table.values())
        if 8*error > 3*8*total:
            raise RuntimeError("tilted error")
        shifted = sum(row[0]**(j-1)*row[y] for y in rows for row in table.values())
        check(shifted, 64*sum(row[0]**(j-1) for row in table.values()), "translation")
        vals.append(total)
    out["moments"] = tuple(vals)
    out["tails"] = (F(1, 16)+F(3, 50)*(F(16, 5)**2+F(8, 5)**2),
                    F(3*16*64**2, 2**19)+F(64**2, 2**16))
    out["rigidity"] = tuple(max(t*(n-7)-3*t*t for t in range(n)) for n in (16, 30, 80, 256))
    for n in range(16, 257):
        t = (n-4)//6
        if 50*(t*(n-7)-3*t*t) <= n*n:
            raise RuntimeError(f"quadratic rigidity bound fails for n={n} at rounded moment order {t}")
    shifts = Counter()
    for u, v in product(range(3), repeat=2):
        tau = sign(u != 0)
        check((1+tau)*(u != 0), 0, "singleton")
        check(2 if u == 0 else -1, (1+3*tau)//2, "conjugates")
        shifts[(u+v) % 3] += 1
    out["ternary"] = tuple(shifts.values())


def walsh(vector):
    a = list(vector)
    step = 1
    while step < len(a):
        for i in range(0, len(a), step*2):
            for j in range(i, i+step):
                a[j], a[j+step] = a[j]+a[j+step], a[j]-a[j+step]
        step *= 2
    return a


def quadratic_data(n):
    pairs = list(combinations(range(n), 2))
    for choices in product(range(2), repeat=len(pairs)):
        rows = [0]*n
        masks = []
        for bit, (i, j) in zip(choices, pairs, strict=True):
            if bit:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
                masks.append((1 << i) + (1 << j))
        yield rows, [sign(sum((v & m) == m for m in masks) % 2) for v in range(1 << n)]


def circuits(out):
    dist = Counter()
    for rows, phase in quadratic_data(4):
        r = rank(rows)
        dist[r] += 1
        support = {j for j, t in enumerate(walsh(phase)) if t % 3}
        check(len(support), 2**r, "sign support")
        anchor = min(support)
        check({rank(rows+[j ^ anchor]) for j in support}, {r}, "affine coset")
    out["polars"] = tuple(dist[t] for t in (0, 2, 4))
    counts = Counter()
    q = tuple(sign((v & 3) == 3) for v in range(8))
    for vec in product(range(3), repeat=8):
        if any(vec):
            u = sum(t % 3 != 0 for t in walsh(vec))
            v = sum(t % 3 != 0 for t in walsh([x*y for x, y in zip(q, vec, strict=True)]))
            counts[u*v] += 1
    out["uncertainty"] = (min(counts), counts[4], sum(counts.values()))
    peak = Counter()
    for a, b in product(range(16), repeat=2):
        freq = Counter((y & z) ^ dot(a, y+4*z) ^ (2*dot(b, y+4*z))
                       for y, z in product(range(4), repeat=2))
        for m in (1, 2, 3):
            peak[1] = max(peak[1], max(sum(freq[v] for v in range(4) if dot(m, v) == t)
                                       for t in range(2)))
        peak[2] = max(peak[2], max(freq.values()))
    out["affine"] = (peak[1], peak[2])
    crts = []
    for accept in range(64):
        def A(res):
            return sign((accept >> res) & 1)
        for w in range(6):
            plus = A((4*w) % 6)
            minus = A((4*w+3) % 6)
            lifted = 2*(plus+minus+sign(w % 2)*(plus-minus)) % 3
            check(lifted, A(w) % 3, "parity interpolation")
            crts.append(lifted)
    out["CRT"] = (len(crts), sum(crts))


def envelope(out):
    n = 3
    masks = range(1 << n)
    bins = Counter()
    for rows in product(masks, repeat=n):
        hist = Counter(rank([v ^ (z & (1 << i)) for i, v in enumerate(rows)]) for z in masks)
        for j in range(n+1):
            if sum(hist[t] for t in range(j+1)) > sum(comb(n, t) for t in range(j+1)):
                raise RuntimeError("rank tail")
        kernel = sum(hist[t]*(1 << (n-t)) for t in range(n+1))
        exact = sum(1 << (n-x.bit_count()) for x in masks
                    if all(dot(row, x) == 0 or (x >> i) & 1 for i, row in enumerate(rows)))
        check(kernel, exact, "kernel")
        bins[kernel] += 1
    out["diagonal"] = (len(bins), max(bins), bins[3**n], sum(bins.values()))
    # One pair of active bits gives the exact local-factor envelope.
    ysign = [sign(y == 3) for y in range(4)]
    out["bent"] = tuple(walsh(ysign))
    # All quadratic and linear perturbations, two triples.
    masks = [sum(1 << i for i in c) for c in combinations(range(6), 2)]
    initial = [sign(((x & 7) == 7) ^ ((x & 56) == 56)) for x in range(64)]
    flip = [[x for x in range(64) if x & m == m] for m in masks]
    histogram = Counter()
    for j in range(1 << len(flip)):
        if j:
            for x in flip[(j & -j).bit_length()-1]:
                initial[x] = -initial[x]
        histogram[max(map(abs, walsh(initial)))] += 1
    out["derivatives"] = (max(histogram), histogram[36], sum(histogram.values()))


def periodic(out):
    # Z[zeta_6] with zeta_6 squared equal to zeta_6 minus one.
    roots = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))

    def multiply(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c+b*d

    def square(z):
        a, b = z
        return a*a+a*b+b*b

    prices = []
    for j, (a, b) in enumerate(roots):
        left = (1+a, b)
        right = (1-a, -b)
        prices.append((square(left), square(right)))
        for i in range(6):
            check(multiply(roots[i], roots[j]), roots[(i+j) % 6], "sixth roots")
        for t in range(2):
            check(tuple((x+sign(t)*y)//2 for x, y in zip(left, right, strict=True)),
                  roots[(j*t) % 6], "expansion")
    out["harmonics"] = tuple(prices)
    # Simultaneous real-part combining via direct Walsh transform of each test.
    minimum = []
    for n in (1, 2, 4, 5, 7, 8):
        coeffs = walsh([sign(v.bit_count() % 3 != 0) for v in range(1 << n)])
        ratios = {F(9*t*t, 4*3**v.bit_count()) for v, t in enumerate(coeffs) if v}
        minimum.append(min(ratios))
        check(max(ratios), F(3), "real part")
    out["combined"] = tuple(minimum)
    # Random linear masks. Average the weighted price with rational surrogate
    # weights and lambda. Compare every z to the pairwise-independence formula.
    q = F(7, 10)
    weights = [prod(2 if dot(t, 1 << j) else 1 for j in range(3)) for t in range(1, 8)]
    means = []
    for z in range(4):
        prices = []
        for a, b, c in product(range(4), repeat=3):
            images = (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
            prices.append(sum(w*q**((i ^ z).bit_count())
                              for w, i in zip(weights, images, strict=True)))
        mu = sum(prices)/len(prices)
        variance = sum((t-mu)**2 for t in prices)/len(prices)
        check(mu, sum(weights)*((1+q)/2)**2, "random mean")
        check(variance, sum(w*w for w in weights)*(((1+q*q)/2)**2-((1+q)/2)**4),
              "random variance")
        means.append((mu, variance))
    check(len(set(means)), 1, "shift invariance")
    out["repricing"] = means[0]
    # Lower and upper rational enclosures for the two slopes.
    lo, hi = F(1732050, 10**6), F(1732051, 10**6)
    a, b = F(707106, 10**6), F(707107, 10**6)
    if not lo*lo < 3 < hi*hi:
        raise RuntimeError("ternary phase price")
    if not a*a < F(1, 2) < b*b:
        raise RuntimeError("binary rank price")
    def threshold(c, rho):
        return next(i for i in range(101) if c**i*rho**100 >= 1)
    out["slopes"] = tuple(threshold((1+x)/2, r)
                          for x, y in ((lo, a), (hi, b)) for r in ((1+y)/2, F(3, 4)))


def compute():
    result = {}
    for stage in (latin, groups, grids, moments, circuits, envelope, periodic):
        stage(result)
    return result


# Small reference counts, independent of the witness during mutation replay.
EXPECTED = {
    "coupling": (16, 16, 2),
    "supports": (3078, 3051, 2),
    "colors": (320, 164),
    "corners": (180, 72, 0),
    "SL2": (120, 2),
    "density": (10, F(5, 4)),
    "centered": (0, 8750, 56250, 5656250, 89531250),
    "sifting": (3125, 160, 170, 190, 230, 310),
    "odd": (F(-11, 5), F(-1331, 125), F(121, 25)),
    "growth": (1166803110, 1380240335536128, 3814697265625),
    "moments": (216, 5940, 290088, 17236692),
    "tails": (F(1661, 2000), F(7, 16)),
    "rigidity": (6, 44, 444, 5166),
    "ternary": (3, 3, 3),
    "polars": (1, 35, 28),
    "uncertainty": (4, 80, 6560),
    "affine": (12, 9),
    "CRT": (384, 576),
    "diagonal": (8, 27, 8, 512),
    "bent": (2, 2, 2, -2),
    "derivatives": (36, 64, 32768),
    "harmonics": ((4, 0), (3, 1), (1, 3), (0, 4), (1, 3), (3, 1)),
    "combined": (3, 1, 1, 1, 1, 1),
    "repricing": (F(3757, 200), F(163773, 40000)),
    "slopes": (51, 93, 51, 93),
}


def data_checks():
    witness = compute()
    obligations = {}
    mutations = {}
    for key, target in EXPECTED.items():
        obligations[key] = lambda obj, k=key, t=target: obj[k] == t
        for j, value in enumerate(target):
            changed = list(target)
            if isinstance(value, tuple):
                changed[j] = value[::-1]
            else:
                changed[j] += 1
            mutations[f"{key}-{j}"] = (key, {**witness, key: tuple(changed)})
    return witness, obligations, mutations


def main():
    w, checks, edits = data_checks()
    check(set(w), set(checks), "coverage")
    for name, predicate in checks.items():
        if not predicate(w):
            raise RuntimeError((name, w[name]))
    print("Latin", w["supports"], "corner", w["corners"], "SL2", w["SL2"])
    print("grid", w["sifting"], "odd", w["odd"][0], "growth", w["growth"][0])
    print("moments", w["moments"], "rigidity", w["rigidity"])
    print("polar", w["polars"], "uncertainty", w["uncertainty"], "affine", w["affine"])
    print("rank", w["diagonal"], "bias", w["derivatives"], "slopes/100", w["slopes"])
    print("OK", len(checks), "certificates", len(edits), "data edits")


if __name__ == "__main__":
    main()

