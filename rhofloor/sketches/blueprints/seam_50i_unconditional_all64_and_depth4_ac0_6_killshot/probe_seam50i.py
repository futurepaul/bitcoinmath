"""Exact finite checks of the six arguments. No numerical tensor prices."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def equal(actual, expected, label):
    if actual != expected:
        raise ArithmeticError((label, actual, expected))


def require(condition, label):
    if not condition:
        raise ValueError(label)


def rank(rows, prime):
    pivots = {}
    for row in rows:
        z = [x % prime for x in row]
        for j in range(len(z)):
            x = z[j]
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, prime)
                pivots[j] = [inv * t % prime for t in z]
                break
            z = [(a - x * b) % prime for a, b in zip(z, pivots[j], strict=True)]
    return len(pivots)


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for j in range(n + 1):
        for rest in compositions(n - j, parts - 1):
            yield (j,) + rest


def tables():
    # Pair actual joint tables with matching marginals on two labels.
    denominator = 5
    fibres = defaultdict(list)
    for a in compositions(denominator, 6):
        key = (sum(a[3:]),) + tuple(a[j] + a[j + 3] for j in range(3))
        fibres[key].append(a)
    groups = Counter()
    minima = Counter()
    count = 0
    for columns in product(range(4), repeat=3):
        decoder = tuple((z >> i) & 1 for i in range(2) for z in columns)
        nested = not (1 in columns and 2 in columns)
        groups[nested] += 1
        best = 5 * denominator
        for (m, *masses), joints in fibres.items():
            outputs = {sum(a * b for a, b in zip(row, decoder, strict=True))
                       for row in joints}
            best = min(best, denominator - max(outputs) + 4 * min(outputs))
            if nested:
                p = denominator - m if 1 in columns else m
                c = sum(v for v, z in zip(masses, columns, strict=True) if z == 3)
                u = sum(v for v, z in zip(masses, columns, strict=True) if z in (1, 2))
                lo = c + max(0, p + u - denominator)
                hi = c + min(p, u)
                equal(outputs, set(range(lo, hi + 1)), "attainable interval")
                count += 1
        minima[nested, best] += 1
    equal(groups, {True: 46, False: 18}, "top classification")
    equal((count, minima), (5796, {(False, 1): 18, (True, 3): 24,
                                    (True, 5): 21, (True, 20): 1}), "all floors")
    equal(min(v for t, v in minima if t), 3, "odd denominator nested floor")
    equal(min(v for t, v in minima if not t), 1, "opposite switches")
    # Check the translate decoder and its row-split implementation.
    grid = range(5)
    tests = 0
    for e in grid:
        hist = Counter((x * y + e) % 5 for x, y in product(grid, repeat=2)
                       if (x + 2 * y) % 5 <= 1)
        predicted = [tuple(hist[(w + j) % 5] for j in grid) for w in grid]
        equal(len(set(predicted)), 5, "cyclic separation")
        for x, y in product(grid, repeat=2):
            counts = Counter()
            for a, b in product(grid, repeat=2):
                i = ((x + a) * (y + b) - x * y) % 5
                for j in grid:
                    split = sum((x * b % 5 == k) and ((a * (y + b) + k) % 5 == j)
                                for k in grid)
                    equal(split, int(i == j), "split offset")
                if (x + a + 2 * (y + b)) % 5 <= 1:
                    counts[i] += 1
            equal(predicted.index(tuple(counts[j] for j in grid)), (x * y + e) % 5,
                  "translate decoder")
            tests += 1
    # Squared inequalities avoid evaluating the square roots in Loop 1.
    for length in (100, 121, 256, 1000):
        w2 = F(4, length)
        require((4 / F(19, 10) - 1)**2 > 1 + w2, "character margin")
        require((F(1, 2) + w2)**2 >= F(1, 4) + w2, "sparse price split")
        require(F(19, 10) > max(F(1, 5), -F(9, 2) + length * w2) + F(6, 5),
                "sum allowance")
    equal(tests, 125, "translate cases")
    print("tables", count, sorted(minima.items()), "decoders", tests)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % 5


def fourier():
    # Work in the integral basis 1,w,w^2,w^3 with w^4=-1-w-w^2-w^3.
    words = list(product(range(5), repeat=2))
    signs = {z: (-1)**z.count(0) for z in words}
    spectrum = {}
    for lam in words:
        bins = [0] * 5
        for z in words:
            bins[-dot(z, lam) % 5] += signs[z]
        equal(bins[1:], [bins[4]] * 4, "real Fourier values")
        spectrum[lam] = F(bins[0] - bins[4], 25)
    equal(Counter(spectrum.values()), {F(9, 25): 1, F(-6, 25): 8, F(4, 25): 16},
          "two-slot spectrum")
    # Joint weights are arbitrary signed sums of projective-line indicators.
    lines = [(1, i) for i in range(5)] + [(0, 1)]
    noise = Counter()
    for bad in product((0, 1), repeat=2):
        noise[(-1)**sum(bad)] += prod(1 if x else 99 for x in bad)
    equal(noise, {1: 9802, -1: 198}, "two independent sign errors")
    tight = 0
    for coefs in product((-1, 0, 1), repeat=6):
        values = [1 + sum(c for c, a in zip(coefs, lines, strict=True)
                          if not dot(a, z)) for z in words]
        bins = {}
        for lam in words:
            parts = [0] * 5
            for z, v in zip(words, values, strict=True):
                parts[dot(lam, z)] += v
            equal(parts[1:], [parts[4]] * 4, "projective symmetry")
            bins[lam] = F(parts[0] - parts[4], 25)
        mean = F(sum(v * signs[z] * e * w for z, v in zip(words, values, strict=True)
                     for e, w in noise.items()), 250000)
        exact = sum(bins[a] * spectrum[a] for a in words) * F(49, 50)**2
        equal(mean, exact, "joint transform pairing")
        cap = F(147, 250)**2 * sum(map(abs, bins.values()))
        require(abs(mean) <= cap, "joint noisy cap")
        tight += abs(mean) == cap
    equal(tight, 1, "only constant sharp")
    print("joint weights", 3**6, "tight", tight, "noise", noise[-1])


def disj(n):
    return [[int((x & y) == 0) for y in range(n)] for x in range(n)]


def multiply(a, b, p):
    cols = list(zip(*b, strict=True))
    return [[sum(u*v for u, v in zip(row, col, strict=True)) % p
             for col in cols] for row in a]


def subtract(a, b, p):
    return [[(x - y) % p for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def nnz(a):
    return sum(v != 0 for row in a for v in row)


def blocks(h):
    n = 1 << h
    return [(list(range(i, i + d)), list(range(i + d, i + 2*d)))
            for l in range(h) for d in [1 << l] for i in range(0, n, 2*d)]


def block_rank(a, bs, p):
    return sum(rank([[a[x][y] for y in right] for x in left], p)
               for left, right in bs)


def spill():
    h, n = 3, 8
    bs = blocks(h)
    z = [row[::-1] for row in disj(n)]
    base = block_rank(z, bs, 2)
    equal(base, h*n//2, "prefix ranks")
    edits = Counter()
    for i, j in product(range(n), repeat=2):
        z[i][j] ^= 1
        edits[base - block_rank(z, bs, 2)] += 1
        z[i][j] ^= 1
    require(min(edits) >= 0 and max(edits) == 1, "single edit")
    masks = range(1, 1 << n)
    incidence = {m: [(any((m >> i) & 1 for i in a), any((m >> i) & 1 for i in b))
                     for a, b in bs] for m in masks}
    total = 0
    for a, b in product(masks, repeat=2):
        hits = sum(x[0] and y[1] for x, y in zip(incidence[a], incidence[b], strict=True))
        i, j = a.bit_count(), b.bit_count()
        require(hits <= min(h * min(i, j), i + j - 1), "branching and ancestor bounds")
        require(hits**2 <= 2*h*i*j, "square-root control")
        total += hits
    # XOR with spill from the subset expansion of the product of (1+x_i y_i).
    outside = 0
    for x, y in product(range(n), repeat=2):
        terms = sum((x & y & a) == a for a in range(n))
        equal(terms % 2, int(not (x & y)), "spilling expansion")
        outside += terms * int(bool(x & y))
    equal(outside, 5**h - 3**h, "genuine cancellation outside")
    equal((total, edits), (196864, {0: 45, 1: 19}), "tree totals")
    print("prefix", base, total, sorted(edits.items()), "spill", outside)


def product_split():
    # The product identity is field universal. Check it over two odd primes
    # with nontrivial phi. Also check the low-rank/sparse split over two.
    cases = heavy = 0
    for p in (2, 5, 7):
        for phi in ([1] if p == 2 else range(2, p)):
            for h in (1, 2, 3):
                n = 1 << h
                d = disj(n)
                scale = (1-phi) * pow(phi, -1, p) % p if p != 2 else 1

                def left(a):
                    return [[v * pow(phi, x.bit_count(), p) * pow(scale, y.bit_count(), p) % p
                             for y, v in enumerate(a[n-1-x])] for x in range(n)]

                full = multiply(left(d), d, p)
                if p != 2:
                    target = [[pow(phi, (x & y).bit_count(), p) for y in range(n)]
                              for x in range(n)]
                    equal(full, target, "two Disjointness factors")
                    equal(rank(full, p), n, "nonzero full rank auxiliary")
                for u in range(1, n + 1):
                    a = [[int((i + 2*j) % n < u) for j in range(n)] for i in range(n)]
                    e = subtract(d, a, p)
                    for cap in range(1, n + 1):
                        bad = {i for i, col in enumerate(zip(*left(e), strict=True))
                               if sum(x != 0 for x in col) > cap}
                        light = [[0 if j in bad else x for j, x in enumerate(row)]
                                 for row in left(e)]
                        sparse = multiply(light, e, p)
                        low = subtract(full, sparse, p)
                        remainder = subtract(low, multiply(left(a), d, p), p)
                        remainder = subtract(remainder, multiply(left(e), a, p), p)
                        equal(remainder, multiply(subtract(left(e), light, p), e, p),
                              "removed middle product")
                        require(rank(low, p) <= 2*rank(a, p) + len(bad), "combined rank")
                        require(nnz(sparse) <= cap*nnz(e), "light path support")
                        require(len(bad)*(cap+1) <= nnz(e), "heavy charging")
                        heavy += len(bad)
                        cases += 1
    alpha, beta = F(19, 20), F(13, 100)
    q = 2*beta + 1 - alpha
    equal(alpha**2 + q**2, F(4993, 5000), "strict price gap")
    # Rational witness for both strict derivative signs.
    w = F(61, 20)
    require(w**2 > alpha**2*(1+w**2) and q**2*(1+w**2) < 1, "aspect ratio")
    cut, gain = F(9, 100), F(1, 25)
    equal((1+gain-cut, gain+cut), (alpha, beta), "cutoff budgets")
    equal((cases, heavy), (756, 1728), "split totals")
    print("factor", cases, "heavy indices", heavy)


def binomial(z, i):
    if z >= 0:
        return comb(z, i)
    return (-1)**i * comb(i-z-1, i)


def increments():
    # Examine every Boolean 4-square prefix candidate, including both ranks.
    d = disj(4)
    opt = {}
    for index in range(1 << 16):
        a = [[(index >> (4*x+y)) & 1 for y in range(4)] for x in range(4)]
        dist = nnz(subtract(d, a, 2))
        r, g = rank(a, 2), rank(a, 3)
        for k in (1, 2, 3):
            if g > 2**k:
                continue
            # Units 1/16 for 2^-k rank + 2^k error.
            cost = (16 >> k)*r + (dist << k)
            if k not in opt or cost < opt[k][0]:
                opt[k] = [cost, 0]
            if cost == opt[k][0]:
                opt[k][1] += 1
    # Check signed carries using integer binomials, including negative inputs.
    for z in range(-150, 151):
        y = (z + (0, 2, -2)[z % 3]) // 3
        equal(y % 2, z % 2, "preserve parity")
        for j in range(1, 10):
            rhs = sum(binomial(z, 3*j-t) for t in range(3)) % 3
            equal(rhs, binomial(y, j) % 3, "signed carry polynomial")
    for k in range(1, 1001):
        h = (10*k + 8)//9
        require(9*(h-1) < 10*k <= 9*h, "batch ceiling")
        low = min(F(19, 20)*h-k, k-F(87, 100)*h)
        require(low >= F(k, 30)-F(87, 100), "batch pressure")
    # Actual nonempty prefix with equal sums, independently varied increments.
    grid = range(5)
    addresses = [(1, 2), (2, 1), (0, 1), (0, 2)]
    prefix_bits = (1, 0, 1, 0)
    checks = different = missed = 0
    for x, y, tau, offset in product(grid, repeat=4):
        predictions = []
        broken = []
        for j in grid:
            out = []
            no_tail = []
            for lam in range(1, 5):
                v = (lam*y + tau) % 5
                e = (-1 - lam*j - x*tau) % 5
                # Use a unit address direction, varying the second coordinate
                # through an invertible shear and its inverse on z.
                words = [dot((a, b), (1, 0)) for a, b in addresses]
                pulled = []
                for a, b in addresses:
                    pulled.append(dot((a+b*offset, b), (1, -offset)))
                equal(pulled, words, "sheared pivot word")
                sign, naive = 1, 1
                for i, a in enumerate(pulled):
                    target = int((a + x*v + e) % 5 == 0)
                    prefix = prefix_bits[i] ^ ((v + e + x) & 1)
                    term = d[(x+i) % 4][(v+e+i*i) % 4]
                    first = term & int(i != 0)
                    second = term & int(i != 1)
                    qbit = target ^ term
                    bits = (qbit, prefix ^ first, first ^ second, second ^ term)
                    equal(sum(bits) % 2, prefix ^ target, "increment telescope")
                    sign *= prod(1 - 2*b for b in bits)
                    naive *= 1 - 2*qbit
                out.append(((1-sign)*2) % 3)
                no_tail.append(((1-naive)*2) % 3)
                different += sign != naive
            predictions.append(prod(out))
            broken.append(prod(no_tail))
        expected = [int(x*y % 5 == j) for j in grid]
        equal(predictions, expected, "fourfold decoder")
        missed += broken != expected
        checks += len(grid)
    equal(opt, {1: [16, 1], 2: [16, 11], 3: [8, 1]}, "optimal prefix budgets")
    equal((checks, different, missed), (3125, 6600, 440), "omitting increments")
    print("prefix optima", sorted(opt.items()), "decisions", checks, different, missed)


def pair_score():
    # Enumerate two proposals without replacing their order by a union.
    d, grid = 2, range(5)
    lists = list(product(grid, repeat=d))
    labels = (0, 1, 1, 2, 3)
    rows = [[((labels[x] & (y % 4)).bit_count() % 2) for y in grid] for x in grid]
    masks = [[int((x+2*y) % 5 not in (0, 1)) for y in grid] for x in grid]
    foreign = [[int((3*x+y) % 5 == 1) for y in grid] for x in grid]
    groups = defaultdict(list)
    for x in lists:
        groups[tuple(sum(rows[i][y] for i in x) % 2 for y in grid)].append(x)
    equal(rank(rows, 2), 2, "class rank")
    law = {}
    for members in groups.values():
        for x, z in product(members, repeat=2):
            law[x+z] = F(1, len(lists)*len(members))
    equal(sum(law.values()), 1, "pair total")
    equal(sum(p*p for p in law.values())*len(lists)**2, len(groups), "density moment")
    mass = [sum(masks[x][y] for x in grid) for y in grid]
    direct = ideal = single = formula = weight = lost = F(0)
    later = first = neither = 0
    selected = defaultdict(F)
    for y in grid:
        for members in groups.values():
            ok = {x: prod(masks[i][y] for i in x) for x in members}
            passed = sum(ok.values())
            raw = {x: prod((1-2*foreign[i][y]) * (-3 if (i*y+1) % 5 == 0 else 2)
                           for i in x) for x in members}
            signed = {x: raw[x]*prod(1-2*rows[i][y] for i in x) for x in members}
            for x, z in product(members, repeat=2):
                equal(signed[x]*signed[z], raw[x]*raw[z], "binary cancellation")
            v = F(sum(signed[x] for x in members if ok[x]), passed*3**d) if passed else F(0)
            p = F(passed, len(members))
            share = F(len(members), len(lists)*len(grid))
            formula += share * p*(1-(1-p)**2)*v*v
            ideal += share * p*v*v
            single += share * p*p*v*v
            trial = F(1, len(grid)*len(lists)*len(members)**2)
            for x, z1, z2 in product(members, repeat=3):
                take1 = ok[x]*ok[z1]
                take2 = ok[x]*(1-ok[z1])*ok[z2]
                candidates = [z for z in (z1, z2) if ok[z]]
                chosen = candidates[0] if ok[x] and candidates else None
                equal((take1 + take2, z1 if take1 else z2 if take2 else None),
                      (int(chosen is not None), chosen), "first passing list")
                if chosen is None:
                    neither += 1
                    lost += trial*ok[x]
                    continue
                first += take1
                later += take2
                weight += trial
                direct += trial*F(raw[x]*raw[chosen], 3**(2*d))
                selected[x+chosen, y] += trial
    equal(direct, formula, "first-success second moment")
    require(single < direct < ideal and direct >= ideal - F(1, 3), "strict resampling gain")
    equal(weight + lost, sum(F(z, 5)**d for z in mass)/5, "paid mask once")
    # Mark on the *proposal* law. Evaluate the full selected Fourier expansion
    # as four integer coefficients over a common denominator.
    common = 5 * len(lists) * prod(len(g)**2 for g in groups.values())
    moments = [(t, y, int(w*common)) for (t, y), w in selected.items()]
    equal(sum(z for _, _, z in moments), weight*common, "integer scaling")
    flags = Counter()
    marked = [0]*5
    rest = [0]*5
    for lam in product(grid, repeat=2*d):
        projected = {t: dot(t, lam) for t in law}
        atoms = Counter()
        for t, p in law.items():
            atoms[projected[t]] += p
        heavy = {v for v, p in atoms.items() if 5*p*p > 1}
        coef = (-1)**(2*d-lam.count(0))
        for t, y, z in moments:
            big = projected[t] in heavy
            bucket = marked if big else rest
            flags[big] += 1
            phase = (sum(lam) + projected[t]*y) % 5
            bucket[phase] += coef*z*prod(1-2*foreign[i][y] for i in t)
    all_bins = [a+b for a, b in zip(marked, rest, strict=True)]
    equal(all_bins[1:], [all_bins[-1]]*4, "cyclotomic reduction")
    equal(F(all_bins[0]-all_bins[4], common*3**(2*d)), direct, "selected Fourier score")
    require(flags[True] and flags[False] and rest[0] != rest[1], "both frequency paths")
    require(5*25**10 < (36*F(82, 100))**10, "marked ratio")
    equal((first, later, neither, flags[True]), (947, 416, 3592, 145), "trial census")
    equal((direct, single, ideal, weight),
          (F(70444, 1488375), F(6646, 212625), F(10808, 151875), F(14269, 55125)),
          "trial measures")
    # A second example forces nonconstant marked frequencies. For d=1
    # conditioning the pair on identical values of the three-bit row label
    # has three singleton classes and one class of size two.
    tags = (0, 1, 2, 3, 3)
    correlated = {(x, y): F(1, 5*tags.count(tags[x])) for x, y in product(grid, repeat=2)
                  if tags[x] == tags[y]}
    seen = set()
    for lam in product(grid, repeat=2):
        dist = Counter()
        for t, z in correlated.items():
            dist[dot(lam, t)] += z
        for v, z in dist.items():
            if 5*z*z > 1:
                seen.add((lam, v, z))
    equal(seen, {((0, 0), 0, F(1))} |
          {((i, 5-i), 0, F(4, 5)) for i in range(1, 5)}, "nonzero heavy projections")
    print("pair", first, later, neither, direct, single, ideal, weight, flags[True])


def span_check():
    total = 0
    for p, m, n in ((2, 3, 3), (3, 2, 3), (5, 2, 2), (7, 2, 2)):
        for data in product(range(p), repeat=m*n):
            rows = [data[i:i+n] for i in range(0, m*n, n)]
            span = {(0,)*n}
            for row in rows:
                span = {tuple((v[i]+a*row[i]) % p for i in range(n))
                        for v in span for a in range(p)}
            equal(p**rank(rows, p), len(span), "independent span")
            total += 1
    equal(total, 4267, "span cases")


def expand_test(s):
    universe = set(range(6))

    def coset(c):
        rows = {frozenset((i+u) % 6 for u in c) for i in universe}
        return [({i for i in universe if (i+min(c)) % 6 in y}, y) for y in rows]

    if not s:
        return []
    if len(s) == 5:
        return [(universe, universe)] + coset(universe-s)
    # Enumerate only cosets of the four subgroups, and pairs of disjoint cosets.
    classes = [{j for j in universe if (j-i) % m == 0}
               for m in (1, 2, 3, 6) for i in range(m)]
    for a in classes:
        if s == a:
            return coset(s)
        if a < s and s-a in classes:
            return coset(a) + coset(s-a)
    shift = next(i for i in universe if (i-1) % 6 not in s and i in s)
    raw = []
    if len(s) == 3:
        for i in (0, 2, 4):
            raw.extend([({i, i+1}, {i+1, i+2}), ({i}, {i}), ({i+1}, {i+3})])
    elif len(s) == 4:
        raw = [({i, i+2}, {i+2, i+3}) for i in universe]
    else:
        raise ValueError(("unclassified test", s))
    return [({i % 6 for i in x}, {(j+shift) % 6 for j in y}) for x, y in raw]


def six_residues():
    examples = []
    for mask in range(64):
        s = {i for i in range(6) if (mask >> i) & 1}
        boxes = expand_test(s)
        for side, i in product(range(2), range(6)):
            require(sum(i in box[side] for box in boxes) <= 2, "participation")
        for x, y in product(range(6), repeat=2):
            equal(sum(x in a and y in b for a, b in boxes) % 2,
                  int((y-x) % 6 in s), "bottom table")
        examples.append((s, boxes))
    # Compose two tests with correlated partial residues on each side.
    hits = 0
    for (s, left), (t, right) in product(examples, repeat=2):
        rectangles = []
        for (a, b), (c, d) in product(left, right):
            row = {i for i in range(6) if i in a and (2*i+1) % 6 in c}
            col = {j for j in range(6) if j in b and (3*j+2) % 6 in d}
            if row and col:
                rectangles.append((row, col))
        for side, i in product(range(2), range(6)):
            require(sum(i in box[side] for box in rectangles) <= 4, "product overlap")
        for x, y in product(range(6), repeat=2):
            n = sum(x in a and y in b for a, b in rectangles)
            equal(n % 2, int((y-x) % 6 in s and (3*y-2*x+1) % 6 in t), "product XOR")
            hits += n
    equal(hits, 41616, "two-test hits")
    print("bottom", len(examples), "product hits", hits)


def branches():
    tests = 0
    balance = 0
    for t in range(1, 9):
        patterns = range(1 << t)
        for b in patterns:
            subsets = [s for s in patterns if s & b == s]
            equal(len(subsets), 1 << b.bit_count(), "subset family")
            for a in patterns:
                success = any((a >> i) & (b >> i) & 1 for i in range(t))
                signs = [(-1)**((a & s).bit_count()) for s in subsets]
                equal(sum(signs), len(subsets)*int(not success), "conditional parity")
                for target in (0, 1):
                    score = F(sum(signs), len(subsets)) * (-1 if target else F(2, 3))
                    ref = F(2, 3)*(1-target)
                    require(score >= ref - int(success != target), "label loss")
                tests += 1
                balance += success
    # Distinct singleton negatives, matched singleton positives.
    t = 5
    ratios = []
    masks = list(product((0, 1), repeat=t))
    for x, y in product(masks, repeat=2):
        pos = sum(x[i] ^ y[i] for i in range(t))
        neg = sum(x[i] ^ y[j] for i, j in product(range(t), repeat=2) if i != j)
        if neg:
            ratios.append(F((t-1)*pos, neg))
        else:
            equal(pos, 0, "no singleton ratio with zero denominator")
    equal(max(ratios), F(5, 2), "unconditional ratio")
    for b in range(t):
        conditional = []
        for w in range(5):
            for a in range(t):
                if (a == b) == (w == 0):
                    prob = F(1, 5) if w == 0 else F(1, 20)
                    conditional.append(prob * (-1 if w == 0 else F(2, 3)) * (-1)**(a == b))
        equal(sum(conditional), F(11, 15), "conditional singleton score")
    # Enumerate ordered pairs of hash vectors. Include exact matches.
    hist = Counter()
    for diff in product((-1, 0, 1), repeat=3):
        vectors = list(product(range(3), repeat=3))
        passes = sum(all(sum(a*x for a, x in zip(v, diff, strict=True)) % 3 == 0
                         for v in (v1, v2)) for v1, v2 in product(vectors, repeat=2))
        hist[passes] += 1
        equal(passes, 81 if any(diff) else 729, "ternary pattern hash")
    # Counterexample to an individual bound without the total-list premise.
    overlap = 0
    for x, y in product(range(64), repeat=2):
        target = (x & y).bit_count() % 5 == 0
        a1, b1 = x == 0, y % 2 == 0
        a2, b2 = target, not (a1 and b1)
        overlap += a1 and a2
        equal((a1 and b1) or (a2 and b2), target, "two-branch exception")
    equal(overlap, 64, "exceptional binary double hits")
    equal((tests, balance), (87380, 77540), "support pairs")
    print("branches", tests, balance, max(ratios), sum(conditional), sorted(hist.items()))


if __name__ == "__main__":
    span_check()
    tables()
    fourier()
    spill()
    product_split()
    six_residues()
    increments()
    pair_score()
    branches()
