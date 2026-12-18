#!/usr/bin/env python3
"""Small exact witnesses and independent ledgers for Seam 58F. No project imports."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, prod


def equal(actual, expected, name):
    if actual != expected:
        raise ArithmeticError((name, actual, expected))


def require(value, name):
    if not value:
        raise ArithmeticError(name)


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def parity(x):
    return x.bit_count() % 2


def signed_cells():
    # Three light words and a fourth heavy one. Keep the unused cell explicit.
    words = range(4)
    points = list(product(words, repeat=3))
    signs = list(product((-1, 1), repeat=3))
    columns = {(x, h): ((x[0] ^ h) + x[1] * x[2] + (x[1] == h)) % 5
               for x in points for h in words}
    cells = range(4)
    equal(set(columns.values()), set(range(5)), "partial coverage")
    base_count = Counter(columns.values())
    counts = clipped = gain = 0
    for plus in combinations(words, 2):
        g = tuple(1 if i in plus else -1 for i in words)
        labels = []
        for j in cells:
            choices = []
            for z in signs:
                for zh in (-1, 1):
                    hits = sum(columns[x, h] == j for x in points for h in words
                               if all(g[a] == b for a, b in zip(x, z)) and g[h] == zh)
                    choices.append((hits, z, zh))
            best, z, zh = max(choices)
            labels.append(z)
            # Transfer at every light point, before averaging on its own fiber.
            rhs = 0
            for x in points:
                section = [h for h in words if columns[x, h] == j]
                num = sum(g[h] == zh for h in section)
                require(Q(num, 2) <= 2 * Q(len(section), 4), "section density")
                if tuple(g[a] for a in x) == z:
                    rhs += len(section)
            require(best <= rhs, "heavy transfer")
            gain += best
        # Compare every subset coefficient with the actual signed difference
        # at every base, after summing replacements only.
        total = sum(base_count[j] for j in cells)
        for slots in list(subsets(range(3)))[1:]:
            a = len(slots)
            weight = [prod(z[i] for i in slots) for z in labels] + [0]
            coeff = 0
            for x in points:
                for h in words:
                    column = columns[x, h]
                    direct = weight[column] * prod(g[x[i]] for i in slots)
                    coeff += direct
                    lookup = {}
                    for y in product(words, repeat=a):
                        alt = list(x)
                        for i, word in zip(slots, y):
                            alt[i] = word
                        lookup[y] = weight[columns[tuple(alt), h]]
                    wanted = sum(val * prod(g[t] for t in y) for y, val in lookup.items())
                    obtained = absolute = 0
                    for y in lookup:
                        cube = [lookup[tuple(y[i] if mask >> i & 1 else x[slot]
                                             for i, slot in enumerate(slots))]
                                for mask in range(1 << a)]
                        delta = sum(val * (-1) ** (a - mask.bit_count())
                                    for mask, val in enumerate(cube))
                        signed = delta * prod(g[t] for t in y)
                        obtained += signed
                        absolute += abs(signed)
                    equal(obtained, wanted, "signed per-base kernel")
                    clipped += absolute > abs(obtained)
                    counts += 1
            total += coeff
        fiber = sum(1 for (x, h), j in columns.items()
                    if j in cells and tuple(g[t] for t in x) == labels[j])
        equal(total, 8 * fiber, "all orders")
    equal(counts, 6 * 7 * 256, "all light subsets")
    require(0 < clipped < counts, "strict signed cancellation")
    return counts, clipped, gain


def coloring():
    # Each tuple gets exactly its own coefficient, including the forbidden word.
    rows = []
    words = range(4)
    for a in (1, 2, 3):
        hits = Counter()
        for colors in product(range(a), repeat=4):
            for y in product(words, repeat=a):
                if all(colors[t] == i for i, t in enumerate(y)):
                    hits[y] += 1
        for y in product(words, repeat=a):
            want = int(len(set(y)) == a)
            equal(hits[y] * a ** a, want * a ** 4, "color kernel")
            for forbidden in ((), (0,), (1, 3)):
                for g in product((-1, 1), repeat=4):
                    term = prod(g[t] for t in y)
                    live = not set(y).intersection(forbidden)
                    got = hits[y] * term * live * a ** a
                    expected = term * a ** 4 if want and live else 0
                    equal(got, expected, "signed exclusion")
        rows.append(sum(hits.values()))
    equal(rows, [4, 48, 72], "color totals")
    return rows


def trimmed():
    # All ordered empirical samples of length four, H=2. Check the implication
    # from the trimmed bound, including sections that violate its premise.
    cases = lost = strict = 0
    words = range(4)
    for sample in product(words, repeat=4):
        freq = [sample.count(i) for i in words]
        for values in product(range(3), repeat=4):
            ids = sorted(words, key=lambda i: (-values[i], i))
            top = sum(values[i] for i in ids[:2])
            equal(top, max(values[i] + values[j] for i, j in combinations(words, 2)),
                  "distinct top")
            residual = [v if i in ids[2:] else 0 for i, v in enumerate(values)]
            low = sum(residual[i] for i in sample)
            high = sum(values[i] for i in sample if i in ids[:2])
            equal(low + high, sum(f * v for f, v in zip(freq, values)), "split")
            require(2 * max(residual) <= top and high <= max(freq) * top, "trim")
            if low <= sum(residual) + 2 * max(residual):
                require(low + high <= sum(values) + (1 + max(freq)) * top, "reassembly")
            else:
                lost += 1
            strict += sum(sorted((values[i] for i in sample), reverse=True)[:2]) > top
            cases += 1
    equal(cases, 20736, "all sections")
    # Both nesting orders, both high/low assignments. Scaling by H^2.
    asymmetric = 0
    for bits in range(512):
        matrix = [[bits >> (3 * i + j) & 1 for j in range(3)] for i in range(3)]
        answers = []
        for arr in (matrix, list(zip(*matrix))):
            top = sum(sorted((sum(sorted(row)[1:]) for row in arr))[1:])
            exhaustive = max(sum(arr[i][j] for i in ix for j in choices[i])
                             for ix in combinations(range(3), 2)
                             for choices in product(list(combinations(range(3), 2)), repeat=3))
            equal(top, exhaustive, "adaptive distinct menus")
            answers.append(top)
            # inner supremum and outer second moment, or the reverse
            for high_i, high_j in product((0, 1), repeat=2):
                axes = [range(3) if high else (None,) for high in (high_i, high_j)]
                bound = sum(max(arr[i][j] for i in range(3) for j in range(3)
                                if (x is None or x == i) and (y is None or y == j))
                            for x, y in product(*axes))
                require(top * top * 2 ** (high_i + high_j) <= 16 * bound, "nested L2")
        asymmetric += answers[0] != answers[1]
    require(lost and strict and asymmetric, "nonvacuous trim controls")
    return cases, lost, strict, asymmetric


def energy():
    missed = hits = 0
    for rec in product(range(4), repeat=4):
        n = [sum((-1) ** parity(i) for i, t in enumerate(rec) if t == z)
             for z in range(4)]
        kernels = []
        for mask in range(4):
            delta = sum((-1) ** (parity(i) + parity(v & mask)) for i, v in enumerate(rec))
            equal(delta, sum(n[z] * (-1) ** parity(z & mask) for z in range(4)),
                  "each parity")
            kernels.append(delta * delta)
        equal(sum(kernels), 4 * sum(t * t for t in n), "record orthogonality")
        hits += any(n)
        missed += bool(any(n) and not any(kernels[1:3]))
    equal((hits, missed), (228, 8), "joint parity witnesses")
    for table in range(256):
        f = [table >> x & 1 for x in range(8)]
        walsh = [sum(v * (-1) ** parity(x & s) for x, v in enumerate(f)) for s in range(8)]
        for mark in range(8):
            # Fresh bits need only be summed where marked.
            corners = [s for s in range(8) if s & mark == s]
            nums = sum(sum((-1) ** parity(s) * f[(x & ~s) | (y & s)]
                           for s in corners) ** 2 for x in range(8) for y in corners)
            mass = sum(c * c for s, c in enumerate(walsh) if s & mark == mark)
            equal(nums * 8, len(corners) ** 2 * mass, "fresh-copy spectrum")
    return hits, missed, 256 * 8


def threshold():
    # Endpoint isolated symbolically by its polynomial and a rational bracket.
    poly = lambda z: 12 * z * z - 22 * z + 9
    lo, hi = Q(61620, 100000), Q(61621, 100000)
    require(poly(lo) > 0 > poly(hi) and 24 * hi < 22, "smaller root")
    v = lo
    g = 2 * v - 1
    atom = 2 * (1 - v - g) / (1 - g)
    density = 2 / (1 - g)
    equal(atom + density * g, 1, "cutoff law")
    mean = density * g * g / 2
    equal(4 - 6 * v - g - mean, Q(183, 4797500), "regular margin")
    require(3 * v + mean < 2 and 3 * v + g > 2, "singleton and old wall")
    # Integrate exactly at all 581 positive grid boundaries, without a CDF call.
    step = Q(1, 2500)
    mass = [(Q(0), atom)] + [((2 * i + 1) * step / 2, density * step) for i in range(581)]
    equal(sum(x * w for x, w in mass), mean, "quadrature mean")
    cumulative = Q(0)
    for j in range(582):
        if j:
            cumulative += mass[j][1] + (atom if j == 1 else 0)
        delta = j * step
        cost = v + g - 1 - delta + (1 - g) * cumulative / 2
        equal(cost, 0 if j else Q(-757, 5000), "per-bin slack")
    equal(cumulative, 1, "total mass")
    # A mixed branch has one shared threshold. Check its value on both
    # sides of each jump, then integrate by exact midpoint quadrature.
    bins = (0, 1, 117, 293, 581)
    for u, r in ((0, 1), (3, 0), (1, 3)):
        integral = Q(0)
        for x, probability in mass:
            term = u * (3 * v + x - 2) / 4 + r * (6 * v + g + x - 4) / 4
            term += sum(v + g - 1 - d * step + (1 - g) * (x < d * step) / 2
                        for d in bins)
            integral += probability * term
        equal(integral, u * (3 * v + mean - 2) / 4 +
              r * (6 * v + g + mean - 4) / 4 + v + g - 1, "mixed cutoff")
    return str(atom), str(mean), len(mass)


def patterns(p):
    for a in range(1, p + 1):
        for b in range(a + 1):
            for e in (range(1, b // 3 + 1) if b else [0]):
                for pairs in range((a - b) // 2 + 1):
                    u = a - b - 2 * pairs
                    for c in range(pairs + 1):
                        yield a, b, e, u, pairs - c, c


def ledger(b, e, u, r, c, v, g, x, bins, high):
    # Four times the log, in grid units of 1/64, with exception data aggregated.
    return (4 * (b * (v - 64) + 64 * e) + u * (3 * v + x - 128)
            + r * (6 * v + g + x - 256) + 4 * (c * (v + g - 64) - bins)
            + 2 * (64 - g) * high)


def from_factors(b, e, u, r, c, v, g, x, bins, high):
    # Reconstruct the log from the collision probability, anchor costs,
    # tuple counts, Cauchy weights and both independent energy estimates.
    prob = 64 * (e - b - r - c) - 32 * u
    count = v * (b + r + c) + g * c - bins
    square1_twice = 2 * v * u + (v + g) * r
    square2_twice = (v + x) * (u + r) + 2 * high * (64 - g)
    return 4 * (prob + count) + square1_twice + square2_twice


def scaling():
    # Affinely independent price probes in (v,g,x,bins,high), also for
    # formal parameters outside a branch. Separately test legal splits.
    origin = (37, 13, 5, 0, 0)
    grid = [origin] + [tuple(t + (j == i) for i, t in enumerate(origin)) for j in range(5)]
    panels = []
    for p in (31, 32):
        sizes = Counter()
        slack2 = None
        odd = 0
        for a, b, e, u, r, c in patterns(p):
            tup = b, e, u, r, c
            equal(u + 2 * (r + c) + b, a, "order")
            require((b == e == 0 or 1 <= e <= b // 3), "block feasibility")
            for args in grid:
                equal(ledger(*tup, *args), from_factors(*tup, *args), "affine audit")
            for high in range(c + 1):
                args = (39, 15, 7, 15 * high + 3 * (c - high), high)
                equal(ledger(*tup, *args), from_factors(*tup, *args), "legal bins")
            slope4 = ledger(*tup, 38, 13, 5, 0, 0) - ledger(*tup, *origin)
            require(slope4 >= 2 * a, "discount slope")
            equal(slope4, 4 * (b + c) + 3 * u + 6 * r, "all slopes")
            # Worst integer k for this p. Exact floor of the irrational endpoint.
            k = (p + 1) ** 2 - 1
            vk = (11 * k - isqrt(13 * k * k) - 1) // 12
            require((11 * k - 12 * vk) ** 2 > 13 * k * k >
                    (11 * k - 12 * (vk + 1)) ** 2, "floor bracket")
            overhead = 2 * (vk + 2) if a == p else 0
            gap = 16 * p * slope4 - a * u - overhead
            equal(Q(gap, 2), 8 * p * slope4 - Q(a * u, 2) - Q(overhead, 2),
                  "no half-bit truncation")
            require(gap > 0, "explicit slack")
            odd += gap % 2
            if a == p:
                slack2 = gap if slack2 is None else min(slack2, gap)
            sizes[a] += 1
        for a in range(1, p + 1):
            independent = sum((1 if b == 0 else b // 3) * (l + 1)
                              for l in range(a // 2 + 1) for b in range(a - 2 * l + 1))
            equal(sizes[a], independent, "exhaustive multiplicities")
        panels.append((sum(sizes.values()), sizes[p], slack2, odd))
    return panels


def address():
    # All essential two-input gates outside XOR/XNOR are signed AND or OR.
    binary = set()
    for a, b, flip in product((0, 1), repeat=3):
        binary.add(tuple(((x ^ a) & (y ^ b)) ^ flip for x, y in product((0, 1), repeat=2)))
    essential = set()
    for truth in product((0, 1), repeat=4):
        if (truth[:2] != truth[2:] and truth[::2] != truth[1::2]):
            essential.add(truth)
    equal(essential - binary, {(0, 1, 1, 0), (1, 0, 0, 1)}, "basis")
    # Three banks with one input literal in each of two mixed read-once trees.
    def tree(x):
        return ((x[0] ^ 1) & x[1]) | x[2]

    paths = 0
    for bank in range(3):
        neutral = next(a for a in product((0, 1), repeat=3)
                       if len({tree(a[:bank] + (t,) + a[bank + 1:]) for t in (0, 1)}) == 2)
        names = set()
        for raw in product((0, 1), repeat=2):
            idx = sum(tree(neutral[:bank] + (t,) + neutral[bank + 1:]) << i
                      for i, t in enumerate(raw))
            names.add(idx)
            column = [((p >> idx) ^ (p >> (idx + 4))) & 1 for p in range(16)]
            equal(column, [(p >> idx) & 1 for p in range(16)], "restricted selector")
            paths += 1
        equal(names, set(range(4)), "bank bijection")
    # Split witness and parity degree. Also keep the nonlinear 56F witness.
    for requested in (0, 1):
        equal({parity(a) ^ requested ^ parity(a) for a in range(8)}, {requested}, "tied")
        equal({parity(a) ^ requested ^ parity(b) for a, b in product(range(8), repeat=2)},
              {0, 1}, "inconsistent copies")
    nae = lambda bits: int(0 < sum(bits) < len(bits))
    values = [nae([nae(x[i:i + 3]) for i in (0, 3, 6)]) for x in product((0, 1), repeat=9)]
    degrees = []
    for table in (values, [parity(x) for x in range(512)]):
        coef = table.copy()
        for i in range(9):
            for x in range(512):
                if x >> i & 1:
                    coef[x] -= coef[x ^ (1 << i)]
        for x in range(512):
            equal(sum(coef[y] for y in range(512) if x & y == y), table[x], "Mobius")
        degrees.append(max(i.bit_count() for i, v in enumerate(coef) if v))
    equal(degrees, [4, 9], "nonlinear and parity degrees")
    return len(essential), paths, degrees


def potential(family):
    return sum(len({tuple(c[i] for i in rows) for c in family
                    if all(c[i] != "*" for i in rows)}) == 1 << len(rows)
               for rows in subsets(range(2)))


def partial():
    columns = list(product("01*", repeat=2))
    equal(len(columns), 9, "two-row ternary universe")
    families = mistakes = predictions = 0
    for fam in subsets(columns):
        if not fam:
            continue
        families += 1
        for target in fam:
            current = fam
            history = []
            while True:
                phi = potential(current)
                sides = [[tuple(c for c in current if c[i] == b) for b in "01"]
                         for i in range(2)]
                prediction = []
                for zero, one in sides:
                    left, right = potential(zero), potential(one)
                    require(left + right <= phi, "partial potential")
                    prediction.append(str(int(left < right)))
                wrong = [i for i in range(2) if target[i] not in ("*", prediction[i])]
                if not wrong:
                    break
                i = wrong[0]
                current = sides[i][int(target[i])]
                history.append(i)
                require(target in current and 0 < 2 * potential(current) <= phi, "halving")
            require(2 ** len(history) <= potential(fam), "mistake budget")
            consistent = {p for p in product("01", repeat=2)
                          if all(t == "*" or t == bit for t, bit in zip(target, p))}
            require(tuple(prediction) in consistent, "last entire prediction")
            mistakes += len(history)
            predictions += 1
    equal((families, predictions), (511, 2304), "partial families")
    # A marked child supplies an actual hole bit. All completions of the
    # outside gate must work simultaneously on each compatible section.
    compatible = conflicting = flips = 0
    for child in product(range(2), repeat=3):
        for gates in product(range(4), repeat=3):
            answers = [g >> port & 1 for g, port in zip(gates, child)]
            rows = [tuple(answer if i == port else None for i in range(2))
                    for port, answer in zip(child, answers)]
            good = [p for p in product(range(2), repeat=2)
                    if all(r[i] in (p[i], None) for r in rows for i in range(2))]
            direct = [p for p in product(range(2), repeat=2)
                      if [p[port] for port in child] == answers]
            equal(good, direct, "common completion iff valid")
            compatible += bool(good)
            conflicting += not good
            for mask in range(8):
                changed = [g ^ ((mask >> i & 1) << (1 - port))
                           for i, (g, port) in enumerate(zip(gates, child))]
                equal([g >> port & 1 for g, port in zip(changed, child)], answers,
                      "arbitrary star flips")
                flips += 1
    return families, mistakes, compatible, conflicting, flips


def incidence():
    examples = profiles = touched = 0
    for q in range(1, 7):
        for h in range(1, q + 1):
            erasures = [sum(1 << i for i in u) for u in combinations(range(q), h)]
            weights = [Q(comb(h, j), comb(q, j)) for j in range(q + 1)]
            for mask in range(1 << q):
                covered = sum(mask & u == mask for u in erasures)
                equal(Q(covered, len(erasures)), weights[mask.bit_count()], "erasure kernel")
                examples += 1
            for a, b, c in zip(weights, weights[1:], weights[2:]):
                require(a >= b >= c and a + c >= 2 * b, "convex weights")
            for reads in combinations_with_replacement(range(q + 1), 5):
                if sum(reads) <= h * len(reads):
                    require(sum(weights[j] for j in reads) * comb(q, h) >= len(reads),
                            "mean read Jensen")
                    profiles += 1
    # Every Boolean message on three bits and each nonempty candidate group.
    # Compare conditional vs unconditional entropies in product form.
    loss = []
    for f in range(256):
        tot = Counter(f >> x & 1 for x in range(8))
        den = prod(n ** n for n in tot.values())
        active = 0
        for mask in range(1, 8):
            fibers = Counter((x & ~mask, f >> x & 1) for x in range(8))
            affected = any((f >> x ^ f >> y) & 1
                           for x in range(8) for y in range(8) if (x ^ y) & ~mask == 0)
            width = 1 << mask.bit_count()
            num = prod(n ** n for n in fibers.values())
            equal(affected, num < width ** 8, "message incidence")
            require(width ** 8 * den <= 8 ** 8 * num, "conditioning")
            require(width ** 8 <= num * (8 ** 8 if affected else 1) // (den if affected else 1),
                    "conditional section charge")
            touched += affected
            if mask.bit_count() == 1:
                active += affected
        if f == 0x96:
            equal((active, den), (3, 4 ** 8), "dense parity incurs three charges")
            loss.append(active)
    equal(loss, [3], "dense message")
    # Shattering oracle on every nonempty section of the 3-cube.
    for fam in list(subsets(range(8)))[1:]:
        shattered = [m for m in range(8) if len({x & m for x in fam}) == 1 << m.bit_count()]
        require(len(shattered) >= len(fam), "Sauer")
        for m in shattered:
            names = [i for i in range(3) if m >> i & 1]
            tests = [next(x for x in fam if all((x >> i & 1) == (i >> j & 1)
                                                 for i in names)) for j in range(2)]
            equal([sum((x >> i & 1) << j for j, x in enumerate(tests)) for i in names],
                  names, "actual coordinate codes")
    return examples, profiles, touched, len(loss)


def change_counts(f, x, a):
    # Numerator at fixed denominator equal to the full cube size.
    return sum(f[x] != f[(x & ~a) | (seed & a)] for seed in range(len(f)))


def detectors():
    families = [fam for fam in subsets(range(1, 8))
                if all(not (i & j) for i, j in combinations(fam, 2))]
    tried = bridges = near = 0
    for truth in range(256):
        f = [truth >> x & 1 for x in range(8)]
        certs = [[m for m in range(8) if m.bit_count() <= 2 and
                  all(f[y] == f[x] for y in range(8) if (x ^ y) & m == 0)] for x in range(8)]
        for x in range(8):
            counts = [change_counts(f, x, a) for a in range(8)]
            for a in range(8):
                direct = sum(f[y] != f[x] for y in range(8) if not ((x ^ y) & ~a))
                equal(counts[a] * (1 << a.bit_count()), 8 * direct, "resampling kernel")
                tried += 1
            if not certs[x]:
                continue
            d = min(m.bit_count() for m in certs[x])
            for fam in families:
                require(sum(counts[a] for a in fam) <= 8 * d, "pointwise packing")
            for y in range(8):
                if f[x] == f[y]:
                    continue
                for m in certs[y]:
                    for a in range(1, 8):
                        if not ((x ^ y) & m & ~a):
                            require(counts[a] * (1 << (m & a).bit_count()) >= 8,
                                    "opposite point witness")
                            bridges += 1
                            near += counts[a] == 2
    equal(tried, 16384, "all detector kernels")
    require(bridges > near > 0, "threshold ties exercised")
    return tried, bridges, near, len(families)


def guard():
    n = 7
    size = 1 << n
    f = [x & 1 if x & 3 in (0, 3) else parity(x >> 2) for x in range(size)]
    fiber = [x for x in range(size) if x & 3 in (0, 3)]
    inf = [sum(f[x] ^ f[x ^ (1 << i)] for x in range(size)) for i in range(n)]
    equal(inf[2:], [size // 2] * (n - 2), "uniform parity cost")
    for x in fiber:
        equal(f[x], int(x % 4 == 3), "both guard values")
        require(all(f[y] == f[x] for y in range(size) if (x ^ y) & 3 == 0), "guard cert")
        for a in range(size):
            value = change_counts(f, x, a)
            require(value == 0 or a & 3 != 0, "every inside-fiber hit")
    # Uniform restriction identity, checking individual edge directions.
    restricted = [0] * n
    for live in range(size):
        for x in range(size):
            for i in range(n):
                if live >> i & 1:
                    restricted[i] += f[x] != f[x ^ (1 << i)]
    equal(restricted, [t * (size // 2) for t in inf], "normalized restriction")
    # Counterexample to using certificates that only force within the fiber.
    and2 = [0, 0, 0, 1]
    equal(change_counts(and2, 0, 1), 0, "relative cert fails off fiber")
    return len(fiber), str(Q(sum(inf), size)), tuple(inf[:2])


def legal(s1, s2):
    return not s1 & s2 and not (s1 | s2) & 1


def pair_precedes(order, i):
    return max(order.index(i), order.index(i + 1)) < order.index(6)


def repairs():
    for left, right in product(range(16), repeat=2):
        a = {i for i in range(4) if left >> i & 1}
        b = {i for i in range(4) if right >> i & 1}
        equal(legal(left, right), a.isdisjoint(b) and 0 not in a.union(b), "invalid repairs")
    for order in permutations(range(7)):
        prefix = order[:order.index(6)]
        for i in (0, 2, 4, 5):
            equal(pair_precedes(order, i), {i, i + 1}.issubset(prefix), "strict prefix")

    # All possible danger families, size cutoff two. Replay the maximal
    # disclosure and check safety of *every* surviving forbidden set.
    positions = [m for m in range(1, 16) if m.bit_count() <= 2]
    groups = Counter()
    for bits in range(1 << 15):
        danger = [m for m in range(1, 16) if bits >> (m - 1) & 1]
        union = 0
        selected = []
        for m in danger:
            if m.bit_count() <= 2 and not m & union:
                union |= m
                selected.append(m)
        require(all(not a & b for a, b in combinations(selected, 2)), "disjoint disclosure")
        equal(sum(selected), union, "union")
        remaining = [m for m in positions if not m & union]
        live = 4 - union.bit_count()
        equal(len(remaining), live + comb(live, 2), "complete safe family")
        require(all(m not in danger for m in remaining), "safety after reveal")
        groups[union] += 1
    equal((len(groups), sum(groups.values())), (16, 32768), "all danger families")

    # Four equal coordinates, disclosing a separate two-bit guard pattern.
    # At each of the four labels a fresh draw reads a uniform replica.
    # The threshold tau=3/4 leaves all sets of size at most two safe.
    # H is fixed inside each group. An independent fifth bit is unrevealed.
    # Restrict this toy to the four replicated queries.
    target = 0
    traces = opposed = misses = 0
    for guard_bits in (0, 3):
        family = [x | (guard_bits << 5) for x in range(32) if x & 15 in (0, 15)]
        for p in family:
            for order in permutations(range(5)):
                before = sum(1 << i for i in order[:order.index(target)])
                conditional = [q for q in family if not ((p ^ q) & before)]
                for other in conditional:
                    for first in range(4):
                        s1 = (1 << first) & ~1
                        forbidden = s1 | 1
                        hits = 0
                        for second in range(4):
                            s2 = (1 << second) & ~forbidden
                            require(legal(s1, s2), "adaptive disjointness")
                            early = not (s1 & ~before) or not (s2 & ~before)
                            if (p ^ other) & 1:
                                agree = not (s2 & (p ^ other))
                                equal(agree, bool(forbidden >> second & 1), "fresh risk kernel")
                                hits += agree
                                if early:
                                    require(not s1 or not s2, "preceding and disagreeing")
                                opposed += 1
                            traces += 1
                            misses += not early
                        require(4 * hits < 3 * 4, "conditional risk after first draw")
    ordered = sum(any(pair_precedes(order, i)
                      for i in (0, 2, 4)) for order in permutations(range(7)))
    exact = Q(ordered, factorial(7))
    equal(exact, sum(Q((-1) ** (i + 1) * comb(3, i), 2 * i + 1)
                     for i in range(1, 4)), "priority integral")
    equal(exact, Q(19, 35), "unconditional dependence")
    require(exact != 1 - Q(2, 3) ** 3, "false product")
    for size in range(1, 33):
        for ones in range(size + 1):
            q = Q(ones, size)
            require(2 * q * (1 - q) >= min(q, 1 - q), "posterior error")
    return groups[0], traces, opposed, misses, str(exact)


def budgets():
    # Price every power in the point-specific disclosure separately.
    q, d, risk, table, trials = Q(1, 32), Q(1, 8), Q(1, 4), Q(1, 16), Q(1, 16)
    disclosure = q + d + risk + table + trials + q
    equal(disclosure, Q(18, 32), "disclosure exponent")
    require(disclosure < 1 - q and trials < risk and trials > Q(1, 32),
            "disclosure and late risk")
    panels = []
    for k in (8192, 9001):
        n = 1 << k
        p = isqrt(k)
        vbits = (11 * k - isqrt(13 * k * k) - 1) // 12
        gbits = (5 * k - isqrt(13 * k * k) - 1) // 6
        s = 1 << (vbits - 32 * p)
        h = 1 << gbits
        a = ((1 << p) - p - 1) * (s // h)
        require(2 * a * a <= n and n // (2 * a) > s * k ** 12, "heavy domain")
        lam = (2 * k * k + 15).bit_length()
        require(1 << (lam - 1) < 2 * k * k + 16 <= 1 << lam, "syntax price")
        fine = n // (1024 * k * k)
        coarse = n // (64 * ((1 << 32) - 33)) // 128
        r = n // (4 * k * k)
        require(128 * fine + 2 * (k + 1) < r, "predictor tail")
        require(64 * coarse + k + 1 < n // (64 * ((1 << 32) - 33)), "two tests")
        for cap in (1, 2, k // (128 * (k - 1).bit_length())):
            cut = fine // (cap * (lam + k))
            require(cap * cut * (lam + k) <= fine < cap * (cut + 1) * (lam + k), "cut")
        panels.append((vbits, gbits, lam, fine.bit_length(), coarse.bit_length()))
    return str(disclosure), panels


def main():
    checks = [
        (signed_cells, (10752, 7096, 158)),
        (coloring, [4, 48, 72]),
        (trimmed, (20736, 36, 2412, 108)),
        (energy, (228, 8, 2048)),
        (threshold, ("757/1919", "337561/4797500", 582)),
        (scaling, [(28394, 3976, 29953, 7383), (32882, 4488, 31424, 7383)]),
        (address, (10, 12, [4, 9])),
        (partial, (511, 1128, 224, 288, 4096)),
        (incidence, (642, 2927, 1730, 1)),
        (detectors, (16384, 28416, 2592, 15)),
        (guard, (64, "7/2", (64, 64))),
        (repairs, (32, 29952, 6912, 5952, "19/35")),
        (budgets, ("9/16", [(5047, 1903, 28, 8157, 8148), (5546, 2091, 28, 8965, 8957)])),
    ]
    for panel, expected in checks:
        actual = panel()
        equal(actual, expected, panel.__name__)
        print(panel.__name__, actual)


if __name__ == "__main__":
    main()
