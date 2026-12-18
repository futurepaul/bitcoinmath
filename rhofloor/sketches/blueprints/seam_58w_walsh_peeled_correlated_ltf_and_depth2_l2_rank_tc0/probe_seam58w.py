"""Finite, exact arithmetic audit for Seam 58W. No project imports."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, prod


TRACE = sha256()
CHECKS = 0


def check(label, value, expected):
    global CHECKS
    if value != expected:
        raise RuntimeError(f"{label}: {value!r} differs from {expected!r}")
    CHECKS += 1
    data = f"{value.numerator:x}/{value.denominator:x}" if isinstance(value, F) else repr(value)
    TRACE.update(f"{label} {data}\n".encode("ascii"))


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * parity(x)


def bit(x, j):
    return (x >> j) & 1


def subsets(n, d):
    return tuple(sum(1 << j for j in js) for js in combinations(range(n), d))


def walsh(values):
    a = list(values)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            for j in range(i, i + h):
                a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
        h *= 2
    return tuple(a)


def coeff(n, j):
    p = F(comb(n, n // 2), 1 << n)
    if j == 0:
        return (1 + p) / 2
    a = j // 2
    return p * (-1)**a * comb(n // 2, a) / (2 * comb(n, 2 * a))


def row(n, r, x):
    return int(2 * (r ^ x).bit_count() <= n)


def level(n, r, x, j):
    return coeff(n, j) * sum(sign((r ^ x) & a) for a in subsets(n, j))


def projection_audit():
    for n in range(2, 13, 2):
        N = 1 << n
        for r in (0, 3, N - 2):
            table = [row(n, r, x) for x in range(N)]
            spectrum = walsh(table)
            for s, v in enumerate(spectrum):
                check("weak majority", F(v, N), sign(s & r) * coeff(n, s.bit_count()))
            check("inversion", walsh(spectrum), tuple(N * v for v in table))
    n = 6
    N = 1 << n
    rows = (5, 2, 33, 27, 42, 56, 8)
    weights = (4, -3, 7, 0, -2, -8, 1)
    raw = [sum(w * row(n, r, x) for r, w in zip(rows, weights)) for x in range(N)]
    score = walsh(raw)
    for j in range(n + 1):
        energy = 0
        masks = subsets(n, j)
        for x in range(N):
            value = sum(w * level(n, r, x, j) for r, w in zip(rows, weights))
            check("labeled score", value, F(sum(sign(x & s) * score[s] for s in masks), N))
            energy += value * value
        gram = sum(sum(w * sign(s & r) for w, r in zip(weights, rows))**2 for s in masks)
        check("level energy", energy / N, coeff(n, j)**2 * gram)
    for s in (1, N - 1):
        adaptive = [sum(sign(s & r) * row(n, r, x) for r in rows) for x in range(N)]
        check("unpeeled spike", walsh(adaptive)[s], len(rows) * N * coeff(n, s.bit_count()))
    masks = subsets(n, 3)
    inner = [sum(sign(x & s) for s in masks) for x in range(N)]
    for u in range(N):
        check("singleton elimination", sum(inner[v] * inner[v ^ u] for v in range(N)),
              N * inner[u])
    for j in range(n):
        for b in subsets(n, 2):
            a = 1 << j
            z = sum(sign((a ^ b) & r) * w for r, w in zip(rows, weights))
            colored = sum(z for mask in range(N) if a & mask and not b & mask)
            check("red blue", colored * 8, 0 if a & b else N * z)
    for r in (5, 27):
        for b in subsets(n, 2):
            before = sum(w * sign(b & t) * (n - 2 * (r ^ t).bit_count())
                         for t, w in zip(rows, weights))
            gone = sum(w * sign(b & t) * sign((r ^ t) & (1 << j))
                       for t, w in zip(rows, weights) for j in range(n) if bit(b, j))
            actual = sum(sign(r & (1 << j)) * score[b | (1 << j)]
                         for j in range(n) if not bit(b, j))
            check("masked contraction", actual, N * coeff(n, 3) * (before - gone))
    total = sum(v * v for v in raw)
    check("Parseval", N * total, sum(v**2 for v in score))
    return total


def gaussian_even(degree):
    return 0 if degree % 2 else prod(range(1, degree, 2))


def pairing_weight(indices):
    if not indices:
        return 1
    return sum(pairing_weight(indices[1:i] + indices[i + 1:])
               for i in range(1, len(indices)) if indices[i] == indices[0])


def moment_audit():
    # Sparse cubic and linear polynomial with distinct labels and signed coefficients.
    terms = [((0, 1, 2), 3), ((1, 2, 3), -2), ((0, 1, 3), 5),
             ((0,), -4), ((3,), 7)]
    gaussian = 0
    cube = 0
    for chosen in product(terms, repeat=4):
        idx = sum((v for v, w in chosen), ())
        coeff_product = prod(w for v, w in chosen)
        moment = prod(gaussian_even(idx.count(j)) for j in range(4))
        check("Gaussian pairings", pairing_weight(idx), moment)
        gaussian += moment * coeff_product
        if moment:
            cube += coeff_product
    # Univariate quadrature exact through degree four, moments 1,0,1,0,3.
    nodes = ((-2, 1), (-1, 2), (0, 6), (1, 2), (2, 1))
    for d in range(5):
        check("quadrature", sum(w * x**d for x, w in nodes), 12 * gaussian_even(d))
    def polynomial(x):
        return sum(w * prod(x[j] for j in v) for v, w in terms)
    check("Gaussian joint", sum(prod(w for x, w in pt) * polynomial([x for x, w in pt])**4
                                for pt in product(nodes, repeat=4)), 12**4 * gaussian)
    check("Boolean joint", sum(polynomial(pt)**4 for pt in product((-1, 1), repeat=4)),
          16 * cube)
    check("distinct moments", gaussian > cube, True)
    for m in range(1, 9):
        counts = Counter(sum((2 * i + 3) * bit(x, i) for i in range(m))
                         for x in range(1 << m))
        check("short band", max(counts[b] + counts[b + 1] + counts[b + 2]
                                for b in range(-2, max(counts) + 1)) <= comb(m, m // 2), True)
    for d, alpha in product((-97, 73), range(-100, 101)):
        mags = (F(1, 4), F(1, 2), F(1)) if 4 * abs(alpha) <= abs(d) else (4, 5, 9)
        for v in mags:
            check("head gap", abs(d + 2 * alpha * v) > 8, True)
    return gaussian, cube


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            c[j + k] += x * y
    return c


def horner(coefficients, x):
    y = 0
    for a in reversed(coefficients):
        y = y * x + a
    return y


def cheb(n):
    a, b = [1], [0, 1]
    for _ in range(1, n):
        c = [0] + [2 * x for x in b]
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    return b if n else a


def kernel(b, power):
    if type(power) is not int or power < 1 or b < 3 or b % 2 != 1:
        raise ValueError("kernel parameters")
    base = cheb(b)[1:]
    p = [1]
    for _ in range(2 * power):
        p = mul(p, base)
    q = [F(0)] + [F(v, j + 1) for j, v in enumerate(p)]
    q[0] = -horner(q, -1)
    den = horner(q, 1)
    return tuple(v / den for v in q)


H = kernel(5, 2)


def endpoint(u, b):
    if u == 0:
        return F(1)
    return (1 - horner(cheb(b), 1 - 2 * u * u)) / (2 * b**2 * u**2)


def cell(z, c, radius, d):
    if d % 2 or d < max(len(H) - 1, 24):
        raise ValueError("degree")
    if abs(c) <= radius:
        u = (z - c) / (4 * radius)
        q = horner(H, u)
        v = 16 * endpoint(u, 7)**2
    else:
        q, v = F(c < 0), F(0)
    return q, v, 2 * (8 * z / radius)**d


def kernel_degree(b, power):
    return 2 * power * (b - 1) + 1


def filter_audit():
    for b in (3, 5, 7):
        for power in (1, 2, 5):
            poly = kernel(b, power)
            degree = kernel_degree(b, power)
            check("integrated degree", degree, len(poly) - 1)
            check("strict leading", poly[degree] > 0, True)
            for cap in range(len(poly) - 3, len(poly) + 1):
                check("boundary degree", degree <= cap, not any(poly[cap + 1:]))
    check("T5", cheb(5), [0, 5, 0, -20, 0, 16])
    for p in (0, -1, True, F(3, 2)):
        try:
            kernel(5, p)
        except ValueError as exc:
            check("integral guard", str(exc), "kernel parameters")
        else:
            raise RuntimeError("invalid power accepted")
    for d in (22, 23, 25, 99, 101):
        try:
            cell(F(2), F(2), 128, d)
        except ValueError as exc:
            check("degree guard", str(exc), "degree")
        else:
            raise RuntimeError("invalid degree accepted")
    check("minimal degree", cell(F(0), F(0), 128, 24), (F(1, 2), 16, 0))
    # Direct multinomial integration using the unreduced T5/y.
    def primitive(u):
        return sum(F(comb(4, i) * comb(4 - i, j) * 16**i * (-20)**j * 5**(4 - i - j),
                     4 * i + 2 * j + 1) * u**(4 * i + 2 * j + 1)
                   for i in range(5) for j in range(5 - i))
    for i in range(-65, 66):
        u = F(i, 64)
        check("integrated", horner(H, u), (1 + primitive(u) / primitive(F(1))) / 2)
        for b in (1, 3, 5, 7, 13):
            # Imaginary part of (cos(v)+i sin(v))^b, with sin(v)=u.
            y = sum((-1)**j * comb(b, 2 * j + 1) * u**(2 * j)
                    * (1 - u**2)**((b - 1) // 2 - j) for j in range((b + 1) // 2))
            a = endpoint(u, b)
            check("endpoint identity", a, (y / b)**2)
            if abs(i) <= 64:
                check("endpoint range", 0 <= a <= 1 and b**2 * u**2 * a <= 1, True)
            if abs(b * u) <= F(1, 4):
                check("endpoint lower", a >= F(1, 4), True)
    # 128 identical opposite pairs. At x=0 the omitted even levels cancel.
    for direction in (-1, 1):
        weights = ((1, -128 * direction), (62, 128 * direction))
        theta = sum(w * row(6, r, 0) for r, w in weights)
        z = sum(w * level(6, r, 0, j) for r, w in weights for j in (3, 5)) / 16
        c = (theta - sum(w * level(6, r, 0, j) for r, w in weights
                         for j in (0, 1, 6))) / 16
        check("attainable tie", (z, c), (2 * direction, 2 * direction))
        q, v, penalty = cell(z, c, 128, 100)
        check("tie midpoint", (q, v), (F(1, 2), 16))
        check("tie domination", abs(q - 1) <= v + penalty, True)
        check("tiny penalty", penalty, F(2, 8**100))
    for c in map(F, (-129, -128, -2, 0, 2, 128, 129)):
        for z in (F(-2**512), F(-131), F(-2), F(0), F(13, 7), F(128), F(2**512)):
            q, v, pen = cell(z, c, 128, 100)
            check("scaled power", pen, F(2 * z.numerator**100, (16 * z.denominator)**100))
            if abs(c) > 128:
                check("outside", (q, v), (int(c < 0), 0))
            else:
                u = (z - c) / 512
                check("inside", q, (1 + primitive(u) / primitive(F(1))) / 2)
                check("filter square", v, 16 * ((7 - 56*u**2 + 112*u**4 - 64*u**6) / 7)**4)
            if abs(z) >= 128:
                check("outlier dominates", abs(q - int(z >= c)) <= pen, True)
    for t in (2, 3, 9, 64, 257, 8193):
        j = (2 * t - 1).bit_length()
        root = 2**22 * t * j
        radius = 128 * root
        b = 16 * radius * t + 1
        check("kernel degree", kernel_degree(b, 32 * j) <= root**2, True)
        check("filter degree", 4 * (radius * t // 16 - 1) <= root**2, True)
        check("kernel tail", b * t**4 <= 4**(32 * j), True)
    check("unsigned error", 123 * F(11, 20) - 123 * F(9, 20), 2 * 123 * F(1, 20))
    return len(H) - 1


def binary_rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def combine(masks, selector):
    v = 0
    for i, mask in enumerate(masks):
        if bit(selector, i):
            v ^= mask
    return v


def twist(w):
    return (-1)**(w // 2)


def multiply4(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    if value & 4:
        value ^= 7
    return value


def rank_audit():
    for m in range(1, 14, 2):
        p = (m - 1) // 2
        values = [1 if x.bit_count() <= p else -1 for x in range(1 << m)]
        spectrum = walsh(values)
        for l in range(p + 1):
            j = 2 * l + 1
            q = F(comb(2 * p, p), 4**p)
            coeff0 = (-1)**l * q * comb(p, l) / comb(2 * p, 2 * l)
            masses = [spectrum[s] for s in subsets(m, j)]
            check("majority coefficients", set(masses), {coeff0 * (1 << m)})
            check("majority level", F(sum(c**2 for c in masses), 4**m),
                  m * q**2 * comb(2*l, l) * comb(2*p - 2*l, p - l)
                  / ((2*l + 1) * comb(2*p, p)))
    for a in range(1, 4):
        check("field permutations", sorted(multiply4(a, b) for b in range(4)), list(range(4)))
    cols = [sum(parity(t & u) << j for j, u in enumerate((1, s, multiply4(s, s))))
            for s in range(4) for t in range(4)]
    for v in range(1, 8):
        bias = sum(sign(v & col) for col in cols)
        check("root bound", 0 <= bias <= 8, True)
        check("field root count", bias,
              4 * sum((bit(v, 0) ^ (s * bit(v, 1)) ^ (multiply4(s, s) * bit(v, 2))) == 0
                      for s in range(4)))
    # Small full-row-rank parity lift. All masks have even weight.
    n = 8
    masks = (0x03, 0x96, 0x27, 0x48, 0x71, 0x5)
    check("even masks", tuple(parity(v) for v in masks), (0,) * 6)
    check("independent masks", binary_rank(masks), 6)
    plain = []
    twisted = []
    for x in range(1 << n):
        features = [sign(x & v) for v in masks]
        score = sum(features[:3]) * sum(features[3:])
        lifted = 0
        for r, s in product(masks[:3], masks[3:]):
            b = r ^ s
            cnt = (x ^ b).bit_count()
            gates = 1 + sum((twist(j) - twist(j - 1)) * int(cnt >= j)
                            for j in range(1, n + 1))
            check("twisted term", twist(b.bit_count()) * gates, twist(x.bit_count()) * sign(b & x))
            lifted += twist(b.bit_count()) * gates
        check("single comparison", lifted, score * twist(x.bit_count()))
        plain.append(1 if score > 0 else -1)
        twisted.append(1 if lifted > 0 else -1)
    for x in range(1 << n):
        for z in (-1, 1):
            const = int(2 * (n - 2 * x.bit_count()) + (2 * n + 1) * z >= 0) * 2 - 1
            check("homogeneous constant", const, z)
            total = 0
            for r, s in product(masks[:3], masks[3:]):
                b = r ^ s
                dot = n - 2 * (x ^ b).bit_count()
                g = const
                for j in range(1, n + 1):
                    form = -2 * dot + (2 * n - 4 * j + 1) * z
                    jump = twist(j) - twist(j - 1)
                    g += (jump // 2) * ((1 if form >= 0 else -1) + const)
                total += g * twist(b.bit_count())
            target = x if z == 1 else x ^ ((1 << n) - 1)
            check("strict homogeneous", total != 0, True)
            check("homogeneous sign", 1 if total >= 0 else -1, z * twisted[target])
            check("even invariant", plain[target], plain[x])
    spectrum = walsh(plain)
    base = walsh([(-1)**(int((x & 7).bit_count() >= 2) + int(x.bit_count() -
                 (x & 7).bit_count() >= 2)) for x in range(64)])
    for v, c in enumerate(base):
        check("lifted Fourier", spectrum[combine(masks, v)], 4 * c)
    check("energy", sum(x*x for x in spectrum), 4**n)
    full = (1 << n) - 1
    for a in range(1, full):
        b = full ^ a
        for side in (a, b):
            counts = Counter(combine(masks, v) & side for v in range(64))
            check("kernel dim", counts[0], 2**(6 - binary_rank([v & side for v in masks])))
            check("kernel fibers", sorted(set(counts.values())), [counts[0]])
            ker = [s for s in range(64) if combine(masks, s) & side == 0]
            avg = sum(n - 2 * combine(masks, v).bit_count() for v in ker)
            covered = sum(all(not bit(combine(masks, v), j) for v in ker) for j in range(n))
            check("kernel average", avg, len(ker) * covered)
            check("kernel support", covered >= side.bit_count(), True)
        for x in range(1 << n):
            left = (x & a).bit_count() % 4
            right = (x & b).bit_count() % 4
            check("rank-four twist", twisted[x] * twist(left + right), plain[x])
    return sum(bool(x) for x in spectrum)


def rounded_maps(weights, h):
    mass = Counter({0: 1})
    maps = []
    for j, w in enumerate(weights, 1):
        sums = Counter()
        for s, count in mass.items():
            sums[s] += count
            sums[s + w] += count
        limit = (1 << j) * h
        out = Counter()
        mp = {}
        start = None
        for s in sorted(sums):
            count = sums[s]
            if start is None or out[start] + count > limit:
                start = s
            mp[s] = start
            out[start] += count
            if count > limit:
                start = None
        mass = out
        maps.append(mp)
        check("propagated mass", sum(out.values()), 1 << j)
    return maps


def rounding_audit():
    weights = (13, -21, 5, -5, 11, -7, 3, 17, -2)
    h = F(1, 16)
    maps = rounded_maps(weights, h)
    losses = []
    for n in range(1, len(weights) + 1):
        hist = Counter()
        rounded = Counter()
        for x in range(1 << n):
            raw = sum(w * bit(x, j) for j, w in enumerate(weights[:n]))
            state = 0
            for j, w in enumerate(weights[:n]):
                state = maps[j][state + w * bit(x, j)]
            check("monotone rounding", state <= raw, True)
            hist[raw] += 1
            rounded[state] += 1
        diff = 0
        for cutoff in sorted(set(hist) | set(rounded), reverse=True):
            diff += hist[cutoff] - rounded[cutoff]
            check("tail difference", 0 <= diff <= (1 << n) * n * h, True)
            if n == len(weights):
                losses.append(diff)
    check("nonzero rounding", max(losses) > 0, True)
    check("labeled worst loss", max(losses), 43)
    return max(losses)


def literal_cut(score):
    return int(score >= 0)


def windows_audit():
    orders = ((3, 9, 0, 11, 6, 7, 5, 2, 4, 10, 8, 1),
              (7, 11, 1, 2, 6, 0, 4, 9, 5, 3, 10, 8),
              (10, 2, 9, 3, 8, 11, 1, 6, 4, 5, 0, 7))
    pairs = [list(zip(order[::2], order[1::2])) for order in orders]
    graph = [set() for _ in range(12)]
    for edges in pairs:
        for j, k in edges:
            graph[j].add(k)
            graph[k].add(j)
    free = []
    for j in range(12):
        if graph[j].isdisjoint(free):
            free.append(j)
    check("free size", len(free) >= 3, True)
    pins = [i for i in range(12) if i not in free]
    masks = (0x06D, 0x831, 0x1AA)
    def private(x, i):
        return sum((k + 1) * (2 * bit(x, u) - 3 * bit(x, v) + (i + 2) * bit(x, u) * bit(x, v))
                   for k, (u, v) in enumerate(pairs[i])) - (1, -5, 11)[i]
    def output(x, scores):
        return tuple(int(s >= 0) ^ parity(x & mask) for s, mask in zip(scores, masks))
    via_dp = Counter()
    direct = Counter()
    for y in range(1 << len(pins)):
        fixed = sum(bit(y, k) << v for k, v in enumerate(pins))
        const = tuple(private(fixed, i) for i in range(3))
        dp = Counter({(const, tuple(parity(fixed & v) for v in masks)): 1})
        for j in free:
            delta = [private(fixed | (1 << j), i) - const[i] for i in range(3)]
            new = dp.copy()
            for (state, ctrl), num in dp.items():
                updated = tuple(v + a for v, a in zip(state, delta))
                mask = tuple(v ^ bit(b, j) for v, b in zip(ctrl, masks))
                new[updated, mask] += num
            dp = new
        for (state, ctrl), num in dp.items():
            via_dp[tuple(int(s >= 0) ^ b for s, b in zip(state, ctrl))] += num
    for x in range(1 << 12):
        scores = tuple(private(x, i) for i in range(3))
        direct[output(x, scores)] += 1
    check("labeled windows", sorted(via_dp.items()), sorted(direct.items()))
    check("asymmetry", direct[1, 0, 0] != direct[0, 1, 0], True)
    for predicate in range(16):
        total = sum(v * bit(predicate, 2 * i + j) * (-1)**k
                    for (i, j, k), v in via_dp.items())
        f00, f01, f10, f11 = (bit(predicate, j) for j in range(4))
        check("mixed predicate", total, sum(v * (-1)**k * (f00 + i * (f10 - f00)
              + j * (f01 - f00) + i * j * (f11 - f10 - f01 + f00))
              for (i, j, k), v in direct.items()))
    missing_shift = 0
    for v, y in product(range(-7, 8), range(8)):
        p = sum((2 + bit(5, j)) * bit(y, j) for j in range(3))
        literal = 0
        for u in range(9):
            gate = int(8 * (p - u) + v >= 0) - int(p >= u + 1)
            check("gated threshold", gate, int(p == u and v >= 0))
            literal += (-1)**u * (2 * v + 1) * (int(p >= u) - int(p >= u + 1))
        expected = int(v >= 0) ^ parity(5 & y)
        check("literal value", literal, (-1)**p * (2 * v + 1))
        check("literal tie", literal_cut(literal), expected)
        missing_shift += literal_cut(literal - (-1)**p) != expected
        check("raw data tie", literal_cut(v), int(v >= 0))
    check("lost odd shift", missing_shift, 4)
    result = tuple(free), tuple(v for k, v in sorted(direct.items()))
    check("private labels", result, ((0, 1, 3, 4), (512, 539, 517, 493, 496, 513, 523, 503)))
    return result


def order_audit():
    for q in range(1, 5):
        runs = Counter()
        for a in subsets(2*q, q):
            changes = sum(bit(a, j) != bit(a, j - 1) for j in range(1, 2*q))
            runs[changes + 1] += 1
        check("separation", runs[2], 2)
        predicted = {}
        for t in range(2, 2*q + 1):
            predicted[t] = 2 * comb(q - 1, t // 2 - 1) * comb(q - 1, (t - 1) // 2)
        check("binary runs", sorted(runs.items()), sorted(predicted.items()))
    # Reveal a new column in two orders, with one old pivot and three A positions.
    a = (0, 1, 2)
    first = (2, 3, 0, 1)
    second = (0, 1, 3, 2)
    def cross(order, labels, col):
        return sum(bit(labels, max((j, col), key=order.index)) << j for j in a)
    insertions = 0
    for b1, b2 in product(range(16), repeat=2):
        pivot = cross(first, b1, 3) ^ cross(second, b2, 3)
        for j, k in product(range(5), repeat=2):
            f = first[:j] + (4,) + first[j:]
            g = second[:k] + (4,) + second[k:]
            prefixes = (sum(1 << t for t in first[:j] if t in a),
                        sum(1 << t for t in second[:k] if t in a))
            h = binary_rank((pivot,) + prefixes) - int(pivot != 0)
            cols = [cross(f, b1 | (u << 4), 4) ^ cross(g, b2 | (v << 4), 4)
                    for u, v in product(range(2), repeat=2)]
            check("prefix directions", (cols[2] ^ cols[0], cols[1] ^ cols[0]), prefixes)
            hits = sum(x in (0, pivot) for x in cols)
            check("affine span mass", hits in (0, 4 >> h), True)
            insertions += hits
    return insertions


def automaton(order, labels, x):
    state = answer = 0
    for j in order:
        b = bit(x, j)
        answer ^= state & b & bit(labels, j)
        state ^= b
    return answer


def polar(values, base, u, v):
    return values[base ^ u ^ v] ^ values[base ^ u] ^ values[base ^ v] ^ values[base]


def program_audit():
    for order in permutations(range(4)):
        for labels, x in product(range(16), repeat=2):
            direct = sum(bit(x, j) * bit(x, i) * bit(labels, j)
                         for i, j in combinations(order, 2)) % 2
            check("width four", automaton(order, labels, x), direct)
    orders = ((6, 0, 3, 5, 7, 4, 1, 2), (4, 7, 1, 6, 0, 2, 3, 5),
              (2, 0, 5, 4, 7, 3, 6, 1))
    labels = (0x29, 0xB2, 0x69)
    values = [sum(automaton(o, b, x) for o, b in zip(orders, labels)) % 2 for x in range(256)]
    # Translation invariance also when the base contains both directions.
    for i, j in product(range(8), repeat=2):
        cross = 0 if i == j else sum(bit(d, max((i, j), key=o.index))
                                     for o, d in zip(orders, labels)) % 2
        for base in range(256):
            check("arbitrary base", polar(values, base, 1 << i, 1 << j), cross)
    counts = Counter()
    for a in combinations(range(8), 3):
        for b in combinations([j for j in range(8) if j not in a], 3):
            rows = [sum((sum(bit(d, max((i, j), key=o.index))
                              for o, d in zip(orders, labels)) % 2) << t
                        for t, j in enumerate(b)) for i in a]
            h = binary_rank(rows)
            counts[h] += 1
            pin = sum(1 << j for j in range(8) if j not in a + b)
            chars = []
            for choice in range(8):
                u = sum(bit(choice, t) << i for t, i in enumerate(a))
                chars.append(sum(polar(values, pin, u, 1 << j) << t for t, j in enumerate(b)))
                check("pinned polarization", chars[-1], combine(rows, choice))
            check("singular groups", sorted(Counter(chars).values()), [2**(3 - h)] * 2**h)
    return tuple(sorted(counts.items()))


def seed_mask(x, m):
    mask = 0
    for j in range(m):
        if bit(x, j):
            mask ^= (x & ((1 << j) - 1)) << j
    return mask


def cubic_audit():
    m = 5
    raw = [seed_mask(x, m) for x in range(1 << m)]
    for x in range(1 << m):
        selected = [i for i in range(m) if bit(x, i)]
        by_index = Counter(i + j for i, j in combinations(selected, 2))
        check("raw seed mask", raw[x], sum(1 << s for s, c in by_index.items() if c % 2))
        for y in range(1 << (2 * m)):
            direct = sum(bit(y, i + j) for i, j in combinations(selected, 2)) % 2
            check("raw cubic", parity(raw[x] & y), direct)
    for base, i, j in product(range(1 << m), range(m), range(m)):
        check("translated cubic", polar(raw, base, 1 << i, 1 << j),
              0 if i == j else 1 << (i + j))
    hist = Counter()
    for a in combinations(range(m), 2):
        for b in combinations([i for i in range(m) if i not in a], 2):
            pin = sum(1 << j for j in range(m) if j not in a + b)
            shifts = [1 << (i + j) for i in a for j in b]
            for i, j in product(a, b):
                check("cubic cross", polar(raw, pin, 1 << i, 1 << j), 1 << (i + j))
            images = [Counter() for _ in range(4)]
            kernel = 0
            for y in range(1 << (2 * m)):
                rows = tuple(sum(parity(y & shifts[2*i + t]) << t for t in range(2))
                             for i in range(2))
                h = binary_rank(rows)
                kernel += 2**(2 - h)
                hist[h] += 1
                for selector in range(1, 4):
                    images[selector][combine(rows, selector)] += 1
            for c in images[1:]:
                check("uniform shift", tuple(sorted(c.items())), tuple((j, 256) for j in range(4)))
            check("kernel identity", kernel, 1024 + 3 * 256)
    return tuple(sorted(hist.items()))


def cell_dp_audit():
    # Aggregate an asymmetric pair by row counters. Independently expand the
    # moving cut and the residual in raw Walsh characters on the same samples.
    banks = (((3, 21, 10, 41), (11, -4, 3, 1), 7),
             ((61, 32, 22, 6), (-8, 5, -2, 2), -3))
    states = Counter({(0,) * 8: 1})
    order = (4, 1, 5, 2, 0, 3)
    for j in order:
        out = Counter()
        for counts, num in states.items():
            for v in (0, 1):
                inc = tuple(bit(r, j) ^ v for rows, ws, cut in banks for r in rows)
                out[tuple(c + step for c, step in zip(counts, inc))] += num
        states = out

    def record(z, c, e, y):
        check("moving weak cut", int(z + e >= c), y)
        grid = F(c * 4 // 1, 4)
        check("moving grid", grid <= c < grid + F(1, 4), True)
        q, v, pen = cell(z, grid, 128, 100)
        return z, c, e, y, q, (v + pen)**2

    counters = Counter()
    for counts, num in states.items():
        pair = []
        for i, (_, ws, cut) in enumerate(banks):
            dist = counts[i*4:i*4+4]
            score = sum(w for w, d in zip(ws, dist) if d <= 3)
            base = F(ws[0] * int(dist[0] <= 3))
            tail = F(0)
            for d, w in zip(dist[1:], ws[1:]):
                base += w * (coeff(6, 0) + coeff(6, 1) * (6 - 2*d) + coeff(6, 6) * (-1)**d)
                for j in (3, 5):
                    tail += w * coeff(6, j) * sum((-1)**l * comb(d, l) * comb(6-d, j-l)
                                                  for l in range(j + 1))
            pair.append(record(tail / 8, (cut - base) / 8, (score - base - tail) / 8,
                               int(score >= cut)))
        counters[tuple(pair)] += num
    direct = Counter()
    for x in range(64):
        pair = []
        for rows, ws, cut in banks:
            raw = sum(w * row(6, r, x) for r, w in zip(rows, ws))
            lev = [sum(w * level(6, r, x, j) for r, w in zip(rows[1:], ws[1:])) for j in range(7)]
            base = ws[0] * row(6, rows[0], x) + lev[0] + lev[1] + lev[6]
            pair.append(record((lev[3] + lev[5]) / 8, (cut - base) / 8,
                               (lev[2] + lev[4]) / 8, int(raw >= cut)))
        direct[tuple(pair)] += 1
    check("joint cell records", sorted(counters.items()), sorted(direct.items()))
    hist = Counter()
    for (a, b), num in direct.items():
        hist[a[3], b[3]] += num
    check("asymmetric labels", hist[0, 1] != hist[1, 0], True)
    return tuple(hist[a, b] for a, b in product((0, 1), repeat=2))


def has_both_supports(hist):
    return 0 in hist and len(hist) > 1


def conjunction_audit():
    # Two blocks, two row labels per block. A column is an affine image
    # of its fresh two-bit vector modulo the already exposed pivot.
    count = 0
    for labels in product(range(4), repeat=4):
        images = [[sum(parity(u & v) << j for j, u in enumerate(labels[:stop]))
                   for v in range(4)] for stop in (2, 4)]
        rank = binary_rank(images[0] + images[1])
        check("block rank", rank >= binary_rank(labels[:2]) + binary_rank(labels[2:]), True)
        for pivot in range(16):
            value = 0
            for image in images:
                h = binary_rank(image + [pivot]) - int(bool(pivot))
                value += h
                for shift in (0, 6, 15):
                    hits = sum((x ^ shift) in (0, pivot) for x in image)
                    check("block quotient", hits in (0, 4 >> h), True)
                    count += hits
            check("sum modulo pivot", value >= rank - int(bool(pivot)), True)
    orders = ((0, 3, 1, 4, 2, 5), (5, 1, 3, 0, 2, 4), (2, 0, 4, 3, 5, 1))
    def compute(t, x):
        order = orders[t]
        labels = (43, 17, 1)[t]
        u = [(j*j + 3*t + j//2) % 4 for j in range(6)]
        v = [(3*j + t*t + 1) % 4 for j in range(6)]
        answer = register = state = 0
        for j in order:
            if bit(x, j):
                answer ^= parity(v[j] & register) ^ (state & bit(labels, j))
                register ^= u[j]
                state ^= 1
        direct = sum(bit(x, i) * bit(x, j) * (bit(labels, j) + parity(u[i] & v[j]))
                     for i, j in combinations(order, 2)) % 2
        check("augmented program", answer, direct)
        return answer
    values = [sum(compute(t, x) << t for t in range(3)) for x in range(64)]
    hist = Counter()
    for free in subsets(6, 4):
        for pins in range(64):
            if pins & free:
                continue
            side = [x for x in range(64) if x & free == x]
            sample = [values[pins | x] for x in side]
            totals = walsh([sample.count(v) for v in range(8)])
            check("AND expansion", sum(totals), 8 * sample.count(0))
            hist[sample.count(0)] += 1
            for sel in range(1, 8):
                rows = [sum(parity(sel & (polar(values, 0, i, j)))
                            << b for b, j in enumerate(1 << k for k in range(6) if bit(free, k)))
                        for i in (1 << k for k in range(6) if bit(free, k))]
                h = binary_rank(rows)
                check("pinned bias", totals[sel]**2 in (0, 1 << (8 - h)), True)
    check("rare and empty", has_both_supports(hist), True)
    check("only empty", has_both_supports(Counter([0, 0])), False)
    check("all positive sizes", has_both_supports(Counter([1, 2])), False)
    check("AND histogram", tuple(hist[i] for i in range(10)), (3, 8, 9, 13, 7, 6, 3, 5, 5, 1))
    def strict_entropy(m, r, exponent):
        return m**m < (1 << exponent) * r**r * (m-r)**(m-r)
    check("entropy", strict_entropy(16, 1, 8), True)
    check("central entropy", strict_entropy(16, 8, 16), False)
    check("low exponent", strict_entropy(16, 1, 4), False)
    check("insertion exponent", 17**16 <= 32**16 // (1 << 14), True)
    return count, tuple(sorted(hist.items()))


def main():
    print("Walsh energy, Gaussian and sign moments", projection_audit(), moment_audit())
    print("Integrated degree, lifted support, maximum prefix loss at terminal",
          filter_audit(), rank_audit(), rounding_audit())
    print("Paired moving cuts", cell_dp_audit())
    print("Free positions and labeled counts", windows_audit())
    print("Insertion hits and signed ranks", order_audit(), program_audit())
    print("Cubic ranks", cubic_audit())
    print("Affine hits and AND sizes", conjunction_audit())
    if TRACE.hexdigest() != "e92cdd08ee1627103b8d7c1fe942694e38506d32bcd83735cb35e6b2cab485a7":
        raise RuntimeError("audit trace changed")
    print("Checks", CHECKS, "trace", TRACE.hexdigest())


if __name__ == "__main__":
    main()
