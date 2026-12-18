#!/usr/bin/env python3
"""Exact finite checks for Seam 56W. Run with or without -O."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb

TRACE = sha256()
CHECKS = 0
FAULTS = []
EXPECTED = "518b5eb82b95b9f94142c4db1243b054f5f1e1cbf42f5e70a3cd21733aac82a6"


def check(name, actual, reference):
    global CHECKS
    if actual != reference:
        raise RuntimeError(name + ": mismatch")
    CHECKS += 1
    if isinstance(actual, F):
        data = hex(actual.numerator) + "/" + hex(actual.denominator)
    else:
        data = repr(actual)
    TRACE.update((name + "=" + data + "\n").encode("ascii"))


def require(name, condition):
    if not condition:
        raise RuntimeError(name)


def reject(name, label, action):
    require("duplicate fault", name not in FAULTS)
    try:
        action()
    except RuntimeError as exc:
        if str(exc).split(":")[0] != label:
            raise
        FAULTS.append(name)
        TRACE.update(("reject " + name + " " + label + "\n").encode("ascii"))
        return
    raise RuntimeError("surviving mutation " + name)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def signs(x, n):
    return tuple(1 - 2 * b for b in bits(x, n))


def dot(a, b):
    require("length", len(a) == len(b))
    return sum(u * v for u, v in zip(a, b))


def vote(a, x, n):
    return int(2 * (a ^ x).bit_count() <= n)


def cover(rows, m, n):
    # Include the diagonal. Check multiplicities, not just a checksum or length.
    counts = Counter(rows)
    require("pair coverage", len(counts) == m * n and
            all(counts[divmod(i, n)] == 1 for i in range(m * n)))
    check("all ordered pairs", tuple(sorted(counts.items())),
          tuple(((i, j), 1) for i in range(m) for j in range(n)))


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def poly(a, x):
    z = 0
    for c in reversed(a):
        z = z * x + c
    return z


def cheb(b):
    a, c = [1], [0, 1]
    for _ in range(1, b):
        nxt = [0] + [2 * v for v in c]
        for i, v in enumerate(a):
            nxt[i] -= v
        a, c = c, nxt
    return c


def cosine_expansion(b):
    # Real part of (v + i sqrt(1-v^2))^b.
    out = [0] * (b + 1)
    for j in range(b // 2 + 1):
        for k in range(j + 1):
            out[b - 2 * j + 2 * k] += (-1) ** (j + k) * comb(b, 2 * j) * comb(j, k)
    return out


def kernel(b, r):
    require("odd b", type(b) is int and b >= 3 and b % 2)
    require("integer r", type(r) is int and r >= 1)
    base = cheb(b)
    check("T_b", base, cosine_expansion(b))
    check("cancel", base[0], 0)
    # The constant b^(-2r) cancels in the ratio of integrals.
    power = [1]
    for _ in range(2 * r):
        power = mul(power, base[1:])
    integ = [0] + [F(v, i + 1) for i, v in enumerate(power)]
    norm = poly(integ, 1) - poly(integ, -1)
    require("positive integral", norm > 0)
    integ[0] = -poly(integ, -1)
    coeff = [v / norm for v in integ]
    check("degree", len(coeff) - 1, 2 * r * (b - 1) + 1)
    check("kernel endpoints", tuple(poly(coeff, x) for x in (-1, 0, 1)), (0, F(1, 2), 1))
    for x in (F(1, 7), F(-2, 3), F(5, 4)):
        deriv = [i * v for i, v in enumerate(coeff)][1:]
        check("integral derivative", poly(deriv, x), (poly(base, x) / x) ** (2 * r) / norm)
    return coeff


def surrogate(h, z, c, step, rho, radius, d, exponent=None):
    require("even penalty", type(d) is int and d % 2 == 0 and d >= len(h) - 1)
    power = d if exponent is None else exponent
    penalty = 2 * (F(8 * z, radius) ** power)
    if abs(c) > radius:
        return int(c < 0), penalty, penalty
    def at(v):
        return poly(h, F(z - c + v, 4 * radius))
    return at(0), at(step) - at(-step) + rho + penalty, penalty


def penalty_check(value, z, radius, d):
    # Square the numerator and denominator separately before exponentiating.
    a, b = (8 * z.numerator) ** 2, (radius * z.denominator) ** 2
    check("scaled penalty", value, F(2 * a ** (d // 2), b ** (d // 2)))


def parameter_audit():
    for bad in (0, -1, True, F(3, 2), F(2, 1)):
        reject("r=" + repr(bad), "integer r", lambda: kernel(5, bad))
    reject("even kernel", "odd b", lambda: kernel(4, 2))
    for t in (2, 3, 17, 32, 127, 256, 1025):
        T = t * t
        j = (2 * T - 1).bit_length()
        K = (1 << 20) * T * j
        d, R = K * K, 128 * K
        b, r = 16 * R * T + 1, 32 * j
        L, stride = 100 * T * T * j ** 3, 50 * T * T * j
        deg = 2 * r * (b - 1) + 1
        check("budget", (deg, d, r, b, L),
              (64 * j * 2048 * K * T + 1, (1 << 40) * T * T * j * j,
               32 * j, 2048 * K * T + 1, 2 * stride * j ** 2))
        check("bounds", (deg <= d, b * T ** 4 <= 4 ** r, R == 128 * K,
                         1 + j ** 2 * stride <= L, 2 ** (25 * j) > 32 * T), (True,) * 5)
    check("order slack", F(2, 3) + F(1, 8), F(19, 24))
    check("pin slack", F(1) - F(3, 4) - F(3, 8), F(-1, 8))
    check("moment scale", F(64, 128) ** 2, F(1, 4))


def joint_histogram(banks, n):
    # Direct product of integer count programs, with no raw input in the states.
    rows = banks[0] + banks[1]
    width = len(banks[0])
    counts = Counter({(0,) * len(rows): 1})
    for i in range(n):
        nxt = Counter()
        for state, mult in counts.items():
            for bit in (0, 1):
                new = tuple(v + int((a >> i) & 1 == bit) for v, a in zip(state, rows))
                nxt[new] += mult
        counts = nxt
        check("joint prefix mass", sum(nxt.values()), 1 << (i + 1))
    hist = Counter()
    for state, mult in counts.items():
        votes = tuple(int(2 * v >= n) for v in state)
        hist[sum(votes[:width]), sum(votes[width:])] += mult
    return hist


def kernel_audit():
    h = kernel(17, 3)
    d, R, step, rho = 100, 128, F(2048, 17), F(17, 4 ** 3)
    reject("degree below kernel", "even penalty",
           lambda: surrogate(h, 1, 0, step, rho, R, 96))
    reject("odd penalty", "even penalty", lambda: surrogate(h, 1, 0, step, rho, R, 101))
    for z in (F(4, 17), F(7, 9), F(1)):
        check("tail bound", 1 - poly(h, z) <= rho, True)
        check("reflected tail", poly(h, z) + poly(h, -z), 1)
    huge = 1 << 512
    for z in (F(-huge), F(huge), F(huge + 7, 3), F(-1, 7), F(0), F(1, 3),
              F(R), F(-R), F(3 * R, 2)):
        for c in (F(-R - 1), F(-R), F(0), F(2, 7), F(R), F(R + 1), z):
            q, major, extra = surrogate(h, z, c, step, rho, R, d)
            penalty_check(extra, z, R, d)
            if c == F(2, 7):
                # Direct powers in ascending order, including for z = +/- 2**512.
                def series(shift):
                    u = (z + shift - c) / (4 * R)
                    return sum(v * u ** i for i, v in enumerate(h) if v)
                check("shifted center", q, series(0))
                check("shifted envelope", major-extra, series(step)-series(-step)+rho)
            check("pointwise", abs(q - int(z >= c)) <= major, True)
            if abs(z) > R:
                check("exterior", major <= 3 * extra, True)
                check("outside interpolation", abs(q) <= (6 * abs(z) / R) ** d, True)
            else:
                check("inside", 0 <= q <= 1, True)
            check("scaled second moment", major ** 2 <=
                  8 * int(abs(z - c) <= 2 * step) + 18 * rho ** 2 + 11 * extra ** 2, True)
    for power in (d - 2, d + 2, len(h) - 1, d // 2):
        z = F(-huge)
        val = surrogate(h, z, F(1, 7), step, rho, R, d, power)[2]
        reject("penalty exponent " + str(power), "scaled penalty",
               lambda: penalty_check(val, z, R, d))
    reject("unscaled penalty", "scaled penalty",
           lambda: penalty_check(2 * F(huge, R) ** d, F(huge), R, d))
    # A smaller, directly certified pair. Choose the actual endpoint tail here.
    h = kernel(33, 1)
    d, R, step = 66, 16, F(3, 4)
    rho = 1 - poly(h, step / (4 * R))
    banks = ((0, 1, 7, 17, 26, 38, 44, 61), (2, 7, 12, 19, 23, 53, 55, 63))
    mu = F(1, 2) + F(comb(6, 3), 128)
    values = {}
    records = []
    for x in range(64):
        pair = []
        for bank in banks:
            score = sum(vote(a, x, 6) for a in bank)
            z = (score - 8 * mu) / 4
            if score not in values:
                values[score] = surrogate(h, z, 0, step, rho, R, d)[:2]
            q, major = values[score]
            check("central score", z, F(4 * score - 21, 16))
            check("central comparison", abs(q - int(score >= 8 * mu)) <= major, True)
            pair.append((q, major, int(z >= 0), score))
        records.append(pair)
    table = joint_histogram(banks, 6)
    check("joint counts", sorted(table.items()),
          sorted(Counter((a[3], b[3]) for a, b in records).items()))
    reject("swap score banks", "joint counts", lambda:
           check("joint counts", sorted(table.items()), sorted(((v, u), c) for (u, v), c in table.items())))
    energies = []
    for j in (0, 1):
        energy = sum(pair[j][1] ** 2 for pair in records) / 64
        hist = Counter()
        for key, count in table.items():
            hist[key[j]] += count
        check("bank energy", energy, sum(count * values[k][1] ** 2
                                          for k, count in hist.items()) / 64)
        energies.append(energy)
    for mask in range(16):
        f00, f01, f10, f11 = bits(mask, 4)
        def extend(x, y):
            return f00 + (f10 - f00) * x + (f01 - f00) * y + (f11 - f10 - f01 + f00) * x * y
        predicted = sum(extend(a[0], b[0]) for a, b in records) / 64
        truth = F(sum((mask >> (2 * a[2] + b[2])) & 1 for a, b in records), 64)
        terms = []
        for (u, v), count in table.items():
            pu, pv = values[u][0], values[v][0]
            for i, j in product((0, 1), repeat=2):
                if mask & (1 << (2*i+j)):
                    terms.append(count * (pu if i else 1-pu) * (pv if j else 1-pv))
        check("independent mixed moment", predicted, F(sum(terms), 64))
        check("pair extension", abs(predicted - truth) ** 2 <=
              3 * (9 * sum(energies) + 4 * energies[0] * energies[1]), True)
    check("finite admission", all(v < F(2, 5) for v in energies), True)
    return tuple(int(v * 1000) for v in energies)


def row_patterns(n, points):
    return Counter(tuple(vote(a, x, n) for x in points) for a in range(1 << n))


def sample_audit():
    # The two orders of integration in (4), including every repeated sample.
    n = 4
    bank_rows = tuple(product(range(16), repeat=3))
    weights = (3, -2, 1)
    response = [[vote(a, x, n) for x in range(16)] for a in range(16)]
    for a, x in product(range(16), repeat=2):
        check("weak row", response[a][x], int(dot(signs(a, n), signs(x, n)) >= 0))
    bank_first = Counter()
    for bank in bank_rows:
        counts = Counter(sum(w * response[a][x] for w, a in zip(weights, bank))
                         for x in range(16))
        for pivot, count in counts.items():
            for r in range(3):
                bank_first[r] += count * sum(c for s, c in counts.items() if abs(pivot-s) <= r) ** 2
    sample_first = Counter()
    laws = Counter()
    for x, y, z in product(range(16), repeat=3):
        laws[tuple(sorted(row_patterns(n, (x, y, z)).items()))] += 1
    for law, mult in sorted(laws.items()):
        diffs = Counter({(0, 0): 1})
        for w in weights:
            nxt = Counter()
            for (u, v), c in diffs.items():
                for (a, b, e), mass in law:
                    nxt[u + w * (b - a), v + w * (e - a)] += c * mass
            diffs = nxt
        check("bank convolution mass", sum(diffs.values()), 16 ** 3)
        for r in range(3):
            sample_first[r] += mult * sum(c for (a, b), c in diffs.items()
                                           if max(abs(a), abs(b)) <= r)
    check("all sample orders", sorted(sample_first.items()), sorted(bank_first.items()))
    check("sample mass", sum(laws.values()), 16 ** 3)
    reject("sample truncated", "sample counts",
           lambda: check("sample counts", sample_first[1] - 1, bank_first[1]))
    # A good small sample has pairwise orthogonal projections but dependent bits.
    n = 8
    points = (0, 15, 51, 85)
    gram = [[dot(signs(x, n), signs(y, n)) for y in points] for x in points]
    check("input Gram", gram, [[8 * int(i == j) for i in range(4)] for j in range(4)])
    law = row_patterns(n, points)
    mu = F(1, 2) + F(comb(n, n // 2), 2 << n)
    check("single row law", sum(law.values()), 256)
    check("largest pattern", max(law.values()), max(
        sum(1 for a in range(256) if tuple(int(dot(signs(a, n), signs(x, n)) >= 0)
                                            for x in points) == y)
        for y in product((0, 1), repeat=4)))
    cov = []
    for i, j in product(range(4), repeat=2):
        value = sum(c * (b[i] - mu) * (b[j] - mu) for b, c in law.items()) / 256
        l = (points[i] ^ points[j]).bit_count()
        pp = sum(comb(l, a) * comb(n-l, b) for a in range(l + 1) for b in range(n-l+1)
                 if n-l-2*b >= abs(l-2*a))
        check("C+D,C-D", value, F(pp, 256) - mu ** 2)
        cov.append(value)
    check("tie covariance exists", cov[1] != 0, True)
    reject("omit ties", "bank mean", lambda: check("bank mean", F(1, 2), mu))
    for a in product(range(-2, 3), repeat=3):
        v = (-sum(a),) + a
        moment = sum(c * dot(v, b) ** 2 for b, c in law.items())
        check("difference variance", F(moment, 256),
              sum(v[i] * v[j] * cov[4*i+j] for i, j in product(range(4), repeat=2)))
    return tuple(bank_first[i] for i in range(3))


def peel(w, T, limit):
    order = sorted((i for i, v in enumerate(w) if v), key=lambda i: (-abs(w[i]), i))
    head = []
    while order and len(head) < limit:
        if T ** 2 * w[order[0]] ** 2 <= sum(w[i] ** 2 for i in order):
            break
        head.append(order.pop(0))
    return head, order


def head_audit():
    check("regular", peel((3, 1, -1, -1, 1, 0), 2, 4), ([0], [1, 2, 3, 4]))
    check("exact", peel((0, 1, 4, -1), 2, 4), ([2, 1, 3], []))
    assignments = list(product((0, 1), repeat=4))
    # A two-parameter family. Record the labels that select the nearest completion.
    cells = {}
    for a, b in product(range(1, 6), repeat=2):
        w = (32768*a, -512*b, 8*a, b)
        head, tail = peel(w, 2, 3)
        check("irregular", (head, tail), ([0, 1, 2], [3]))
        vals = [dot(w[:3], u[:3]) for u in assignments[::2]]
        check("separation", min(abs(x-y) for x, y in combinations(vals, 2)) >= 8 * a, True)
        for ref, other in product(assignments, repeat=2):
            target = dot(w, ref)
            residuals = [z + b * other[3] - target for z in vals]
            def sign(v):
                return int(v > 0) - int(v < 0)
            # Tie ordering and the actual linear comparison forms.
            labels = tuple((sign(u - v), sign(u + v)) for u, v in combinations(residuals, 2))
            best = min(range(8), key=lambda i: (abs(residuals[i]), i))
            direct = min(range(8), key=lambda i: (residuals[i] ** 2, i))
            check("cell winner", cells.setdefault(labels, best), direct)
            if abs(dot(w, other) - target) <= 1:
                check("decode", assignments[2*best][:3], other[:3])
    # Integer high moments from the full centered row law, with repetitions.
    mu = F(11, 16)
    for weights in ((1, 1, -2), (-1, 4, -7), (3, 0, 1)):
        for d in range(1, 6):
            raw = sum((sum(w * (vote(i, 0, 4) - mu) for i, w in zip(row, weights))) ** (2*d)
                      for row in product(range(16), repeat=3))
            exact = sum(11 ** sum(b) * 5 ** (3-sum(b)) * (dot(weights, b) - mu * sum(weights)) ** (2*d)
                        for b in product((0, 1), repeat=3))
            check("even moment", raw, exact)
            check("moment bound", raw <= 16 ** 3 * (4*d*dot(weights, weights)) ** d, True)
    reject("head off by one", "critical index",
           lambda: check("critical index", peel((8, 1, 1, 1, 1), 2, 0)[0], [0]))
    return len(cells)


def word(x, positions):
    return sum(((x >> j) & 1) << i for i, j in enumerate(positions))


def embed(x, positions):
    return sum(((x >> i) & 1) << j for i, j in enumerate(positions))


def rectangle_count(mat):
    return sum(sum(x*y for x, y in zip(row, other)) ** 2 for row in mat for other in mat)


def positions(mask, n):
    return tuple(i for i in range(n) if mask & (1 << i))


def box_audit():
    # All pinned cuts on six bits, oriented sides, and all rectangles with replacement.
    n = 6
    rows = (0, 3, 14, 21, 25, 31, 37, 42, 49, 50, 54, 60, 63)
    truth = []
    for x in range(64):
        s = sum(vote(a, x, n) for a in rows)
        chain = sum((-1) ** (u+1) * int(s >= u) for u in range(1, len(rows)+1))
        check("threshold parity", chain, s % 2)
        truth.append(1-2*chain)
    total, pinned = 0, 0
    for layout in product(range(3), repeat=n):
        left, right, rest = (tuple(i for i in range(n) if layout[i] == t) for t in range(3))
        if not left or not right:
            continue
        A = [embed(x, left) for x in range(1 << len(left))]
        B = [embed(y, right) for y in range(1 << len(right))]
        for pins in range(1 << len(rest)):
            c = embed(pins, rest)
            mat = [[truth[x | y | c] for y in B] for x in A]
            # Enumerate by masks on full coordinates here, without indexing mat.
            sum4 = 0
            for x, y in product(A, B):
                base = c | x | y
                for dx, dy in product(A, B):
                    sum4 += truth[base] * truth[base ^ dx] * truth[base ^ dy] * truth[base ^ dx ^ dy]
            check("box/trace", sum4, rectangle_count(mat))
            check("purity range", max(len(A), len(B))*len(A)*len(B) <= sum4 <=
                  (len(A)*len(B))**2, True)
            total += (len(A)*len(B))**2
            pinned += 1
    check("all pinned splits", pinned, 4**n - 2*3**n + 2**n)
    check("rectangle population", total, 10**n - 2*6**n + 2**n)
    # Independent annealed second moment of P. Keep all signs, including negative means.
    # One bit mask over the 16 orientations for each labeled rectangle.
    masks = []
    for i, j, k, l in product(range(4), repeat=4):
        corners = (i | k << 2, i | l << 2, j | k << 2, j | l << 2)
        masks.append(sum((sum(vote(a, v, 4) for v in corners) % 2) << a for a in range(16)))
    check("ordered rectangles", len(masks), 4 ** 4)
    pairs = list(product(range(len(masks)), repeat=2))
    cover(pairs, 256, 256)
    reject("truncated rectangle pair", "pair coverage", lambda: cover(pairs[:-1], 256, 256))
    annealed = sum((16 - 2*(masks[i] ^ masks[j]).bit_count()) ** 3 for i, j in pairs)
    direct = 0
    for bank in product(range(16), repeat=3):
        matrix = [[(-1) ** sum(vote(a, i+4*j, 4) for a in bank) for j in range(4)]
                  for i in range(4)]
        direct += rectangle_count(matrix) ** 2
    check("P squared", annealed, direct)
    def wrong_power():
        got = sum((16 - 2*(a ^ b).bit_count()) ** 2 for a, b in product(masks, repeat=2))
        check("bank exponent", 16 * got, direct)
    reject("row power two", "bank exponent", wrong_power)
    # Force isolated-corner success on a concrete tied slice.
    n = 12
    corners = (0, 7, 7 << 6, 7 | (7 << 6))
    arrivals = Counter()
    good = 0
    for a in range(1 << n):
        if a.bit_count() != n//2:
            continue
        if any(abs(n-2*(a^v).bit_count()) <= 2 for v in corners[1:]):
            continue
        before = tuple(vote(a, v, n) for v in corners)
        good += 1
        for i in range(n):
            if not a & (1 << i):
                other = a ^ (1 << i)
                check("tie image", tuple(vote(other, v, n) for v in corners), (0,) + before[1:])
                arrivals[other] += 1
    check("image mass", sum(arrivals.values()), good*n//2)
    check("image multiplicity", good > 0 and max(arrivals.values()) <= n, True)
    for dist in range(1, n):
        hist = Counter((a & ((1 << dist)-1)).bit_count() for a in range(1 << n)
                       if a.bit_count() == n//2)
        check("tie hypergeometric", tuple(hist.get(k, 0) for k in range(dist+1)),
              tuple(comb(dist, k)*comb(n-dist, n//2-k) if k <= n//2 else 0
                    for k in range(dist+1)))
    return pinned, total, annealed, good


def separate(pool, orders):
    u = len(pool) // 2
    a, b = set(pool[:u]), set(pool[u:2*u])
    for order in orders:
        active = [i for i in order if i in a or i in b]
        require("pool mismatch", len(active) == 2*u and len(set(active)) == 2*u)
        early = set(active[:u])
        if len(a & early) < len(b & early):
            a, b = b, a
        u //= 2
        a, b = set(sorted(a & early)[:u]), set(sorted(b - early)[:u])
        require("split size", len(a) == len(b) == u and not (a & b))
    for order in orders:
        side = [int(i in a) for i in order if i in a or i in b]
        require("crossing order", sum(i != j for i, j in zip(side, side[1:])) == 1)
    return tuple(sorted(a)), tuple(sorted(b))


def run_piece(order, start, end, x, state):
    # State low bit is the pending AND input, next bit is the running parity.
    for j in range(start, end):
        bit = (x >> order[j]) & 1
        if j % 2 == 0:
            state = (state & 2) | bit
        else:
            state = (state & 2) ^ (2 * (bit & state & 1))
    return state


def ip(order, x):
    return sum(((x >> a) & 1) * ((x >> b) & 1)
               for a, b in zip(order[::2], order[1::2])) % 2


def profile(order, first, cut, side, x):
    if first == side:
        return (run_piece(order, 0, cut, x, 0),)
    return tuple(run_piece(order, cut, len(order), x, k) >> 1 for k in range(4))


def product_audit():
    n = 16
    orders = (tuple(range(0, n, 2)) + tuple(range(1, n, 2)),
              (15, 4, 13, 0, 12, 9, 8, 2, 7, 11, 10, 5, 1, 14, 3, 6))
    a, b = separate(tuple(range(n)), orders)
    rest = tuple(i for i in range(n) if i not in a+b)
    check("separated size", (len(a), len(b)), (2, 2))
    cuts = []
    for order in orders:
        first = int(min(map(order.index, b)) < min(map(order.index, a)))
        cut = min(map(order.index, (a, b)[1-first]))
        cuts.append((first, cut))
    parity = (1 << a[0]) | (1 << b[-1]) | 37
    answer = Counter()
    seen = bytearray(1 << n)
    pair_ids = list(product(range(4), repeat=2))
    cover(pair_ids, 4, 4)
    reject("drop ordered pair", "pair coverage", lambda: cover(pair_ids[:-1], 4, 4))
    reject("repeat ordered pair", "pair coverage", lambda: cover(pair_ids[:-1]+[pair_ids[0]], 4, 4))
    for setting in range(1 << len(rest)):
        fixed = embed(setting, rest)
        groups = []
        for side, subset in enumerate((a, b)):
            local = Counter()
            for u in range(4):
                free = embed(u, subset)
                args = tuple(profile(order, first, cut, side, free | fixed)
                             for order, (first, cut) in zip(orders, cuts))
                local[args, (free & parity).bit_count() % 2] += 1
            groups.append(local)
        column = Counter()
        for (av, ap), ac in groups[0].items():
            for (bv, bp), bc in groups[1].items():
                out = []
                for j, (first, _) in enumerate(cuts):
                    pre, post = (av[j], bv[j]) if first == 0 else (bv[j], av[j])
                    out.append(post[pre[0]])
                column[tuple(out)+(ap ^ bp ^ ((fixed & parity).bit_count() % 2),)] += ac*bc
        ref = Counter()
        for i, j in pair_ids:
            x = embed(i, a) | embed(j, b) | fixed
            seen[x] += 1
            ref[ip(orders[0], x), ip(orders[1], x), (x & parity).bit_count() % 2] += 1
        check("pinned product", sorted(column.items()), sorted(ref.items()))
        answer.update(column)
    check("all assignments", tuple(sorted(Counter(seen).items())), ((1, 1 << n),))
    # Independent full input loop checks every truth-table cell with its parity filter.
    table = Counter()
    for x in range(1 << n):
        f, g = (ip(order, x) for order in orders)
        table[2*f+g, (x & parity).bit_count() % 2] += 1
    for pred, par in product(range(16), range(2)):
        got = sum(count for (f, g, e), count in answer.items()
                  if e == par and pred & (1 << (2*f+g)))
        check("predicate with parity", got, sum(table[i, par] * ((pred >> i) & 1)
                                                for i in range(4)))
    def ordered_record(x, first, second):
        check("ordered inputs", (first, second), (ip(orders[0], x), ip(orders[1], x)))
    witness = next(x for x in range(1 << n) if ip(orders[0], x) != ip(orders[1], x))
    f, g = (ip(order, witness) for order in orders)
    ordered_record(witness, f, g)
    reject("swap pair inputs", "ordered inputs", lambda: ordered_record(witness, g, f))
    bad = list(orders[0])
    bad[0], bad[2] = bad[2], bad[0]
    witness = next(x for x in range(1 << n) if ip(bad, x) != ip(orders[0], x))
    reject("swap read positions", "ordered inputs",
           lambda: ordered_record(witness, ip(bad, witness), ip(orders[1], witness)))
    return tuple(table[i, par] for i, par in product(range(4), range(2)))


def pieces_audit():
    order = (6, 4, 2, 0, 1, 3, 5, 7)
    a, b = separate(tuple(range(8)), [tuple(range(8))])
    parts = (order[:4], order[4:])
    check("reversed piece", parts[0], tuple(sorted(parts[0], reverse=True)))
    check("forward piece", parts[1], tuple(sorted(parts[1])))
    runs = []
    current = None
    start = 0
    for i, coord in enumerate(order):
        side = 0 if coord in a else 1 if coord in b else None
        if side is not None and side != current:
            if current is not None:
                runs.append((start, i, current))
                start = i
            current = side
    runs.append((start, len(order), current))
    check("piece runs", (2 < len(runs) <= 4), True)
    rest = tuple(i for i in range(8) if i not in a+b)
    for x in range(256):
        pinned = embed(word(x, rest), rest)
        sides = tuple(pinned | embed(word(x, axes), axes) for axes in (a, b))
        count = 0
        for guessed in product(range(4), repeat=len(runs)-1):
            path = (0,)+guessed
            valid = True
            for j, (lo, hi, side) in enumerate(runs):
                state = run_piece(order, lo, hi, sides[side], path[j])
                valid = valid and (state == path[j+1] if j+1 < len(path) else state >= 2)
            count += int(valid)
        check("boundary states", count, ip(order, x))
    return len(runs)


def rounding_audit():
    order = (6, 3, 8, 1, 2, 7, 4, 0, 5)
    n, width = len(order), 2
    h = F(1, 32)
    def transition(state, i, bit):
        return (state ^ bit, (2*bit-1)*(1-2*state)*(1 + i*i))
    # Exact paths and the rounded paths on the same input prefix.
    paths = [(0, 0, 0, 0)]
    worst = F(0)
    for layer, i in enumerate(order, 1):
        updated = []
        counts = Counter()
        for x, state, orig, approx in paths:
            for bit in (0, 1):
                dest, add = transition(state, i, bit)
                updated.append((x | bit << i, dest, orig+add, approx+add))
                counts[dest, approx+add] += 1
        mapping = {}
        for state in range(width):
            load = 0
            for value in sorted(v for a, v in counts if a == state):
                mass = counts[state, value]
                if load == 0 or load+mass > h * len(updated):
                    rep, load = value, 0
                mapping[state, value] = rep
                load += mass
        paths = [(x, a, v, mapping[a, u]) for x, a, v, u in updated]
        check("pointwise rounding", all(u <= v for _, _, v, u in paths), True)
        displacement = 0
        for a in range(width):
            subset = [(v, u) for _, state, v, u in paths if state == a]
            displacement += max(sum(u < cut <= v for v, u in subset) for cut, _ in subset)
        worst = max(worst, F(displacement, len(paths)))
        check("prefix bound", displacement <= layer * width * h * len(paths), True)
        check("prefix mass", sum(counts.values()), 1 << layer)
    for x, state, v, _ in paths:
        par, score = 0, 0
        for i in order:
            par ^= (x >> i) & 1
            score += (2*par-1)*(1 + i*i)
        check("private route", (state, v), (par, score))
    lost = sum(u < 3 <= v for _, _, v, u in paths)
    check("rounding active", 0 < lost <= n * width * h * (1 << n), True)
    return lost, worst


def controlled_audit():
    masks = (3, 5, 9)
    orders = ((0, 1, 2, 3), (1, 3, 2, 0), (2, 1, 0, 3))
    miss = 0
    joint = Counter()
    for x in range(16):
        patterns = Counter()
        for y in range(16):
            responses = []
            for mask, order in zip(masks, orders):
                a, b, c, d = (int(x >> i & 1) for i in order)
                forms = (3*a-2*b-1, 1-c-d, 2*d-c)
                weights = (3, -5, 2)
                v = dot(weights, tuple(int(z >= 0) for z in forms))
                P = 2*y.bit_count() + (y & mask).bit_count()
                literal = 0
                for u in range(9+mask.bit_count()):
                    delta = int(P >= u) - int(P >= u+1)
                    cuts = tuple(int(9*(P-u)+z >= 0)-int(P >= u+1) for z in forms)
                    check("gated LTF", cuts, tuple(int(z >= 0 and P == u) for z in forms))
                    literal += (-1)**u * (2*dot(weights, cuts)+delta)
                target = (-1)**((y & mask).bit_count()) * (2*int(v >= 0)-1)
                check("odd tie", 2*int(literal >= 0)-1, target)
                responses.append(target)
                miss += int(2*int((-1)**P*v >= 0)-1 != target)
            patterns[tuple(responses)] += 1
        check("conditional independence", sorted(patterns.items()),
              [(k, 2) for k in product((-1, 1), repeat=3)])
        joint.update(patterns)
    check("full controls", sum(joint.values()), 256)
    reject("remove tie shift", "tie errors", lambda: check("tie errors", miss, 0))
    return miss


def interval_audit():
    # Test (14) with exact nonasymptotic tail and arbitrary signed child intervals.
    b, r = 33, 1
    h = kernel(b, r)
    rho = 1 - poly(h, F(4, b))
    check("finite kernel precision", rho < F(1, 8), True)
    offset, gap = 2*rho, F(16, b)
    def ends(lo, hi):
        return ((1+offset)*poly(h, (lo-gap/2)/2)-offset,
                (1+offset)*poly(h, (hi+gap/2)/2))
    def signed(children, weights, cut):
        a = sum(abs(v) for v in weights)
        return tuple((sum(v * entry[side ^ int(v < 0)] for v, entry in zip(weights, children))
                      - cut) / a for side in range(2))
    leaf = ((F(0), F(0)), (F(1), F(1)))
    mids = []
    for u, v in product(range(2), repeat=2):
        children = (leaf[u], leaf[v])
        intervals = []
        for w, cut in (((2, -3), -1), ((-1, 4), 0)):
            lo, hi = signed(children, w, cut)
            check("signed endpoint", lo, F(dot(w, (u, v))-cut, sum(map(abs, w))))
            low, high = ends(lo, hi)
            bit = int(dot(w, (u, v)) >= cut)
            check("middle interval", -offset <= low <= bit <= high <= 1+offset, True)
            intervals.append((low, high, bit))
        mids.append(intervals)
    for a, b in mids:
        for weights, cut in (((1, -2), -1), ((-4, 3), 0)):
            lo, hi = signed((a, b), weights, cut)
            corners = [F(dot(weights, (u, v))-cut, sum(map(abs, weights)))
                       for u, v in product(a[:2], b[:2])]
            check("interval minimum", lo, min(corners))
            check("interval maximum", hi, max(corners))
            low, high = ends(lo, hi)
            check("nested comparison", low <= int(dot(weights, (a[2], b[2])) >= cut) <= high, True)
    reject("unswapped negative", "negative edge",
           lambda: check("negative edge", -a[0], min(-v for v in a[:2])))


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def cubic_audit():
    m = 5
    seed_count = 1 << (2*m)
    # Sparse truth table as a mask on seed positions, using direct cubic evaluation.
    forms = []
    for x in range(1 << m):
        form = 0
        for i in range(m):
            for j in range(i+1, m):
                if x & (1 << i) and x & (1 << j):
                    form ^= 1 << (i+j)
        forms.append(form)
    totals = Counter()
    cases = 0
    for q in (1, 2):
        subsets = list(combinations(range(m), q))
        pairs = [(a, b) for a in subsets for b in subsets if not set(a).intersection(b)]
        by_masks = [(positions(a, m), positions(b, m))
                    for a in range(1 << m) for b in range(1 << m)
                    if a.bit_count() == b.bit_count() == q and not a & b]
        check("all disjoint ordered sides", sorted(pairs), sorted(by_masks))
        for a, b in pairs:
            size = 1 << q
            rows = [embed(i, a) for i in range(size)]
            cols = [embed(j, b) for j in range(size)]
            pinmask = ((1 << m)-1) ^ sum(1 << i for i in a+b)
            cross = [[forms[pinmask ^ u ^ v] ^ forms[pinmask ^ u] ^
                      forms[pinmask ^ v] ^ forms[pinmask] for v in cols] for u in rows]
            # Check every setting of the unused data variables as a seed form.
            for pins in range(1 << m):
                if pins & ~pinmask:
                    continue
                for i, j in product(range(size), repeat=2):
                    x, y = rows[i], cols[j]
                    check("pinned polarization", forms[pins | x | y] ^ forms[pins | x] ^
                          forms[pins | y] ^ forms[pins], cross[i][j])
            masses = [Counter() for _ in rows]
            kernels = 0
            for y in range(seed_count):
                matrix = [word(y, tuple(i+j for j in b)) for i in a]
                rank = binary_rank(matrix)
                outputs = []
                for i in range(size):
                    z = 0
                    for k, row in enumerate(matrix):
                        if i & (1 << k):
                            z ^= row
                    outputs.append(z)
                    masses[i][z] += 1
                sign_rows = tuple(sum(((y & form).bit_count() % 2) << j
                                      for j, form in enumerate(r)) for r in cross)
                expected = tuple(sum(((z & j).bit_count() % 2) << j for j in range(size))
                                 for z in outputs)
                check("Hankel character", sign_rows, expected)
                check("character row groups", sorted(Counter(sign_rows).values()),
                      [size >> rank] * (1 << rank))
                nullity = sum(v == 0 for v in outputs)
                check("kernel mass", nullity, size >> rank)
                kernels += nullity
                totals[q, rank] += 1
                cases += 1
            check("expected kernel size", kernels, seed_count + (size-1)*(seed_count >> q))
            for mass in masses[1:]:
                check("shift surjection", sorted(mass.items()),
                      [(v, seed_count >> q) for v in range(size)])
    reject("constant seed", "uniform forms",
           lambda: check("uniform forms", [seed_count, 0], [seed_count//2]*2))
    return cases, tuple(sorted(totals.items()))


def main():
    parameter_audit()
    energies = kernel_audit()
    interval_audit()
    samples = sample_audit()
    cells = head_audit()
    pinned, total, annealed, ties = box_audit()
    joint = product_audit()
    runs = pieces_audit()
    lost, worst = rounding_audit()
    misses = controlled_audit()
    cases, ranks = cubic_audit()
    digest = TRACE.hexdigest()
    summary = (f"central floor(1000 ED^2)={energies} sample={samples} head_cells={cells}\n"
               f"pins={pinned} rectangles={total} P2_numerator={annealed} isolated_ties={ties}\n"
               f"joint={joint} runs={runs} rounded={lost} worst={worst} tie_faults={misses}\n"
               f"cubic={cases} ranks={ranks}\n"
               f"checks={CHECKS} mutations={len(FAULTS)} trace={digest}")
    print(summary)
    require("audit digest", digest == EXPECTED)


if __name__ == "__main__":
    main()
