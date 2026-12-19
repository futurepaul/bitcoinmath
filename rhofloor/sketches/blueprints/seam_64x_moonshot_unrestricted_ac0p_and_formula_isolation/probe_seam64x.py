#!/usr/bin/env python3
"""Exact replay of the small witnesses in Seam 64X. No project imports."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, prod
from operator import xor
from functools import reduce


def check(name, observed, expected):
    if observed != expected:
        raise ValueError((name, observed, expected))


def parity(x):
    return x.bit_count() % 2


def sign(x):
    return (-1) ** x


def span(rows):
    words = {0}
    for row in rows:
        words |= {x ^ row for x in words}
    return words


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def orthogonal(rows, n):
    return [x for x in range(1 << n) if not any(parity(x & r) for r in rows)]


def live_pairs():
    """Check the actual mixture, residual and signed marked marginal, both orders."""
    total = 0
    for d in range(1, 5):
        n = 1 << d
        z = 2 * n - 1
        for shifted, reverse in product(range(2), repeat=2):
            # The diagonal never uses the shifted components.
            for diagonal in range(2 - shifted):
                mass, mark = Counter(), Counter()
                prob = Q(1, 16) if shifted else Q(1, 8 * n)
                for a, c in product(range(2), repeat=2):
                    if not diagonal and not c:
                        continue
                    offsets = range(n if shifted else 1)
                    for h, u in product(offsets, range(n)):
                        pair = (2 * u + a, 2 * (u ^ h) + c)
                        if reverse:
                            pair = pair[::-1]
                        if u:
                            mass[pair] += prob / ((n - 1) * len(offsets))
                        weight = sign(a + diagonal * c) / prob
                        mark[pair] += prob * weight * sign(parity(u)) / len(offsets)
                full = Counter()
                expected = Counter()
                for x, y in product(range(2 * n), repeat=2):
                    pair = (y, x) if reverse else (x, y)
                    ok = shifted or x // 2 == y // 2
                    eligible = ok and (diagonal or y % 2)
                    size = (n - 1) * (n if shifted else 1)
                    share = prob / size if eligible and x >= 2 else 0
                    check("live atom", mass[pair], share)
                    base = Q(int(bool(x and y)), z * z)
                    residual = base - share
                    check("live residual", residual >= 0, True)
                    full[pair] = residual + mass[pair]
                    if eligible:
                        expected[pair] = Q(sign(parity(x) + diagonal * (y % 2)),
                                           n if shifted else 1)
                    total += 1
                check("marked measure", dict(mark), dict(expected))
                check("base total", sum(full.values()), 1)
                check("live total", sum(mass.values()), prob * (4 if diagonal else 2))
    return total


def simulation():
    # Exhaust all truth tables on three points per fiber, with nonbalanced error.
    gaps = [Q(i.bit_count() - (j.bit_count()), 3)
            for j in range(8) for i in range(8)]
    histogram = Counter()
    for i, j in product(range(64), repeat=2):
        e0, e1 = ((b & 7).bit_count() for b in (i ^ j, (i ^ j) >> 3))
        err = Q(e0 + e1, 6)
        loss = abs(gaps[i] - gaps[j])
        check("fiber penalty", loss <= 2 * err, True)
        histogram[e0, e1, loss] += 1
    check("unbalanced flip", gaps[1] - gaps[0], Q(1, 3))
    # At t=4 the weight in (1) still matters.
    check("four-step penalty", 2 * 4 * (gaps[1] - gaps[0]) / 6, Q(4, 9))
    for a, b in product(range(4), repeat=2):
        expected = 64 * comb(3, a) * comb(3, b)
        check("fiber multiplicity", sum(c for (x, y, _), c in histogram.items()
                                         if (a, b) == (x, y)), expected)
    return sum(histogram.values()), histogram[1, 0, Q(1, 3)], max(
        d for a, b, d in histogram if a + b == 1)


def pivots():
    # Three disjoint bases with parallel and nonparallel copies.
    columns = (1, 2, 4, 3, 5, 4, 7, 2, 1)
    bases = [frozenset(range(i, i + 3)) for i in (0, 3, 6)]

    def basis(indices):
        return len(span([columns[i] for i in indices])) == 8

    def merge(left, right, alpha):
        if left == right:
            return Counter({left: Q(1)})
        i = min(left - right)
        j = next(j for j in sorted(right - left)
                 if basis((left - {i}) | {j}) and basis((right - {j}) | {i}))
        law = Counter()
        for prob, sub in ((1 - alpha, merge(left ^ {i, j}, right, alpha)),
                          (alpha, merge(left, right ^ {i, j}, alpha))):
            for chosen, weight in sub.items():
                law[chosen] += prob * weight
        return law

    law = Counter({bases[0]: Q(1)})
    for step in (1, 2):
        old, law = law, Counter()
        for left, p in old.items():
            for item, weight in merge(left, bases[step], Q(step, step + 1)).items():
                law[item] += p * weight
    check("basis samples", all(basis(s) for s in law), True)
    check("basis mass", sum(law.values()), 1)
    for k in range(4):
        for indices in combinations(range(9), k):
            mass = sum(p for s, p in law.items() if s.issuperset(indices))
            if k <= 1:
                check("basis marginal", mass, Q(1, 3 ** k))
            check("basis inclusion", mass <= Q(1, 3 ** k), True)
    # The unrounded mixture places a whole basis together too often.
    check("naive inclusion fails", Q(1, 3) > Q(1, 27), True)
    return len(law), sum(v * v for v in law.values())


def toeplitz():
    # Pair triangularity for every pair of live sets and vote coefficients.
    histogram = Counter()
    for zset, uset, coeff in product(range(16), range(32), range(1, 4)):
        offset = (coeff & -coeff).bit_length() - 1
        pairs = [j for j in range(4) if zset >> j & 1 and uset >> (j + offset) & 1]
        selected = sum(1 << (j + offset) for j in pairs)
        check("triangular minor", rank([(coeff << j) & selected for j in pairs]),
              len(pairs))
        histogram[len(pairs)] += 1
    for k in range(5):
        check("pair law", histogram[k], 6 * comb(4, k) * 3 ** (4 - k))

    # Condition on z0+z1+z3=u0 and u5=u0. Eliminate z0, retain 2 of 4 free z's.
    joint = Counter()
    for small in range(32):
        u = small + ((small & 1) << 5)
        raw = [u & 31, (u >> 1) & 31]
        effective = [(r >> 1) ^ ((r & 1) * 5) for r in raw]
        for pair in combinations(range(4), 2):
            live = sum(1 << j for j in pair)
            d = rank([row & live for row in effective])
            votes = Counter()
            for y in range(16):
                z = 2 * y + (parity(y & 5) ^ (u & 1))
                check("flat", (parity(z & 11), u >> 5), (u & 1, u & 1))
                word = tuple(parity(z & r) for r in raw)
                check("pivot substitution", tuple(parity(y & r) ^ (u & raw[i] & 1)
                                                   for i, r in enumerate(effective)), word)
                # The two coefficients occur at adjacent reversed-convolution indices.
                poly = reduce(xor, (u << (4 - j) for j in range(5) if z >> j & 1), 0)
                check("reversed product", ((poly >> 4) & 1, (poly >> 5) & 1), word)
                votes[y & ~live, word] += 1
            check("vote fibers", (len(votes), set(votes.values())), (4 * 2 ** d, {2 ** (2 - d)}))
            joint[d] += 1
    return tuple(histogram[i] for i in range(5)), tuple(joint[i] for i in range(3))


def overlap():
    law = Counter()
    for triples in product(range(8), repeat=3):
        images = [reduce(xor, (triples[j] for j in range(3) if i >> j & 1), 0)
                  for i in range(1, 8)]
        y = images.count(0)
        law[y] += 1
        for h in range(1, 8):
            partial = sum(sign(i) * comb(y, i) for i in range(h))
            check("truncated sieve", abs(partial - (y == 0)) <= comb(y, h), True)
    for k in range(3):
        check("pair moments", sum(comb(y, k) * v for y, v in law.items()),
              comb(7, k) * 8 ** (3 - k))
    check("dependent triples", sum(comb(y, 3) * v for y, v in law.items()), 28 + 7 * 8)
    check("avoidance", Q(law[0], 512), prod(1 - Q(1, 2 ** i) for i in (1, 2, 3)))
    return tuple(law[i] for i in (0, 1, 3, 7))


def fractional():
    # H=2, every possible firing set and every sample at a heterogeneous load.
    probabilities = (Q(1), Q(1, 2), Q(1, 3), Q(0), Q(3, 4))
    samples = range(32)
    law = {s: prod(p if s >> i & 1 else 1 - p for i, p in enumerate(probabilities))
           for s in samples}
    check("sample mass", sum(law.values()), 1)
    deficits = Counter()
    for active in samples:
        hits = [p for i, p in enumerate(probabilities) if active >> i & 1]
        def elementary(k):
            return sum(prod(c) for c in combinations(hits, k))
        miss = int(bool(active)) * prod(1 - p for p in hits)
        avg = 0
        for selected, prob in law.items():
            y = (selected & active).bit_count()
            lower = y - comb(y, 2)
            check("one-sided", lower <= int(y > 0), True)
            avg += prob * lower
        check("averaged minorant", avg, elementary(1) - elementary(2))
        deficit = int(bool(active)) - avg
        check("fractional error", miss <= deficit <= miss + elementary(3), True)
        deficits[deficit] += 1
    # Complete Walsh spectrum of the shorter masked inner product.
    spectrum = Counter()
    for left, right, pad in product(range(8), range(8), range(2)):
        coefficient = sum(sign(parity(a & b) ^ e ^ parity(a & left) ^ parity(b & right) ^ (e * pad))
                          for a, b, e in product(range(8), range(8), range(2)))
        check("Walsh pin", coefficient, (16 * sign(parity(left & right))) if pad else 0)
        spectrum[coefficient] += 1
    return len(deficits), max(deficits), tuple(spectrum[i] for i in (-16, 0, 16))


def formula():
    # Two candidate formulas with different frequent variables and a common live pool.
    def evaluate(k, x):
        a, b, c, d, e = [(x >> ((i + k) % 5)) & 1 for i in range(5)]
        return (a & b) ^ ((a ^ c) & (d | e))

    totals = Counter()
    for pool in combinations(range(5), 3):
        live = sum(1 << j for j in pool)
        for x in range(32):
            terms, hits = [], []
            for k in (0, 1):
                hits.append(evaluate(k, x))
                # Replay with up to one private live mark. Second mark depends on first.
                for a in range(2):
                    j = (k + 1 + a) % 5
                    for b in range(2):
                        marks = (1 << k) + (1 << j)
                        pin = (a << k) + (b << j)
                        if (marks & live).bit_count() > 1:
                            continue
                        if x & marks == pin:
                            terms.append(evaluate(k, (x & ~marks) | pin))
            old, new = any(hits), any(terms)
            totals[old, new] += 1
            check("no false hit", new and not old, False)
    # GF(8) table P(a)=a^3+a, trace via a fixed coordinate.
    def multiply(a, b):
        x = reduce(xor, (a << i for i in range(3) if b >> i & 1), 0)
        for j in (4, 3):
            if x >> j & 1:
                x ^= 11 << (j - 3)
        return x

    table = [(multiply(multiply(x, x), x) ^ x) & 1 for x in range(8)]
    anf = [i for i in range(8) if sum(table[j] for j in range(8) if i & j == j) % 2]
    check("Frobenius bound", max(i.bit_count() for i in anf), 2)
    for x in range(8):
        check("XOR replay", sum(x & i == i for i in anf) % 2, table[x])
    return tuple(totals[k] for k in ((False, False), (True, False), (True, True))), tuple(anf)


def gf4(a, b):
    return (a * (b & 1)) ^ ((a << 1) * (b >> 1)) ^ (7 * (a >> 1) * (b >> 1))


def lines():
    # All affine lines in GF(4)^2, binary rank and the good monomials.
    pts = tuple(product(range(4), repeat=2))
    checks = set()
    for (x, y), (dx, dy) in product(pts, pts[1:]):
        line = frozenset((x ^ gf4(dx, a), y ^ gf4(dy, a)) for a in range(4))
        checks.add(line)
    check("affine count", len(checks), 20)
    rows = [sum(1 << pts.index(p) for p in line) for line in checks]
    binary_rank = rank(rows)
    def power(x, k):
        return reduce(gf4, [x] * k, 1)
    valid = set()
    for i, j in pts:
        if all(reduce(xor, (gf4(power(x, i), power(y, j)) for x, y in line)) == 0
               for line in checks):
            valid.add((i, j))
    good = {(i, j) for i, j in pts if i | j != 3}
    check("rotated zeros", good <= valid, True)
    check("scalar extension", len(valid), 16 - binary_rank)
    # A concrete finite positivity check and an integer bound for huge h.
    # (1-p)^b <= 1/(1+bp) by Bernoulli on the reciprocal.
    check("rate certificate", Q(1, 1 + (12 << 120) * Q(1, 1 << 120)) < Q(1, 12), True)
    delta, eta = Q(1, 64), Q(1, 512)
    distance = delta * (delta - eta) * (delta - eta - eta / (1 - eta))
    return len(checks), binary_rank, len(good), distance


def algebra():
    # Binary 3 by 3 matrix polynomials, represented by nonzero unit-word pairs.
    one = frozenset((i, i, "") for i in range(3))
    def letter(i, w):
        return frozenset({(i, (i + len(w)) % 3, w)})
    def multiply(a, b):
        out = set()
        for (i, j, x), (k, l, y) in product(a, b):
            if j == k and len(x + y) <= 4 and "xx" not in x + y and "yy" not in x + y:
                out.symmetric_difference_update({(i, l, x + y)})
        return frozenset(out)
    def select(terms, mask):
        return reduce(xor, (v for j, v in enumerate(terms) if mask >> j & 1), frozenset())
    x = letter(0, "x")
    ys = [letter(i, "y") for i in range(3)]
    zs = [x, letter(2, "yx"), letter(0, "xy"), letter(2, "yxy")]
    check("zero product", {multiply(a, b) for a, b in product(zs, repeat=2)}, {frozenset()})
    normal = {}
    for z, y in product(range(16), range(8)):
        normal[z, y] = multiply(one ^ select(zs, z), one ^ select(ys, y))
    check("unique form", len(set(normal.values())), 128)
    seen = {one}
    for _ in range(128):
        enlarged = seen | {multiply(v, one ^ a) for v, a in product(seen, [x] + ys)}
        if enlarged == seen:
            break
        seen = enlarged
    check("generated block", seen, set(normal.values()))
    shifts = Counter()
    for (z, y), mat in normal.items():
        left, right = y >> 2, (y >> 1) & 1
        step = 1 + 2 * left + 4 * right + 8 * left * right
        shifts[step] += 1
        for alpha, beta in product(range(2), repeat=2):
            actual = multiply(mat, one ^ select([x, ys[0]], alpha + 2 * beta))
            check("right action", actual, normal[z ^ (step * alpha), y ^ beta])
    def comm(a, b):
        # Here a and b are involutions.
        ab = multiply(a, b)
        return multiply(ab, ab)
    c = [one ^ letter(i, "x") ^ letter(i, "y") for i in range(3)]
    nested = comm(comm(c[0], c[1]), comm(c[2], c[0]))
    check("fourth length", nested, one ^ letter(0, "xyxy") ^ letter(0, "yxyx"))
    return len(seen), tuple(sorted(shifts.items()))


def links():
    # Exact joint orbit law in K3, all GF(4) modes and row Grams.
    pts = tuple(product(range(4), repeat=2))
    def central(a, b):
        return gf4(a[0], b[1]), gf4(a[1], b[0])
    def mode(c, pt):
        return sign((gf4(c[0], pt[0]) ^ gf4(c[1], pt[1])) & 1)
    joint = Counter()
    for a, b, w in product(pts, repeat=3):
        u, v = central(a, b)
        joint[(b, w), (a, (w[0] ^ u, w[1] ^ v))] += 1
    check("orbit multiplicity", set(joint.values()), {1})
    all_labels = tuple(product(pts, repeat=2))
    for slot in range(2):
        check("label laws", Counter(k[slot] for k in joint), Counter({x: 16 for x in all_labels}))
    profile = Counter()
    for c in pts:
        matrix = {a: [mode(c, central(a, b)) for b in pts] for a in pts}
        for a, other in product(pts, repeat=2):
            inner = sum(i * j for i, j in zip(matrix[a], matrix[other]))
            same = all(not ci or x == y for ci, x, y in zip(c, a, other))
            check("Gram", inner, 16 * int(same))
        support = sum(bool(x) for x in c)
        profile[support] += len({tuple(row) for row in matrix.values()})
    return len(joint), tuple(profile[i] for i in range(3))


def privacy():
    # A small asymmetric binary triple. The four elementary products span C.
    n = 7
    A, B = (93, 98), (21, 122)
    C = tuple(a & b for a, b in product(A, B))
    offsets = orthogonal(B, n)
    slopes = orthogonal(C, n)
    distance = min(w.bit_count() for w in span(C) if w)
    check("product distance", distance, 3)
    square = [a & b for a, b in product(A, A)]
    check("square entries", square, [93, 64, 64, 98])
    check("square fails", min(w.bit_count() for w in span(square) if w), 1)
    def project(h, subset):
        return tuple((h >> j) & 1 for j in subset)
    leaking = []
    for size in range(4):
        for subset in combinations(range(n), size):
            histogram = Counter(project(h, subset) for h in slopes)
            if len(histogram) != 2 ** size:
                leaking.append(subset)
            else:
                check("uniform projection", set(histogram.values()), {len(slopes) // 2 ** size})
    check("first leak", len(leaking[0]), distance)

    def basis(words):
        rows = []
        for w in words:
            if w not in span(rows):
                rows.append(w)
        return rows
    hb = basis(offsets)
    ha = basis(orthogonal(A, n))
    def linear(rows, index):
        return reduce(xor, (row for j, row in enumerate(rows) if index >> j & 1), 0)
    certificates = {linear(hb, w): w for w in range(1 << len(hb))}
    check("dual uniqueness", len(certificates), len(offsets))
    full = (1 << n) - 1

    def record(x, p, q):
        X = linear(A, x)
        first = p & (full ^ X)
        second = q & X
        v = first ^ second
        y = sum(parity(v & b) << j for j, b in enumerate(B))
        w = certificates[v ^ y]
        # Raw parity-chain states, including check outputs and the coefficient certificate.
        ha_states = tuple(parity(X & row & ((1 << i) - 1)) for row in ha for i in range(1, n + 1))
        hb_states = tuple(linear(hb[:i], w) for i in range(1, len(hb) + 1))
        a_chain, b_chain = [], []
        for row in ha:
            partial = 0
            for j in range(n):
                partial ^= ((X >> j) & 1) * ((row >> j) & 1)
                a_chain.append(partial)
        total = 0
        for j, row in enumerate(hb):
            if w >> j & 1:
                total ^= row
            b_chain.append(total)
        check("partial A", ha_states, tuple(a_chain))
        check("partial B", hb_states, tuple(b_chain))
        check("A checks", (X & 3, any(parity(X & a) for a in ha)), (x, False))
        check("B checks", hb_states[-1], v ^ y)
        return (x, X, first, second, v, y, w, ha_states, hb_states, y == 0)

    cache = {(x, v): record(x, v, v) for x, v in product(range(4), range(128))}
    def selected_trace(x, p, q):
        X = linear(A, x)
        v = (p & (X ^ full)) ^ (q & X)
        return cache[x, v]

    def observe(trace, p, q):
        _, X, _, _, v, _, w = trace[:7]
        i = (v + w) % n
        c = 1 - ((X >> i) & 1)
        bit = ((p, q)[c] >> i) & 1
        j = (i + bit * (1 + (w % 6))) % n
        d = 1 - ((X >> j) & 1)
        return ((i, c, bit), (j, d, ((p, q)[d] >> j) & 1))

    # Independent oracle from all coset representatives and lazy opposite bits.
    oracle = {}
    for x, y in product(range(4), repeat=2):
        histogram = Counter()
        for v in range(128):
            if v ^ y not in offsets:
                continue
            tr = cache[x, v]
            check("oracle syndrome", tr[5], y)
            i = (v + tr[6]) % 7
            side = 1 ^ (tr[1] >> i & 1)
            for first, fresh in product(range(2), repeat=2):
                j = i if not first else (i + 1 + tr[6] % 6) % 7
                last = fresh if i != j else first
                answers = ((i, side, first), (j, 1 ^ (tr[1] >> j & 1), last))
                histogram[tr, answers] += 4
        oracle[x, y] = histogram

    laws, keys, upgrades = 0, 0, 0
    for x, d0, d1 in product(range(4), repeat=3):
        law = Counter()
        y = (d0 & (3 ^ x)) | (d1 & x)
        for a, h in product(offsets, slopes):
            p, q = a ^ d0, a ^ h ^ d1
            tr = selected_trace(x, p, q)
            check("selected values", tr[5], y)
            law[tr, observe(tr, p, q)] += 1
            if y:
                continue
            for i in range(2):
                s = 1 << i
                if not (d0 | d1) & s:
                    continue
                new = (a ^ (d0 & ~s), a ^ h ^ (d1 & ~s))
                check("only opposite", (p ^ new[0], q ^ new[1]), (x & s, (x ^ 3) & s))
                check("old wires", selected_trace(x, *new), tr)
                sibling = x ^ s
                before, after = selected_trace(sibling, p, q), selected_trace(sibling, *new)
                check("sibling", (before[5], before[-1], after[5], after[-1]), (s, False, 0, True))
                upgrades += 1
        check("adaptive law", law == oracle[x, y], True)
        keys += len(law)
        laws += 1
    for k in range(3):
        for subset in combinations(range(3), k):
            for bit in (0, 1):
                law = Counter(project(v, subset) for v in range(8) if parity(v) == bit)
                check("partial shares", law, Counter({v: 2 ** (2 - k) for v in product(range(2), repeat=k)}))
    return tuple(leaking), laws, keys, upgrades


def replay():
    pair_hist, votes = toeplitz()
    shrink, anf = formula()
    leak, laws, keys, upgrades = privacy()
    return {
        "pair entries": live_pairs(),
        "simulation": simulation(),
        "rounding": pivots(),
        "live diagonals": pair_hist,
        "pivot fibers": votes,
        "overlap": overlap(),
        "fractional": fractional(),
        "common pool": shrink,
        "ANF": anf,
        "lines": lines(),
        "quotient": algebra(),
        "link": links(),
        "first leaks": leak,
        "adaptive": (laws, keys),
        "upgrades": upgrades,
    }


EXPECTED = {
    "pair entries": 8160,
    "simulation": (4096, 192, Q(1, 3)),
    "rounding": (33, Q(65, 1944)),
    "live diagonals": (486, 648, 324, 72, 6),
    "pivot fibers": (12, 108, 72),
    "overlap": (168, 294, 49, 1),
    "fractional": (11, Q(1), (28, 64, 36)),
    "common pool": (120, 41, 159),
    "ANF": (2, 4, 6),
    "lines": (20, 9, 7, Q(3065, 1224736768)),
    "quotient": (128, ((1, 32), (3, 32), (5, 32), (15, 32))),
    "link": (4096, (1, 24, 144)),
    "first leaks": ((0, 2, 4), (1, 5, 6), (3, 4, 6)),
    "adaptive": (64, 6144),
    "upgrades": 8192,
}


def data_checks():
    witness = replay()
    obligations = {k: (lambda w, name=k: w[name] == EXPECTED[name]) for k in EXPECTED}
    edits = [
        ("missing transposes", "pair entries", 4080),
        ("lose factor two", "simulation", (4096, 192, Q(1, 6))),
        ("single basis", "rounding", (3, Q(1, 3))),
        ("reverse triangularity", "live diagonals", (6, 72, 324, 648, 486)),
        ("ignore pivots", "pivot fibers", (0, 120, 72)),
        ("invent independence", "overlap", (169, 293, 49, 1)),
        ("omit pad", "fractional", (11, Q(1), (28, 0, 36))),
        ("drop path errors", "common pool", (120, 0, 200)),
        ("miss a product", "ANF", (2, 4)),
        ("wrong extension", "lines", (20, 10, 7, Q(3065, 1224736768))),
        ("forget double conjugation", "quotient", (128, ((1, 32), (3, 32), (5, 32), (7, 32)))),
        ("flatten modes", "link", (4096, (1, 96, 144))),
        ("miss one obstruction", "first leaks", ((0, 2, 4), (1, 5, 6))),
        ("merge transcripts", "adaptive", (64, 4096)),
        ("skip siblings", "upgrades", 0),
    ]
    mutations = {label: (name, {**witness, name: new}) for label, name, new in edits}
    return witness, obligations, mutations


if __name__ == "__main__":
    results = replay()
    check("fixture labels", tuple(results), tuple(EXPECTED))
    for label, value in results.items():
        check(label, value, EXPECTED[label])
        print(label, value)
