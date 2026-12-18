"""Seam 48I. Exhaustive small instances and exact arithmetic controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

ORDERS = ((2, 3), (3, 2))


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def transpose(rows):
    return list(zip(*rows, strict=True))


def eliminate(rows, p):
    pivots = {}
    for row in rows:
        a = list(row)
        for j in range(len(a)):
            c = a[j] % p
            if c:
                if j in pivots:
                    a = [(x - c * y) % p for x, y in zip(a, pivots[j], strict=True)]
                else:
                    pivots[j] = [(x * pow(c, -1, p)) % p for x in a]
                    break
    return len(pivots)


def rank(rows, p):
    r = eliminate(rows, p)
    check(r == eliminate(transpose(rows), p), "row vs column rank")
    return r


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True)) % 5


def rows_of(mask, n):
    return [[(mask >> (n * i + j)) & 1 for j in range(n)] for i in range(n)]


def hilbert(rows, q, d):
    n = len(rows)
    words = [[1] * n]
    for k in range(1, d + 1):
        for chosen in combinations(rows, k):
            words.append([int(all(column)) for column in transpose(chosen)])
    return rank(words, q)


def projection_tests():
    totals = [0, 0]
    cases = 0
    for mask in range(1 << 9):
        cases += 1
        a = rows_of(mask, 3)
        b = rows_of(mask ^ 273, 3)
        for side, (p, q) in enumerate(ORDERS):
            x, y = (a, b) if p == 2 else (b, a)
            for u, v in ((x, y), (transpose(x), transpose(y))):
                h = rank(u, p)
                for d in (1, 2):
                    dim = hilbert(v, q, d)
                    lhs = sum(comb(3 - dim, j) for j in range(d + 1))
                    check(lhs <= p**h, "projected syndrome inequality")
                    totals[side] += int(lhs == p**h)
    check(cases == 512, "all equality splits")
    # A directed witness to an actual change under transposition.
    rect = [[1, 0, 0], [1, 0, 0], [1, 0, 0]]
    check((hilbert(rect, 3, 1), hilbert(transpose(rect), 3, 1)) == (2, 1),
          "direction of evaluation space")
    rejected = 0
    for p, q in ORDERS:
        x = [[int(p == 2)] * 4 for _ in range(4)]
        y = [[int(q == 2)] * 4 for _ in range(4)]
        for d in (1, 2):
            h, dim = rank(x, p), hilbert(y, q, d)
            rejected += sum(comb(4 - dim, j) for j in range(d + 1)) > p**h
    check(rejected == 4, "unrefined principal block")
    return tuple(totals), rejected


def mul(a, b, modulus):
    """Polynomial basis over two, with the top monomial included."""
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return value


def xor(values):
    result = 0
    for v in values:
        result ^= v
    return result


def hybrid_tests():
    # 16 addresses. Embed their four coordinate bits in an eight-bit field.
    for size, mod in ((16, 19), (256, 283)):
        for a in range(1, size):
            check(len({mul(a, x, mod) for x in range(size)}) == size, "field")
    addresses = range(16)
    powers = [[1, a] for a in addresses]
    all_short = list(combinations(addresses, 2)) + list(combinations(addresses, 4))
    collisions = []
    for s in all_short:
        if all(xor(powers[a][i] for a in s) == 0 for i in range(2)):
            collisions.append(s)
    check(len(collisions) == 140 and all(len(s) == 4 for s in collisions),
          "Vandermonde girth")
    # Nonzero slope recovers the row even for a row-dependent pair.
    slopes = []
    for u in range(256):
        a, b = u % 16, (u // 16 + u + 1) % 16
        if a == b:
            b ^= 1
        c = a ^ b
        slopes.append((c, mul(c, u, 283)))
    check(len(set(slopes)) == 256, "row recovery")
    # The small hash uses one field multiplier, without the long-word stage.
    hashes = [[mul(a, z, 19) >> 2 for a in addresses] for z in range(1, 16)]
    for i, j in combinations(addresses, 2):
        check(sum(h[i] == h[j] for h in hashes) == 3, "hash collision rate")
    buckets = Counter()
    for s in collisions:
        counts = [sum(v % 2 for v in Counter(h[a] for a in s).values()) for h in hashes]
        check(sum(counts) >= 24, "isolated bucket lower bound")
        buckets[tuple(sorted(Counter(counts).items()))] += 1
    us = [sum(x << (2 * j) for j, x in enumerate(blocks))
          for blocks in product(range(1, 4), repeat=4)]
    check(len(us) == 81 and len(hashes) == 15, "rows and common hashes")
    chosen = [collisions[u % len(collisions)] for u in us]
    ranks = []
    for h in hashes:
        chars = []
        masks = []
        for u, s in zip(us, chosen, strict=True):
            masked = xor(u & (3 << (2 * h[a])) for a in s)
            masks.append(masked)
            row = []
            for v in range(256):
                bit = xor(((u & v) >> (2 * h[a]) & 3).bit_count() % 2 for a in s)
                check(bit == (masked & v).bit_count() % 2, "actual slot parity")
                row.append(1 - 2 * bit)
            chars.append(row)
        check(rank(chars, 3) == len(set(masks)), "character rank on a common hash")
        ranks.append(len(set(masks)))
    return sorted(buckets.values()), min(ranks), max(ranks), sum(ranks)


def fibre_tests():
    points = list(product(range(5), repeat=3))
    unit = (1, 0, 0)
    zero = (0, 0, 0)
    normal = (0, 1, 0)
    # All full-rank X with X_1 + 2 X_2 = unit, a nontrivial frozen direction.
    fibre = [(tuple((c - 2 * x) % 5 for c, x in zip(unit, b, strict=True)), b)
             for b in points if b[1:] != (0, 0)]
    check(len(fibre) == 120, "fibre size")
    words = {(j, 2 * j % 5) for j in range(5)}
    counts = Counter()
    for z in points:
        if dot(unit, z):
            continue
        law = Counter((dot(a, z), dot(b, z)) for a, b in fibre)
        if z == zero:
            check(law == {(0, 0): 120}, "exceptional zero seed")
        else:
            check(law == {w: 20 if w == (0, 0) else 25 for w in words},
                  "conditional distribution on a code")
        counts.update(law)
    check(counts == {w: 600 for w in words}, "average over annihilator")
    for beta in words:
        for a, b in fibre:
            check(sum((dot(a, z), dot(b, z)) == beta for z in points) == 5,
                  "conditional multiplicity")
    # Independently enumerate the residual random equation, including all
    # dependent rows. Use a nonconstant error depending on the address seed.
    variances = []
    for first, second in product(range(5), repeat=2):
        domain = [z for z in points if z != zero and dot(unit, z) == first]
        err = {z: int((z[1] + 2 * z[2]) % 5 in (0, 1)) for z in domain}
        vals = [sum(err[z] for z in domain if dot(b, z) == second) for b in points]
        mean = F(sum(vals), 125)
        var = F(sum(x * x for x in vals), 125) - mean * mean
        check(mean == F(sum(err.values()), 5) and var <= 4 * mean,
              "collinear-pair variance")
        variances.append(var)
    check(len(variances) == 25, "all projected words")
    check(dot(unit, normal) == 0 and (1, 2) in words, "conditional pivot")
    return min(variances), max(variances), sum(variances)


def decoder_tests():
    pts = list(product(range(5), repeat=2))
    labels = (1, 2, 0, 0)
    errors = []
    for p, q in ORDERS:
        legal = [bits for bits in product(range(2), repeat=4)
                 if (sum(bits[:2]) - sum(bits[2:])) % p == 0]
        total, failures, unsigned = 0, 0, 0
        for w, y in product(pts, repeat=2):
            # The chosen u lies over w. The affine offset depends on u.
            u = (*w, (w[0] + w[1]) % 5)
            tau = (1, 3, 2)
            for j in range(5):
                ds, wrong = [], []
                for lam in range(1, 5):
                    v = tuple((t + lam * x) % 5 for t, x in zip(tau, (*y, 0), strict=True))
                    e = (-1 - lam * j - dot(u, tau)) % 5
                    bits = legal[(w[0] + 5 * y[1] + j + 2 * lam) % len(legal)]
                    foreign = [x ^ int((r + dot(u, v) + e) % 5 == 0)
                               for r, x in zip(labels, bits, strict=True)]
                    signed = sum(foreign[:2]) - sum(foreign[2:])
                    ds.append(int(signed % p != 0))
                    wrong.append(int(sum(foreign) % p != 0))
                    weight = sum(foreign[:2] + [1 - bit for bit in foreign[2:]])
                    check((weight - 2) % p == signed % p, "signed weight")
                failures += all(ds) != (dot(w, y) == j)
                unsigned += all(wrong) != (dot(w, y) == j)
                total += 1
        check(total == 3125 and failures == 0, "affine decoder")
        for w, x in product(pts, repeat=2):
            counts = Counter((dot(w, y) - dot(x, y)) % 5 for y in pts)
            check(counts == ({0: 25} if w == x else dict.fromkeys(range(5), 5)),
                  "orthogonality")
            check(25 % q != 0, "invertible order")
        errors.append(unsigned)
    return errors


def weight_tests():
    # Predict k from its residue and the exact weight in a random half.
    # Each residue indicator is represented in the binomial basis mod q.
    n = 36
    worst = []
    for q, period in ((2, 16), (3, 9)):
        for residue in range(period):
            coeff = []
            for k in range(period):
                coeff.append((int(k == residue) -
                              sum(c * comb(k, i) for i, c in enumerate(coeff))) % q)
            for k in range(n + 1):
                check(sum(c * comb(k, i) for i, c in enumerate(coeff)) % q
                      == int(k % period == residue), "binomial period")
        probs = []
        for k in range(n + 1):
            candidates = list(range(k % period, n + 1, period))
            bad = total = 0
            for h in range(n // 2 + 1):
                ways = comb(k, h) * comb(n - k, n // 2 - h)
                total += ways
                if min(candidates, key=lambda a: abs(a - 2 * h)) != k:
                    bad += ways
            check(total == comb(n, n // 2), "hypergeometric normalization")
            probs.append(F(bad, total))
        check(max(probs) <= F(4 * n, period * period), "one-level tail")
        worst.append(max(probs))
    return worst


def phase_norm(coeff):
    # Squared norm at a primitive p-th root, as an integer.
    if len(coeff) == 2:
        return (coeff[0] - coeff[1]) ** 2
    x, y, z = coeff
    return x * x + y * y + z * z - x * y - x * z - y * z


def pairing_tests():
    # Five rows, one field coordinate, and length-two lists.  The law of a
    # pair is uniform *within* a conditional fibre, with size-biased labels.
    field = range(5)
    left = [[(x >> (y % 3)) & 1 for y in field] for x in field]
    target = [[int((x * y + 2) % 5 == 0) for y in field] for x in field]
    right = [[left[x][y] ^ target[x][y] ^ int((x, y) in ((0, 1), (1, 4)))
              for y in field] for x in field]
    pairs = list(product(field, repeat=2))
    freqs = list(product(field, repeat=4))
    coeffs = []
    for freq in freqs:
        coeff = 1
        for digit in freq:
            coeff *= -2 if digit else 3
        coeffs.append(coeff)
    check(sum(map(abs, coeffs)) == 11**4 and max(coeffs) == 3**4,
          "Fourier norms")
    # Exact inverse transform in Q[omega] by reducing the five coefficients
    # against 1 + omega + ... + omega^4. The inputs here include the shift.
    for t in freqs:
        cyclo = [0] * 5
        for freq, c in zip(freqs, coeffs, strict=True):
            cyclo[dot(t, freq)] += c
        cyclo[0] -= 5**4 * (-1)**t.count(0)
        check(len(set(cyclo)) == 1, "inverse Fourier product")
    stats = []
    for p, q in ORDERS:
        groups = {}
        for a, b in pairs:
            sig = tuple((left[a][y] + left[b][y]) % p for y in field)
            groups.setdefault(sig, []).append((a, b))
        law = {x + y: F(1, 25 * len(group)) for group in groups.values()
               for x, y in product(group, repeat=2)}
        check(sum(law.values()) == 1 and 625 * sum(w*w for w in law.values()) == len(groups),
              "conditional density second moment")
        check(all(sum(w for t, w in law.items() if t[:2] == x) == F(1, 25)
                  for x in pairs), "pair marginal")
        value = lower = squared = F(0)
        pulled = []
        for t, mass in law.items():
            row = [xor(right[i][y] for i in t) for y in field]
            pulled.append(row)
            value += mass * F(sum((-1)**(row[y] + sum(target[i][y] for i in t))
                                  for y in field), 5)
        check(rank(pulled, q) <= (1 + rank(right, q))**4, "parity pullback rank")
        for y in field:
            single = [0] * p
            for i in field:
                single[left[i][y]] += (-1)**(right[i][y] + target[i][y])
            lower += F(phase_norm(single)**2, 5**5)
            for sig, group in groups.items():
                counts = [0] * p
                for x in group:
                    counts[sum(left[i][y] for i in x) % p] += (
                        (-1)**sum(right[i][y] + target[i][y] for i in x))
                check(all(not c or j == sig[y] for j, c in enumerate(counts)),
                      "phase cancellation")
                squared += F(phase_norm(counts), 125 * len(group))
        check(value == squared and value >= lower >= (F(3, 4) * F(21, 25)**2)**2,
              "paired moment with two errors")
        marks = {t: [] for t in law}
        for freq in freqs:
            masses = Counter()
            for t, weight in law.items():
                masses[dot(t, freq)] += weight
            heavy = {b for b, w in masses.items() if 5*w*w > 1}
            check(len(heavy)**2 <= 5, "heavy value count")
            for t in law:
                if dot(t, freq) in heavy:
                    marks[t].append(freq)
        dims = [rank(a, 5) for a in marks.values()]
        check(all(len(a) <= 5**k for a, k in zip(marks.values(), dims, strict=True)),
              "marks lie in their span")
        stats.append((len(groups), len(law), value, max(dims)))
    return stats


def table_tests():
    regular = exceptional = 0
    minimum = F(1)
    for columns in product(range(4), repeat=3):
        if 1 in columns and 2 in columns:
            exceptional += 1
            for z, p in product(range(3), range(2)):
                col = columns[z]
                if col in (1, 2):
                    check((p ^ (col & 1)) == (col >> p & 1), "XOR orientation")
            continue
        regular += 1
        # P denotes the row that accepts the switching columns, if any.
        for p, c, s in product(range(11), repeat=3):
            if c + s > 10:
                continue
            high = c + min(p, s)
            low = c + max(0, p + s - 10)
            minimum = min(minimum, F(10 - high + 4 * low, 50))
    check((regular, exceptional, minimum) == (46, 18, F(1, 10)), "table coupling")
    for a, b in product(range(4), repeat=2):
        if a in (1, 2) and b in (1, 2):
            check(bool(a & b) == bool((a & 1) ^ (b >> 1)), "two successes")
    return regular, exceptional, minimum


def error_tests():
    k, t, s = 16, 4, 3
    check(t * s == 12 and k == 16, "comparison dimensions")
    for p in (2, 3):
        missed = set()
        for a, j in product(range(t), range(s)):
            rows = [[int(x ^ y == a * s + j) for y in range(k)] for x in range(k)]
            support = {(x, y) for x, y in product(range(k), repeat=2) if rows[x][y]}
            check(rank(rows, p) == k and len(support) == k and missed.isdisjoint(support),
                  "offset comparison error")
            missed.update(support)
        check(F(len(missed), k**2) == F(t * s, k), "union loss")
    tight = [0, 0]
    cases = 0
    for mask in range(1 << 9):
        cases += 1
        a = rows_of(mask, 3)
        edits = (mask ^ 273).bit_count()
        for i, p in enumerate((2, 3)):
            r = rank(a, p)
            check(r + edits >= 3, "rank perturbation")
            tight[i] += r + edits == 3
    check(cases == 512, "all Boolean perturbations")
    return tuple(tight), F(len(missed), k**2)


def main():
    cases = (
        (projection_tests, ((60, 4), 4)),
        (hybrid_tests, ([60, 80], 31, 49, 577)),
        (fibre_tests, (F(24, 25), F(84, 25), F(196, 5))),
        (decoder_tests, [0, 1600]),
        (weight_tests, [F(3339893, 324111975), F(280909, 1550775)]),
        (pairing_tests, [(8, 89, F(101, 125), 3), (14, 53, F(117, 125), 3)]),
        (table_tests, (46, 18, F(1, 10))),
        (error_tests, ((8, 8), F(3, 4))),
    )
    for test, expected in cases:
        result = test()
        check(result == expected, (test.__name__, result, expected))
        print(test.__name__, result)


if __name__ == "__main__":
    main()
