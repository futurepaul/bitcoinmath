"""Finite checks for Seam 42I. No assertion or floating point dependencies."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def vectors(n, p=2):
    return product(range(p), repeat=n)


def rank(rows, p):
    """Eliminate over the prime field without changing the input."""
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j, value in enumerate(v):
            if not value:
                continue
            if j not in pivots:
                inv = pow(value, -1, p)
                pivots[j] = [a * inv % p for a in v]
                break
            v[:] = [(a - value * b) % p for a, b in zip(v, pivots[j], strict=True)]
    return len(pivots)


def crt(u, v):
    return (3 * u + 4 * v) % 6


def get(table, i, j):
    return table >> crt(i, j) & 1


def check_transfer():
    check(4 * 19**5 > 25**5 and 2**31 * 6**15 > 25**15, "price constants")
    check(F(4, 2 + F(2, 100)) >= F(99, 50), "target gain")
    check(F(180, 2**20) < F(1, 512), "decoder")
    check(F(3, 4)**10 < F(1, 17) and F(5 * 18 * 19, 6 * 17**2) < 1, "witness")
    codes = {5: ((0, 15, 51, 204, 240), (0, 244, 179, 206, 47)),
             3: ((0, 3, 15), (0, 5, 15)), 2: ((0, 1), (0, 1))}
    seen = 0
    for q, (xs, ys) in codes.items():
        for u, v in vectors(2, q):
            law = Counter()
            for a, b in vectors(2, q):
                x, y = xs[(u + a) % q], ys[(v + b) % q]
                law[x, y] += 1
                sigma = (b * u + a * v + a * b) % q
                check(((x & y).bit_count() - u * v - sigma) % q == 0, "mask", q)
                seen += 1
            check(len(law) == q * q and max(law.values()) == 1, "law", q)
        for a, b, t in vectors(3, q):
            rows = [[int((b * u + a * v + a * b - t) % q == 0)
                     for v in range(q)] for u in range(q)]
            for p in (2, 3):
                check(rank(rows, p) <= q, "offset")
    boxes = phases = 0
    for p in (2, 3):
        check({pow(p, i, 5) for i in range(4)} == {1, 2, 3, 4}, "order")
        for start in range(16):
            for d in range(13):
                mat = [[comb(start + j, i) for i in range(d + 1)] for j in range(d + 1)]
                check(rank(mat, p) == d + 1, "binomial box", p, start, d)
                boxes += 1
        # Prime field coefficients in the power basis modulo 1+x+x^2+x^3+x^4.
        def phase(coeffs):
            return tuple((c - coeffs[4]) % p for c in coeffs[:4])

        for mask in range(1, 31):
            ind = [mask >> i & 1 for i in range(5)]
            base = [ind[-i % 5] for i in range(5)]
            check(any(phase(base)), "nonvanishing", p, mask)
            for w in range(5):
                lhs = phase([ind[(w - j) % 5] for j in range(5)])
                rhs = phase([base[(j - w) % 5] for j in range(5)])
                check(lhs == rhs, "slice phase", p, mask, w)
                phases += 1
    print("transfer", seen, "mask choices,", boxes, "boxes,", phases, "slice identities")


def check_witness():
    # Two rows and 20 disjoint minors per prime. The other prime may still
    # have arbitrary nonzero coefficients on the same columns.
    dist = Counter({(0, 0): 1})
    for p in (2, 3):
        for j in range(20):
            cols = [(1, j), (j + 1, 1 + j * (j + 1))]
            check(rank(cols, p) == 2, "minor")
            for a, b in cols:
                def coeff(x):
                    return crt(x, 1 - x) if p == 2 else crt(1 + x, x)
                c, d = coeff(a), coeff(b)
                new = dist.copy()
                for (u, v), n in dist.items():
                    new[(u + c) % 6, (v + d) % 6] += n
                dist = new
    check(sum(dist.values()) == 2**80 and len(dist) == 36, "witness distribution")
    gamma20 = F(3, 4) ** 10
    cap = (F(1, 6) * (1 + gamma20) * (1 + 2 * gamma20))**2
    check(F(max(dist.values()), 2**80) <= cap, "witness cap")
    for a, b in vectors(2, 6):
        mass = sum(n for (u, v), n in dist.items() if u != a and v != b)
        check(F(mass, 2**80) <= 25 * cap < 1, "failed witness")
    # Real expectation in (5), including empty and all-zero lists.
    totals = 0
    for p in (2, 3):
        for size in range(5):
            coefs = list(vectors(size, p))
            for z in coefs:
                nz = sum(pow(sum(x * y for x, y in zip(w, z, strict=True)), p - 1, p)
                         for w in coefs)
                check(F(nz, len(coefs)) == F(p - 1, p) * any(z), "group", p, z)
                totals += 1
    print("witness", sum(dist.values()), "assignments,", totals, "grouped tests")


def check_protocol_and_lifts():
    # Resolving the witness when any of its tested conditions fails is exact.
    # The event of a retry is contained in satisfaction of the witness,
    # even when the rest of a branch has imposed additional conditions.
    trials = 0
    for length in range(1, 8):
        for assignment in vectors(length):
            for size in range(1, length + 1):
                retry = all(assignment[:size])
                if not retry:
                    check(not all(assignment), "false certificate")
                trials += 1
    # 1 + sum_{j>=2} j / 2^(j-1) = 4. Check the geometric remainder.
    for n in range(1, 30):
        partial = sum(F(j, 2**(j - 1)) for j in range(1, n + 1))
        check(partial + F(n + 2, 2**(n - 1)) == 4, "retry cost")
    # For the local complex phase, the squared singular values sum to 4,
    # and the determinant of the Gram matrix is 2-w^j-w^(-j).
    # Its nonzero conjugates solve z^2-5z+5=0 modulo the cyclotomic relation.
    for j in range(1, 5):
        coeff = [2, 0, 0, 0, 0]
        coeff[j] -= 1
        coeff[-j] -= 1
        square = [sum(coeff[i] * coeff[(k - i) % 5] for i in range(5))
                  for k in range(5)]
        poly = [square[k] - 5 * coeff[k] + 5 * (k == 0) for k in range(5)]
        check(len(set(poly)) == 1 and len(set(coeff)) > 1, "local determinant")
    lifts = digits = 0
    for q in (2, 3):
        p = 6 // q
        for weights in product(range(1, q), repeat=5):
            for bits in vectors(5):
                total = mean = 0
                for signs in vectors(5):
                    prob = prod(F(w if s else q - w, q)
                                for w, s in zip(weights, signs, strict=True))
                    z = sum((w - q * s) * bit
                            for w, s, bit in zip(weights, signs, bits, strict=True))
                    residue = sum(w * bit for w, bit in zip(weights, bits, strict=True))
                    check(z % q == residue % q, "lifted residue")
                    total += prob
                    mean += z * prob
                    lifts += 1
                check(total == 1 and mean == 0, "centered lift", weights, bits)
        for b in range(1, 5):
            modulus = p**b
            for t in range(3 * modulus + 1):
                vals = [comb(t, p**i) % p for i in range(b)]
                for c in range(modulus):
                    indicator = prod(1 - pow(v - c // p**i % p, p - 1, p)
                                     for i, v in enumerate(vals))
                    check(indicator == (t % modulus == c), "digits", p, b, t, c)
                    digits += 1
            for z in range(-((modulus - 1) // 2), (modulus - 1) // 2 + 1):
                centered = z % modulus
                if 2 * centered > modulus:
                    centered -= modulus
                check(centered == z and centered % q == z % q, "centered decoding")
    print("protocol", trials, "certificates,", lifts, "lifts,", digits, "digit checks")


def chain_bound(rows, ncols):
    """Check the potentials, both sharp cyclic couplings and checkerboards."""
    full = 2**ncols - 1
    chain = sorted(set(rows), key=int.bit_count)
    t = len(chain)
    for x, y in combinations(chain, 2):
        if x & ~y and y & ~x:
            j = (x & ~y).bit_length() - 1
            k = (y & ~x).bit_length() - 1
            check([z >> h & 1 for z in (x, y) for h in (j, k)] == [1, 0, 0, 1],
                  "opposite diagonals")
            return None
    if t == 1 and chain[0] in (0, full):
        return ()
    a = sum(r != 0 for r in chain)
    b = sum(r != full for r in chain)
    js = [next((i for i, r in enumerate(chain) if r >> j & 1), t) for j in range(ncols)]
    for i, row in enumerate(chain):
        for j, cutoff in enumerate(js):
            check((row >> j & 1) == (i >= cutoff), "order realization")
            check(-b <= i - cutoff <= a - 1, "potential", rows, js)
    good = [i for i, r in enumerate(chain) if r]
    bad = [i for i, r in enumerate(chain) if r != full]
    check(set(good) <= set(js) and {i + 1 for i in bad} <= set(js), "witness columns")
    check(sum(i >= good[(k + 1) % a] for k, i in enumerate(good)) == 1, "negative cycle")
    check(sum(i < bad[k - 1] + 1 for k, i in enumerate(bad)) == 1, "positive cycle")
    return a, b


def check_tables():
    classes = Counter()
    for table in range(64):
        check(all(get(table, z % 2, z % 3) == (table >> z & 1) for z in range(6)), "CRT")
        rows = [sum(get(table, i, j) << j for j in range(3)) for i in range(2)]
        bound = chain_bound(rows, 3)
        if bound is None:
            switches = sum(get(table, 0, j) != get(table, 1, j) for j in range(3))
            classes[switches] += 1
        else:
            classes["nested"] += 1
        if table.bit_count() == 1:
            check(bound == (1, 2), "singleton")
        if table.bit_count() == 5:
            check(bound == (2, 1), "complement")
    check(classes == Counter({"nested": 46, 2: 12, 3: 6}), "table classification")
    check([get(3, i, j) for i in range(2) for j in range(2)] == [1, 0, 0, 1], "example")
    # Independently optimize balanced pairs on three rows. Uniform permutations
    # on each subset (repeated columns allowed) supply all elementary cycles.
    comparisons = 0
    for rows in vectors(3, 8):
        bound = chain_bound(rows, 3)
        if bound == ():
            continue
        opt = [F(1)] * 4
        for length in (1, 2, 3):
            for idx in combinations(range(3), length):
                for cols in product(range(3), repeat=length):
                    hits = [sum(rows[i] >> j & 1 for i, j in zip(idx, perm, strict=True))
                            for perm in permutations(cols)]
                    pos_missed = length - max(hits)
                    neg_hit = min(hits)
                    for i in range(1, 5):
                        val = F(i * pos_missed + (5 - i) * neg_hit, 5 * length)
                        opt[i - 1] = min(opt[i - 1], val)
                        comparisons += 1
        predicted = ([0] * 4 if bound is None else
                     [min(F(i, 5 * bound[1]), F(5 - i, 5 * bound[0])) for i in range(1, 5)])
        check(predicted == opt, "marginal optimum", rows, bound, opt)
    for k in range(1, 5):
        rows = []
        for u in range(1 << k):
            row = 0
            for v in range(1 << k):
                answer = any(crt(1 - (u >> i & 1), 1 - (v >> j & 1)) == 0
                             for i in range(k) for j in range(i + 1))
                row |= int(answer) << v
            rows.append(row)
        check(chain_bound(rows, 1 << k) == (k, k + 1), "levels")
    check(all(z != 0 for z in (4, 3)) and 4 % 2 == 0 and 3 % 3 == 0, "OR trap")
    print("tables 46 nested, 12 with one constant column, 6 full XOR,", comparisons,
          "balanced comparisons")


def check_coupling():
    conversions = laws = 0
    for table in range(64):
        choices = [[j for j in range(3) if (get(table, 0, j), get(table, 1, j)) == (v, 1 - v)]
                   for v in (0, 1)]
        if not all(choices):
            continue
        col0, col1 = [c[0] for c in choices]
        for mask in range(8):
            for bias, *weights in vectors(4, 3):
                for bits in vectors(3):
                    score = (bias + sum(a * x for a, x in zip(weights, bits, strict=True))) % 3
                    v = mask >> score & 1
                    via_products = 0
                    for z in range(3):
                        if mask >> z & 1:
                            sq = (bias - z)**2 + sum(2 * (bias - z) * w * x
                                                    for w, x in zip(weights, bits, strict=True))
                            sq += sum(weights[i] * weights[j] * (bits[i] & bits[j])
                                      for i, j in vectors(2, 3))
                            via_products += 1 - sq
                    check(via_products % 3 == v, "quadratic")
                    for u in range(2):
                        residue = crt(u, col0 + (col1 - col0) * via_products)
                        check(table >> residue & 1 == u ^ v, "programmed table")
                        check((crt(u, v - 1) == 0 or crt(u - 1, v) == 0) == (u ^ v),
                              "two successes")
                        conversions += 1
        for w in range(5):
            joint = [(u, u ^ (1 << (-w % 5))) for u in range(32) if u.bit_count() % 2 == 0]
            for u, v in joint:
                for j in range(5):
                    col = (col0, col1)[v >> j & 1]
                    check(get(table, u >> j & 1, col) == ((w + j) % 5 == 0), "coupling")
            for side in range(2):
                for mask in range(1, 31):
                    law = Counter(pair[side] & mask for pair in joint)
                    check(len(law) == 2**mask.bit_count() and
                          set(law.values()) == {16 // len(law)}, "four-wise law")
                    laws += 1
    check(conversions == 18 * 8 * 3**4 * 8 * 2 and laws == 18 * 5 * 2 * 30, "coverage")
    print("coupling", conversions, "CRT programs,", laws, "masked laws")


def check_crossings():
    # Prime-field ranks and F4 rank via the two-dimensional regular representation.
    # Multiplication by w sends 1 to w, and w to 1+w.
    mult = (((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)))
    k, n = 5, 32
    counts = [[(x & y).bit_count() for y in range(n)] for x in range(n)]
    check(rank([[(-1)**z for z in row] for row in counts], 3) == n, "binary phase")
    check(rank([[z % 2 for z in row] for row in counts], 3) >= n - 1, "binary bit")
    ternary_ranks = [rank([[int(z % 3 == a) for z in row] for row in counts], 2)
                     for a in range(3)]
    check(3 * max(ternary_ranks) >= n == 2**k, "ternary foreign ranks")
    lift = [[mult[z % 3][a][b] for z in row for b in range(2)]
            for row in counts for a in range(2)]
    check(rank(lift, 2) == 2 * n, "ternary phase")
    for d in range(1, 31):
        tab = [d >> (i % 5) & 1 for i in range(21)]
        for z in range(21):
            telescoped = tab[0] + sum((tab[i] - tab[i - 1]) * (z >= i) for i in range(1, 21))
            check(telescoped == tab[z], "threshold")
    check(0 % 6 == 6 % 6 and (0 >= 1) != (6 >= 1), "threshold vs residue")
    # All pairs of 3-bit blocks, all one-live-bit choices and fixed completions.
    trials = 0
    for ax, ay in vectors(2, 3):
        for fixed in vectors(4):
            for x, y in vectors(2):
                left, right = list(fixed[:2]), list(fixed[2:])
                left.insert(ax, x)
                right.insert(ay, y)
                a, b = sum(fixed[:2]), sum(fixed[2:])
                z = sum(u * v for u in left for v in right)
                check(z == x * y + b * x + a * y + a * b, "raw expansion")
                check(sum(left) % 2 == (x ^ (a % 2)) and
                      sum(right) % 2 == (y ^ (b % 2)), "parity")
                for q in (2, 3):
                    for j in range(q):
                        test = ((z - j) * (6 // q)) % 6 == 0
                        check(test == (z % q == j), "embedding")
                        trials += 1
    # For each support calculate exact survival counts via independent
    # restrictions within each block. The required literal is positive.
    supports = 0
    for ell in (2, 3, 4):
        block = []
        for w in range(ell + 1):
            hist = Counter()
            for live in range(ell):
                for fixed in vectors(ell - 1):
                    full = list(fixed)
                    full.insert(live, 1)
                    if all(full[:w]):
                        hist[int(live < w)] += 1
            block.append(hist)
        for widths in vectors(5, ell + 1):
            w = sum(widths)
            if w < 2:
                continue
            hits = sum(prod(block[a][b] for a, b in zip(widths, flags, strict=True))
                       for flags in vectors(5) if sum(flags) >= 2)
            prob = F(hits, (ell * 2**(ell - 1))**5)
            bound = F(comb(w, 2), ell**2) * F(ell + 1, 2 * ell)**(w - 2)
            check(prob <= bound <= F(64, ell**2), "survival", widths, prob)
            supports += 1
    print("crossings", ternary_ranks, "foreign ranks,", trials, "live tests,",
          supports, "support histograms")


def check_graph():
    # Every bipartite graph on 3+3 vertices. Compare the average number
    # of common nonneighbors with the exact degree formula.
    cases = 0
    for rows in vectors(3, 8):
        degrees = [sum(r >> j & 1 for r in rows) for j in range(3)]
        for size in range(1, 4):
            score = sum(sum(all(not (r >> j & 1) for r in sub) for j in range(3))
                        for sub in combinations(rows, size))
            check(score == sum(comb(3 - d, size) for d in degrees), "graph formula")
            cases += 1
    for nx in range(2, 41):
        for degree in range(nx // 2 + 1):
            for r in range(1, nx // 2 + 1):
                prob = F(comb(nx - degree, r), comb(nx, r))
                check(prob >= (1 - F(2 * degree, nx))**r, "common nonneighbor")
    # The live state has two equiprobable encodings and each fixed state one.
    for w in range(1, 8):
        assignments = [z for z in vectors(w, 4) if 0 not in z]
        check(len(assignments) == 3**w, "survival law")
        edges = sum(comb(sum(i >= 2 for i in z), 2) for z in assignments)
        check(F(edges, 4**w) <= comb(w, 2) * F(3, 4)**w <= 36, "expected edges")
    check(F(3, 4)**2 == 36 * (1 - F(3, 4))**3, "edge series")
    check(144 * 36 < 2**16 and 8 * 144 * 9 * 2 < 2**16, "graph constants")
    # An actual addressed restriction. Surviving same-side supports may be wide.
    def addressed(x, y, slots):
        return sum(x[i] * y[j] for active, i, j in slots
                   if active and i < len(x) and j < len(y)) % 5

    left, right = (0, 2, 3, 5, 6), (4, 5, 1, 0, 3)
    slots = [(1, i, j) for i, j in zip(left, right, strict=True)] + [(0, 1, 2), (1, 7, 0)]
    assignments = 0
    for x, y in vectors(2, 128):
        xx, yy = [(x >> i) & 1 for i in range(7)], [(y >> i) & 1 for i in range(7)]
        check(addressed(xx, yy, slots) == sum(xx[left[i]] * yy[right[i]]
                                              for i in range(5)) % 5, "selector")
        assignments += 1
    hashes = 0
    for colors in (2, 3):
        for i, j in vectors(2, 4):
            matches = 0
            for labels in vectors(4, colors):
                matrix = [[int(a == b) for b in labels] for a in labels]
                for p in (2, 3):
                    check(rank(matrix, p) <= colors, "hash rank")
                matches += matrix[i][j]
                hashes += 1
            check(F(matches, colors**4) == (1 if i == j else F(1, colors)), "collision")
    check(sum(a + b != 2 for a, b in vectors(2)) == 3, "inequality rectangle")
    print("selectors", cases, "graph averages,", assignments, "assignments,", hashes,
          "hash cases")


def main():
    check_transfer()
    check_witness()
    check_protocol_and_lifts()
    check_tables()
    check_coupling()
    check_crossings()
    check_graph()
    print("Seam 42I finite checks passed")


if __name__ == "__main__":
    main()
