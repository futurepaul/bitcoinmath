"""Finite checks for Seam 40M. All decisions use integers or rational numbers."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def bits(n):
    return product((0, 1), repeat=n)


def subsets(xs):
    for size in range(len(xs) + 1):
        yield from combinations(xs, size)


def selector_and_sparse_rows():
    # Each clause is the tuple of its literal truth values.
    trials = 0
    for n in range(7):
        for lits in bits(n):
            for y in (0, 1):
                implied = all(not y or lit for lit in lits)
                long_clause = (y,) + tuple(1 - lit for lit in lits)
                signed = sum((-1) ** z for z in (0, 1)
                             if not z or not any(long_clause))
                check(implied * signed == int(y == all(lits)), "signed AND")
                trials += 1
    # A true positive assignment and a spurious negative assignment.
    # The row x=0 removes the latter. The empty row keeps it.
    candidates = ((0,), (0, 1))
    scores = [sum((-1)**x for x in xs) for xs in candidates]
    check(scores[1] < scores[0] and len(candidates[0]) < len(candidates[1]),
          "signed greedy counterexample")
    # Three overlapping XOR rows, indexed by squarefree monomial masks.
    rows = ((0, 1, 3, 6), (1, 2, 4, 5, 10), (8, 9, 12))
    weights = ((-1, 3), (5, -2), (1, -1), (4, 7))

    def zero(row, word):
        return int(sum((word & term) == term for term in row) % 2 == 0)

    def mul(entries):
        value = 1
        for entry in entries:
            value *= entry
        return value

    direct = sum(mul(pair[(x >> i) & 1] for i, pair in enumerate(weights))
                 for x in range(16) if all(zero(row, x) for row in rows))
    row_coeffs = []
    for row in rows:
        coeff = [0] * 16
        for choice in subsets(row):
            mask = 0
            for term in choice:
                mask |= term
            j = len(choice)
            coeff[mask] += (-1) ** j * (1 << (j - 1)) if j else 1
        for mask in range(16):
            mobius = sum((-1) ** ((mask ^ t).bit_count()) * zero(row, t)
                         for t in range(16) if t & mask == t)
            check(coeff[mask] == mobius, "squarefree incidence coefficient")
        row_coeffs.append([(i, v) for i, v in enumerate(coeff) if v])
    for precision in range(1, 8):
        total = 0
        for selection in product(*row_coeffs):
            used = 0
            degree = 0
            for mask, _ in selection:
                used |= mask
                degree += mask.bit_count()
            value = mul(v for _, v in selection)
            if degree > 2 * (len(rows) + precision - 1):
                check(value % (1 << precision) == 0, "valuation cutoff")
                continue
            total += value * mul(pair[1] if used >> j & 1 else sum(pair)
                                 for j, pair in enumerate(weights))
        check((total - direct) % (1 << precision) == 0, "weighted row sum")
    # A single linear row with five monomials genuinely reaches the cutoff.
    for degree in range(1, 6):
        coeff = sum((-1)**(degree-t) * comb(degree, t) * (1-t % 2)
                    for t in range(degree+1))
        check(coeff == (-1)**degree * 2**(degree-1), "valuation equality")
        check((coeff % 16 == 0) == (degree > 4), "precision boundary")
    for n in range(1, 17):
        check(2**n * 3**(3*n) < 4**(3*n), "greedy parity filtering")
    for sizes in ((1, 4, 5), (3, 3, 3), (0, 0, 4)):
        for k in range(sum(sizes) + 1):
            choices = sum(mul(comb(s, d) for s, d in zip(sizes, ds))
                          for ds in product(*(range(s + 1) for s in sizes))
                          if sum(ds) == k)
            check(choices == comb(sum(sizes), k), "group indexing")
    return trials, direct


# (Z/2^p)[U]/(U^2+U+1). All four binary lifts are used.
MOD = 1 << 8
ZERO, ONE = (0, 0), (1, 0)
POINTS = tuple(bits(2))


def add(a, b):
    return tuple((x + y) % MOD for x, y in zip(a, b))


def scale(a, n):
    return tuple(x * n % MOD for x in a)


def times(a, b):
    x, y = a
    z, w = b
    return ((x * z - y * w) % MOD, (x * w + y * z - y * w) % MOD)


def power(a, n):
    out = ONE
    for _ in range(n):
        out = times(out, a)
    return out


def inverse(a):
    x, y = a
    norm = x*x - x*y + y*y
    check(norm % 2 == 1, "nonunit")
    return scale((x-y, -y), pow(norm, -1, MOD))


def interpolate():
    result = []
    for alpha in POINTS:
        # Coefficients of the Lagrange basis polynomial at alpha.
        poly = [ONE]
        for beta in POINTS:
            if beta == alpha:
                continue
            inv = inverse(add(alpha, scale(beta, -1)))
            tmp = [ZERO] * (len(poly) + 1)
            for i, val in enumerate(poly):
                lead = times(inv, val)
                tmp[i] = add(tmp[i], scale(times(beta, lead), -1))
                tmp[i+1] = add(tmp[i+1], lead)
            poly = tmp
        result.append(poly)
    for want, actual in product(range(4), repeat=2):
        value = ZERO
        for point, poly in zip(POINTS, result):
            value = add(value, times(poly[want], power(point, actual)))
        check(value == (ONE if want == actual else ZERO), "coefficient extraction")
    return result


def shared_statistics():
    coeff = interpolate()
    check(power(ZERO, 0) == ONE, "zero power")
    check(8 * 4 % (1 << 5) == 0 and 8 * 4 < 1 << 6, "numerator overflow")
    counts = []
    # h=2(1-x)+y feeds two lookups, v=x+y+z, w=a+y mod 2.
    for table in range(256):
        def first(h, v):
            return table >> (2*h+v) & 1

        def second(h, w):
            return int(h >= 2) ^ w

        direct = sum(second(2*(1-x)+y, first(2*(1-x)+y, x ^ y ^ z) ^ y)
                     for x, y, z in bits(3))
        total = ZERO
        for h, v, w in product(range(4), range(2), range(2)):
            a = first(h, v)
            if not second(h, w):
                continue
            for alpha, poly in zip(POINTS, coeff):
                for b, c in bits(2):
                    # Ordinary contraction of three independent unary factors.
                    u_x = add(power(alpha, 2), scale(ONE, (-1)**b))
                    u_y = add(ONE, scale(alpha, (-1)**(b+c)))
                    u_z = scale(ONE, 1 + (-1)**b)
                    sign = (-1)**(b*v + c*(w+a))
                    prod = times(times(u_x, u_y), u_z)
                    total = add(total, scale(times(poly[h], prod), sign))
        check(total == (4 * direct, 0), "tuple and character recovery")
        counts.append(direct)
    check(min(counts) == 0 and max(counts) == 8, "lookup coverage")
    return len(counts), min(counts), max(counts)


def lagrange_at_zero(values, prime):
    result = 0
    for t, y in enumerate(values, 1):
        factor = 1
        for j in range(1, len(values) + 1):
            if j != t:
                factor = factor * (-j) * pow(t-j, -1, prime) % prime
        result += y * factor
    return result % prime


def field_checks():
    p = 11
    plane = tuple(product(range(p), repeat=2))

    def correct(x, y):
        return (x*y + 2*x + 3*y + 1) % p

    def forged(x, y):
        return (correct(x, y) + int(x == 0)) % p

    # Transformed points all lie in the corrupted slice.
    check(all(forged(0, y) != correct(0, y) for _, y in plane), "shifted slice")
    for x, y in plane:
        for a, b in plane:
            points = [((x+t*a) % p, (y+t*b) % p) for t in range(1, 4)]
            value = lagrange_at_zero([correct(*z) for z in points], p)
            check(value == correct(x, y), "punctured line recovery")
            if x == 0:
                repair = lagrange_at_zero([forged(*z) for z in points], p)
                check((repair == correct(x, y)) == (a != 0), "slice correction")
    # A legitimate Boolean condition can be a nonzero formal polynomial.
    check(2 * (2 - 1) % p != 0, "formal PIT differs from a grid test")
    for x, y in plane:
        z_x, z_y = x*(x-1), y*(y-1)
        residual = (x*y)**2 - x*y
        check((residual - z_x*y*y - z_y*x) % p == 0, "grid quotient")
        if x in (0, 1) and y in (0, 1):
            check(residual == 0, "Boolean product")
    check((1**2 + 1**2) % 2 == 0, "isotropic vector")
    # All pairs of seeds from a binary Toeplitz map have uniform joint counts.
    r, width = 3, 3
    for i, j in combinations(range(1 << width), 2):
        hist = [0] * (1 << (2*r))
        for diagonals in range(1 << (r + width - 1)):
            def apply(index):
                return sum(((index & (diagonals >> a)).bit_count() & 1) << a
                           for a in range(r))

            left, right = apply(i), apply(j)
            for offset in range(1 << r):
                hist[((left ^ offset) << r) + (right ^ offset)] += 1
        check(set(hist) == {1 << (width-1)}, "pairwise independence")
    return len(plane)**2, comb(1 << width, 2)


def diagonal():
    # Each row i gives the set of strings proving M(i). Check every relation.
    size = 4
    sound = 0
    for mask in range(1 << (size*size)):
        rows = [(mask >> (size*i)) & 15 for i in range(size)]
        d = [not (rows[0] >> i & 1) and (i+1 == size or bool(rows[i+1]))
             for i in range(size)]
        if any(row and not entry for row, entry in zip(rows, d)):
            continue
        sound += 1
        check(not rows[0], "acceptance at zero")
        # Prefix existence search for least pair. Rows need not be monotone.
        if mask:
            lo, hi = 0, size*size-1
            while lo < hi:
                mid = (lo+hi)//2
                if mask & ((1 << (mid+1))-1):
                    hi = mid
                else:
                    lo = mid+1
            j, witness = divmod(lo, size)
            check(rows[j] >> witness & 1 and not any(rows[:j]), "least pair")
            index = j-1
        else:
            index = size-1
        check(not rows[index] and d[index], "missing accepting computation")
    check(sound == sum(15**j for j in range(size)), "sound relation count")
    # Bitwise existence for different witnesses need not yield one valid word.
    check((1 | 2) not in (1, 2), "existential bit gluing")
    return sound


def correlation():
    # Greedy projections for all sign matrices on a 2 by 2 domain.
    def ip(x, y):
        return sum(a*b for a, b in zip(x, y)) * F(1, len(x))

    rho = F(1, 4)
    tested = 0
    for values in product((-1, 1), repeat=4):
        sections = (values[:2], values[2:], values[::2], values[1::2])
        for f in product((-1, 1), repeat=2):
            h = [0, 0]
            basis = []
            while True:
                diff = [a-b for a, b in zip(f, h)]
                g = next((g for g in sections if abs(ip(diff, g)) > rho), None)
                if g is None:
                    break
                v = list(g)
                for b in basis:
                    v = [x-y*ip(v, b)/ip(b, b) for x, y in zip(v, b)]
                basis.append(v)
                h = [x+y*ip(f, v)/ip(v, v) for x, y in zip(h, v)]
                new = [a-b for a, b in zip(f, h)]
                check(ip(diff, diff)-ip(new, new) > rho*rho, "projection gain")
            check(ip(h, h)+ip(diff, diff) == 1, "orthogonality")
            l1 = sum(map(abs, h)) * F(1, 2)
            prod_f = [a*b for a in f for b in f]
            check(abs(ip(values, prod_f)) <= l1*l1 + rho*(1+l1), "telescoping")
            tested += 1
    # A repeated auxiliary name and an asymmetric distribution of errors.
    slots = ((0, 1, 1, 1), (2, 0, 2, 2))
    for mask in range(256):
        errors = [((mask >> i) & 1) for i in range(8)]
        best = [min(e for e, key in zip(errors, sum(slots, ())) if key == name)
                for name in range(3)]
        failures = sum(any(best[key] for key in row[:3]) for row in slots)
        check(F(failures, 2) <= 4*F(sum(errors), 8), "cofactor bound")
    return tested


def clocks():
    for d, e in ((180194, 0), (1696405, 100000), (1340717, 500000),
                 (1060127, 900000)):
        opt = min(max(e+r, d-r) for r in ((d-e)//2, (d-e+1)//2))
        check(opt == (d+e+1)//2, "checkpoint rounding")
    check(F(3, 4)*F(180194, 100000) == F(1351455, 1000000) > 1, "message")
    check(F(399797, 400000)*F(101, 100) > 1, "translated pair")
    check(F(23242, 28433)*F(1223, 1000) < 1, "single count")
    for degree in range(2, 30):
        check(1 + (degree-1) == degree, "finite-field PIT boundary")
        saving = F(1, 10)
        check(1 + (degree-1-saving) < degree, "hypothetical PIT saving")
        # Enumerate the four cells of the two balanced cuts in CGGM.
        for left in range((degree+2)//3, (2*degree)//3+1):
            for right in range((degree+2)//3, (2*degree)//3+1):
                for both in range(max(0, left+right-degree), min(left, right)+1):
                    outside = degree-left-right+both
                    gain = max(min(left-both, right-both), min(both, outside))
                    check(gain >= (degree+5)//6, "balanced cut PIT gain")
    # Illustrative constants for the inequality, not contractor constants.
    dilation, cost = 50, 24
    alpha = F(1, 100*dilation*cost)
    beta = F(1, 100*dilation)
    check((6*beta + 3*cost*alpha)*dilation < F(1, 2), "simultaneous slack")
    for exponent in (64, 256, 1024, 4096):
        n = 1 << exponent
        denom = (exponent-1).bit_length()
        for div in (1, denom):
            cap = n*isqrt(exponent)//div
            check(cap*div <= n*isqrt(exponent) < (cap+1)*div, "floor")
            check(cap >= n and cap.bit_length()-1 <= 2*exponent, "fixed scale")
    # Take log m = 2^(8j), a=1/8. Even the U ratio diverges.
    previous = 0
    for j in range(4, 20):
        loss = 8*j * (1 << (2*j))
        u_ratio = F(1 << (4*j), 8*j * loss)
        check(u_ratio > previous, "amplification cost")
        previous = u_ratio
    return previous


def main():
    for test in (selector_and_sparse_rows, shared_statistics, field_checks,
                 diagonal, correlation, clocks):
        print("PASS", test.__name__, test())


if __name__ == "__main__":
    main()
