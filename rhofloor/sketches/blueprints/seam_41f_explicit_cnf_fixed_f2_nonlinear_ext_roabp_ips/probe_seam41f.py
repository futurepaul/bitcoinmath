#!/usr/bin/env python3
"""Deterministic finite controls for Seam 41F. No optimization-dependent checks."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def xsum(values):
    acc = 0
    for v in values:
        acc ^= v
    return acc


# GF(4), bit basis 1,w, w^2 = 1+w.
def mul(a, b):
    z = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return z ^ (7 if z & 4 else 0)


TIMES = tuple(tuple(mul(a, b) for b in range(4)) for a in range(4))
CHI = (1, 2, 3)


def chi(z):
    return CHI[z % 3]


def rank(rows):
    pivots = {}
    for original in rows:
        row = list(original)
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                inv = TIMES[x][x]
                pivots[j] = [TIMES[inv][y] for y in row]
                break
            table = TIMES[x]
            row = [a ^ table[b] for a, b in zip(row, pivots[j], strict=True)]
    return len(pivots)


def bits(w):
    while w:
        b = w & -w
        yield b.bit_length() - 1
        w ^= b


def submasks(w):
    s = w
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & w


def controls():
    for a, b, c in product(range(4), repeat=3):
        check(mul(a, b ^ c) == mul(a, b) ^ mul(a, c), "field distributivity")
        check(mul(mul(a, b), c) == mul(a, mul(b, c)), "field associativity")
        check(not a or mul(mul(a, a), a) == 1, "field units")
        check(mul(chi(a), chi(b)) == chi(a + b), "residue character")
    for j in range(3):
        check(rank([[1, 1], [1, chi(j)]]) == 1 + int(j != 0), "pair rank")
    for fn, arity in ((lambda a, b: a & b, 2), (lambda a, b: a | b, 2),
                      (lambda a: 1 ^ a, 1)):
        rows = [x + (1 ^ fn(*x),) for x in product(range(2), repeat=arity)]
        for r in product(range(2), repeat=arity + 1):
            check(sum(v == r for v in rows) == (r[-1] != fn(*r[:-1])), "gate row")
    # Exhaustive 3 by 3 selector tests and routing of four possible address values.
    good = 0
    for mask in range(1 << 9):
        rows = [[(mask >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        lines = rows + list(zip(*rows))
        valid = all(any(line) and not any(a & b for a, b in combinations(line, 2))
                    for line in lines)
        check(valid == all(sum(line) == 1 for line in lines), "permutation clauses")
        if valid:
            good += 1
            for values in product(range(4), repeat=3):
                routed = [sum(rows[i][j] * values[i] for i in range(3))
                          for j in range(3)]
                check(sorted(values) == sorted(routed), "incoming addresses")
                double = 1
                for i, j in product(range(3), repeat=2):
                    double = mul(double, 1 ^ (rows[i][j] * (1 ^ chi(values[i]))))
                check(double == chi(sum(values)) == chi(sum(routed)), "product routing")
    check(good == 6, "permutations")
    # Repeated addresses including a loop. The table uses one literal per distinct bit.
    tables = 0
    for addresses in ((0, 1, 2, 3, 0, 1, 2, 3), (0, 0, 1, 2, 1, 2, 2, 0),
                      (0, 1, 2, 3, 4, 5, 6, 7)):
        for value in range(1 << (1 + max(addresses))):
            a, b, c, e, f, g, h, j = ((value >> z) & 1 for z in addresses)
            q, incoming = a*b - c*e, f*g - h*j
            for charge in (0, 1):
                wrong = (q - incoming - charge) % 3 != 0
                check(wrong == (chi(q) != mul(chi(charge), chi(incoming))), "table")
                for pad, pin in product(range(2), repeat=2):
                    test = pad * pin * int(wrong)
                    unit = 1 ^ pad
                    check(test ^ (unit * pin * int(wrong)) == pin * int(wrong), "unit")
                    tables += 1
    print("controls", good, "permutations,", tables, "local unit/table cases")


def graph_and_cuts():
    # d = 193, n = 16. Twelve full rotation lists and one spanning cycle.
    n = 16
    shifts = [1] + list(range(n)) * 12
    check(len(shifts) == 193, "degree")
    count, minimum = 0, n * 193
    for seq in combinations(range(n), n // 2 - 1):
        subset = set(seq)
        exits = sum((v + j) % n not in subset for j in range(n) for v in seq) * 12
        exits += sum((v + 1) % n not in subset for v in seq)
        minimum = min(minimum, exits)
        count += 1
    check(minimum == 757 and count == comb(16, 7), "balanced exits")
    # Prove every numerical inequality used in the restriction at a range of scales.
    for k in range(4, 14):
        n = 1 << k
        p, m = 1024*n*n, 386*n
        draws = 192*(n//2 - 1)
        check(draws//8 >= 10*n and draws//4 > n and 9**4 < 2*8**4, "tail")
        check(p >> (k+1) >= m and 8*193+2 == 1546, "arity and addresses")
        check(2*m*(p.bit_length()-1) < (m-1)*4*(p.bit_length()-1), "cut obstruction")
        check(8*n - 2*(n-1) - 4*n - 1 == 2*n+1, "width budget")
    trials = 0
    # All pairs of orders on eight positions up to relabeling the first.
    for second in permutations(range(8)):
        x, y = list(range(4)), list(range(4, 8))
        orders = [tuple(range(8)), second]
        for order in orders:
            x.sort(key=order.index)
            y.sort(key=order.index)
            k = len(x)//2
            if order.index(x[k-1]) < order.index(y[k-1]):
                x, y = x[:k], y[k:]
            else:
                x, y = x[k:], y[:k]
            check(len(x) == len(y) == k, "half sets")
            for tested in orders[:1 if k == 2 else 2]:
                colors = [v in x for v in tested if v in x or v in y]
                check(sum(a != b for a, b in zip(colors, colors[1:])) == 1, "cut")
        trials += 1
    print("graph", count, "cuts, min exits", minimum, "order pairs", trials)


def toy_rank():
    # Four-cycle. Each edge has a + pair and a - pair, with bits numbered 2e,2e+1.
    n, m = 4, 8
    h = 1 << m
    potentials = [p for p in product(range(3), repeat=n) if p.count(0) > n//2]
    check(len(potentials) == 9, "majority count")
    full, delta = [], []
    diag = []
    for z in range(h):
        flows = [((z >> (2*v)) & 1) - ((z >> (2*v+1)) & 1) for v in range(n)]
        d = [(flows[v] - flows[v-1] - int(v == 0)) % 3 for v in range(n)]
        check(sum(d) % 3 == 2 and any(d), "flow contradiction")
        delta.append(d)
        terms = [chi(z.bit_count() + sum(a*b for a, b in zip(p, d, strict=True)))
                 for p in potentials]
        full.append(xsum(terms))
        for v in range(n):
            if d[v]:
                boundary = xsum(t for p, t in zip(potentials, terms, strict=True)
                                if p[v] == 0 and p.count(0) == n//2+1)
                check(boundary == full[-1], "local character cancellation")
        val = 0
        for p in potentials:
            coeff = chi(-p[0])
            for bit in bits(z):
                v = bit//2
                k = 1 + (1-2*(bit & 1))*(p[v] - p[(v+1) % n])
                coeff = mul(coeff, 1 ^ chi(k))
            val ^= coeff
        diag.append(val)
    transformed = full.copy()
    for i in range(m):
        for z in range(h):
            if z & (1 << i):
                transformed[z] ^= transformed[z ^ (1 << i)]
    check(transformed == diag, "tensor diagonalization")
    check(all(diag[z] for z in range(h) if z & 63 == 63), "spanning path")
    wrank = rank(([full[x & y] for y in range(h)] for x in range(h)))
    check(wrank == sum(v != 0 for v in diag) >= h >> (2*(n-1)), "rank")
    ranks = Counter()
    for v in range(n):
        mask = (3 << (2*v)) | (3 << (2*((v-1) % n)))
        groups = {b: [w for w in range(h) if w & mask == b] for b in submasks(mask)}
        for a, b in product(groups, repeat=2):
            if not delta[a & b][v]:
                continue
            sub = [[full[x & y] for y in groups[b]] for x in groups[a]]
            ranks[rank(sub)] += 1
    check(wrank == 200 and ranks == {6: 160, 9: 60, 10: 96, 12: 129, 13: 138, 15: 18},
          "cycle rank and all 601 test restrictions")
    print("cycle side", h, "W rank", wrank, "live test ranks", sorted(ranks.items()))



def convolution():
    # G = prod(a_i+Y_i)^power for formal pads, prod(1+Y_i) elsewhere.
    # Enumerate every split and every nonzero clause valuation on six tests.
    n = 6
    trials = 0
    for live in range(1 << n):
        other = (1 << n) - 1 - live
        for power in (1, 2, 1 << 17):
            terms = []
            for r in submasks(live):
                for t in submasks(other):
                    alpha = tuple(power*((live ^ r) >> i & 1) for i in range(n))
                    exps = tuple(power*(r >> i & 1) for i in range(n))
                    terms.append((alpha, t, exps, r))
            check(len(set((a, t) for a, t, _, _ in terms)) == 1 << n, "mixed support")
            for violations in range(1, 1 << n):
                coeffs = Counter()
                for a, t, exps, r in terms:
                    if (t | r) & ~violations:
                        continue
                    beta = tuple(ai+ei for ai, ei in zip(a, exps, strict=True))
                    check(sum((1 << i) for i in range(n) if beta[i] > a[i]) == r,
                          "coefficient shift")
                    coeffs[beta] ^= 1
                check(not any(coeffs.values()), "all formal padding coefficients")
                trials += 1
    # A full formal example on one bit, including the missing Boolean correction.
    # Formal F2 monomials in (x,a,b). Clauses are padded x and 1+x, with both units.
    one = {(0, 0, 0)}
    x, a, b = {(1, 0, 0)}, {(0, 1, 0)}, {(0, 0, 1)}

    def times(f, g):
        out = set()
        for u, v in product(f, g):
            out.symmetric_difference_update({tuple(i+j for i, j in zip(u, v, strict=True))})
        return out

    residual = times(a ^ times(a, x), b ^ times(b, one ^ x))
    correction = times(times(a, b), times(x, x) ^ x)
    check(residual == correction and len(residual) == 2, "formal Boolean correction")
    for _ in range(14):
        residual = times(residual, residual)
        correction = times(correction, correction)
        check(residual and not residual ^ correction, "Frobenius correction")
    check(trials == 12096, "split coverage")
    print("padding", trials, "coefficient systems, formal correction to power", 1 << 14)


def jets():
    # GF(4)[s]/(s^3). Check all points on x and 1+x with arbitrary first two jet terms.
    def times(f, g):
        return tuple(xsum(mul(f[i], g[k-i]) for i in range(k+1)) for k in range(3))

    def plus1(f):
        return (1 ^ f[0], f[1], f[2])

    def power(f, k):
        v = (1, 0, 0)
        for _ in range(k):
            v = times(v, f)
        return v

    tested = 0
    for x in product(range(4), repeat=3):
        check(times(plus1(power(x, 12)), plus1(power(plus1(x), 12))) == (0, 0, 0),
              "truncated prefix")
        tested += 1
    roots = 0
    for u, z in product(range(4), repeat=2):
        copy = (mul(u, 1 ^ z), mul(1 ^ u, z))
        check((copy == (0, 0)) == (u == z and u in (0, 1)), "copy gate")
        if mul(u, u) ^ u == 1:
            roots += int(z == mul(u, u))
            check(any(copy), "off-cube copy residual")
    check(roots == 2, "Artin-Schreier roots")
    print("jets", tested, "copy roots", roots)


def extensions():
    # Binary linear parts followed by two chained products, with pad in GF(4).
    linear = (0b11001100, 0b10010101, 0b01111000, 0b01011001)
    trials = 0
    for a in range(4):
        matrix = [[0]*16 for _ in range(16)]
        target = [[0]*16 for _ in range(16)]
        for x, y in product(range(16), repeat=2):
            z = x | (y << 4)
            r, s, t, u = ((mask & z).bit_count() & 1 for mask in linear)
            e = mul(a ^ r, 1 ^ s)
            g = mul(t ^ e, a ^ u ^ e)
            target[x][y] = mul(g, g) ^ g ^ e
        for rec in product(range(2), repeat=4):
            r, s, t, u = rec
            e = mul(a ^ r, 1 ^ s)
            g = mul(t ^ e, a ^ u ^ e)
            indicator = [[0]*16 for _ in range(16)]
            for x, y in product(range(16), repeat=2):
                on = 1
                for mask, required in zip(linear, rec, strict=True):
                    row = (mask & x).bit_count() & 1
                    col = (mask & (y << 4)).bit_count() & 1
                    on &= 1 ^ row ^ col ^ required
                indicator[x][y] = on
                matrix[x][y] ^= on*(mul(g, g) ^ g ^ e)
                trials += 1
            check(rank(indicator) <= (1 << len(linear)), "record rank")
        check(matrix == target, "gate and gate Boolean substitution")
    check(trials == 16384, "extension coverage")
    print("chained extensions", trials, "record evaluations")


def private_orders():
    check(2**33 * 3**84 < 4**84, "stronger graph")
    check((2**12 + 1)**2 < 2 * 2**24, "support weight")
    for a in range(1, 17):
        r = 2*a+1
        d = 1 + 16*r*16**r
        check(16*(d-1) >= 12*d and 3*d >= 48*r*16**r, "density and expectation")
        check(8*d+12 < 16*d and r-2*a == 1, "support and interval savings")
    # Exact distribution for four disjoint triples under balanced sampling.
    counts = Counter()
    for selected in combinations(range(12), 6):
        marked = sum(1 << pos for pos in selected)
        intervals = sum((marked >> pos) & 7 == 7 for pos in range(0, 12, 3))
        counts[intervals] += 1
    for k in range(5):
        lhs = sum(comb(j, k)*v for j, v in counts.items() if j >= k)
        rhs = comb(4, k)*comb(12-3*k, 6-3*k) if k <= 2 else 0
        check(lhs == rhs, "conditioning and interval counts")
    # Five pairs, first three blank. A width-two product with the three
    # marked row bits together. Leave both other pairs fully nonblank.
    best = 0
    for order in permutations(range(3)):
        for start in range(8):
            layers = [5, 3, 6, 4, 7, 8, 9]
            layers[start:start] = order
            rows = []
            for x in range(32):
                row = []
                for y in range(32):
                    bits_xy = x | (y << 5)
                    left, right = 1, 0
                    for i in layers:
                        bit = (bits_xy >> i) & 1
                        left, right = right, left ^ (bit * right)
                    row.append(mul(right, chi(((x & y) >> 3).bit_count())))
                rows.append(row)
            rk = rank(rows)
            best = max(best, rk)
            check(rk <= 16, "one-sided interval cut")
    check(best == 16 and counts == {0: 594, 1: 324, 2: 6}, "interval extremes")
    print("marked intervals", sorted(counts.items()), "max toy rank", best)


def main():
    controls()
    graph_and_cuts()
    toy_rank()
    private_orders()
    convolution()
    jets()
    extensions()
    print("Seam 41F PASS")


if __name__ == "__main__":
    main()
