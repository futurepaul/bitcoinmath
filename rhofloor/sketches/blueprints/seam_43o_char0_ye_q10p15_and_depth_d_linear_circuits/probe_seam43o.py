"""Exact finite controls for Seam 43O. Run normally and under -O."""
from fractions import Fraction
from itertools import product
from math import prod


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def mat(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    cols = transpose(b)
    check(len(a[0]) == len(b), "inner dimension")
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def nnz(a):
    return sum(v != 0 for row in a for v in row)


def determinant(a):
    # Fraction-free elimination with exact division, including row pivots.
    t = [list(row) for row in a]
    n = len(t)
    sign = previous = 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if t[i][k]), None)
        if i is None:
            return 0
        if i != k:
            t[i], t[k] = t[k], t[i]
            sign = -sign
        pivot = t[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t[i][j], rem = divmod(pivot * t[i][j] - t[i][k] * t[k][j], previous)
                check(rem == 0, "Bareiss exact division")
            t[i][k] = 0
        previous = pivot
    return sign * t[-1][-1]


def tests(n):
    # A mask encodes a subset of the 2**n leaf labels.
    size = 1 << n
    for j in range(n):
        side = 1 << j
        for base in range(0, size, 2 * side):
            low = ((1 << side) - 1) << base
            yield low << side, low, side
    for x in range(size):
        yield 1 << x, 1 << x, 1


def indices(mask):
    return [x for x in range(mask.bit_length()) if mask & (1 << x)]


def trie():
    n = 3
    cuts = list(tests(n))
    count = 0
    for r, c in product(range(1, 1 << (1 << n)), repeat=2):
        hits = sum(bool(r & a) and bool(c & b) for a, b, _ in cuts)
        check(hits <= r.bit_count() + c.bit_count() - 1, "gate charge")
        if r.bit_count() == c.bit_count() == 1:
            check(hits <= 1, "direct wire")
        count += 1
    for n in range(1, 6):
        size = 1 << n
        # Alternating signs and varying magnitudes. A second matrix deletes
        # every entry with difference of cardinalities at least two.
        full = mat(size, size, lambda x, y:
                   (-1) ** (x + y) * (1 + (13*x + 29*y + x*y) % 23)
                   if y & x == y else 0)
        sparse = mat(size, size, lambda x, y: full[x][y] if (x ^ y).bit_count() <= 1 else 0)
        total = 0
        for a, b, side in tests(n):
            rows, cols = indices(a), indices(b)
            check(len(rows) == len(cols) == side, "cut size")
            for m in (full, sparse):
                block = [[m[x][y] for y in cols] for x in rows]
                det = determinant(block)
                check(det == prod(block[i][i] for i in range(side)), "suffix triangular")
                check(det != 0 and det % 29 != 0, "full rank over Q and F29")
            total += side
        check(total == nnz(sparse) == size + n * (size // 2), "rank-test ceiling")
        check(nnz(full) == 3 ** n, "full support")
    print("Trie: %d nonempty ordered support pairs, full and truncated tests n=1..5" % count)


def adversary():
    z = mat(4, 4, lambda x, y: int(x & y == y))
    # Use only two overlapping interior stars and the two corner singletons.
    l = [row[:] for row in z]
    r = [row[:] for row in z]
    for i in (1, 2, 3):
        l[i][0] = 0
    for j in (0, 1, 2):
        r[3][j] = 0
    a = mul(l, r)
    check(a == mat(4, 4, lambda x, y: z[x][y] + int((x, y) == (3, 0))), "overlap")
    check(nnz(l) + nnz(r) == 12, "wires")
    check(a[1][0] * a[3][1] != a[1][1] * a[3][0], "cycle")
    # Choose nonreal weights in the right half-plane, using pairs for Z[i].
    re = mul(l, r)
    im = mul(l, mat(4, 4, lambda i, j: (i-1)*r[i][j]))
    check(im[3][0] == 1 and re[3][0] == 2, "nonreal overlap")
    check(all(((re[x][y], im[x][y]) != (0, 0)) == bool(z[x][y])
              for x, y in product(range(4), repeat=2)), "complex support")
    bit = [[1, 0], [1, 1]]
    left = mat(4, 4, lambda x, y: bit[x >> 1][y >> 1] * int(x % 2 == y % 2))
    right = mat(4, 4, lambda x, y: int(x >> 1 == y >> 1) * bit[x % 2][y % 2])
    check(mul(left, right) == z and nnz(left) + nnz(right) == 12, "two coordinate layers")
    for p in (2, 3, 5, 7, 11):
        # Each full rectangle has three forced entries. The fourth is determined.
        corners = {(u * v % p, u * w % p, t * w % p, t * v % p)
                   for u, t, v, w in product(range(1, p), repeat=4)}
        check({d for b, c, e, d in corners if b == c == e == 1} == {1}, "forced fourth")
        check(all((a[x][y] % p != 0) == bool(z[x][y]) for x, y in product(range(4), repeat=2))
              == (p != 2), "collision modulo p")
    # Reduce a cycle ratio to zero at all primes in the proposed list.
    primes = (2, 3, 5, 7, 11, 13)
    bad = [row[:] for row in z]
    bad[3][0] = prod(primes)
    ratio = Fraction(bad[3][0]*bad[1][1], bad[1][0]*bad[3][1])
    for p in primes:
        check(ratio.numerator % p == 0 and ratio.denominator % p != 0, "bad prime list")
    print("Reweighting: overlap, forced fourth entries, small-characteristic control")


def reciprocals():
    for m in range(1, 5):
        side = 1 << m
        block = mat(side, side, lambda i, j: 1 + int(i == j))
        check(determinant(block) == side + 1, "forced reciprocal minor")
        check(all(((i*side + side-1) & j) == j
                  for i, j in product(range(side), repeat=2)), "all-supported block")
    size = 16
    z = mat(size, size, lambda x, y: int(x & y == y))
    a = mat(size, size, lambda x, y: Fraction(z[x][y], x + 2*y + 1))
    a[-1][0] += 1
    # Split A as L R plus one direct entry, then use two row/column scalings.
    l = [row[:] for row in a]
    l[-1][0] = 0
    r = mat(size, size, lambda x, y: int(x == y))
    left = [[(x+1)*u for u in row] + row for x, row in enumerate(l)]
    right = r + [[2*y*u for y, u in enumerate(row)] for row in r]
    got = mul(left, right)
    got[-1][0] += size*a[-1][0]
    check(got[-1][0] - z[-1][0] == size, "single residual")
    got[-1][0] -= size
    check(got == z, "reciprocal repair")
    print("Reciprocals: forced minor, rank-two completion, direct term and sparse error")


def chirp():
    for s in (1, 2, 4):
        points = list(product(range(3), repeat=s))
        q = len(points)
        norm = lambda x: sum(a*a for a in x) % 3
        diff = lambda x, y: tuple((a-b) % 3 for a, b in zip(x, y))
        f = mat(q, q, lambda i, j: pow(2, norm(diff(points[i], points[j])), 7))
        b = [[(x-1) % 7 for x in row] for row in f]
        check(all(sum(row) % 7 == pow(5, s, 7) for row in f), "Gauss sum")
        g = mul(b, transpose(b))
        for i, j in product(range(q), repeat=2):
            dot = sum(a*c for a, c in zip(points[i], points[j]))
            check(f[i][j] == pow(2, norm(points[i]) + norm(points[j]) + dot, 7),
                  "Fourier diagonal equivalence")
            want = pow(2, s, 7) * f[i][j]**2
            check((g[i][j] - want - q + 2 * 5**s) % 7 == 0, "chirp product")
            check((g[i][j] % 7 == want % 7) == (s % 3 == 1), "row-sum condition")
        degree = [1 + (i*i + 3*i) % 17 for i in range(q)]
        number = {v: i for i, v in enumerate(points)}
        costs = []
        for h in points:
            shift = [number[diff(v, h)] for v in points]
            costs.append(sum(degree[i] * degree[shift[i]] for i in range(q)))
            check(all(b[i][j] == b[shift[i]][shift[j]] for i, j in product(range(q), repeat=2)),
                  "translation commutation")
        check(sum(costs) == sum(degree)**2, "junction averaging")
        check(min(costs)*q <= sum(degree)**2, "choose shift")
    print("F7 chirp: orders 3, 9 (negative control), 81, every translation")


# a + b*w, w*w + w + 1 = 0. No floating point or complex arithmetic.
def emul(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c - b*d


def decode(triple):
    a, b, c = triple
    return a-c, b-c


def lift():
    masks = [(1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1), (1, 0, 1)]
    powers = [(1, 0)]
    for _ in range(6):
        powers.append(emul(powers[-1], (1, 1)))
    check(powers[6] == (1, 0) and list(map(decode, masks)) == powers[:6], "six units")
    for a in range(6):
        t = 1 << a

        def entry(i, j):
            x, h = divmod(i, 3)
            y, k = divmod(j, 3)
            return int(x == y) if k == 2 else masks[(x & y).bit_count() % 6][(h-k) % 3]

        u = mat(3*t, 3*t, entry)
        check(all(v in (0, 1) for row in u for v in row), "binary")
        check(abs(determinant(u)) == 1, "unimodular")
        for x, y, k in product(range(t), range(t), range(3)):
            got = decode([u[3*x+h][3*y+k] for h in range(3)])
            want = (0, 0) if k == 2 else powers[((x & y).bit_count() + 2*k) % 6]
            check(got == want, "quotient columns")
            if k == 0:
                check((got[0]+got[1]) % 3 == pow(-1, (x & y).bit_count(), 3),
                      "characteristic three, repeated root")
    print("Binary lift: all six units, order 3 through 96, determinants and quotient")


def shortcut():
    # Edges are (start,end,weight). Include cancellation, short paths and relays.
    edges = [(0, 2, 1), (1, 2, -1), (0, 3, 1), (2, 3, 2), (2, 4, 3),
             (3, 5, 1), (4, 5, -1), (0, 5, 2), (1, 6, 1), (3, 6, 2)]
    level = [0, 0, 1, 2, 2, 3, 3]
    a = mat(7, 7, lambda i, j: sum(w for u, v, w in edges if u == j and v == i))
    powers = [mat(7, 2, lambda i, j: int(i == j))]
    for _ in range(3):
        powers.append(mul(a, powers[-1]))
    paths = [m[5:] for m in powers[1:]]
    check(paths == [[[2, 0], [0, 1]], [[1, 0], [2, 0]], [[-1, 1], [4, -4]]], "lengths")
    layers = [mat(7, 7, lambda i, j: a[i][j] if (level[i], level[j]) == (h, h-1) else 0)
              for h in range(1, 4)]
    check(mul(layers[2], mul(layers[1], mul(layers[0], powers[0])))[5:] == paths[-1],
          "longest paths")
    check(sum(map(nnz, layers)) < len(edges), "short edges left out")
    print("Shortcuts: direct and skipped edges charged once, length decomposition")


def bounds():
    check(1414**2 < 2 * 1000**2, "E2 > 1.207")
    check(81**207 * 50**1000 > 123**1000 and 81 * 50**12 < 73**12, "order 81")
    check(2**(16 * 1207 * 12) > (3 * 2**16)**(13 * 1000), "binary example")
    for d in range(2, 129):
        # b_j is the positive root of x^2+2(j-1)x-1.
        def poly(j, x):
            return x*x + 2*(j-1)*x - 1
        check(poly(d, Fraction(1, 2*d)) < 0, "E_d lower")
        check(poly(2*d-1, Fraction(1, 2*d)) > 0, "rho upper")
        check(poly(d, Fraction(d, 4)) > 0, "E_d upper")
        check(Fraction(5, 4) * 3 < 16*d*d * Fraction(1, 4*d*d), "rounding slack")
    print("Exponent comparisons: rational certificates through depth 128")


def main():
    trie()
    adversary()
    reciprocals()
    chirp()
    lift()
    shortcut()
    bounds()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
