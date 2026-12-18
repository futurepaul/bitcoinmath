"""Finite checks for Seam 42O. All arithmetic is integral or in a finite field."""

from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def matrix(n, m, entry):
    return tuple(tuple(entry(i, j) for j in range(m)) for i in range(n))


def identity(n):
    return matrix(n, n, lambda i, j: int(i == j))


def transpose(a):
    return tuple(zip(*a, strict=True))


def mul(a, b, p):
    check(len(a[0]) == len(b), "incompatible dimensions")
    bt = transpose(b)
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True)) % p
                       for col in bt) for row in a)


def combine(a, b, p, sign=1):
    check((len(a), len(a[0])) == (len(b), len(b[0])), "sum dimensions")
    return matrix(len(a), len(a[0]), lambda i, j: (a[i][j] + sign * b[i][j]) % p)


def kron(a, b):
    return tuple(tuple(x * y for x in row for y in line) for row in a for line in b)


def power(seed, n, p):
    a = ((1,),)
    for _ in range(n):
        a = kron(a, seed)
    return tuple(tuple(x % p for x in row) for row in a)


def weights(a):
    return tuple(sum(x != 0 for x in row) for row in a)


def nnz(a):
    return sum(weights(a))


def rank(a, p):
    work = [list(row) for row in a]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(work)) if work[i][j] % p), None)
        if pivot is None:
            continue
        work[pivot], work[r] = work[r], work[pivot]
        inv = pow(work[r][j], -1, p)
        work[r] = [x * inv % p for x in work[r]]
        for i in range(r + 1, len(work)):
            c = work[i][j]
            work[i] = [(x - c * y) % p for x, y in zip(work[i], work[r], strict=True)]
        r += 1
    return r


WALSH = ((1, 1), (1, -1))
ZETA = ((1, 0), (1, 1))
TERNARY = matrix(3, 3, lambda i, j: int(i != j))


def butterfly(seed, p, blocks):
    # Columns are inputs. Each block acts on a different set of tensor axes.
    q = len(seed)
    n = sum(blocks)
    order = q ** n
    value = identity(order)
    layers = []
    done = 0
    for length in blocks:
        left = identity(q ** done)
        right = identity(q ** (n - done - length))
        layer = kron(kron(left, power(seed, length, p)), right)
        check(nnz(layer) == q ** (n - length) * nnz(seed) ** length, "block wires")
        value = mul(layer, value, p)
        layers.append(layer)
        done += length
    check(value == power(seed, n, p), "butterfly factorization")
    return layers


def test_cyclic_fft():
    # F17 has a primitive sixteenth root 3. For N = a*b use
    # input i + a*j, output k + b*l, and middle index (i,k).
    p = 17
    for a, b in ((2, 4), (4, 2), (4, 4), (2, 8)):
        n = a * b
        w = pow(3, 16 // n, p)
        check(pow(w, n, p) == 1 and pow(w, n // 2, p) != 1, "root order")
        first = matrix(n, n, lambda m, x: pow(w, a * (x // a) * (m % b), p)
                       if m // b == x % a else 0)
        last = matrix(n, n, lambda y, m: pow(w, (m // b) * y, p)
                      if m % b == y % b else 0)
        dft = matrix(n, n, lambda y, x: pow(w, x * y, p))
        check(mul(last, first, p) == dft, "twiddled Cooley-Tukey")
        check((nnz(first), nnz(last)) == (n * b, n * a), "cyclic FFT wires")
        check(rank(dft, p) == n, "cyclic character table")
    collapsed = power(WALSH, 4, 2)
    check(rank(collapsed, 2) == 1 and nnz(collapsed) == 16 ** 2, "binary collapse")
    print("cyclic FFT over F17 and characteristic-two control OK")


def test_cuts():
    for blocks in ((1, 3), (1, 2, 1), (1, 1, 1, 1)):
        layers = butterfly(WALSH, 7, blocks)
        wires = sum(map(nnz, layers))
        target = power(WALSH, sum(blocks), 7)
        order = len(target)
        for r in range(order):
            # Strict inequality is necessary to erase at most r vertices.
            value = identity(order)
            erased = 0
            for layer in layers[:-1]:
                keep = tuple(w * (r + 1) <= wires for w in weights(layer))
                erased += keep.count(False)
                cut = tuple(row if live else (0,) * len(row)
                            for row, live in zip(layer, keep, strict=True))
                value = mul(cut, value, 7)
            value = mul(layers[-1], value, 7)
            check(rank(combine(target, value, 7, -1), 7) <= erased <= r, "rank cut")
            check(nnz(value) * (r + 1) ** (len(layers) - 1) <= wires ** len(layers),
                  "surviving paths")
    # A nonuniform rank cut with cancellation, bypasses and high fan-in.
    # The dense column contributes a multiple of the sum of all inputs.
    n = 16
    h = power(WALSH, 4, 7)
    l = matrix(n, n + 1, lambda i, j: (i + 1) % 7 if j == n else int(i == j))
    direct = identity(n)
    rmat = matrix(n + 1, n, lambda i, j: 1 if i == n else
                  (h[i][j] - l[i][-1] - direct[i][j]) % 7)
    check(combine(mul(l, rmat, 7), direct, 7) == h, "bypass calculation")
    check(rank(mul(l, rmat, 7), 7) == n, "invertible length-two part")
    costs = [x * y for x, y in zip(weights(transpose(l)), weights(rmat), strict=True)]
    order = sorted(range(len(costs)), key=costs.__getitem__, reverse=True)
    s = nnz(l) + nnz(rmat)
    for r in range(1, n + 1):
        keep = set(order[:r])
        part = tuple(row if i in keep else (0,) * n for i, row in enumerate(rmat))
        approx = mul(l, part, 7)
        edits = nnz(combine(h, approx, 7, -1))
        tail = sum(costs[j] for j in order[r:])
        check(rank(approx, 7) <= r and edits <= tail + nnz(direct), "top-r cut")
        check(16 * r * tail <= s * s, "tail bound")
    check(2 * isqrt(n * nnz(direct)) - nnz(direct) == n, "direct-wire optimum")
    # A separate cut actually erases a vertex. The regular butterflies above
    # need no erasures for r < n. The large gate now broadcasts one sum.
    incoming = identity(n) + ((1,) * n,)
    outgoing = transpose(incoming)
    budget = nnz(incoming) + nnz(outgoing)
    r = 4
    low = tuple(row if deg * (r + 1) <= budget else (0,) * n
                for row, deg in zip(incoming, weights(incoming), strict=True))
    residual = mul(outgoing, low, 7)
    whole = mul(outgoing, incoming, 7)
    check(residual == identity(n) and rank(combine(whole, residual, 7, -1), 7) == 1,
          "erased broadcast gate")
    check(nnz(whole) == n ** 2 and rank(whole, 7) == n, "dense invertible cheap map")
    print("cuts and bypass wires OK")


def test_rigidity():
    # Every rank <= r candidate has all rows inside some r-dimensional subspace.
    # Enumerate the actual subspaces, then minimize row errors independently.
    h = power(WALSH, 2, 3)
    vectors = tuple(product(range(3), repeat=4))
    spaces = {frozenset({(0,) * 4})}
    curve = []
    for r, expected in enumerate((1, 40, 130, 40, 1)):
        check(len(spaces) == expected and all(len(v) == 3 ** r for v in spaces),
              "ternary subspaces")
        curve.append(min(sum(min(sum(a != b for a, b in zip(row, w, strict=True))
                                 for w in v) for row in h) for v in spaces))
        if r < 4:
            spaces = {
                frozenset(tuple((x + a * y) % 3 for x, y in zip(u, w, strict=True))
                          for a in range(3) for u in v)
                for v in spaces for w in vectors if w not in v
            }
    check(curve == [16, 4, 3, 1, 0], "exact H_2 rigidity over F3")
    for k in (1, 2, 3):
        h = power(WALSH, 2 * k, 7)
        n = len(h)
        e = matrix(n, n, lambda i, j: (2 ** k * int(i == j)) % 7)
        check(rank(combine(h, e, 7, -1), 7) == n // 2 and nnz(e) == n, "half rank")
    for n in range(2, 9):
        for a in range(1, n // 2 + 1):
            labels = [x for x in range(2 ** n) if x.bit_count() >= a]
            bound = sum(comb(n, j) for j in range(n - 2 * a + 1))
            check(max(sum((x & y) == 0 for y in labels) for x in labels) <= bound,
                  "disjointness deletion support")
            if n <= 5:
                size = 2 ** n
                lost = matrix(size, size, lambda x, y: (1 + (x + y) % 2)
                              if x & y == 0 and (x not in labels or y not in labels) else 0)
                check(rank(lost, 3) <= 2 * (size - len(labels)), "weighted deletion rank")
    print("F3 Walsh order 4 rigidity", curve, "and non-rigidity controls OK")


def test_junctions():
    for n in (2, 3, 4):
        r, l = butterfly(ZETA, 7, (1, n - 1))
        z = power(ZETA, n, 7)
        d = power(((1, 0), (0, -2)), n, 7)
        h = power(WALSH, n, 7)
        core = mul(mul(r, d, 7), transpose(r), 7)
        check(mul(mul(l, core, 7), transpose(l), 7) == h, "merged Walsh product")
        check(nnz(core) <= sum(x * x for x in weights(transpose(r))), "square charge")
        rev = mul(mul(transpose(z), d, 7), z, 7)
        check(rev == power(((-1, -2), (-2, -2)), n, 7), "reverse product")
        check(nnz(rev) == 4 ** n and rank(rev, 7) == 2 ** n, "reverse maximal seed")
        check(sum(c * c for c in weights(transpose(z))) == 5 ** n, "zeta second moment")
        check(2 ** n * 5 ** n > nnz(z) ** 2, "false second-moment inequality")
        # Exact expansion for each light/heavy split and both orientations.
        for out, inner in ((l, r), (transpose(r), transpose(l))):
            u = mul(out, inner, 7)
            whole = mul(mul(u, d, 7), transpose(u), 7)
            for cutoff in (1, 2, 4):
                light = tuple(v <= cutoff for v in weights(out))
                deg = weights(transpose(inner))
                rem = matrix(len(u), len(u), lambda i, j: whole[i][j] * light[i] * light[j])
                for heavy in (False, True):
                    mask = matrix(len(u), len(u), lambda i, j: d[i][j] *
                                  int((deg[i] > cutoff) == heavy))
                    mid = mul(mul(inner, mask, 7), transpose(inner), 7)
                    if not heavy:
                        check(nnz(mid) <= cutoff * nnz(inner), "light product bound")
                    part = mul(mul(out, mid, 7), transpose(out), 7)
                    keep = matrix(len(u), len(u), lambda i, j: part[i][j] * light[i] * light[j])
                    rem = combine(rem, keep, 7, -1)
                check(nnz(rem) == 0, "endpoint projection and partition")
    n = 16
    star = matrix(n, n, lambda i, j: int(j == 0 or i == j))
    check(nnz(star) == 2 * n - 1 and rank(star, 7) == n, "star size and rank")
    check(nnz(mul(star, transpose(star), 7)) == n * n, "star fill-in")
    swap = ((0, 1), (1, 0))
    check(mul(mul(ZETA, swap, 7), transpose(ZETA), 7) == ((0, 1), (1, 2)),
          "zeta does not preserve arbitrary shifts")
    print("two junction orientations, moments and failed shift OK")


def test_translations():
    # Use a nonuniform first layer, so averaging is non-vacuous.
    for n in (1, 2, 3):
        labels = tuple(product(range(3), repeat=n))
        order = len(labels)
        b = power(TERNARY, n, 7)
        if n >= 2:
            butterfly(TERNARY, 7, (1, n - 1))
        r = matrix(order, order, lambda i, j: int(j == 0 or i == j))
        inv = matrix(order, order, lambda i, j: (2 * int(i == j) - r[i][j]) % 7)
        l = mul(b, inv, 7)
        check(mul(l, r, 7) == b, "nonregular factorization")
        c = weights(transpose(r))
        chirp = matrix(3, 3, lambda i, j: pow(2, (1 - i*i + 2*i*j - j*j) % 3, 7))
        target = power(chirp, n, 7)
        check(target == mul(b, transpose(b), 7), "chirp")
        check(rank(target, 7) == order and nnz(target) == order ** 2, "ternary transform")
        counts = []
        for g in labels:
            index = [labels.index(tuple((x + y) % 3 for x, y in zip(a, g, strict=True)))
                     for a in labels]
            shift = matrix(order, order, lambda i, j: int(i == index[j]))
            middle = mul(mul(r, shift, 7), transpose(r), 7)
            shifted = mul(mul(l, middle, 7), transpose(l), 7)
            check(shifted == mul(shift, target, 7), "translation commutation")
            counts.append(sum(c[i] * c[j] for j, i in enumerate(index)))
            check(nnz(middle) <= counts[-1], "shifted support charge")
        check(sum(counts) == nnz(r) ** 2, "transitive mean")
        check(min(counts) * order < nnz(r) ** 2 < max(counts) * order, "nonconstant costs")
    print("all shifts of ternary orders 3, 9, 27 OK")


def test_support():
    # F4 is F2[x]/(x^2+x+1), encoded by coefficients of 1 and x.
    def times4(a, b):
        raw = (b if a & 1 else 0) ^ ((b << 1) if a & 2 else 0)
        return raw ^ 7 if raw & 4 else raw

    for a, b, c in product(range(4), repeat=3):
        check(times4(a, b ^ c) == times4(a, b) ^ times4(a, c), "F4 distributivity")
        check(times4(times4(a, b), c) == times4(a, times4(b, c)), "F4 associativity")
        check(times4(a, times4(a, a)) == int(a != 0), "F4 norm")
    for p, h in ((2, 1), (2, 2), (2, 4), (3, 2), (5, 1), (7, 3)):
        check(sum((p - 1) * p ** j for j in range(h)) == p ** h - 1, "Frobenius count")

    # Every nonzero assignment on the nine supported entries, including nonproducts.
    z = power(ZETA, 2, 3)
    coords = [(i, j) for i, j in product(range(4), repeat=2) if z[i][j]]
    check(len(coords) == 9, "zeta support")
    shear = matrix(4, 4, lambda i, j: int(i == j or (j == 0 and i > 0)))
    inv = matrix(4, 4, lambda i, j: (2 * int(i == j) - shear[i][j]) % 3)
    bad_cycles = 0
    for signs in product((1, 2), repeat=len(coords)):
        values = dict(zip(coords, signs, strict=True))
        a = matrix(4, 4, lambda i, j: values.get((i, j), 0))
        if (a[1][0] * a[3][1] - a[1][1] * a[3][0]) % 3:
            bad_cycles += 1
        r = mul(inv, a, 3)
        check(mul(shear, r, 3) == a, "support circuit")
        u = matrix(4, 16, lambda i, j: shear[i][j // 4] * shear[i][j % 4])
        v = matrix(16, 4, lambda i, j: (r[i // 4][j] * r[i % 4][j]) % 3)
        check(mul(u, v, 3) == z, "entrywise tuple expansion")
        check(weights(u) == tuple(x ** 2 for x in weights(shear)), "outer degrees")
        check(weights(transpose(v)) == tuple(x ** 2 for x in weights(transpose(r))),
              "junction degrees")
        # 1/40 > b_6/4, so this tests a sufficient rational lower estimate for (14).
        check((prod(weights(shear)) * nnz(r) ** 4) ** 10 >= 4 ** 41,
              "geometric outer degree instance")
    check(bad_cycles == 256, "cross-ratio obstruction")
    for t in (1, 2, 3, 5):
        for k in (1, 2, 3, 4):
            degrees = [prod(word) for word in product((1, 1, 2, 4), repeat=k)]
            total = 8 ** k
            check(sum(degrees) == total, "tensor degree sum")
            for h in sorted(set(degrees)):
                group = [v for v in degrees if h <= v < 2 * h]
                width = len(group)
                inside = sum(v ** t for v in group)
                check(inside ** 2 * width ** (2 * t - 2) <= (2 * total) ** (2 * t),
                      "restricted identity layers")
    print("F4 norm, 512 F3 reweightings, tuple degrees and bin costs OK")


def test_constants():
    scale = 10 ** 8

    def bounds(j):
        base = (j - 1) * scale
        lower = isqrt(base ** 2 + scale ** 2) - base
        return Fraction(lower, scale), Fraction(lower + 1, scale)

    for d in range(2, 65):
        m = 2 * d
        check(bounds(m - 1)[0] > bounds(m)[1] > bounds(m + 1)[1], "strict depth gain")
        left, right = Fraction(m - 1, 2 * m), Fraction(m + 1, 2 * m)
        check(left + right == 1 and left * Fraction(1, m - 1) + right * Fraction(1, m + 1) == Fraction(1, m),
              "interpolation weights")
        # Rational samples of the upper envelope via squared nonnegative terms.
        for j in range(101):
            alpha = Fraction(j, 100)
            budget = (d - 1) * (1 - alpha) + bounds(d)[1]
            check(budget ** 2 >= 1 - alpha ** 2, "rigidity envelope")
    check(bounds(4)[0] - bounds(5)[1] > Fraction(9, 250), "light junction saving")
    check(bounds(4)[0] > Fraction(16, 500), "short-path saving")
    check(bounds(6)[1] < Fraction(1, 10), "finite support rational comparison")
    check(2 ** 10 * 512 < 2 ** 100, "separated rigidity regimes")
    print("exact rational comparisons OK")


def main():
    test_cyclic_fft()
    test_cuts()
    test_rigidity()
    test_junctions()
    test_translations()
    test_support()
    test_constants()
    print("Seam 42O PASS")


if __name__ == "__main__":
    main()
