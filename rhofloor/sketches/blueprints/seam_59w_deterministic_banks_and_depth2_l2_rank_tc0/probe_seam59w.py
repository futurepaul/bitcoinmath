"""Exact finite checks for Seam 59W. Run with or without optimization."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod

TRACE = sha256()
CHECKS = 0


def check(label, actual, expected):
    global CHECKS
    if actual != expected:
        raise ArithmeticError(f"{label}: got {actual!r}, expected {expected!r}")
    CHECKS += 1
    TRACE.update(f"{label} {actual!r}\n".encode("ascii"))


def sign(x):
    return (-1)**x.bit_count()


def bit(x, j):
    return (x >> j) & 1


def masks(n, j):
    return [sum(1 << k for k in s) for s in combinations(range(n), j)]


def walsh(a):
    v = list(a)
    step = 1
    while step < len(v):
        for j in range(len(v)):
            if j & step:
                v[j-step], v[j] = v[j-step]+v[j], v[j-step]-v[j]
        step *= 2
    check("final Walsh stride", step, len(v))
    return v


def frame(n, t):
    f = [1, F(t, n)]
    for j in range(1, n):
        f.append((t*f[j] - j*f[j-1]) / (n-j))
    return f


def spectra():
    for n in (4, 6, 8, 10):
        size = 1 << n
        p = F(comb(n, n//2), size)
        for delta in range(n+1):
            y = (1 << delta)-1
            f = frame(n, n-2*delta)
            for j, a in enumerate(f):
                check("frame", a, F(sum(sign(y & u) for u in masks(n, j)), comb(n, j)))
                check("complement", a, (-1)**delta * f[n-j])
        for r in (0, 3, size-7):
            table = [int(2*(x ^ r).bit_count() <= n) for x in range(size)]
            spectrum = walsh(table)
            for u, val in enumerate(spectrum):
                k = u.bit_count()//2
                coef = p*(-1)**k*comb(n//2, k)/(2*comb(n, 2*k))
                check("weak coefficient", F(val, size), sign(r & u)*coef if u else (1+p)/2)
            check("labeled inverse", walsh(spectrum), [size*z for z in table])
    # Trace of the fourth power of the off-diagonal level-two Gram.
    n = 3
    features = masks(n, 2)
    poly = Counter()
    for walk in product(range(3), repeat=4):
        edges = list(zip(walk, walk[1:]+walk[:1]))
        if any(i == j for i, j in edges):
            continue
        for labels in product(features, repeat=4):
            monomial = 0
            for (i, j), u in zip(edges, labels):
                monomial ^= (u << (n*i)) ^ (u << (n*j))
            poly[monomial] += 1
    values = []
    for x in range(512):
        rows = [(x >> (n*i)) & 7 for i in range(3)]
        gram = [[sum(sign((r ^ s) & u) for u in features) if i != j else 0
                 for j, s in enumerate(rows)] for i, r in enumerate(rows)]
        for i, j in combinations(range(3), 2):
            d = (rows[i] ^ rows[j]).bit_count()
            check("labeled gram", gram[i][j], (3, -1, -1, 3)[d])
        val = sum(sum(gram[i][k]*gram[k][j] for k in range(3))**2
                  for i, j in product(range(3), repeat=2))
        check("monomial evaluation", sum(w*sign(x & u) for u, w in poly.items()), val)
        values.append(val)
    def conditional(terms, y, j):
        return sum(w*sign(u & y) for u, w in terms.items() if u < 1 << j)
    for j in range(9):
        edge = {0: 3, 1 << j: 11}
        check("first unset bit", conditional(edge, 0, j), 3)
        check("just set bit", conditional(edge, 1 << j, j+1), -8)
    x = 0
    for j in range(1, 10):
        options = []
        for y in (x, x + (1 << (j-1))):
            cond = conditional(poly, y, j)
            check("conditional trace", cond, F(sum(values[y::1 << j]), 1 << (9-j)))
            options.append((cond, y))
        cost, x = min(options)
        check("chosen prefix", (cost, x), min((F(sum(values[y::1 << j]), 1 << (9-j)), y)
                                              for _, y in options))
    check("finished trace", values[x], min(values))
    return poly[0], x, cost


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def norm2(a):
    return sum(x*x for row in a for x in row)


def deflate():
    # An ordered cubic, including signed coefficients and all three slot choices.
    n = 5
    labels = list(product(range(n), repeat=3))
    original = {s: F(3*i-2*j+7*k-5) if len(set(s)) == 3 else F(0)
                for s in labels for i, j, k in [s]}
    residual = original.copy()
    pieces = []
    for slot, v in enumerate(((1, 2, -1, 0, 3), (-1, 0, 4, 1, 2), (0, -5, 1, 1, 1))):
        def insert(a, i, j):
            return (i, j)[:slot]+(a,)+(i, j)[slot:]
        q = [[sum(v[a]*residual[insert(a, i, j)] for a in range(n))/dot(v, v)
              for j in range(n)] for i in range(n)]
        before = sum(t*t for t in residual.values())
        piece = {}
        for a, i, j in labels:
            s = insert(a, i, j)
            piece[s] = v[a]*q[i][j]
            residual[s] -= piece[s]
        check("projection cost", before-sum(t*t for t in residual.values()),
              dot(v, v)*norm2(q))
        for i, j in product(range(n), repeat=2):
            check("orthogonality", sum(v[a]*residual[insert(a, i, j)] for a in range(n)), 0)
        sym = [[(q[i][j]+q[j][i])/2 if i != j else F(0) for j in range(n)] for i in range(n)]
        w = (1, 4, -2, 3, 1)
        lam = dot(w, mv(sym, w))/dot(w, w)**2
        low = [[sym[i][j]-lam*w[i]*w[j] for j in range(n)] for i in range(n)]
        check("symmetric cost", norm2(sym)-norm2(low), lam**2*dot(w, w)**2)
        check("Rayleigh residual", dot(w, mv(low, w)), 0)
        linear = [2*sum(v[i]*sym[i][j] for i in range(n)) for j in range(n)]
        pieces.append((v, sym, low, w, lam, linear, piece))
    def form(tensor, x):
        return sum(val*x[i]*x[j]*x[k] for (i, j, k), val in tensor.items()
                   if len({i, j, k}) == 3)
    scores = []
    for x in product((-1, 1), repeat=n):
        score = form(residual, x)
        for v, sym, low, w, lam, linear, piece in pieces:
            light = dot(x, mv(low, x))-sum(low[i][i] for i in range(n))
            heavy = lam*(dot(w, x)**2-dot(w, w))
            check("centered quadratic", light+heavy, dot(x, mv(sym, x)))
            term = dot(v, x)*(light+heavy)-dot(linear, x)
            check("masked term", term, form(piece, x))
            score += term
        check("reconstructed score", score, form(original, x))
        scores.append(score)
    # Exact trace-ratio witness on a PSD matrix with a known eigensystem.
    for eig in ((7, 1, 2), (0, 5, 4), (4, 4, 4)):
        a, b, c = map(F, eig)
        mat = [[(a+b)/2, (a-b)/2, 0], [(a-b)/2, (a+b)/2, 0], [0, 0, c]]
        for power in (1, 2, 5):
            cols = []
            for i in range(3):
                u = [int(i == j) for j in range(3)]
                for _ in range(power):
                    u = mv(mat, u)
                cols.append(u)
            for j in (0, 1):
                total = sum(dot(v, mv(mat, v) if j else v) for v in cols)
                check("power trace", total, sum(z**(2*power+j) for z in eig))
    energy = sum(s*s for s in scores)
    check("cubic label energy", energy, 1639680)
    return energy


def ibp():
    # Project off the first two coordinates, leaving their moving shift untouched.
    # The fifth chaos has two overlapping monomials, only one meets the shift.
    terms = ((3, (0, 2, 3, 4, 5)), (-2, (2, 3, 4, 5, 6)))
    retained = (2, 3, 4, 5, 6)
    nodes = ((-2, 1), (-1, 2), (0, 6), (1, 2), (2, 1))
    for d in range(5):
        check("quadrature", sum(w*x**d for x, w in nodes), (12, 0, 12, 0, 36)[d])
    # Parity cancels odd powers. Integrate even powers by using their exact moments.
    def moment(s):
        return prod((1, 0, 1, 0, 3)[s.count(i)] for i in range(7))
    score = terms + ((7, (2, 3, 4)), (11, (0,)), (-9, (1,)), (1, ()))
    def derivative(poly, j):
        return [(w, tuple(i for i in s if i != j)) for w, s in poly if j in s]
    div = [(w*len(set(s).intersection(retained)), s) for w, s in terms]
    check("projected divergence", div, [(12, terms[0][1]), (-10, terms[1][1])])
    cov = [(a*b, u+v) for j in retained
           for a, u in derivative(terms, j) for b, v in derivative(score, j)]
    for d in (1, 2, 3):
        lhs = sum(a*prod(w for w, s in factors)*moment(u+sum((s for w, s in factors), ()))
                  for a, u in div for factors in product(score, repeat=d))
        rhs = sum(d*a*prod(w for w, s in factors)*moment(u+sum((s for w, s in factors), ()))
                  for a, u in cov for factors in product(score, repeat=d-1))
        check("Gaussian integration by parts", lhs, rhs)
        check("labeled Gaussian moment", lhs, (56, 112, 459408)[d-1])
    return lhs


def cheb(n, x):
    a, b = 1, x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


def endpoint(b, u):
    if not u:
        return F(1)
    return (1-cheb(b, 1-2*u*u))/(2*b*b*u*u)


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return out


def kernel(b, r):
    a, c = [1], [0, 1]
    for _ in range(1, b):
        d = [0]+[2*x for x in c]
        for j, x in enumerate(a):
            d[j] -= x
        a, c = c, d
    p = [1]
    for _ in range(2*r):
        p = multiply(p, c[1:])
    return tuple(F(x, j+1) for j, x in enumerate(p))


def integral(p, u):
    return sum(v*u**(j+1) for j, v in enumerate(p))


def parameters(t, radius):
    j = (2*radius*t-1).bit_length()
    b = 16*radius*t + 1
    r = 32*j
    return j, b, r, 2*r*(b-1)+1


def filters():
    for b in range(1, 15):
        for i in range(-10, 11):
            u = F(i, 8)
            # For even b one factor cos(arcsin u) remains BEFORE squaring.
            a = sum((-1)**j*comb(b, 2*j+1)*u**(2*j)*(1-u*u)**((b-2*j-1)//2)
                    for j in range((b+1)//2))
            check("even and odd endpoint", endpoint(b, u),
                  (1-u*u)**int(b % 2 == 0)*(a/b)**2)
    for t in (1, 2, 3, 4, 7, 16, 17, 257):
        for radius in (1, 2, 3, t**6, 1 << 32):
            j, b, r, d = parameters(t, radius)
            ceil = next(k for k in range(128) if 1 << k >= 2*radius*t)
            least = next(k for k in range(16*radius*t, 16*radius*t+3) if k % 2)
            check("exact parameters", (j, b, r, d),
                  (ceil, least, 32*ceil, 64*ceil*(least-1)+1))
    # Factor B out of the degree comparison. No enormous integer is allocated.
    for t in (128, 129, 255, 256, 257):
        j = 4*t**24 + (2*t-1).bit_length()
        expected = 4*pow(t, 24) + next(k for k in range(16) if 2**k >= 2*t)
        check("large-grid ceiling", j, expected)
        deg_a = parameters(t, t**6)[3]
        check("first cap slack", 2*t**9-deg_a,
              2*pow(t, 9)-1024*pow(t, 7)*((2*t**7-1).bit_length())-1)
        check("second cap slack per B before unit", 2*t**28-1024*j*t,
              2*pow(t, 28)-64*expected*16*t)
    for b, r in product((3, 5, 7), (1, 2, 4)):
        p = kernel(b, r)
        check("integral degree", len(p), 2*r*(b-1)+1)
        for i in range(-3, 4):
            u = F(i, 3)
            check("integrand", sum(v*(j+1)*u**j for j, v in enumerate(p)),
                  (cheb(b, u)/u if u else b)**(2*r))
    p = kernel(3, 1)
    def weights(z):
        cumul = [F(1)]
        for j in range(-1, 3):
            u = (z-j)/8
            h = (1+integral(p, u)/integral(p, 1))/2
            check("cumulative", h, (1+(9*u-8*u**3+F(16, 5)*u**5)/F(21, 5))/2)
            cumul.append(h)
        cumul.append(F(0))
        return [a-b for a, b in zip(cumul, cumul[1:])]
    def mass(a, b):
        return sum(a), sum(b), min(a+b) >= 0
    check("empty bins", mass([1, 0], [0, 1]), (1, 1, True))
    check("signed bins", mass([-1, 2], [0, 1]), (1, 1, False))
    grid = [F(j, 2) for j in range(-4, 5)]
    count = 0
    for u, v in product(grid, repeat=2):
        a, b = weights(u), weights(v)
        check("mass", mass(a, b), (1, 1, True))
        conv = multiply(a, b)
        for cut in range(-5, 6):
            q = sum(x*y for i, x in enumerate(a, -2) for j, y in enumerate(b, -2)
                    if i+j >= cut)
            band = sum(x*y for i, x in enumerate(a, -2) for j, y in enumerate(b, -2)
                       if abs(i+j-cut) <= 2)
            check("weak cut", q, sum(conv[max(0, 4+cut):]))
            check("band edges", band, sum(conv[max(0, 2+cut):max(0, 7+cut)]))
            count += q == 1
    check("saturated cuts", count, 162)
    return count


def twist(j):
    return (-1)**(j//2)


def weak_sign(score):
    return 1 if score >= 0 else -1


def jump_form(n, j, dot_product, z):
    return -2*dot_product + (2*n-4*j+1)*z


def twisted_score(z, y, coefficient):
    return z*twist(y.bit_count())*coefficient


def jump_scores():
    check("weighted twist", tuple(twisted_score(-1, 3, w) for w in (-7, 0, 4)), (-7, 0, 4))
    check("linear extension", tuple(jump_form(6, 2, 4, z) for z in (-3, 0, 2)),
          (-23, -8, 2))
    check("weak sign", tuple(map(weak_sign, (-1, 0, 1))), (-1, 1, 1))
    count = 0
    for n in (3, 4, 6, 7):
        full = (1 << n)-1
        for x, b, z in product(range(1 << n), range(0, 1 << n), (1, -1)):
            if b.bit_count() % 2:
                continue
            y = x if z == 1 else x ^ full
            dot_product = sum(sign((x ^ b) & (1 << i)) for i in range(n))
            g = z
            for j in range(1, n+1):
                score = jump_form(n, j, dot_product, z)
                check("raw jump", score, z*(4*((y ^ b).bit_count()-j)+1))
                jump = twist(j)-twist(j-1)
                g += (jump//2)*(weak_sign(score)+z)
            check("per-mask score", twist(b.bit_count())*g,
                  twisted_score(z, y, sign(b & y)))
            count += 1
    return count


def prefix_height(size):
    return (size-1).bit_length()


def prefix_rectangles(left, right):
    # Left is the query threshold, right is the value tested against it.
    data = sorted([(x, 0, i) for i, x in enumerate(left)] +
                  [(y, 1, j) for j, y in enumerate(right)])
    terms = []
    height = prefix_height(len(data))
    for d in range(height):
        blocks = {}
        for rank, (_, side, idx) in enumerate(data):
            prefix = rank >> (height-d)
            a, b = blocks.setdefault(prefix, ([], []))
            if bit(rank, height-d-1) == side:
                (a, b)[side].append(idx)
        terms.extend((tuple(a), tuple(b)) for a, b in blocks.values() if a and b)
    return terms


def dominance():
    check("prefix lengths", tuple(map(prefix_height, range(1, 12))),
          (0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4))
    left = ((0, 1, -3), (4, -2, 1), (-7, 1, 1), (2, -2, 5), (0, 1, 5))
    right = ((-2, 1, 1), (0, 1, -3), (6, 1, 5), (0, -4, 1), (5, 3, -1), (0, 1, 5))
    check("labeled ties", [(i, j) for i, x in enumerate(left)
                            for j, y in enumerate(right) if x == y], [(0, 1), (4, 5)])
    check("left totals", tuple(map(sum, left)), (-2, 3, -5, 5, 6))
    check("right totals", tuple(map(sum, right)), (0, -2, 12, -3, 7, 6))
    def valid(terms):
        return all(bool(a) and bool(b) for a, b in terms)
    check("left empty", valid([((), (1,))]), False)
    check("right empty", valid([((1,), ())]), False)
    rectangles = []
    for k in range(3):
        terms = prefix_rectangles([x[k] for x in left], [y[k] for y in right])
        check("nonempty factors", valid(terms), True)
        rectangles.append(terms)
        for i, j in product(range(len(left)), range(len(right))):
            check("first difference", sum(i in a and j in b for a, b in terms),
                  int(left[i][k] <= right[j][k]))
    total = 0
    for rect in product(*rectangles):
        a = set.intersection(*(set(s) for s, t in rect))
        b = set.intersection(*(set(t) for s, t in rect))
        total += sum(sign(i) for i in a)*sum(sign(j) for j in b)
    direct = sum(sign(i)*sign(j) for i, x in enumerate(left) for j, y in enumerate(right)
                 if all(v >= u for u, v in zip(x, y)))
    check("signed product", total, direct)
    # Prefix-key aggregation, with equal totals and signed multiplicities.
    maps = [Counter(), Counter()]
    sides = (left, right)
    for side, points in enumerate(sides):
        for i in range(len(points)):
            choices = [[t for t, rect in enumerate(terms) if i in rect[side]]
                       for terms in rectangles]
            for key in product(*choices):
                maps[side][key] += sign(i)
    check("key join", sum(v*maps[1][k] for k, v in maps[0].items()), direct)
    for a in range(1, 8):
        for w in range(1, 6):
            for m in range(1, 62):
                q = ((m+a*(w-1))//(1+a*(w-1)))//2
                check("greedy ceiling", q, (len(range(0, m, 1+a*(w-1))))//2)
    return tuple(map(len, rectangles)), total


def cubic_seed():
    m = 5
    def evaluate(x, y):
        v = 0
        for j in range(m):
            if bit(x, j):
                v ^= (x & ((1 << j)-1)) << j
        return sign(v & y)
    for x in range(1 << m):
        for y in range(1 << (2*m-2)):
            expected = prod((-1)**bit(y, i+j) for i, j in combinations(range(m), 2)
                            if bit(x, i) and bit(x, j))
            check("raw cubic", evaluate(x, y), expected)
    sizes = Counter()
    for a in combinations(range(m), 2):
        for b in combinations([i for i in range(m) if i not in a], 2):
            kernels = 0
            for mask in range(1, 4):
                u = sum(bit(mask, j) << i for j, i in enumerate(a))
                hist = Counter()
                for y in range(256):
                    vals = tuple(sign((u << j) & y) for j in b)
                    point = (1 << m)-1
                    for val, j in zip(vals, b):
                        v = 1 << j
                        observed = prod(evaluate(point ^ delta, y) for delta in (0, u, v, u ^ v))
                        check("translated cross term", observed, val)
                    hist[vals] += 1
                check("uniform shift", tuple(sorted(hist.items())),
                      tuple((key, 64) for key in product((-1, 1), repeat=2)))
                kernels += hist[1, 1]
            sizes[kernels+256] += 1
    check("kernel sums", dict(sizes), {448: 30})
    return tuple(sizes.items())


def main():
    print("Frame trace and greedy row bits", spectra())
    print("Cubic score energy and projected moment", deflate(), ibp())
    print("Grid and homogeneous scores", filters(), jump_scores())
    print("Dominance rectangles and signed count", dominance())
    print("Shift kernel sums", cubic_seed())
    if TRACE.hexdigest() != "df4e159ecc4ac16e468e03125ca2517b1183a656d91d8881cb05cfa85a38b399":
        raise ArithmeticError(TRACE.hexdigest())
    print("Checks", CHECKS, "trace", TRACE.hexdigest())


if __name__ == "__main__":
    main()
