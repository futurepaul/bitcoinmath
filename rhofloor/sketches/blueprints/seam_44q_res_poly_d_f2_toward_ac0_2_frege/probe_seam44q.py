"""Exact finite checks for Seam 44Q. No random sampling or external packages."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def span_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return list(pivots.values())


def rank(rows):
    return len(span_basis(rows))


def xor(rows):
    value = 0
    for row in rows:
        value ^= row
    return value


def combinations_of(rows):
    return [xor(row for i, row in enumerate(rows) if mask >> i & 1)
            for mask in range(1 << len(rows))]


def bitmask(values):
    return sum(int(value) << i for i, value in enumerate(values))


def check_boolean():
    for a, b, x, y in product(range(2), repeat=4):
        q = 1 ^ (a * x) ^ (b * y)
        mult = {(0, 0): (1 ^ x) * (1 ^ y), (0, 1): 1 ^ x,
                (1, 0): 1 ^ y, (1, 1): 1 ^ x}[a, b]
        check(q * mult == (1 ^ x) * (1 ^ y), "combination certificate")
        check((1 ^ x) * (1 ^ (x * y)) == 1 ^ x, "multiply certificate")
        check((x ^ y) == ((x & (1 ^ y)) | ((1 ^ x) & y)), "MOD recurrence")
        check((1 ^ (x | y)) == (1 ^ x) * (1 ^ y), "small OR")
        check((x * y) * (1 ^ x) == 0, "cut")
    for f, a, b, c in product(range(2), repeat=4):
        if not f * c * (1 ^ a) * (1 ^ b):
            check(f*c == (f*a*c ^ f*b*c*(1 ^ a)), "weighted replay")
    for mask in range(256):
        values = [(mask >> j) & 1 for j in range(8)]
        products = [1]
        for bit in values:
            products.append(products[-1] * (1 ^ bit))
        check(1 ^ products[-1] == xor(x * y for x, y in zip(values, products)),
              "telescoping")
    # Cut, merge, and the recurrence use Boolean operator identities.
    for gamma, delta, a, b in product(range(2), repeat=4):
        left, right, out = gamma | a, delta | (1 ^ a), gamma | delta
        check(not left or not right or out, "context cut")
        check(((a | b) | gamma) == (a | (b | gamma)), "merge and unmerge")
        x, y, z = a, a ^ b, 1 ^ a
        check(all((b | x | (1 ^ y), b | (1 ^ x) | y,
                   (1 ^ b) | (1 ^ y) | z, (1 ^ b) | y | (1 ^ z))),
              "four modular clauses")
    cases = 0
    for left, right, out in product(range(16), repeat=3):
        if out & ~(left | right):
            continue
        check((out & left) ^ (out & right & ~left) == out, "binary replay")
        cases += 1
    check(cases == 7**4, "semantic inference count")
    check(sorted([sum(x*y == i for x, y in product(range(2), repeat=2))
                  for i in range(2)]) == [1, 3], "non-affine split")
    for r in range(1, 6):
        size = 1 << (2*r + 1)  # One spare coordinate.
        vals = [(v & (v >> r) & ((1 << r)-1)).bit_count() % 2 for v in range(size)]
        check(F(sum(1-2*q for q in vals), size) == F(1, 1 << r), "bias")
        rows = [bitmask(vals[(1 << i) ^ (1 << j)] ^ vals[1 << i] ^ vals[1 << j]
                        for j in range(2*r + 1)) for i in range(2*r + 1)]
        check(rank(rows) == 2*r < 2*r+1, "polar rank")
        check(all(not vals[v] for v in range(size) if not (v >> r & ((1 << r)-1))),
              "half-space construction")
    print("Boolean certificates, MOD, telescoping, semantic steps", cases, "bias pairs 1..5")


def check_growth():
    # Evaluation on four Boolean variables with non-invariant trial spaces.
    points = range(16)
    one = (1 << 16)-1
    x = [bitmask((v >> i) & 1 for v in points) for i in range(4)]
    words = [one] + x + [a & b for a, b in combinations(x, 2)]
    u = [one, x[0] ^ x[1], x[2] ^ x[3], x[0] & x[2]]
    vectors = combinations_of(u)
    subs = {frozenset([0])}
    for v in vectors[1:]:
        subs |= {s | frozenset(y ^ v for y in s) for s in subs}
    check(len(subs) == 67, "subspaces over F2")
    trial = []
    for sub in subs:
        w = span_basis(sub)
        if w:
            z = span_basis(v & mon for v in w for mon in words)
            trial.append((F(len(z), len(w)), w, z))
    rho, w, z = min(trial)
    check(1 < rho < len(points) and len(w) < len(z) < len(points), "proper growth")
    count = 0
    for tests in combinations(words[1:], 3):
        survive = one
        for step in range(3):
            mask = survive & (tests[0] | tests[1] | tests[2])
            rw = rank(v & mask for v in w)
            rz = rank(v & mask for v in z)
            check(rz <= rho*rw, "minimum growth comparison")
            if not rz:
                break
            y = span_basis(v & mask for v in w)
            tail = 0
            for j in reversed(range(len(tests))):
                prev = tests[:j]
                space = [v for v in combinations_of(y) if all(not (v & t) for t in prev)]
                old = rank(v & tail for v in space if not (v & tests[j]))
                alt = [tail, tail ^ tests[j]]
                tail = max(alt, key=lambda p: rank(v & p for v in space))
                gain = rank(v & tail for v in space) - old
                check(2*gain >= rank(v & tests[j] for v in space), "backwards rank")
            check(2*rank(v & tail for v in y) >= rw, "halving")
            remain = rank(v & mask & ~tail for v in z)
            check(remain <= (1-F(1, 2)/rho)*rz, "kernel growth")
            check(all(rank(z + [v & tail]) == len(z) for v in w), "image in Z")
            survive &= ~tail
            count += 1
    check(count >= 120, "positive rank iterations")
    # Greedy definitions, with a quotient that kills points outside valid.
    valid = x[2] | x[3]
    gates = 0
    for f0, g0, g1, h in product([one, x[0], x[1], x[0] ^ x[2]],
                                 [0, *x], [0, x[0] & x[2], x[3]], [0, *x]):
        f = f0
        prior = 0
        failures = []
        for tests in ([g0, g1], [h ^ prior, prior & g1], [prior ^ g0, h & g1]):
            witness = next((t for t in tests if f & valid & t), 0)
            prior = one if witness else 0
            if witness:
                f &= witness
            failures.append(prior ^ (tests[0] | tests[1]))
        check(f & valid and not (f & ~f0), "surviving multiplier")
        check(all(not (f & valid & e) for e in failures), "chained definitions")
        gates += 1
    # Nontrivial stack union and degree budget.
    s, g, t, d, radius = 8, 2, 24, 3, 200
    bound = s*(1 << g)*F(3, 4)**t
    check(0 < bound < F(1, 2) and (2*t+g+8)*d < radius, "union and degree")
    print("Growth ratio", rho, "positive rank iterations", count, "chains", gates)


# F4 represented by coefficients of 1 and omega. Addition is XOR.
def mul(a, b):
    table = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    return table[a][b]


def omega(k):
    return (1, 2, 3)[k % 3]


def prod4(values):
    v = 1
    for x in values:
        v = mul(v, x)
    return v


def add3(a, b):
    check(len(a) == len(b), "addition arity")
    return tuple((x+y) % 3 for x, y in zip(a, b))


def sub3(a, b):
    check(len(a) == len(b), "subtraction arity")
    return tuple((x-y) % 3 for x, y in zip(a, b))


def grad(edges, v):
    return tuple((v[i]-v[j]) % 3 for i, j in edges)


def support(x):
    return sum(bool(t) for t in x)


def normalize(v):
    return min((tuple((x-j) % 3 for x in v) for j in range(3)),
               key=lambda w: (support(w), w))


def quotient(edges, c, b):
    # Complete graph with paths from vertex zero.
    r = (0,) + tuple((-c[edges.index((0, i))]) % 3 for i in range(1, b))
    return sub3(c, grad(edges, r)), r


def check_local():
    for j, t, l in product(range(3), repeat=3):
        p = [omega(-j*i) for i in range(3)]
        q = [omega(-t*i) for i in range(3)]
        check(xor(mul(p[i], q[(l-i) % 3]) for i in range(3)) ==
              (p[l] if t == j else 0), "orthogonal projectors")
        check(p[(l-1) % 3] == mul(omega(j), p[l]), "edge spectrum")
        check(xor(omega(-k*l) for k in range(3)) == int(l == 0), "partition")
    # K6. All two-edge words and all single-star words from the zero class.
    b = 6
    edges = list(combinations(range(b), 2))
    m = len(edges)
    stars = [[e for e, pair in enumerate(edges) if i in pair] for i in range(b)]
    labels = set()
    for coords in [*combinations(range(m), 2), *stars]:
        for vals in product(range(3), repeat=len(coords)):
            c = [0]*m
            for j, t in zip(coords, vals):
                c[j] = t
            labels.add(tuple(c))
    reps = {}
    group = {}
    for c in labels:
        base, r = quotient(edges, c, b)
        group[c] = base
        reps[base] = min(reps.get(base, c), c, key=lambda z: (support(z), z))
    check(1 < len(reps) < len(labels) < 3**(m-b+1), "proper local rank")
    s = {}
    for c in labels:
        delta = sub3(c, reps[group[c]])
        base, r = quotient(edges, delta, b)
        s[c] = normalize(r)
        check(not any(base) and grad(edges, s[c]) == delta and support(s[c]) <= 1,
              "small support normalization")
    transitions = 0
    shifts = {}
    for c in labels:
        for e in range(m):
            z = list(c)
            z[e] = (z[e]+1) % 3
            target = tuple(z)
            if target not in labels:
                continue
            step = sub3(s[target], s[c])
            check(normalize(step) == step, "triangle lift")
            phase = omega(step[0])
            check(mul(phase, omega(s[c][0])) == omega(s[target][0]), "telescoping phase")
            key = group[c], e
            image = group[target], phase
            check(shifts.setdefault(key, image) == image, "coset independence")
            transitions += 1
    for v, star in enumerate(stars):
        unit = tuple(int(i == v) for i in range(b))
        change = grad(edges, unit)
        for values in product(range(3), repeat=len(star)):
            c = [0]*m
            for j, t in zip(star, values):
                c[j] = t
            c = tuple(c)
            other = add3(c, change)
            check(group[other] == group[c] and sub3(s[other], s[c]) == unit, "star shift")
    # A full assignment test of a cubic star Fourier projector with wrong charge.
    for charge in range(3):
        for values in product(range(3), repeat=3):
            signed = (values[0]-values[1]+values[2]) % 3
            for i, j in product(range(3), repeat=2):
                acc = xor(omega(-sum(a*f for a, f in zip(values, (i+k, j-k, k))) +
                                charge*k) for k in range(3))
                check(acc == (omega(-i*values[0]-j*values[1]) if signed == charge else 0),
                      "wrong-charge projector cancellation")
    # Growth in the full quotient, using the same gauge.
    zero = (0,)*m
    moves = {quotient(edges, tuple(a*int(i == j) for j in range(m)), b)[0]
             for i in range(m) for a in (1, 2)}
    ball = {zero}
    sizes = [1]
    for j in range(1, 4):
        ball |= {add3(x, z) for x in ball for z in moves}
        check(len(ball) <= (1+F(2*m, j))*sizes[-1] and len(ball) < 3**(m-b+1),
              "quotient growth")
        sizes.append(len(ball))
    print("Trit labels", len(labels), "classes", len(reps), "transitions", transitions,
          "quotient balls", sizes)


def check_semantic():
    tested = 0
    for b in (3, 4, 5, 6):
        mid = b//2
        check(max(mid, b-mid) == (b+1)//2 < b, "half-star degree")
        for mask in product(range(1 << 3), repeat=b):
            invalid = any(x.bit_count() != 1 for x in mask)
            edge_fail = any((1 ^ (x.bit_count() % 2)) or any((x >> i & 1) * (x >> j & 1)
                            for i, j in combinations(range(3), 2)) for x in mask)
            check(edge_fail == invalid, "edge failure tests")
            if invalid:
                continue
            signs = [(-1)**i for i in range(b)]
            values = [x.bit_length()-1 for x in mask]
            for charge in range(3):
                terms = [xor(omega(signs[i]*j*(1 if i < mid else -1))
                             for j in range(3) if x >> j & 1) for i, x in enumerate(mask)]
                failure = prod4(terms[:mid]) ^ mul(omega(charge), prod4(terms[mid:]))
                check(bool(failure) == (sum(x*y for x, y in zip(values, signs)) % 3 != charge),
                      "half-star identity")
                tested += 1
    # Full K4 refutation on trits. Invalid encodings are handled by the edge tests.
    edges = list(combinations(range(4), 2))
    stars = [[int(v == i)-int(v == j) for i, j in edges] for v in range(4)]
    pts = list(product(range(3), repeat=6))
    clauses = []
    for v, signs in enumerate(stars):
        active = [j for j, s in enumerate(signs) if s]
        failures = [omega(signs[active[0]]*p[active[0]]) ^
                    omega(int(v == 0)-sum(signs[j]*p[j] for j in active[1:])) for p in pts]
        clauses.extend(bitmask(x >> i & 1 for x in failures) for i in range(2))
    current = (1 << len(pts))-1
    for i, test in enumerate(clauses):
        other = 0
        for rem in clauses[i+1:]:
            other |= rem
        check(current == other | test and not (current & ~test & ~other),
              "tautology then delete")
        current = other
    check(current == 0, "empty clause")
    print("Local charge comparisons", tested, "K4 trits", len(pts), "deletions", len(clauses))


def check_trit_rank():
    m, k, d = 5, 4, 2
    pts = list(product(range(3), repeat=m))
    all_pts = (1 << len(pts))-1
    layers = [[all_pts]]
    for j in range(1, k+1):
        layers.append([bitmask(all(p[i] == x for i, x in zip(coords, vals)) for p in pts)
                       for coords in combinations(range(m), j)
                       for vals in product((1, 2), repeat=j)])
    cols = sum(layers, [])
    check(rank(cols) == sum(2**j*comb(m, j) for j in range(k+1)) < len(pts), "trit basis")
    low = sum(layers[:k-d+1], [])
    trials = 0
    for i in range(24):
        tests = [layers[2][(i+j*7) % len(layers[2])] ^ layers[1][(i+3*j) % (2*m)]
                 for j in range(4)]
        outside = 0
        for test in tests:
            outside |= test
        check(0 < outside.bit_count() < len(pts), "proper error set")
        errors = outside
        for step in range(3):
            h = rank(c & errors for c in cols)
            l = rank(c & errors for c in low)
            check(0 < l <= h < len(pts) and l >= F(k, 6*m)**d*h, "trit shadow")
            gains = []
            for q in combinations_of(tests):
                nx = errors & ~q
                new = rank(c & nx for c in cols)
                hit = rank(c & errors & q for c in low)
                check(h - new >= hit, "vanishing evaluation subspace")
                gains.append((hit, new, nx))
            check(2*sum(x for x, _, _ in gains) >= len(gains)*l, "average detected rank")
            hit, new, nx = max(gains)
            check(hit*2 >= l and new <= (1-F(1, 2)*F(k, 6*m)**d)*h, "decay")
            errors = nx
            trials += 1
            if not errors:
                break
    # A bounded family of forbidden triples. Each 5-edge bundle is a cut.
    edges = range(15)
    good = [1]
    supports = []
    for i in range(1, 6):
        allowed = [s for s in combinations(edges, i)
                   if all(sum(e//5 == j for e in s) <= 2 for j in range(3))]
        if i == 4:
            supports = [sum(1 << e for e in s) for s in allowed]
        good.append(len(allowed)*prod_int(range(1, i+1)))
    check(0 < good[-1] < prod_int(range(11, 16)), "proper packing")
    for j in range(2, 5):
        check(good[j+1] >= (15-j)*good[j] - comb(j, 2)*180*good[j-2], "tuple recurrence")
    for a, b in combinations(supports, 2):
        check(all(((a | b) >> (5*j)) & 31 != 31 for j in range(3)), "no covered bundle")
    # Nonvacuous numerical regime of (14)-(17), with illustrative finite constants.
    m, d, alpha, cost = 1 << 112, 2, F(1, 1 << 32), 16
    k, radius = int(m*alpha), m//256
    t, g = radius//(8*d), 1 << 16
    gain = t*F(1, 2)*F(k, 6*m)**d
    check(k+g*d+max(5, d, 3*t*d) < radius < m, "semantic budget")
    check(gain > 2*(cost*m*alpha**(d+1)+g+1) > 1, "positive exponent")
    print("Trit error reductions", trials, "ordered packings", good)


def prod_int(values):
    a = 1
    for v in values:
        a *= v
    return a


def check_spectral():
    # At b=2 the exact unordered GUE eigenvalue law is two N(0,1/2)
    # variables times (x-y)^2. Verify the resolvent identity at infinity.
    mom = [F(1), F(0)]
    for k in range(2, 17):
        mom.append((k-1)*mom[k-2]/2)

    def moment(i, j):
        return mom[i+2]*mom[j] - 2*mom[i+1]*mom[j+1] + mom[i]*mom[j+2]

    check(moment(0, 0) == 1 and moment(1, 0) == 0, "GUE normalization")
    for k in range(2, 15):
        coeff = sum((moment(k-2, 0)+moment(i, k-2-i))/2 for i in range(k-1))
        check(coeff == moment(k, 0), "GUE quadratic resolvent identity")
    # Finite orthogonal polynomial ensemble. K projects onto constants and x.
    pts = [-3, -1, 1, 3]
    kernel = lambda x, y: F(1, 4) + F(x*y, 20)
    f = lambda x: F(1, x-5)
    for x, y in product(pts, repeat=2):
        check(sum(kernel(x, t)*kernel(t, y) for t in pts) == kernel(x, y), "projection")
        if x != y:
            check((f(x)-f(y))/(x-y) == -f(x)*f(y), "resolvent pair derivative")
        check(x*f(x) == 1+5*f(x), "scalar resolvent")
    law = {(x, y): F((x-y)**2, 80) for x, y in combinations(pts, 2)}
    check(sum(law.values()) == 1 and all(0 < p < 1 for p in law.values()), "DPP law")
    for x in pts:
        check(sum(p for pair, p in law.items() if x in pair) == kernel(x, x), "one point")
    for (x, y), prob in law.items():
        check(prob == kernel(x, x)*kernel(y, y)-kernel(x, y)**2, "two points")
    mean = sum(p*(f(x)+f(y)) for (x, y), p in law.items())
    variance = sum(p*(f(x)+f(y)-mean)**2 for (x, y), p in law.items())
    bound = sum(f(x)**2*kernel(x, x) for x in pts)
    correction = sum(f(x)*f(y)*kernel(x, y)**2 for x, y in product(pts, repeat=2))
    check(0 < variance == bound-correction < bound, "spectral variance")
    # Exact projected equation at two nonidentical rank-one matrices.
    v = [F(1, 2)]*4
    w = [F(1, 2)]*3+[-F(1, 2)]
    for mu in (F(9, 10), F(1), F(11, 10)):
        G = [[(int(i == j)-x*y)/mu for j, y in enumerate(v)] for i, x in enumerate(v)]
        E = [[mu*w[i]*w[j]-v[i]*v[j] for j in range(4)] for i in range(4)]
        a = sum(x*y for x, y in zip(v, w))
        delta2 = 4*sum(x*x for row in E for x in row)
        M = sum(x != 0 for row in E for x in row)
        ew = [sum(x*y for x, y in zip(row, w)) for row in E]
        check([a*x+sum(y*z for y, z in zip(row, ew)) for x, row in zip(v, G)] == w,
              "projected eigenvector equation")
        check((1-mu)**2 <= M*delta2/64 and sum(map(abs, ew))**2 <= M*delta2/16,
              "masked Cauchy bounds")
        check(1-a <= sum((x-a*y)**2 for x, y in zip(w, v)), "phase alignment")
    # Exact real interpolation via the (3,4,5) rotation.
    for x, y in product(range(-4, 5), repeat=2):
        X, Y = F(3*x+4*y, 5), F(3*y-4*x, 5)
        check(X*X+Y*Y == x*x+y*y and (3*X-4*Y)/5 == x, "orthogonal interpolation")
    check(0 < F(2*(1 << 64), 1 << 128) < 1, "generator search bound")
    check(F(1, 4)+F(2, 16)+F(1, 256) < F(1, 2), "zig-zag norm")
    print("Discrete spectral variance", variance, "below", bound, "projected pairs 3")


# Pairs encode a + b*zeta over the integers, zeta^2 + zeta + 1 = 0.
def times(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c-b*d)


def add_eis(values):
    a, b = 0, 0
    for x, y in values:
        a += x
        b += y
    return a, b


def norm2(x):
    a, b = x
    return a*a-a*b+b*b


def rotate(x, j):
    return times(x, ((1, 0), (0, 1), (-1, -1))[j % 3])


def check_tensor():
    idx = range(4)
    triples = list(product(idx, repeat=3))
    raw = [(i+1, i*i-3) for i in idx]
    T = {k: (1+i % 3, i % 7) for i, k in enumerate(triples)}
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    labels = list(product(range(3), repeat=4))

    def paths(c):
        h = [[0]*4 for _ in idx]
        for i, j in combinations(idx, 2):
            h[i][j] = sum(c[i:j]) % 3
            h[j][i] = -h[i][j] % 3
        return h

    def tensor(h):
        return {(i, j, k): rotate(T[i, j, k], -h[i][k]-h[j][k]) for i, j, k in triples}

    def cube(v):
        return {(i, j, k): times(times(v[i], v[j]), v[k]) for i, j, k in triples}

    def fill(c):
        return ((c[0]-int(sum(c) % 3 == 1)) % 3,) + c[1:]

    base = cube(raw)
    shifts = 0
    masks = 0
    for c in labels:
        h = paths(c)
        t = tensor(h)
        H = add_eis(times(t[q], base[q]) for q in triples)
        check(norm2(H) > 0, "orientation exists")
        check(sum(fill(c)) % 3 != 1 and support(sub3(c, fill(c))) <= 1, "nearest label")
        for r in labels:
            delta = grad(edges, r)
            new_c = add3(c, delta)
            h2 = paths(new_c)
            check(fill(new_c) == add3(fill(c), delta), "equivariant filling")
            check(all((h2[i][j]-h[i][j]-r[i]+r[j]) % 3 == 0 for i, j in product(idx, repeat=2)),
                  "path gauge")
            # Test selected gradient representatives and all their tensor entries.
            if r[0] != 0:
                continue
            v = [rotate(x, y) for x, y in zip(raw, r)]
            new = cube(v)
            t2 = tensor(h2)
            check(all(new[q] == rotate(base[q], sum(r[i] for i in q)) and
                      times(t2[q], new[q]) == times(t[q], base[q]) for q in triples),
                  "tensor covariance")
            check(add_eis(times(t2[q], new[q]) for q in triples) == H, "scalar orientation")
            shifts += 1
        for e in idx:
            h2 = paths(add3(c, tuple(int(i == e) for i in idx)))
            t2 = tensor(h2)
            rows = [sum(x != y for x, y in zip(a, b)) for a, b in zip(h, h2)]
            M = sum(rows)
            if not M:
                continue
            affected = sum(t[q] != t2[q] for q in triples)
            check(0 < M < 16 and 0 < affected <= 2*4*M and affected < 64, "edit mask")
            check(sum(rows[i]+rows[j]+rows[k] for i, j, k in triples) == 3*16*M,
                  "summed squared coordinate bound")
            masks += 1
    # Tensor expansion of w = alpha*v + sum_j coeff[j]*column[j].
    def eval_t(a, b, c):
        return add_eis(times(T[i, j, k], times(times(a[i], b[j]), c[k]))
                       for i, j, k in triples)

    cols = [raw] + [[(int(i == j)*4-1, 0) for i in idx] for j in idx]
    coefs = [(1, 0), (0, -1), (-2, 1), (0, 0), (1, 1)]
    w = [add_eis(times(c, col[i]) for c, col in zip(coefs, cols)) for i in idx]
    expanded = add_eis(times(times(times(coefs[i], coefs[j]), coefs[k]),
                             eval_t(cols[i], cols[j], cols[k]))
                       for i, j, k in product(range(len(cols)), repeat=3))
    check(expanded == eval_t(w, w, w) and norm2(expanded) > 0, "trilinear expansion")
    for phase in range(3):
        check(cube([rotate(x, phase) for x in raw]) == base, "common cube root")
    # cos(theta) in [1/2,1], cos(3 theta) = 4 cos(theta)^3 - 3 cos(theta).
    for i in range(51):
        x = F(50+i, 100)
        for j in range(101):
            r = F(j, 100)
            check(0 <= 1-r*x <= 1-r**3*(4*x**3-3*x), "tensor distance")
    # The two conditional marginals need not be independent.
    fibers = [(x, y) for x, y in product(range(3), repeat=2)]
    rotated = [(x, (y+1) % 3) for x, y in fibers]
    check(sorted(fibers) == sorted(rotated) and all(x == u and y != v
          for (x, y), (u, v) in zip(fibers, rotated)), "conditional permutation")
    domain = {0: 1, 2: 4, 6: -2}
    ext = [min(y+2*abs(i-x) for x, y in domain.items()) for i in range(9)]
    check(all(ext[i] == domain[i] for i in domain) and
          all(abs(a-b) <= 2 for a, b in zip(ext, ext[1:])), "Lipschitz extension")
    print("Gauge pairs", shifts, "nonempty path masks", masks, "phase-distance tests", 51*101)


def check_obstruction():
    edges = list(combinations(range(4), 2))

    def potential(c):
        q, r = quotient(edges, c, 4)
        return add3(r, (0, 1, 1, 0) if any(q) else (0, 0, 0, 0))

    def move(c, e):
        t = add3(c, tuple(int(i == e) for i in range(6)))
        return t, omega(normalize(sub3(potential(t), potential(c)))[0])

    def twice(c, i, j):
        t, p = move(c, i)
        u, q = move(t, j)
        return u, mul(p, q)

    bad = 0
    for suffix in product(range(3), repeat=3):
        c = (0, 0, 0) + suffix
        for i, j in combinations(range(6), 2):
            x, a = twice(c, i, j)
            y, b = twice(c, j, i)
            check(x == y, "same total label")
            bad += int(a != b)
    check(bad == 20 < 27*15, "global commutation counterexample")
    zero = (0,)*6
    check(twice(zero, 0, 2)[1] == 1 and twice(zero, 2, 0)[1] == omega(2),
          "explicit bad square")
    print("Noncommuting shift squares", bad, "of", 27*15)


def check_graphs():
    # K4 and K4 x K2 are cubic and 4-regular. Enumerate their cuts.
    for k in (1, 2):
        v = list(product(range(4), range(k)))
        edges = [(i, j) for i, j in combinations(range(len(v)), 2)
                 if v[i][0] == v[j][0] or v[i][1] == v[j][1]]
        cuts = []
        for mask in range(1, (1 << len(v))-1):
            size = min(mask.bit_count(), len(v)-mask.bit_count())
            cut = sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)
            cuts.append(cut)
            check(cut >= size, "positive expansion")
        check(min(cuts) == k+2 < len(edges), "edge connectivity")
    # Repeated ports of doubled K4 in the cycle replacement.
    for x in product(range(2), repeat=3):
        if min(x) != max(x):
            y = x+x
            check(sum(a != b for a, b in zip(y, y[1:]+y[:1])) >= 4, "port transition")
    # A tiny lazy walk. Count all length-3 paths from each ordered endpoint.
    walk = [[F(1, 2) if i == j else F(1, 6) for j in range(4)] for i in range(4)]
    loads = [F(0)]*3
    for i, j in product(range(4), repeat=2):
        weights = []
        for a, b in product(range(4), repeat=2):
            path = (i, a, b, j)
            weights.append((path, walk[i][a]*walk[a][b]*walk[b][j]))
        prob = sum(w for _, w in weights)
        check(F(1, 8) < prob < 1, "mixing")
        for path, w in weights:
            for e, (x, y) in enumerate(zip(path, path[1:])):
                if {x, y} == {0, 1}:
                    loads[e] += w/prob
    check(all(0 < z < 8 for z in loads), "conditional loads")
    # Integer upper bounds on the tail prefactor, with ln(b) <= L.
    L = 360
    b = 1 << L
    D = (1 << (L//3))//L**5
    M = 4*D*b*L
    check(1 < D < b//20 and 0 < M < b*b and 2*b*M < b**3, "proper mask regime")
    # u^2=400 D L, pi^2<10, e>2. Count at most (8b)^(2D) edits.
    tail_bits = 3+3*L+2*D*(3+L)-80*D*L
    check(tail_bits < -100, "uniform conditional tail")
    check(0 < F(D*L**4, 1 << (L//3)) < F(1, 100), "radius scaling")
    for k in range(2, 32):
        check(all(3*x+x*(k-x) >= k+2 for x in range(1, k)), "layer cuts")
    print("Graph cuts and conditional loads", [str(x) for x in loads], "tail < 2^-100")


if __name__ == "__main__":
    check_boolean()
    check_growth()
    check_local()
    check_semantic()
    check_trit_rank()
    check_spectral()
    check_tensor()
    check_obstruction()
    check_graphs()
    print("seam44q: all exact finite checks passed")
