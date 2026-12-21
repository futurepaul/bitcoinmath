"""Finite, exact tests for the six sections."""
from fractions import Fraction as F
from itertools import product, combinations


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def fact(n):
    return prod(range(1, n+1))


def choose(n, k):
    return fact(n)//(fact(k)*fact(n-k))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


Z = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def phase(terms):
    a = b = 0
    for weight, j in terms:
        x, y = Z[j % 6]
        a += x*weight
        b += y*weight
    return a, b


def energy(terms):
    a, b = phase(terms)
    return a*a+a*b+b*b


def cubic():
    for mask in range(64):
        g = [(mask >> i) & 1 for i in range(6)]
        check(sum(energy((v, i*j) for i, v in enumerate(g)) for j in range(6))
              == 6*sum(g), "gate Parseval")
    T = [(1-2*x*y*z, (x, y, z, x*y, x*z, y*z))
         for x, y, z in product(range(2), repeat=3)]
    vals = [energy((t, 2*dot(row, a)) for t, row in T)
            for a in product(range(3), repeat=6)]
    check(max(vals) == 39, "quadratic peak")
    check(4*max(vals)**2 <= 3*8**4, "two duplications")
    floor = [energy((t, 2*dot(row, a)) for t, row in T)
             for a in product(range(3), repeat=3)]
    check(sum(floor) == 27*8, "linear phase mean")
    cases = list(product(range(3), repeat=3))
    D = [prod((-1, 2, 2)[i] for i in v) for v in cases]
    H = [prod(1-2*(i == 0) for i in v) for v in cases]
    check(dot(D, H) == 125, "residue margin")
    for a in cases:
        def coeff(g):
            return phase((b, -2*dot(x, a)) for b, x in zip(g, cases))
        check(coeff(D) == (27*(-1)**sum(i != 0 for i in a), 0), "dual spectrum")
        check(coeff(H) == ((-2)**sum(i != 0 for i in a), 0), "parity spectrum")
    check(36*3**13 < 4**13 and 36*3**12 > 4**12, "single test cutoff")
    return max(vals), dot(D, H)


def differences(g, n):
    r = []
    for _ in range(n+1):
        r.append(g[0])
        g = [y-x for x, y in zip(g, g[1:]+g[:1])]
    return r


def lift():
    out = []
    checked = []
    for k in range(1, 7):
        m = 3**k
        for g in product(range(2), repeat=3):
            c = differences(list(g), 39)
            check(all(a % m == 0 for a in c[2*k+1:]), "tail")
            for t in range(40):
                r = sum(c[i]*choose(t, i) for i in range(min(t, 2*k)+1))
                check((r-g[t % 3]) % m == 0, "lift values")
        top = differences([1, 0, 0], 2*k)[-1]
        out.append(top)
        check(top == (-3)**(k-1)*(1, 1, -2)[(k-1) % 3], "exact valuation")
        check(top % m != 0, "degree needed")
        if k <= 4:
            checked.append(k)
            mask = sum(1 << (2*i) for i in range(2*k))
            alt = sum((-1)**x.bit_count() for x in range(1 << (4*k))
                      if (x & (x >> 1) & mask).bit_count() % 3 == 0)
            check(alt == top, "full pair difference")
    check(checked == [1, 2, 3, 4], "difference coverage")
    return tuple(out)


# Laurent polynomial coefficients. A shift of 2*M*t represents minus one.
def ring(terms, half):
    result = {}
    for x, c in terms:
        q, j = divmod(x, half)
        result[j] = result.get(j, 0)+c*(1-2*(q % 2))
    return {i: a for i, a in result.items() if a}


def sine(x, offset):
    return [(offset+x, 1), (offset-x, -1)]


def rounding():
    count = 0
    for m in (3, 9, 27):
        for t in (2, 5, 8):
            h = 2*m*t
            for j, r in product(range(m), range(t+1)):
                a = j*t+r
                for b in (0, 1):
                    # Multiply the centered interpolation by 2i sin(pi/M).
                    p = 2*a+2*j*t*(2*b-1)
                    lhs = sine(2*(t-r), p)+sine(2*r, p+2*t*(2*b-1))
                    check(ring(lhs, h) == ring(sine(2*t, 4*a*b), h), "endpoints")
                    count += 1
                lhs = [v for u in (-t, t) for x in (2*r, 2*(t-r)) for v in sine(x, u)]
                rhs = sine(2*t, 2*r-t)+sine(2*t, t-2*r)
                check(ring(lhs, h) == ring(rhs, h), "cosine ratio")
            # Paired endpoints for parity recover its sign times 2 cos(pi/(2M)).
            for b in (0, 1):
                terms = [(b*h+u*(2*b-1), 1) for u in (-t, t)]
                check(ring(terms, h) == {t: (-1)**b, h-t: -(-1)**b}, "midpoint")
        check(min(abs(2*j-m) for j in range(m)) == 1, "parity dual maximum")
    check(count == 1404, "all endpoint samples")
    return count


def mul(x, y, m):
    if m == 1:
        return x & y
    d = m//2
    mask = (1 << d)-1
    x0, x1, y0, y1 = x & mask, x >> d, y & mask, y >> d
    high = mul(x1, y1, d)
    b = mul(x0, y0, d) ^ mul(high, 1 << (d-1), d)
    c = high ^ mul(x0, y1, d) ^ mul(x1, y0, d)
    return b ^ (c << d)


def contract(v):
    a = 1
    for x in v:
        a = mul(a, x, 2)
    return a


def cycle(y, x, tr):
    return y == x and tr in (0, 1)


def field():
    check([cycle(y, 1, tr) for y in (0, 1) for tr in range(3)] ==
          [False, False, False, True, True, False], "trace controls")
    for m in (1, 2, 4, 8):
        H = range(1 << m)
        a = 1 << (m-1)
        for x in H:
            y, tr = x, 0
            for _ in range(m):
                tr ^= y
                y = mul(y, y, m)
            check(cycle(y, x, tr), "squaring cycle")
            check(mul(x, x, m) ^ x != a, "no root")
            if x == a:
                check(tr == 1, "tower element")
        if m <= 4:
            for x in H[1:]:
                check(sorted(mul(x, y, m) for y in H) == list(H), "field permutation")
    H = range(4)
    coeff = [v for v in product((1, 2), repeat=5) if contract(v) & 1]
    samples = []
    for p in product(H, repeat=5):
        bit = sum(all(x & b for x, b in zip(p, v)) for v in coeff) % 2
        check(bit == contract(p) & 1, "tensor evaluation")
        x, y, z, w, u = p
        samples.append((1-2*bit, (x*y*z*w, (x+y)*z*w*u+y*z, x*u+w+y)))
    hits = sum(contract(p) == 0 for p in product(H, repeat=4))
    check(hits == 175, "difference survival")
    peak = max(energy((b, dot(row, a)) for b, row in samples)
               for a in product(range(6), repeat=3))
    check(peak**8*256 <= hits*1024**16, "four duplications")
    for p in product(H, repeat=4):
        d = (3, 2, 1, 2)
        for last in H:
            cube = [tuple(x ^ (u*b) for x, u, b in zip(p, d, z))
                    for z in product(range(2), repeat=4)]
            alt = sum(contract(c+(last,)) & 1 for c in cube)
            check(alt % 2 == (contract(d+(last,)) & 1), "mixed difference")
    for k in range(1, 7):
        m = 1 << (8*k)
        check(m//16**k == 16**k, "exponent")
        check(9**k < 16**k < 81**k, "precision crossover")
    return len(coeff), hits, peak


def conv(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def value(coef, x):
    a = 0
    for c in reversed(coef):
        a = a*x+c
    return a


def solve(A, b):
    rows = [list(map(F, row))+[F(x)] for row, x in zip(A, b)]
    for i in range(len(A)):
        j = next(j for j in range(i, len(A)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        p = rows[i][i]
        rows[i] = [F(x, p) for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x-row[i]*y for x, y in zip(row, rows[i])]
    z = [row[-1] for row in rows]
    check([dot(v, z) for v in A] == list(b), "solve residual")
    return z


def area_ok(m, I):
    return F(1, 8*m) <= I <= F(2, m)


def kernel(m):
    # coefficients of m R in the variable t^2
    R = [0]*((m+1)//2)
    for j in range(len(R)):
        a = len(R)-1-j
        for i in range(a+1):
            R[i+j] += (-1)**(i+j)*choose(m, 2*j+1)*choose(a, i)
    box = [F(x, m) for x in R]
    K = conv(conv(box, box), conv(box, box))
    J = [F(x, 2*i+1) for i, x in enumerate(K)]
    I = value(J, F(1, 4))*F(1, 2)
    check(area_ok(m, I), "kernel area")
    check(len(K) == 2*m-1 and K[0] == 1, "kernel degree")
    for i in range(21):
        t = F(i, 40)
        a, b = 0, 1
        for _ in range(1, m, 2):
            a, b = b, (2-4*t*t)*b-a
        # Seed the sine recurrence with sin(-theta) and sin(theta).
        c, d = -1, 1
        for _ in range(m//2):
            c, d = d, (2-4*t*t)*d-c
        check(d == value(R, t*t), "independent sine recurrence")
        check(d == a+b, "adjacent cosine identity")
    # Normalized first absolute moment, and retained mass at the window edge.
    moment = [F(c, 2*i+2) for i, c in enumerate(K)]
    check(m*value(moment, F(1, 4)) <= 32*I, "first moment")
    edge = F(1, 4)*value(J, F(1, 16))
    check(0 <= (I-edge)*m**3 <= 192*I, "kernel truncation")
    cache = {}
    def evaluate(t):
        if t not in cache:
            k, j = value(K, t*t), F(t*value(J, t*t), I)
            z = m*abs(t)
            check(0 <= k <= 1 and k*z**4 <= 1, "kernel decay")
            check(abs(j) <= 1 and (1-abs(j))*z**3 <= 3, "step decay")
            check(2*z > 1 or 4*k >= 1, "core")
            cache[t] = k, j
        return cache[t]
    return evaluate


def panel(s, L, roots, evaluate):
    def arg(z, r):
        return F(z-r, 4*s)
    def G(z):
        return 1-len(roots) % 2 + sum((-1)**(i+1)*evaluate(arg(z, r))[1]
                                      for i, r in enumerate(roots))
    def row(z):
        return [evaluate(arg(z, r))[0] for r in roots]
    A = [row(z) for z in roots]
    check(all(2*sum(r) < 3 for r in A), "diagonal dominance")
    a = solve(A, [G(z) for z in roots])
    def P(z):
        return F(G(z)-dot(row(z), a), 2)
    check(all(P(r) == 0 for r in roots), "prescribed zeros")
    vals = [P(2*w) for w in range(s+1)]
    for w, v in enumerate(vals):
        sign = (-1)**sum(r < 2*w for r in roots)
        dist = min(abs(2*w-r) for r in roots)
        check(F(min(2*L, dist), 128*L) <= sign*v <= 1, "step margin")
    return vals


def interpolation():
    for D in range(1, 9):
        mass = F()
        for j in range(D+1):
            p = [1]
            div = 1
            for i in range(D+1):
                if i != j:
                    p = conv(p, [-i, D])
                    div *= j-i
            check([value(p, F(i, D)) for i in range(D+1)] ==
                  [div*(i == j) for i in range(D+1)], "Lagrange values")
            mass += F(sum(map(abs, p)), abs(div))
        check(mass <= F(4**D*D**D, fact(D)) <= 12**D, "monomial cost")
    M = 4096
    check(2*32 < M**3 and 480*32 < M**3 and 4000*16 < M**3, "error budget")
    check(96+192*2 == 480 and 256+8*192*2 <= 4000, "correction constants")
    check([j for j in range(18) if area_ok(3, F(j, 24))] == list(range(1, 17)), "area limits")
    for m in (1, 3, 7):
        kernel(m)
    f = kernel(25)
    u = panel(24, 8, (1, 17, 39), f)
    v = panel(24, 8, (3, 21, 41), f)
    roots = (1, 3, 17, 21, 25, 27, 39, 41)
    for w, (a, b) in enumerate(zip(u, v)):
        p = a*b*F((2*w-25)*(2*w-27), 48**2)
        sign = (-1)**sum(r < 2*w for r in roots)
        check(F(4, (256*8)**2*96**2) <= p*sign <= 1, "irregular roots")
    return len(u), len(roots)


def clusters():
    s = 8
    tested = 0
    for mask in range(1, 1 << s):
        roots = [2*i+1 for i in range(s) if mask >> i & 1]
        for L in range(1, s+1):
            q = max(sum(t <= r < t+2*L for r in roots) for t in roots)
            groups = [roots[i::q] for i in range(q)]
            check(1 <= q <= L, "local density")
            check(all(y-x >= 2*L for g in groups for x, y in zip(g, g[1:])), "spacing")
            for w in range(s+1):
                ds = [min(abs(r-2*w) for r in g) for g in groups]
                check(prod(min(d, 2*L)*2 for d in ds) >= fact(q), "nearest roots")
                check(prod(2*abs(2*w-r) for r in roots) >= fact(len(roots)), "defects")
            tested += 1
    check(tested == 2040, "tables")
    for q, r in product(range(1, 9), range(9)):
        mu = F(q, 768*s)**q*F(r, 12*s)**r
        check(mu*(1-F(mu, 4))-F(mu, 4) >= F(mu, 2), "error margin")
    return tested


def examples():
    for x, y, z, w in product(range(2), repeat=4):
        check(((x*y+z*w) % 3 == 2) == bool(x*y*z*w), "four factors")
        check((2*(1-x)*y+3*z*w) % 6 == (2*y-2*x*y+3*z*w) % 6, "literal")
    H = range(8)
    for L in range(1, 13):
        attained = set()
        for x, y, z in product(H, repeat=3):
            W = sum((((x >> j) & 1)*((y >> j) & 1)+((z >> j) & 1)) % 3 == 2
                    for j in range(3))
            attained.add(L*W)
            T = (x & y & z).bit_count() % 2
            check(((L*W)//L) % 2 == T, "spaced construction")
            if L % 2 == 0:
                check(((L//2)*W % L == 0) == (T == 0), "periodic pulses")
        check(sorted(attained) == [0, L, 2*L, 3*L], "attained weights")
    # A pair of controls selects one of four count tables.
    bits = list(product(range(2), repeat=3))
    for x in bits:
        table = [(-1)**(sum(x)//(c+1)) for c in range(4)]
        indicators = [int(a == x[0] and b == x[1]) for a, b in product(range(2), repeat=2)]
        check(sum(indicators) == 1, "one control branch")
        check(dot(indicators, table) == table[2*x[0]+x[1]], "branch expression")


def det(A):
    if not A:
        return 1
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in A[1:]])
               for i, x in enumerate(A[0]))


def cramer(A):
    den = det(A)
    check(den != 0, "full column rank")
    return [det([row[:j]+[1]+row[j+1:] for row in A])*(1 if den > 0 else -1)
            for j in range(len(A))]


def weights():
    rows = [[1, x+z, y-z] for x, y, z in product(range(2), repeat=3)]
    labels = {tuple(1 if dot(row, w) >= 0 else -1 for row in rows)
              for w in product(range(-4, 5), repeat=3)}
    for g in labels:
        signed = [[a*t for a in row] for row, t in zip(rows, g)]
        for A in combinations(signed, 3):
            if det(A):
                v = cramer(A)
                check(max(map(abs, v)) <= 48, "Cramer size")
                check(all(dot(r, v) == abs(det(A)) for r in A), "tight rows")
                if min(dot(r, v) for r in signed) >= 1:
                    break
        else:
            raise RuntimeError("missing separating vertex")
        check(all((dot(r, v) > 0) == (t > 0) for r, t in zip(rows, g)), "threshold")
    for t in range(1, 7):
        w = [2 << j for j in range(t)]
        for i, a in enumerate(w):
            check(a-sum(w[:i]) == 2, "comparison gap")
        for x, y in product(range(1 << t), repeat=2):
            score = 1+sum(a*(((x >> i) & 1)-((y >> i) & 1)) for i, a in enumerate(w))
            check(score == 1+2*(x-y) and (score > 0) == (x >= y), "comparison cut")
    # Fourier inversion and interval coefficient estimate on a cycle of order three.
    for g in ((1, 1, -1), (-1, 1, -1)):
        spec = [phase((v, -2*i*j) for i, v in enumerate(g)) for j in range(3)]
        for i, t in enumerate(g):
            val = phase((v, 2*i*j+k) for j, pair in enumerate(spec) for k, v in enumerate(pair))
            check(val == (3*t, 0), "interval expansion")
        check([energy(((a, 0), (b, 1))) for a, b in spec] == [1, 4, 4], "interval cost")
    return len(labels)


def data_checks():
    good, tests, edits = {}, {}, {}
    def add(name, x, y, test):
        good[name] = x
        tests[name] = lambda v: test(v[name])
        edits[name] = y
    add("root", Z, Z[:-1], lambda v: tuple(map(sum, zip(*v))) == (0, 0))
    add("dual", (-1, 2, 2), (-1, 1, 2), lambda v: dot(v, (-1, 1, 1)) == 5)
    add("cubic", (3, 4), (1, 4), lambda v: v[1]*39**2 <= v[0]*8**4)
    add("lift", [1, 0, 0], [1, 1, 0], lambda v: differences(v, 4)[4] == -3)
    add("degree", (4, 3), (3, 3), lambda v: differences([1, 0, 0], v[0])[-1] % 9 == 9-v[1])
    add("midpoint", (1, 17), (1, 16), lambda v: sum(v) == 18 and min(v) == 1)
    add("squares", (2, 3), (2, 1), lambda v: mul(v[0], v[0], 2) == v[1])
    add("tensor", (1, 2, 3, 2, 3), (1, 2, 3, 2, 1), lambda v: contract(v) == 1)
    add("survival", (4, 175), (4, 176), lambda v: 4**v[0]-3**v[0] == v[1])
    add("rate", (9, 16, 81), (9, 8, 81), lambda v: v[0] < v[1] < v[2])
    add("kernel", (3, -4), (3, -3), lambda v: value(v, F(1, 4)) == 2)
    add("zeros", (1, -2, 1), (1, -1, 1), lambda v: value(v, 1) == 0)
    add("dominance", (1, F(1, 4)), (1, F(3, 4)), lambda v: 2*v[1] < v[0])
    add("clusters", (1, 3, 17, 21), (1, 3, 15, 21),
        lambda v: min(y-x for x, y in zip(v, v[2:])) >= 16)
    add("margin", (1, 1, 3, 3), (1, 1, 3, 0), lambda v: 16*prod(v) >= fact(4))
    add("pulse", (4, 2, 3), (4, 4, 3), lambda v: v[1]*v[2] % v[0] != 0)
    add("vertex", [1, 2, -1], [2, 2, -1], lambda v: dot(v, [1, 1, 2]) == 1)
    add("comparison", (2, 4, 8), (2, 4, 7), lambda v: v[-1]-sum(v[:-1]) >= 2)
    return good, tests, {k: (k, {**good, k: y}) for k, y in edits.items()}


def noise():
    for t in range(7):
        L = 2*t+1
        for w in range(5*L+1):
            close = [i for i in range(6) if abs(i*L-w) <= t]
            check(close == [(w+t)//L], "adversarial decoding")
    for h in range(1, 10):
        s = h*2**h
        check(s <= 2**h*s.bit_length(), "exponential spacing")
    for k in range(21):
        peak = choose(k, k//2)
        check(peak**2*(k+1) <= 2*4**k, "peak mass")
    # Independent flips with probability one fourth.
    def law(n, w):
        a = [1]
        for i in range(n):
            a = conv(a, [1, 3] if i < w else [3, 1])
        check(sum(a) == 4**n, "channel mass")
        return a
    for n in range(1, 18):
        reciprocal = sum(F(choose(n-1, k), k+1) for k in range(n))
        check(n*reciprocal == (1 << n)-1, "refresh integral")
        prev = law(n, 0)
        for w in range(1, n+1):
            q = law(n, w)
            gap = sum(abs(a-b) for a, b in zip(q, prev))
            check(gap**2*n <= 16*16**n, "noisy slope")
            prev = q
    errors = []
    for w in (0, 32, 64):
        q = law(64, w)
        a = 16+w//2
        check(dot(range(65), q) == a*4**64, "noisy mean")
        check(dot([(x-a)**2 for x in range(65)], q) == 12*4**64, "variance")
        err = sum(b for i, b in enumerate(q) if (24 <= i < 40) != (w == 32))
        check(4*err <= 4**64, "nearest index")
        errors.append(err)
    for a, b in product((0, 1), repeat=2):
        v = 2*a+b-1
        if abs(v) < 2 and a == int(v >= 0):
            check((v >= 0) != (2*(1-a)+b-1 >= 0), "pivotal bit")
    return tuple(errors)


def main():
    print("cubic and dual", cubic())
    print("top differences and endpoint count", lift(), rounding())
    print("field and survival", field())
    print("kernel and density", interpolation(), clusters())
    examples()
    print('noisy error counts', noise())
    n = weights()
    check(n == 38, "threshold label count")
    good, tests, edits = data_checks()
    check(all(test(good) is True for test in tests.values()), "positive controls")
    for key, (name, sample) in edits.items():
        check([k for k, t in tests.items() if t(sample) is False] == [name], key)
    check(sum(abs(a-b) for a, b in zip(good["vertex"], edits["vertex"][1]["vertex"])) == 1,
          "single unit perturbation")
    check(sum(a != b for a, b in zip(good["margin"], edits["margin"][1]["margin"])) == 1,
          "single misplaced root")
    print("threshold tables and controls", n, len(edits))


if __name__ == "__main__":
    main()
