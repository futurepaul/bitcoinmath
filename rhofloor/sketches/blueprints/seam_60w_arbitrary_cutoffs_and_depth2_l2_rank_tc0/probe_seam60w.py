"""Finite exact identities and adversarial fixtures for 60W."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, prod

TRACE = sha256()
TOTAL = 0


def check(name, value, expected):
    global TOTAL
    if value != expected:
        raise ArithmeticError(f"{name}: {value!r} != {expected!r}")
    TRACE.update(f"{name} {value!r}\n".encode("ascii"))
    TOTAL += 1


def chi(x):
    return (-1)**x.bit_count()


def bit(x, j):
    return (x >> j) & 1


def weak(a, t):
    return int(a >= t)


def frame(n, d):
    t = n-2*d
    v = [F(1), F(t, n)]
    for j in range(1, n):
        v.append((t*v[j]-j*v[j-1])/(n-j))
    return v


def walsh(f):
    v = list(f)
    for k in range((len(v)-1).bit_length()):
        step = 1 << k
        for j in range(len(v)):
            if j & step:
                v[j-step], v[j] = v[j-step]+v[j], v[j-step]-v[j]
    return v


def peel():
    for n in range(2, 10):
        for d in range(n+1):
            v = frame(n, d)
            for j, z in enumerate(v):
                raw = sum((-1)**u*comb(d, u)*comb(n-d, j-u) for u in range(j+1))
                check("block Gram", z, F(raw, comb(n, j)))
                check("conjugate", v[n-j], chi((1 << d)-1)*z)
    def invert(i, n):
        return 2*i > n
    check("midpoint policy", tuple(invert(i, 4) for i in range(5)),
          (False, False, False, True, True))
    blocks = (7, 120)
    def weights(x):
        return tuple((x & b).bit_count() for b in blocks)
    size = 128
    energy = []
    for mask, a, b, t in ((0, 1, 1, 3), (53, 2, 5, 0), (92, 1, 4, -3),
                          (27, 0, 3, 6), (75, 2, 3, 1)):
        def gate(x):
            i, j = weights(x)
            return weak(a*(3-2*i)+b*(4-2*j), t)
        coeff = walsh(gate(x) for x in range(size))
        seen, peeled, high = {}, {}, {}
        for s in range(size):
            i, j = weights(s)
            check("radial", coeff[s], seen.setdefault((i, j), coeff[s]))
            complement = sum(g for g, c in zip(blocks, (i, j)) if invert(c, g.bit_count()))
            q = s ^ complement
            check("reduced degree", q.bit_count(), min(i, 3-i)+min(j, 4-j))
            w = chi(mask & s)*coeff[s]
            if q.bit_count() < 2:
                peeled[complement, q] = w
            else:
                high[s] = w
        for x in range(size):
            scores = tuple(sum(w*chi(p & x)*chi(q & x) for (p, q), w in peeled.items()
                               if p == c) for c in (0, 7, 120, 127))
            shadow = sum(w*chi(s & x) for s, w in high.items())
            check("shift reconstruction", sum(scores)+shadow, size*gate(x ^ mask))
            check("high projection", shadow, sum(chi((x ^ mask) & s)*coeff[s] for s in high))
        energy.append(sum(w*w for w in high.values()))
    check("even leakage", walsh([int(x.bit_count() <= 2) for x in range(128)])[3], 5)
    check("energy labels", tuple(energy), (768, 384, 384, 384, 576))
    return tuple(energy)


def hermite(j, t):
    a, b = 1, t
    for k in range(1, j+1):
        a, b = b, t*b-k*a
    return a


def chebyshev(k, x):
    a, b = 1, x
    for _ in range(k):
        a, b = b, 2*x*b-a
    return a


def smooth():
    for t in range(-4, 5):
        for j in range(12):
            formula = sum((-1)**i*factorial(j)//(2**i*factorial(i)*factorial(j-2*i))
                          *t**(j-2*i) for i in range(j//2+1))
            check("Hermite", hermite(j, t), formula)
            check("no twin root", bool(formula or hermite(j+1, t)), True)
    for k in (3, 5, 7):
        a, b = [1], [0, 1]
        for _ in range(1, k):
            c = [0]+[2*z for z in b]
            for i, z in enumerate(a):
                c[i] -= z
            a, b = b, c
        check("odd cancellation", b[0], 0)
        integ = [F(0)]*(2*k)
        for i, u in enumerate(b[1:]):
            for j, v in enumerate(b[1:]):
                integ[i+j+1] += F(u*v, i+j+1)
        check("leading degree", integ[-1], F(4**(k-1), 2*k-1))
        def primitive(z):
            return sum(c*z**i for i, c in enumerate(integ))
        def step(z):
            return (1+primitive(z)/primitive(1))/2
        for j in range(-8, 9):
            z = F(j, 8)
            check("integrand", sum(i*c*z**(i-1) for i, c in enumerate(integ) if i),
                  (chebyshev(k, z)/z if z else k)**2)
            check("complementary", step(z)+step(-z), 1)
            if k == 3:
                check("off center", step(z), (21+45*z-40*z**3+16*z**5)/42)
        check("step endpoints", (step(-1), step(0), step(1)), (0, F(1, 2), 1))


def box(f, groups, x, y):
    total = 0
    for w in range(1 << len(groups)):
        alt = sum(g for j, g in enumerate(groups) if bit(w, j))
        total += chi(w)*f(sum((x & ~alt, y & alt)))
    return total


def differences():
    groups = (3, 4, 8)
    def f(x):
        return 7*chi(x & 5)-4*chi(x & 8)+9*chi(x & 13)-2*chi(x & 15)+3
    check("box input coefficients", walsh(f(x) for x in range(16)),
          [16*{0: 3, 5: 7, 8: -4, 13: 9, 15: -2}.get(k, 0) for k in range(16)])
    square = 0
    for x, y in product(range(16), repeat=2):
        def rainbow(s):
            return prod(chi(x & s & g)-chi(y & s & g) for g in groups)
        val = box(f, groups, x, y)
        check("all corners", val, 9*rainbow(13)-2*rainbow(15))
        square += val*val
    check("rainbow energy", square, 256*8*(81+4))
    for r in (2, 3, 4):
        parts = tuple(1 << j for j in range(r))
        check("corner counts", 1 << r, len(tuple(product((0, 1), repeat=r))))
        gate = lambda x: weak(r-2*x.bit_count(), r)
        check("positive jump", box(gate, parts, 0, (1 << r)-1), 1)
        check("negative jump", box(gate, parts, 1, (1 << r)-2), -1)
        missing = (1 << r)-2
        check("missing input", missing, sum(parts[1:]))
        check("missed color", box(gate, parts, 0, missing), 0)
    # Fewer differences leave a degree-two obstruction.
    check("quadratic survives", box(lambda z: chi(z & 5), (3, 4), 0, 5), 4)
    return square


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def gaussian(powers):
    return prod(prod(range(1, d, 2)) if d % 2 == 0 else 0 for d in powers)


def projection():
    # F=x0*x1*x2, remove span(1,2,-1). Keep the off-diagonal Hessian term.
    w = (1, 2, -1)
    P = [[int(i == j)-F(w[i]*w[j], dot(w, w)) for j in range(3)] for i in range(3)]
    check("off axis", P, [[F(5, 6), F(-1, 3), F(1, 6)],
                          [F(-1, 3), F(1, 3), F(1, 3)],
                          [F(1, 6), F(1, 3), F(5, 6)]])
    def mean(indices):
        return gaussian(tuple(indices.count(i) for i in range(3)))
    lhs = []
    for powers in product(range(4), repeat=3):
        test = tuple(i for i in range(3) for _ in range(powers[i]))
        main = correction = rhs = F(0)
        for i, j in product(range(3), repeat=2):
            grad = tuple(k for k in range(3) if k != j)
            main += P[i][j]*mean((i,)+grad+test)
            if i != j:
                correction += P[i][j]*mean((3-i-j,)+test)
            if powers[i]:
                rhs += P[i][j]*powers[i]*mean(grad+test[:test.index(i)]+test[test.index(i)+1:])
        check("divergence", main-correction, rhs)
        lhs.append((main, correction, rhs))
    check("Hessian witness", lhs[1], (F(-2, 3), F(-2, 3), 0))
    # A full contraction against the smaller chaos need not be constant.
    for j in (2, 3, 4):
        top = tuple(range(j))
        for extra in ((), (j,), (j, j+1)):
            other = top+extra
            for test in ((), (j,), (j, j+1), (j+1,), (0, 0)):
                cross = 0
                for k in top:
                    term = tuple(i for i in top if i != k)+tuple(i for i in other if i != k)
                    cross += gaussian(tuple((term+test).count(i) for i in range(j+2)))
                if test == (0, 0):
                    expected = 3*j-2 if not extra else 0
                else:
                    expected = j if test == extra else 0
                check("complete contraction", cross, expected)
    return len(lhs)


def centering():
    # Recheck both parts separately by summing only off-diagonal pairs.
    v = (1, -2, 3)
    lam = F(-3, 7)
    q = ((0, 2, 4), (2, 0, -5), (4, -5, 0))
    rem = [[q[i][j]-lam*v[i]*v[j] for j in range(3)] for i in range(3)]
    trace = sum(rem[i][i] for i in range(3))
    check("trace fixture", trace, 6)
    for x in product((-1, 1), repeat=3):
        light = sum(a*dot(row, x) for a, row in zip(x, rem))-trace
        heavy = lam*(dot(v, x)**2-dot(v, v))
        def mixed(m):
            return 2*sum(m(i, j)*x[i]*x[j] for i, j in combinations(range(3), 2))
        check("light alone", light, mixed(lambda i, j: rem[i][j]))
        check("heavy alone", heavy, mixed(lambda i, j: lam*v[i]*v[j]))
        check("both pieces", light+heavy, mixed(lambda i, j: q[i][j]))


def character():
    left = ((0, 1, -3), (4, -2, 1), (-7, 1, 1), (2, -2, 5), (0, 1, 5))
    right = ((-2, 1, 1), (0, 1, -3), (6, 1, 5), (0, -4, 1), (5, 3, -1), (0, 1, 5))
    check("left labels", tuple(map(sum, left)), (-2, 3, -5, 5, 6))
    check("right labels", tuple(map(sum, right)), (0, -2, 12, -3, 7, 6))
    pairs = [(i, j) for i, x in enumerate(left) for j, y in enumerate(right)
             if all(a <= b for a, b in zip(x, y))]
    for a, b, expected in ((7, 7, -3), (1, 1, -1), (0, 1, 3)):
        labels = [chi(i & a)*chi(j & b) for i, j in pairs]
        check("character vector", labels, [prod(-1 for k in range(3) if bit(i, k)*bit(a, k))*
                                            prod(-1 for k in range(3) if bit(j, k)*bit(b, k))
                                            for i, j in pairs])
        check("signed sum", sum(labels), expected)


def hybrids():
    # Averages over a resampled bucket. Compute fourth moments twice.
    n = 4
    f = {3: 2, 6: -5, 9: 7, 12: 1, 14: -3}
    values = [sum(v*chi(x & s) for s, v in f.items()) for x in range(16)]
    def moving(flags, labels):
        moved = 0
        for j, s in enumerate(labels):
            if bit(flags, j):
                moved ^= s
        return moved
    for flags in range(16):
        check("selected basis", moving(flags, (1, 2, 4, 8)), flags)
    for mask in range(16):
        direct = sum((values[x]-values[(x & ~mask) | (y & mask)])**4
                     for x, y in product(range(16), repeat=2))
        expansion = 0
        for u, v, w in product(f, repeat=3):
            z = u ^ v ^ w
            if z not in f:
                continue
            # Every label split between original and resampled must be even on mask.
            for flags in range(16):
                moved = moving(flags, (u, v, w, z))
                if moved & mask == 0:
                    expansion += chi(flags)*f[u]*f[v]*f[w]*f[z]
        check("fourfold collision", direct, 256*expansion)
    # Conditional variance potential after querying one sign.
    for k in range(n):
        affected = sum(v*v for s, v in f.items() if bit(s, k))
        before = sum(s.bit_count()*v*v for s, v in f.items())
        after = []
        for t in (-1, 1):
            rest = Counter()
            for s, v in f.items():
                rest[s & ~(1 << k)] += v*t**bit(s, k)
            after.append(sum(s.bit_count()*v*v for s, v in rest.items()))
        check("tree potential", sum(after), 2*(before-affected))
    # An adaptive transcript and a refreshed input are independent.
    joint = Counter()
    for x in range(16):
        j = 1+bit(x, 0)
        check("next query", j, (1, 2)[x % 2])
        mask = (3, 5)[j-1]
        for y in range(16):
            joint[x & mask, (x & ~mask) | (y & mask)] += 1
    check("refresh", sorted(joint.items()), [((t, z), 4) for t in (0, 1, 2, 5) for z in range(16)])
    # The generator forces even parity on four prefix signs.
    # It matches up to three signs jointly with parity given enough slack.
    for size in (5, 6, 7, 8):
        for label in range(2):
            true = [x for x in range(1 << size) if x.bit_count() % 2 == label]
            check("true parity", {chi(x) for x in true}, {chi(label)})
            gen = []
            for x in range(1 << (size-1)):
                if (x & 15).bit_count() % 2:
                    continue
                gen.append(sum((x, (label ^ (x.bit_count() & 1)) << (size-1))))
            for u in range(1 << size):
                if u.bit_count() <= size-5:
                    check("parity-conditioned", 2*sum(chi(x & u) for x in gen),
                          sum(chi(x & u) for x in true))
            check("conditioned endpoint", {chi(x) for x in gen}, {chi(label)})
            if size == 5:
                check("one too few", sum(chi(x & 16) for x in gen), 8*chi(label))
    # The cycle repair has exact uniform fibers of size two.
    for size in range(3, 9):
        for c in range(2):
            hist = Counter()
            for seed in range(1 << size):
                out = sum((bit(seed, j) ^ bit(seed, (j+1) % size)) << j for j in range(size))
                out ^= c << (size-1)
                hist[out] += 1
                check("cycle parity", chi(out), chi(c))
                check("cycle order", out, seed ^ (seed >> 1) ^ (((seed & 1) ^ c) << (size-1)))
            check("cycle fibers", sorted(hist.items()),
                  [(u, 2) for u in range(1 << size) if chi(u) == chi(c)])
    check("potential label", before, 185)
    return before


def sandwich():
    def stop(y):
        u = min(F(1), max(F(0), (y+1)*F(1, 2)))
        return sum(comb(9, i)*u**i*(1-u)**(9-i) for i in range(5, 10))
    for y in (F(i, 8) for i in range(-8, 9)):
        u = (y+1)/2
        check("integrated beta", stop(y), 630*sum((-1)**i*comb(4, i)*u**(5+i)/(5+i)
                                                  for i in range(5)))
    for p, w, e in product(range(-7, 8), (-3, 0, 4), range(-2, 3)):
        for v in range(-3, 4):
            t = stop(F(v, 2))
            soft = bump = 0
            for i, prob in enumerate((1-t, t)):
                z = p+w*i
                soft += prob*stop(F(z, 2))
                bump += prob*(stop(F(z+6, 2))-stop(F(z-6, 2)))
            if e == 0 and v == -3:
                check("band endpoints", bump, {5: F(124659, 131072), 6: F(1, 2),
                                               7: F(6413, 131072)}.get(abs(p), 1))
            check("probability range", 0 <= bump <= 1, True)
            val = weak(p+w*weak(v, 0)+e, 0)
            boundary = int(abs(v) <= 2)
            check("head endpoints", boundary, int(v in (-2, -1, 0, 1, 2)))
            check("soft bracket", abs(soft-val) <= bump+boundary, True)
    scores = tuple(F(2*x-3, 8) for x in range(4))
    check("nonzero fourth", sum(z**4 for z in scores), F(41, 1024))


def powers():
    for a, b in ((1, 1), (4, 2), (8, 3)):
        r = 100*(a+b+1)
        u = 100000*(r+b+10)**2
        check("fixed costs", (r, u), {(1, 1): (300, 9672100000),
                                     (4, 2): (700, 50694400000),
                                     (8, 3): (1200, 147136900000)}[a, b])
        # Signed exponents in T. Verify the individual scales, then their combinations.
        d, radius, gap, tau, k, width, delta, buckets, depth, noise = (
            60, 40, -5, -4*u, 10*u, -100*u, -2000*u, 4000*u, 3000*u+1, -6000*u)
        check("ridge scales", (2*d, radius-d//2, -18-2*gap), (120, 10, -8))
        check("regularity budget", (k+2*tau, tau//2, 2*gap+4), (2*u, -2*u, -6))
        check("hybrid budget", (4*k-4*width+delta, k-buckets, depth+noise),
              (-1560*u, -3990*u, 1-3000*u))
        check("frame and singleton slack", (F(r, 10)-a, F(r, 5)-2*a),
              (9*a+10*b+10, 18*a+20*b+20))
    for t in (2, 3, 4, 7):
        check("filter degree", 2*((2*t**60+1)-1)+1, 4*pow(t, 60)+1)
        check("box loss", t**(-2*gap), pow(t, 10))
    for n in (2, 3, 6):
        for k in range(1, n+1):
            for j in range(1, n+1):
                rho = F(1, 2*k)
                loss = 2*sum(comb(j, i)*rho**i*(1-rho)**(j-i)
                             for i in range(1, j+1, 2))
                check("Fourier noise", loss, 1-(1-2*rho)**j)
                check("strict noise boundary", loss > F(1, 2), 2*(k-1)**j < k**j)
                if j >= k:
                    check("tail numerator", 2*loss, 2-2*F(k-1, k)**j)


def main():
    print("Reduced high energies", peel())
    smooth()
    print("Box square and projection cases", differences(), projection())
    centering()
    character()
    print("Tree potential", hybrids())
    sandwich()
    powers()
    if TRACE.hexdigest() != "cfa8e4246d9a20b5cbdf09dab57a34d53e35ceec8b0496de57a785c38f46f4a9":
        raise ArithmeticError(TRACE.hexdigest())
    print("Checks", TOTAL, "trace", TRACE.hexdigest())


if __name__ == "__main__":
    main()
