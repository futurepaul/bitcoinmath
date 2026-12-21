"""Finite exact checks for Seam 86W. No estimate of the universal C."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, isqrt, prod


def check(ok, name):
    if not ok:
        raise RuntimeError("Seam 86W exact witness check failed at " + name)


def cube(n):
    return tuple(product(range(2), repeat=n))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add_blocks(values):
    radix = 32
    qprev = 0
    result = 0
    place = 1
    gen = []
    prop = []
    for i in range(4):
        block = sum((v // place) % radix for v in values)
        q, r = divmod(block, radix)
        check(2*q < radix, "block quotient")
        prior = sum(gen[j]*all(prop[j+1:i]) for j in range(i))
        result += (r + qprev + prior) % radix * place
        gen.append(r + qprev >= radix)
        prop.append(r + qprev == radix - 1)
        qprev = q
        place *= radix
    return result


def stars():
    signs = tuple(tuple(2*x-1 for x in a) for a in cube(6))
    weights = tuple(tuple((37*i+17*j+3*i*j) % 117-58 for j in range(6))
                    for i in range(len(signs)))
    out = []
    mindist = len(signs)
    for a in cube(2):
        for x in cube(2):
            for y in cube(2):
                bits = a+x+y
                live = tuple(int(dot(r, bits) >= 0) for r in signs)
                votes = []
                raw = 0
                shift = 0
                for i, w in enumerate(weights):
                    lit = tuple(z ^ ((i+j) & 1) for j, z in enumerate(bits))
                    raw += live[i]*dot(w, lit)
                    # Two payloads per side of the shared control.
                    left = sum(map(abs, w[:4]))
                    right = sum(map(abs, w[4:]))
                    shift += left+right
                    u = left+live[i]*dot(w[:4], lit[:4])
                    v = right+live[i]*dot(w[4:], lit[4:])
                    value = sum((1 << j)*(((u >> j) ^ (v >> j) ^
                                 int((u % (1 << j)) + (v % (1 << j)) >= (1 << j))) & 1)
                                for j in range(10))
                    check(value == u+v, "local carry")
                    votes.append(value)
                offset = 23*int(dot(x, y) == 1)-11
                packed = [sum(votes[j:j+8]) for j in range(0, len(votes), 8)]
                recovered = add_blocks(packed)-shift
                check(recovered == raw, "star reweight")
                out.append((live, recovered, int(recovered >= offset)))
    for (x, _, _), (y, _, _) in combinations(out, 2):
        mindist = min(mindist, sum(a != b for a, b in zip(x, y, strict=True)))
    for case in ((31, 1, 992, 31744), (31, 31, 31), (1023, 1), (0, 0)):
        check(add_blocks(case) == sum(case), "propagation")
    return (mindist, sum(t for _, _, t in out), sum((i+1)*s for i, (_, s, _) in enumerate(out)))


def differences(p):
    vals = [int(i % 3 == 1) for i in range(2*p+9)]
    coeff = []
    while vals:
        coeff.append(vals[0])
        vals = [y-x for x, y in zip(vals, vals[1:])]
    check(not any(v % (3**(p+1)) for v in coeff[2*p+3:]), "lift tail")
    return coeff[:2*p+3]


def lift(v, p, coeff):
    return sum(comb(v, j)*c for j, c in enumerate(coeff)) % (3**(p+1))


def crt():
    for p in range(1, 7):
        coeff = differences(p)
        for v in range(129):
            check(lift(v, p, coeff) == int(v % 3 == 1), "periodic lift")
    p = 2
    coeff = differences(p)
    batch = cube(p)
    outside = cube(3)
    table = []
    for x in outside:
        for y in outside:
            counted = 0
            truth = 0
            for a in batch:
                row = x[0] ^ a[0]
                col = y[1] ^ a[1]
                msg = x[2] & a[1]
                extra = (x[1]*y[0], a[0]*x[2]*y[2])
                total = row+col+msg*y[0]+2*sum(extra)
                truth += int(total % 6 == 0)
                # Fixed transcript. The ternary zero polynomial is 1+2t^2.
                gates = ((row, 1), (1, col), (msg, y[0]),
                         (x[1], y[0]), (x[1], y[0]),
                         (a[0]*x[2], y[2]), (a[0]*x[2], y[2]))
                z = 1 + 2*sum(l*r*u*v for l, r in gates for u, v in gates)
                mask = sum(int(msg == b)*int(row == c)*int((col ^ (b & y[0])) == c)
                           for b, c in cube(2))
                counted += mask*lift(z, p, coeff)
            check(counted % (3**(p+1)) == truth, "joint total")
            table.append(counted)
    return tuple(table)


def rank(rows, prime):
    pivots = {}
    for row in rows:
        r = list(row)
        for j, x in enumerate(r):
            if x % prime:
                if j in pivots:
                    r[:] = [(v-x*w) % prime for v, w in zip(r, pivots[j], strict=True)]
                else:
                    pivots[j] = [(v*pow(x, -1, prime)) % prime for v in r]
                    break
    return len(pivots)


def wall():
    bits = cube(5)
    def r(t, shift, prime):
        return rank([[int((t*dot(x, y)+shift) % 6 == 0) for y in bits] for x in bits], prime)
    return (r(3, 0, 3), *(r(2, i, 2) for i in (0, 2, 4)))


def tensor():
    # Truncate the three trilinear summands and compare the entire tensor.
    q = 64
    got = {}
    def add(power, xyz, coeff):
        key = (power, *xyz)
        got[key] = got.get(key, 0)+coeff
    for i in range(1, q+1):
        for bits in cube(3):
            if sum(bits) <= 2:
                add(1+sum(bits), tuple(i*b for b in bits), 1)
        for j in range(3):
            add(2, tuple(i*int(j == t) for t in range(3)), -1)
    add(0, (0, 0, 0), -1)
    add(0, (0, 0, 0), 1)
    add(1, (0, 0, 0), -q)
    add(3, (0, 0, -1), 1)
    want = {(3, 0, 0, -1): 1}
    for i in range(1, q+1):
        for j in range(3):
            want[(3, *(0 if j == t else i for t in range(3)))] = 1
    check({k: v for k, v in got.items() if v} == want, "tensor support")
    return len(want)


def table_check():
    # Interpolate all claimed lines on a four-point grid in a test prime field.
    prime = 11
    def eval_line(values, x):
        return sum(v*prod((x-k)*pow(j-k, -1, prime)
                          for k in range(len(values)) if k != j)
                   for j, v in enumerate(values)) % prime
    actual = [(x**3+2*x+4) % prime for x in range(prime)]
    check([eval_line(actual[:4], x) for x in range(prime)] == actual, "honest line")
    hits = [0]*4
    for reply in product(range(4), repeat=4):
        if reply[0]*reply[1] % prime != actual[0]*actual[1] % prime:
            agree = sum(eval_line(reply, x) == v for x, v in enumerate(actual))
            check(agree <= 3, "false transition")
            hits[agree] += 1
    return tuple(hits)


tree = ("or", ("xor", ("and", 0, 1), 2), ("and", 0, ("xor", 1, 3)))
means = (F(1, 3), F(1, 2), F(2, 5), F(3, 4))
points = cube(len(means))


def value(t, x):
    if type(t) is int:
        return x[t]
    op, left, right = t
    u = value(left, x)
    v = value(right, x)
    return {"and": u & v, "or": u | v, "xor": u ^ v}[op]


def leaves(t):
    if type(t) is int:
        return [(t, 0, 0)]
    op, l, r = t
    a = leaves(l)
    b = leaves(r)
    shared = {i for i, _, _ in a} & {i for i, _, _ in b}
    return [(i, h+int(op == "xor" or i in shared), j+int(op == "xor")) for i, h, j in a+b]


def expand(t, neg=0):
    if type(t) is int:
        return (t, neg)
    op, l, r = t
    if op == "xor":
        return ("or", ("and", expand(l), expand(r, 1-neg)),
                ("and", expand(l, 1), expand(r, neg)))
    return (("or" if op == "and" else "and") if neg else op, expand(l, neg), expand(r, neg))


def expanded(t, x):
    if len(t) == 2:
        return (x[t[0]] ^ t[1], 1)
    a, m = expanded(t[1], x)
    b, n = expanded(t[2], x)
    return (a*b if t[0] == "and" else max(a, b), m+n)


def prob(x):
    return prod(p if z else 1-p for p, z in zip(means, x, strict=True))


def flip(x, j):
    return x[:j]+(1-x[j],)+x[j+1:]


def weighted(t, x):
    return sum((1-p if x[j] else p)*int(value(t, x) != value(t, flip(x, j)))
               for j, p in enumerate(means))


def branching():
    paths = leaves(tree)
    expanded_size = sum(2**j for _, _, j in paths)
    costs = [sum(8**h for i, h, _ in paths if i == j) for j in range(4)]
    # Top-down left then right. Old bits must have lost a branching charge.
    seen = set()
    for fragment in tree[1:]:
        for j, h, _ in leaves(fragment):
            check((8**h)*(8 if j in seen else 1) <= costs[j], "fragment cost")
        seen.update(i for i, _, _ in leaves(fragment))
    t = expand(tree)
    directed = [F(0), F(0)]
    moment = F(0)
    for x in points:
        b = value(tree, x)
        check(expanded(t, x) == (b, expanded_size), "xor duplication")
        u = weighted(tree, x)
        directed[b] += prob(x)*u
        moment += prob(x)*u**8
    edge = sum(prob(x)*means[j]*int(value(tree, x) != value(tree, flip(x, j)))
               for j in range(4) for x in points if not x[j])
    check(directed == [edge, edge], "directed identity")
    return (*costs, expanded_size, edge, moment)


def path_approx(x, y):
    # Two length-two paths, each edge has resistance 1/2, closing edge 1.
    open_edges = (x, 1-y, 1-x, y, 1)
    resistance = (F(1, 2),)*4+(F(1),)
    def inner(u, v):
        return dot([a*b for a, b in zip(u, resistance, strict=True)], v)
    a = (1, 1, 0, 0, 1)
    b = (0, 0, 1, 1, 1)
    z = (0, 0, 0, 0, 1)
    total = [0]*5
    length = 36
    for _ in range(length):
        total = [l+r for l, r in zip(total, z, strict=True)]
        u, v = inner(a, z), inner(b, z)
        c, d = (2*u-v)*F(1, 3), (2*v-u)*F(1, 3)
        proj = (c, c, d, d, c+d)
        z = tuple((2*m-1)*(2*h-t) for m, h, t in zip(open_edges, proj, z, strict=True))
        check(inner(z, z) == 1, "isometry")
    return inner(total, total)*F(1, length**2)


def resistance_check():
    result = []
    def accurate(probability, truth, limit):
        return abs(probability-truth) < limit
    check(not accurate(F(9, 10), 1, F(1, 10)), "strict amplification bound")
    for x, y in cube(2):
        a = path_approx(x, y)
        ok = F(1, 2) <= a <= 1 if x ^ y else 0 <= a <= F(1, 256)
        check(ok, "path vs cut")
        amplified = sum(comb(32, i)*a**i*(1-a)**(32-i) for i in range(8, 33))
        check(accurate(amplified, x ^ y, F(1, 10)), "binomial amplification")
        result.append(a)
    return tuple(result)


def evolution():
    # Enumerate a biased cube. Independently compute the projected multiplier
    # by the centered multiplication rule and by integration of basis products.
    u = F(1, 7)
    tau = F(1, 100)
    f = {x: value(tree, x) for x in points}
    h = {x: tau+(1-2*tau)*v for x, v in f.items()}
    def expect(fun):
        return sum(prob(x)*fun(x) for x in points)
    def Dtilde(x):
        return sum((1-p if x[j] else p)*
                   (h[x]+h[flip(x, j)]-2*h[x]*h[flip(x, j)])
                   for j, p in enumerate(means))*F(1, 2)
    norm2 = expect(lambda x: Dtilde(x)**2)
    Bprime = 2+isqrt(norm2.numerator//norm2.denominator)
    if norm2 >= (Bprime-1-4*tau)**2:
        Bprime += 1
    true2 = expect(lambda x: weighted(tree, x)**2)*F(1, 4)
    def valid_norm(b, t):
        return t <= (b-1)**2 and (b <= 3 or (b-3)**2 <= 9*t)
    check(valid_norm(Bprime, true2), "integer norm certificate")
    check(valid_norm(3, 0), "norm endpoint")
    check(valid_norm(6, 1), "B prime must attain three times the norm bound when the true norm equals one")
    check(not valid_norm(1, true2), "undershoot")
    check(not valid_norm(4, 0), "overshoot")
    def refreshed(x, y):
        return prod((1-u)*int(a == b)+u*(p if b else 1-p)
                    for a, b, p in zip(x, y, means, strict=True))
    trans = {(x, y): refreshed(x, y) for x, y in product(points, repeat=2)}
    cost = expect(lambda x: (sum(trans[x, y]*abs(f[y]-f[x]) for y in points)*F(1, 2))**2)
    def valid_cost(v, t):
        return v <= 4*u*u*t
    check(valid_cost(cost, true2), "refresh bound")
    check(valid_cost(F(4, 49), 1), "quadratic endpoint")
    check(not valid_cost(F(5, 49), 1), "quadratic slack")
    basis = [s for j in range(5) for s in combinations(range(4), j)]
    mon = {(s, x): prod(x[j]-means[j] for j in s) for s in basis for x in points}
    var = {s: prod(means[i]*(1-means[i]) for i in s) for s in basis}
    coeff = {s: expect(lambda x: f[x]*mon[s, x])/var[s] for s in basis}
    for x in points:
        a = sum(trans[x, y]*f[y] for y in points)
        b = sum(coeff[s]*(1-u)**len(s)*mon[s, x] for s in basis)
        check(a == b, "refresh spectrum")
    small = [s for s in basis if len(s) <= 2]
    matrix = {}
    for t in small:
        column = dict.fromkeys(small, 0)
        for s, v in coeff.items():
            cross = set(s) & set(t)
            rest = set(s) ^ set(t)
            for pattern in cube(len(cross)):
                term = v
                dest = rest.copy()
                for j, one in zip(sorted(cross), pattern, strict=True):
                    if one:
                        dest.add(j)
                        term *= 1-2*means[j]
                    else:
                        term *= var[(j,)]
                if len(dest) <= 2:
                    column[tuple(sorted(dest))] += term
        for s, v in column.items():
            matrix[s, t] = v*var[s]
            check(matrix[s, t] == expect(lambda x: mon[s, x]*f[x]*mon[t, x]), "projection")
    check(all(a == matrix[t, s] for (s, t), a in matrix.items()), "skew generator")
    return (Bprime, norm2, true2, cost, sum(matrix.values()))


def kernel():
    m = 7
    r = 4
    sequence = [1]
    for _ in range(r):
        temp = [0]*(len(sequence)+m-1)
        for i, t in enumerate(sequence):
            for j in range(m):
                temp[i+j] += t
        sequence = temp
    diff = [sum(v*sequence[j+i] for j, v in enumerate(sequence[:len(sequence)-i]))
            for i in range(len(sequence))]
    check(diff[0]+2*sum(diff[1:]) == m**(2*r), "kernel mass")
    check(all(0 <= a <= diff[0] for a in diff), "normalized coefficients")
    return (len(diff), diff[0], diff[1], sum(i*v for i, v in enumerate(diff)))


def ternary():
    # Cubic extension, coefficients in ascending degree modulo z^3-z-1.
    points3 = tuple(product(range(3), repeat=3))
    def times(a, b):
        poly = [0]*5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                poly[i+j] += x*y
        for i in (4, 3):
            poly[i-3] += poly[i]
            poly[i-2] += poly[i]
        return tuple(x % 3 for x in poly[:3])
    def cube3(a):
        return times(a, times(a, a))
    def trace(a):
        b = cube3(a)
        c = cube3(b)
        check(cube3(c) == a, "Frobenius")
        return tuple((x+y+z) % 3 for x, y, z in zip(a, b, c, strict=True))
    check(trace((0, 0, 2)) == (1, 0, 0), "trace one")
    for a in points3[1:]:
        check(len({times(a, b) for b in points3}) == 27, "field units")
    # Count indicators on a toy interval of radius 4, using modulus 9.
    good = 0
    for w in range(73):
        digits = [comb(w, j) % 3 for j in (1, 3, 9, 27)]
        check(sum(d*3**j for j, d in enumerate(digits)) == w, "base three")
        for v in range(w+1):
            if abs(3*v-w) <= 4:
                candidates = [i for i in range(73)
                              if i % 9 == digits[0]+3*digits[1] and abs(3*v-i) <= 4]
                check(candidates == [w], "count spacing")
                good += 1
    return good


def witness():
    return dict(
        stars=stars(),
        crt=crt(),
        ranks=wall(),
        tensor=tensor(),
        lines=table_check(),
        branches=branching(),
        flow=resistance_check(),
        generator=evolution(),
        fejer=kernel(),
        trits=ternary(),
    )


def expected():
    # Frozen exact regression records plus a separate truth table for CRT.
    direct = []
    for x, y in product(cube(3), repeat=2):
        direct.append(sum(int((int(x[0] != a)+int(y[1] != b)+x[2]*b*y[0]+
                               2*(x[1]*y[0]+a*x[2]*y[2])) % 6 == 0) for a, b in cube(2)))
    low = F(4353448592645768, 4052555153018976267)
    high = F(2026341702679873646, 4052555153018976267)
    return dict(stars=(10, 41, 123789), crt=tuple(direct), ranks=(32, 22, 21, 20),
                tensor=193, lines=(112, 92, 10, 10),
                branches=(72, 128, 8, 8, 11, F(67, 160), F(114906653850911, 7464960000000)),
                flow=(low, high, high, low),
                generator=(2, F(8203644603, 40000000000), F(33, 160),
                           F(2657751, 752953600), F(210647, 192000)),
                fejer=(25, 398567, 392848, 13063280), trits=216)


def data_checks():
    result = witness()
    obligations = {key: (lambda w, k=key, v=val: w[k] == v) for key, val in expected().items()}
    mutations = {}
    def inj(label, key, pos, value):
        copy = result.copy()
        if pos is None:
            copy[key] = value
        else:
            seq = list(copy[key])
            seq[pos] = value
            copy[key] = tuple(seq)
        mutations[label] = (key, copy)
    inj("lost-shift", "stars", 2, 123788)
    inj("merged-pattern", "stars", 0, 0)
    inj("forgot-mask", "crt", 31, 4)
    inj("rank-loss", "ranks", 0, 31)
    inj("missing-star-output", "tensor", None, 192)
    inj("line-hit", "lines", 3, 9)
    inj("duplicate-split", "branches", 1, 256)
    inj("unexpanded-xor", "branches", 4, 6)
    inj("eighth-moment", "branches", 6, F(15))
    inj("wrong-edge", "flow", 0, result["flow"][1])
    inj("missing-norm-slack", "generator", 0, 1)
    inj("dropped-projection", "generator", 4, F(1))
    inj("wrong-band", "fejer", 0, 26)
    inj("residue-alias", "trits", None, 0)
    return result, obligations, mutations


def main():
    result, obligations, mutations = data_checks()
    for name, test in obligations.items():
        check(test(result), name)
    for label, (name, damaged) in mutations.items():
        check(not obligations[name](damaged), label)
    for name, record in result.items():
        print(name, record)
    print("exact checks passed")


if __name__ == "__main__":
    main()
