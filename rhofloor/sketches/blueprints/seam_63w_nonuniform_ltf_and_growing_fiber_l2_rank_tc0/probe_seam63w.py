"""Exact small models for Seam 63W. Run directly, with -O or via tools/mutate."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod


def equal(actual, expected):
    if actual != expected:
        raise ArithmeticError((actual, expected))


def require(condition):
    if not condition:
        raise ArithmeticError("failed finite obligation")


def chi(x, mask):
    return (-1) ** ((x & mask).bit_count())


def fwht(values):
    if len(values) == 1:
        return values
    half = len(values) // 2
    a, b = fwht(values[:half]), fwht(values[half:])
    return [u + v for u, v in zip(a, b)] + [u - v for u, v in zip(a, b)]


def evaluate(coeff, x):
    return sum(c * x**j for j, c in enumerate(coeff))


def cheb(k):
    prev, curr = [1], [0, 1]
    for _ in range(1, k):
        prev, curr = curr, [a - b for a, b in zip([0] + [2*x for x in curr],
                                                  prev + [0, 0], strict=True)]
    return curr


def integrate_square(k):
    # Integrate the squared quotient using convolution.
    poly = cheb(k)[1:]
    integ = [F(0)] * (2*k)
    for i, a in enumerate(poly):
        for j, b in enumerate(poly):
            integ[i+j+1] += F(a*b, i+j+1)
    denom = 2 * sum(integ)
    integ[0] = denom / 2
    return [c / denom for c in integ]


def closed_integral(k, y):
    # Explicit cosine coefficients and direct termwise definite integrals.
    terms = [(k-2*j-1, F((-1)**j * k * comb(k-j, j) * 2**(k-2*j-1), k-j))
             for j in range((k+1)//2)]
    def integral(x):
        return sum(a*b * (x**(i+j+1) - (-1)**(i+j+1)) / (i+j+1)
                   for i, a in terms for j, b in terms)
    return integral(y) / integral(1)


def clamp(x):
    return min(F(1), max(F(0), (1+x)*F(1, 2)))


def smooth(x):
    u = clamp(x)
    return sum(comb(9, j)*u**j*(1-u)**(9-j) for j in range(5, 10))


def smooth_ref(x):
    u = clamp(x)
    return u**5 * (126 - 420*u + 540*u**2 - 315*u**3 + 70*u**4)


def charge(x, a, width):
    return smooth((x+a+2*width)/width) - smooth((x-a-2*width)/width)


def polynomials():
    for k in (3, 5, 7, 11):
        coeff = integrate_square(k)
        equal(len(coeff), 2*k)
        for i in range(-2*k, 2*k+1):
            x = F(i, 2*k)
            equal(evaluate(coeff, x), closed_integral(k, x))
    for width in (F(1, 3), F(2), F(5, 4)):
        for a in (F(0), F(3, 7), F(5)):
            for j in range(-40, 41):
                x = a + width*F(j, 8)
                equal(smooth(x), smooth_ref(x))
                c = charge(x, a, width)
                ref = sum(sign*smooth_ref((x+sign*a)/width+sign*2) for sign in (-1, 1))
                equal(c, ref)
                require(0 <= c <= 1)
                if abs(x) <= a+width:
                    equal(c, 1)
                if abs(x) >= a+3*width:
                    equal(c, 0)


def linear(row, x):
    return sum(w * chi(x, 1 << j) for j, w in enumerate(row))


def filtered_pair(a, b, r):
    # Distribution-valued coefficient of the noise parameter. Each pair of
    # local signs has weight (1+rho*x*y)/4. No numerical Fourier quadrature.
    states = Counter({(0, 0, 0): 1})
    for u, v in zip(a, b, strict=True):
        nxt = Counter()
        for (s, t, j), value in states.items():
            for x, y in product((-1, 1), repeat=2):
                nxt[s+x*u, t+y*v, j] += value
                nxt[s+x*u, t+y*v, j+1] += x*y*value
        states = nxt
    return {(s, t): F(sum(states[s, t, j] for j in range(r, len(a)+1)), 4**len(a))
            for s, t, _ in states}


def main_tensor(row, coeff, mask):
    j = mask.bit_count()
    variance = sum(x*x for x in row)
    value = sum(c*factorial(d)*F(variance**((d-j)//2),
                                  2**((d-j)//2)*factorial((d-j)//2))
                for d, c in enumerate(coeff) if d >= j and (d-j) % 2 == 0)
    return value * prod(w for i, w in enumerate(row) if mask >> i & 1)


def pairing_oracle(row, coeff):
    # In each power sum, contract disjoint pairs of positions and leave
    # the others on distinct coordinates. Enumerate the partial matchings.
    def enumerate_masks(slots, mask):
        if not slots:
            return Counter({mask: 1})
        totals = Counter()
        for i, w in enumerate(row):
            if not (mask >> i & 1):
                for m, c in enumerate_masks(slots[1:], mask | (1 << i)).items():
                    totals[m] += w*c
        for i in range(1, len(slots)):
            tail = slots[1:i] + slots[i+1:]
            for m, c in enumerate_masks(tail, mask).items():
                totals[m] += sum(w**2 for w in row)*c
        return totals
    result = Counter()
    for d, c in enumerate(coeff):
        for m, v in enumerate_masks(list(range(d)), 0).items():
            result[m] += c*v
    return result


def distance_sum(a, b, u, v):
    return sum(min((u*x+v*y) % 1, (-u*x-v*y) % 1)**2
               for x, y in zip(a, b, strict=True))


def ridges():
    for a, b in [((1, -2, 3, 4), (4, 1, -2, 2)),
                 ((2, 1, -1, 3, 0), (-3, 4, -2, 0, 5))]:
        size = 1 << len(a)
        for u, v in product((F(0), F(1, 2), F(2, 5), F(-1, 7)), repeat=2):
            equal(distance_sum(a, b, u, v),
                  sum(min((z-t)**2 for t in range(-8, 9))
                      for z in [u*x+v*y for x, y in zip(a, b)]))
        for r in (1, 2, 3):
            measure = filtered_pair(a, b, r)
            for s, t in product((-4, 0, 2, 3), repeat=2):
                aa = fwht([int(linear(a, x) >= s) for x in range(size)])
                bb = fwht([int(linear(b, x) >= t) for x in range(size)])
                direct = sum(aa[i]*bb[i] for i in range(size) if i.bit_count() >= r)
                equal(sum(w for (x, y), w in measure.items() if x >= s and y >= t),
                      F(direct, size**2))
        coeff = integrate_square(3)
        expected = pairing_oracle(a, coeff)
        for m in range(size):
            equal(main_tensor(a, coeff, m), expected[m])
    # A coherent lattice pair still has a joint resonance.
    equal(distance_sum((1, 1), (1, -1), F(1, 2), F(1, 2)), 0)
    equal(distance_sum((1, 1), (1, -1), F(1, 4), F(1, 4)), F(1, 4))


def events(x):
    return (int((x & 3) == 3), int((x & 12) == 4),
            int((x & 6) == 2), int((x & 9) == 8))


def cycle(e, label, n):
    return e ^ (e >> 1) ^ (((e & 1) ^ label) << (n-1))


def mobius(law, k):
    result = Counter()
    for row, count in law.items():
        active = [i for i, bit in enumerate(row) if bit]
        for j in range(min(k, len(active))+1):
            for chosen in combinations(active, j):
                for sub in range(1 << j):
                    subset = {chosen[t] for t in range(j) if sub >> t & 1}
                    atom = tuple(int(i in subset) for i in range(len(row)))
                    result[atom] += count*(-1)**(j-len(subset))
    return result


def colors():
    supports = (3, 12, 6, 9)
    weights = (2, 1, 3, 4)
    for pair in ((0, 1), (2, 3)):
        i, j = pair
        equal(supports[i] & supports[j], 0)
        equal(sum(events(x)[i]*events(x)[j] for x in range(16)), 1)
    def mgf(indices):
        return F(sum(2**sum(weights[i]*events(x)[i] for i in indices)
                     for x in range(16)), 16)
    equal(mgf(range(4)), F(1, 16)*sum(2**sum(w*b for w, b in zip(weights, row))*c
                                       for row, c in Counter(map(events, range(16))).items()))
    require(mgf(range(4))**2 <= prod(1 + F(4**w-1, 4) for w in weights))
    require(sum(events(x)[0]*events(x)[2] for x in range(16)) != 1)
    # Repeating a single event violates a one-color product bound.
    require(mgf([0, 0]) > mgf([0])**2)
    for label in (0, 1):
        images = [cycle(e, label, 4) for e in range(16)]
        equal(Counter(images), Counter({x: 2 for x in range(16)
                                        if x.bit_count() % 2 == label}))
        law = Counter(map(events, images))
        for k in range(5):
            est = mobius(law, k)
            equal(sum(est.values()), 16)
            err = sum(abs(est[row]-law[row]) for row in set(est) | set(law))
            tail = sum((1+3**sum(row))*n for row, n in law.items() if sum(row) > k)
            require(err <= tail)
            if k == 4:
                equal(err, 0)
        # Exact interpolation between coupled and conditionally independent.
        def test(x, y):
            return int(linear((2, 5, 3, -7), x) + sum(a*b for a, b in
                       zip((4, -3, 6, -2), events(y))) >= 2)
        hist = []
        for t in range(5):
            mask = (1 << t)-1
            hist.append(sum(test(images[e], images[(e & ~mask) | (f & mask)])
                            for e, f in product(range(16), repeat=2)))
        equal(hist[0], 16*sum(test(x, x) for x in images))
        equal(hist[-1], sum(test(x, y) for x in images for y in images))
        for v in range(4):
            mixed = 0
            for e, f in product(range(16), repeat=2):
                other = e ^ (1 << v)
                h = (e & -(1 << v)) | (f % (1 << v))
                x, xx = images[e], images[other]
                y, yy = images[h], images[h ^ (1 << v)]
                equal((x ^ xx).bit_count(), 2)
                mixed += test(x, y) - test(xx, y) - test(x, yy) + test(xx, yy)
            equal(mixed, 4*(hist[v]-hist[v+1]))


def twist(d):
    return (-1)**(d//2)


def jump(n, mask, x, z):
    total = sum(chi(x, 1 << j)*chi(mask, 1 << j) for j in range(n))
    constant = 1 if 2*total+(2*n+1)*z >= 0 else -1
    result = constant
    for j in range(1, n+1):
        gate = 1 if -2*total+(2*n-4*j+1)*z >= 0 else -1
        result += (twist(j)-twist(j-1)) * F(gate+constant, 2)
    return twist(mask.bit_count()) * result


def jump_oracle(n, mask, x, z):
    y = x if z == 1 else x ^ ((1 << n)-1)
    size = y.bit_count()
    return z * (-1)**comb(size, 2) * chi(y, mask)


def score_tests():
    for n in (2, 3, 4, 5, 7):
        for mask in range(1 << n):
            if mask.bit_count() % 2:
                continue
            for x, z in product(range(1 << n), (-1, 1)):
                equal(jump(n, mask, x, z), jump_oracle(n, mask, x, z))
    equal(jump(3, 0, 3, 1), -1)
    for u, v in product(range(9), repeat=2):
        equal(twist(u+v), twist(u)*twist(v)*(-1)**((u % 2)*(v % 2)))


def majority_coeff(m, t):
    if t % 2 == 0:
        return F(0)
    p, j = (m-1)//2, (t-1)//2
    return F((-1)**j * comb(2*p, p)*comb(p, j), 4**p * comb(2*p, 2*j))


def block(s):
    return [[chi(i, j) for j in range(s)] for i in range(s)]


def gram(a):
    return [[sum(x*y for x, y in zip(u, v, strict=True)) for v in a] for u in a]


def spectral():
    for m in (3, 5, 7, 9):
        size = 1 << m
        actual = fwht([1 if 2*x.bit_count() < m else -1 for x in range(size)])
        equal(actual, [size*majority_coeff(m, x.bit_count()) for x in range(size)])
        for start in (0, 1, 2):
            mass = sum(c*c for i, c in enumerate(actual) if i.bit_count() >= 2*start+1)
            p = m//2
            formula = sum(F(m*comb(2*p, p)*comb(2*j, j)*comb(2*p-2*j, p-j),
                            (2*j+1)*16**p) for j in range(start, p+1))
            equal(F(mass, size**2), formula)
    for s in (2, 4, 8, 16):
        equal(gram(block(s)), [[s*int(i == j) for j in range(s)] for i in range(s)])
    # Actual split truth tables. A side stores m tag bits, then m*d data bits.
    for m, d in ((1, 2), (3, 1)):
        s = 1 << d
        size = 1 << (m*(d+1))
        def row(x):
            result = []
            for y in range(size):
                signs = [chi(x ^ y, 1 << i) * chi((x & y) >> (m+i*d), s-1)
                         for i in range(m)]
                result.append(1 if sum(signs) > 0 else -1)
            return result
        right = [fwht(row(x)) for x in range(size)]
        transform = [fwht(col) for col in zip(*right)]
        for i, line in enumerate(transform):
            a = i % (1 << m)
            active = sum((s-1) << (d*j) for j in range(m) if (a >> j) & 1)
            t = a.bit_count()
            for j, value in enumerate(line):
                predicted = F(0)
                if j % (1 << m) == a and not (((i | j) >> m) & ~active):
                    predicted = majority_coeff(m, t)*chi(i >> m, j >> m)/s**t
                equal(F(value, size**2), predicted)
        # Check the compiled pre-threshold sum on padded even feature masks.
        nbits = m*(d+1)
        n = 2*(nbits+1)
        def pad(mask):
            return mask | ((mask.bit_count() % 2) << nbits)
        for x in range(0, 1 << n, max(1, (1 << n)//37)):
            for z in (-1, 1):
                score = 0
                want = 0
                for i in range(m):
                    tag = pad(1 << i)
                    tag_sign = chi(x, tag | (tag << (nbits+1)))
                    u = sum((1 << j) for j in range(d)
                            if chi(x, pad(1 << (m+i*d+j))) < 0)
                    v = sum((1 << j) for j in range(d)
                            if chi(x >> (nbits+1), pad(1 << (m+i*d+j))) < 0)
                    want += tag_sign*chi(u, v)
                    for a, b in product(range(s), repeat=2):
                        mask = pad((1 << i) | (a << (m+i*d)))
                        mask |= pad((1 << i) | (b << (m+i*d))) << (nbits+1)
                        val = jump(n, mask, x, z)
                        equal(val, jump_oracle(n, mask, x, z))
                        score += chi(a, b)*val
                equal(score, s*want*jump_oracle(n, 0, x, z))


def rectangles(left, right, weak, dim=0):
    if not left or not right:
        return
    if dim == len(weak):
        yield left, right
        return
    order = sorted([(row[dim], side != int(not weak[dim]), i, side)
                    for side, rows in enumerate((left, right)) for i, row in rows.items()])
    mid = len(order)//2
    def part(entries, side):
        return {i: (left, right)[side][i] for _, _, i, which in entries if which == side}
    a, b = (part(order[:mid], side) for side in range(2))
    c, d = (part(order[mid:], side) for side in range(2))
    yield from rectangles(a, b, weak, dim)
    yield from rectangles(c, d, weak, dim)
    yield from rectangles(a, d, weak, dim+1)


def private():
    for q in range(1, 5):
        size = 1 << q
        left = {i: (i % 3, (3*i) % 7, (i & 5)) for i in range(size)}
        right = {i: (i % 4, (5*i) % 7, (i & 3)) for i in range(size)}
        for weak in product((False, True), repeat=3):
            covered = Counter()
            cost, signed = 0, 0
            for a, b in rectangles(left, right, weak):
                covered.update(product(a, b))
                cost += len(a)+len(b)
                signed += sum(chi(x, 3) for x in a)*sum(chi(y, 5) for y in b)
            pairs = [(i, j) for i, u in left.items() for j, v in right.items()
                     if all(x < y or (x == y and z) for x, y, z in zip(u, v, weak))]
            equal(covered, Counter(pairs))
            equal(signed, sum(chi(i, 3)*chi(j, 5) for i, j in pairs))
            require(cost <= 2*size*comb(q+1+len(weak), len(weak)))
    # Not an independent set. Edges within one side are permitted.
    windows = [(0, 1, 2), (3, 4), (2, 3), (1, 5), (4, 6)]
    vertices = set(range(7))
    closed = [set().union({i}, *(set(w) for w in windows if i in w)) for i in vertices]
    def available(chosen):
        return vertices - set().union(*(closed[i] for i in chosen))
    def forecast(chosen, slots):
        left = len(vertices)-len(chosen)
        return sum(F(comb(left-len(closed[i]), slots), comb(left, slots))
                   for i in available(chosen))
    for q in (1, 2, 3):
        chosen = ()
        for step in range(q):
            rem = q-step
            forecasts = [len(available(chosen + tail))
                         for tail in combinations(vertices-set(chosen), rem)]
            equal(forecast(chosen, rem), F(sum(forecasts), len(forecasts)))
            nxt = max(vertices-set(chosen), key=lambda i: forecast(chosen+(i,), rem-1))
            chosen += (nxt,)
        require(len(available(chosen)) >= forecast((), q))
    require({3, 4, 6} <= available((0, 1)))


def data_checks():
    # Each named predicate is also exercised by the standalone program.
    n, mask, x = 5, 3, 0
    coeff = integrate_square(5)
    a = (1, -2, 3, 4)
    tensor = pairing_oracle(a, coeff[:5])
    law = Counter(map(events, range(16)))
    weak = (True,)
    left = {0: (0,), 1: (2,)}
    right = {0: (0,), 1: (1,)}
    def cells(ties):
        return Counter(pair for u, v in rectangles(left, right, ties)
                       for pair in product(u, v))
    witness = dict(positive=jump(n, mask, x, 1), negative=jump(n, mask, x, -1),
                   integrated=evaluate(coeff, F(2, 7)), polynomial=smooth(F(1, 3)),
                   band=charge(F(5, 3), F(1), F(1, 3)), matrix=block(4),
                   level=majority_coeff(7, 3), histogram=mobius(law, 4),
                   cells=cells(weak), tensor=main_tensor(a, coeff[:5], 1),
                   lattice=distance_sum((1, 1), (1, -1), F(1, 4), F(1, 4)))
    obligations = {
        "positive": lambda w: w["positive"] == jump_oracle(n, mask, x, 1),
        "negative": lambda w: w["negative"] == jump_oracle(n, mask, x, -1),
        "integrated": lambda w: w["integrated"] == closed_integral(5, F(2, 7)),
        "polynomial": lambda w: w["polynomial"] == F(16832, 19683),
        "band": lambda w: w["band"] == F(1, 2),
        "matrix": lambda w: gram(w["matrix"]) == [[4*int(i == j) for i in range(4)]
                                                  for j in range(4)],
        "level": lambda w: w["level"] == F(-1, 16),
        "histogram": lambda w: w["histogram"] == law,
        "cells": lambda w: w["cells"] == Counter([(0, 0), (0, 1)]),
        "tensor": lambda w: w["tensor"] == tensor[1],
        "lattice": lambda w: w["lattice"] == F(1, 4)}
    damaged = {
        "doubled jump": ("positive", 3),
        "constant at negative orientation": ("negative", -witness["negative"]),
        "missing denominator": ("integrated", witness["integrated"]*2),
        "lost last Bernstein term": ("polynomial", smooth(F(1, 3))-F(2, 3)**9),
        "one width instead of two": ("band", charge(F(2), F(1), F(1, 3))),
        "unsigned Walsh": ("matrix", [[1]*4 for _ in range(4)]),
        "absolute majority": ("level", abs(witness["level"])),
        "missing intersections": ("histogram", mobius(law, 1)),
        "lost equality": ("cells", cells((False,))),
        "no repeated pairs": ("tensor", coeff[1]),
        "wrong period": ("lattice", F(0))}
    mutations = {name: (key, {**witness, key: value}) for name, (key, value) in damaged.items()}
    return witness, obligations, mutations


def audit():
    witness, obligations, mutations = data_checks()
    for predicate in obligations.values():
        require(predicate(witness))
    for key, damaged in mutations.values():
        equal([k for k, predicate in obligations.items() if not predicate(damaged)], [key])
    print("targeted controls", len(mutations))


if __name__ == "__main__":
    for suite in (polynomials, ridges, colors, score_tests, spectral, private, audit):
        suite()
        print(suite.__name__, "ok")
