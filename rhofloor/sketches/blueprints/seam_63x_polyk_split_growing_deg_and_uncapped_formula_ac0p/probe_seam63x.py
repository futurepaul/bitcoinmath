#!/usr/bin/env python3
"""Finite exact checks for 63X. No project imports or optimization-sensitive tests."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import comb, factorial, prod
from operator import xor


def check(got, expected, name):
    if got != expected:
        raise ValueError(name, str(got)[:180], str(expected)[:180])


def parity(x):
    return x.bit_count() & 1


def xor_sum(seq):
    return reduce(xor, seq, 0)


def subsets(n):
    return (tuple(i for i in range(n) if mask >> i & 1) for mask in range(1 << n))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


# Loop 1. Integer arithmetic in Z[w], w^2 = -1-w.
def root_sum(values):
    counts = Counter(v % 3 for v in values)
    return counts[0]-counts[2], counts[1]-counts[2]


def conj(z):
    a, b = z
    return a-b, -b


def mul(z, y):
    a, b = z
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def norm(z):
    a, b = z
    return a*a-a*b+b*b


def plus(terms):
    a = b = 0
    for c, d in terms:
        a += c
        b += d
    return a, b


def phase(z):
    a, b, c, d = z
    return a*b*c + b*d + c*a + d*d + c


def field_test():
    cube = tuple(product(range(3), repeat=4))
    groups = ((0, 1), (2, 3))
    pairs = tuple(product(*groups))
    fr = {i: tuple((j == i[0]) + 2*(j == i[1]) for j in range(4)) for i in pairs}
    hats = {i: root_sum(phase(z)-dot(a, z) for z in cube) for i, a in fr.items()}
    for i, j in product(pairs, repeat=2):
        a, b = fr[i], fr[j]
        want = mul(hats[i], conj(hats[j]))
        def terms():
            for h, z in product(cube, repeat=2):
                w = tuple(x+y for x, y in zip(z, h, strict=True))
                yield phase(w)-phase(z)-dot(a, h)-dot(a, z)+dot(b, z)
        check(root_sum(terms()), want, "shifted derivative")
    zeta = ((1, 0), (0, 1), (-1, -1))
    v = {i: mul(hats[i], zeta[(i[0]+i[1]) % 3]) for i in pairs}
    d = []
    for S in subsets(2):
        energy = sum(norm(plus(v[i] for i in pairs if all(i[j] == u[j] for j in S)))
                     for u in product(*(groups[j] if j in S else (None,) for j in range(2))))
        d.append(energy)
    total = plus(v.values())
    moment = cross = 0
    for mask in range(16):
        left = plus(v[i] for i in pairs if all(mask >> j & 1 for j in i))
        right = plus(v[i] for i in pairs if all(not (mask >> j & 1) for j in i))
        moment += norm(tuple(4*x-y for x, y in zip(left, total, strict=True)))
        cross += mul(left, conj(right))[0]
    check(moment, 16*sum(d[1:]), "renormalized split variance")
    check(cross, d[0]-d[1]-d[2]+d[3], "remove all coincidences")
    check(d[3] > 0, True, "nonzero field fixture")
    return tuple(d)


def hn_sq(r, k):
    return (4*3**r)**(2*k)*factorial(k)


def envelope(d, k, binary):
    a = 128*d if binary else 64*d*(d+3)
    return (1 << a*k)*(k+1)**(8*k)


def growth():
    for r, k in product(range(1, 11), range(1, 18)):
        h2 = hn_sq(r, k)
        loss = sum(comb(k, s)*hn_sq(r, k-s) for s in range(1, k+1))
        check(15*loss < h2, True, "multiple-group Bessel budget")
        check(16**k*hn_sq(r-1, 2*k) < (h2-loss)**2, True, "square root closure")
    check([hn_sq(0, 3), hn_sq(2, 2)], [24576, 3359232], "field normalization")
    check([envelope(2, 1, flag) for flag in (True, False)],
          [2**264, 2**648], "Boolean normalization")
    for d, k, binary in product(range(1, 9), range(1, 12), (False, True)):
        b = d+1
        eta = F(1, (k+1) << (16*b))
        big = envelope(d, k, binary)
        cost = 2**(8*b)
        c = 4 if binary else b+2
        small = cost*eta
        rho = eta**2 + 8*small + 4*small**2
        check(max(small, rho) < F(1, 8*k), True, "local contraction")
        for s in range(k+1):
            good = 4**(k-s)*2**(2*c*(k-s)+(b+2)*s)*envelope(d-1, 2*k-s, binary)
            check(4*good <= (big*eta**s)**2, True, "good product")
            check((1+rho)**(k-s)*(1+small)**s < F(5, 4), True, "absorption")
            rest = k-s
            smaller = F(1, (rest+1) << (16*b))
            exponent = rest+3*s
            check(exponent, k+2*s, "exact mixed-arm exponent")
            check(envelope(d, rest, binary)*smaller**rest <= big*eta**exponent,
                  True, "simultaneous singular losses")


# Loops 2-3. Matrices indexed by (copy one, copy two), last bit least significant.
def outer(a, b):
    return tuple(x*y for x in a for y in b)


def combine(*terms):
    return tuple(map(sum, zip(*terms, strict=True)))


def scale(c, a):
    return tuple(c*x for x in a)


def transpose(a, n):
    return tuple(a[j*n+i] for i in range(n) for j in range(n))


def measures(b, shift):
    n = 1 << b
    m = n//2
    nu = tuple((-1)**parity(i) for i in range(n))
    mu = (0,) + (F(1, n-1),)*(n-1)
    base, diag, original = outer(mu, mu), outer(nu, nu), outer(nu, mu)
    g = [0]*(n*n)
    j = [0]*(n*n)
    live = [0]*(n*n)
    diagonal_live = [0]*(n*n)
    steps = range(m) if shift else (0,)
    mass = F(1, 16 if shift else 4*n)
    for u, a in product(range(m), range(2)):
        x = 2*u+a
        for h in steps:
            pos = n*x+2*(u ^ h)+1
            g[pos] += F(nu[x], len(steps))
            if u:
                live[pos] += mass/(len(steps)*(m-1))
        for c in range(2):
            pos = n*x+2*u+c
            j[pos] += nu[x]*(-1)**c
            if u:
                diagonal_live[pos] += F(1, 4*n*(m-1))
    check(tuple(g), tuple(nu[x]*(F(1, m) if shift else int(x//2 == y//2))*(y & 1)
                          for x, y in product(range(n), repeat=2)), "G pointwise")
    check(tuple(j), tuple((x//2 == y//2)*(-1)**(parity(x//2)+(x & 1)+(y & 1))
                          for x, y in product(range(n), repeat=2)), "J pointwise")
    check(sum(live), 2*mass, "G eligibility price")
    check(sum(diagonal_live), F(1, n), "J eligibility price")
    for law in (live, diagonal_live):
        check(all(0 <= v <= u for u, v in zip(base, law, strict=True)), True, "domination")
    e = combine(g, scale(-1, original))
    star = combine(j, scale(-1, diag))
    for error in (e, star):
        for arr in (error, transpose(error, n)):
            check(tuple(sum(arr[i:i+n]) for i in range(0, n*n, n)), (0,)*n, "marginal")
        check(error[0], 0, "double hole")
        # Coefficient of nu on the left and on the right is read at the hole.
        lo = error[:n]
        ro = error[::n]
        ordinary = combine(error, scale(-1, outer(nu, lo)), scale(-1, outer(ro, nu)))
        check((ordinary[:n], ordinary[::n]), ((0,)*n, (0,)*n), "ordinary two-sided part")
    check(e[::n], (0,)*n, "opposite ordinary")
    return base, diag, original, tuple(g), tuple(j), e, star


def square_test(shift):
    # Two groups of two sites. Pair kernels are in units of 1/36 per site.
    b, d, o, g, j, e, star = (tuple(int(v*36) for v in arr) for arr in measures(2, shift))
    check(sum(b), 36, "integer normalization")
    def kernels(forced):
        if forced:
            return (combine(outer(d, b), outer(b, d)),
                    combine(outer(j, b), outer(b, j)),
                    combine(outer(star, b), outer(b, star)))
        def sep(x, y):
            r = transpose(y, 4)
            return scale(-1, combine(outer(x, r), outer(r, x)))
        diagonal = combine(outer(d, b), outer(b, d))
        return (combine(diagonal, sep(o, o)), sep(g, g),
                combine(scale(-1, diagonal), sep(e, o), sep(o, e), sep(e, e)))
    def f(x):
        a, b1, c, d1 = x
        return (-1)**parity((a*b1) ^ (c*d1) ^ (a*c) ^ (b1+d1) ^ (a >> 1))
    xs = tuple(product(range(4), repeat=4))
    fs = {x: f(x) for x in xs}
    pairs = [(16*(4*x[0]+y[0])+4*x[1]+y[1], 16*(4*x[2]+y[2])+4*x[3]+y[3],
              fs[x]*fs[y]) for x, y in product(xs, repeat=2)]
    def evaluate(p, q):
        return sum(p[i]*q[l]*sign for i, l, sign in pairs)
    vals = {}
    for i, l in product((0, 1), (2, 3)):
        vals[i, l] = sum(fs[x]*prod(6*(-1)**parity(z) if a in (i, l) else 2*int(z != 0)
                                    for a, z in enumerate(x)) for x in xs)
    result = []
    for s, t in product((False, True), repeat=2):
        p, q, r = kernels(s)
        x, y, z = kernels(t)
        check(combine(p, r), q, "full pair correction")
        check(combine(x, z), y, "second pair correction")
        v2 = sum(a*b1*(1 if s else (-1)**(i+k))*(1 if t else (-1)**(l+m))
                 for (i, l), a in vals.items() for (k, m), b1 in vals.items()
                 if (not s or i == k) and (not t or l == m))
        check(evaluate(p, x), v2, "independent unsummed square")
        terms = (evaluate(q, y), evaluate(r, x), evaluate(p, z), evaluate(r, z))
        check(terms[0]-sum(terms[1:]), v2, "joint expansion")
        result.append((v2, *terms))
    return tuple(result)


def sharpness():
    for b in range(2, 6):
        n = 1 << b
        for shift in (False, True):
            measures(b, shift)
        cube = tuple(product(range(1, n), repeat=2))
        def spike(x):
            return sum(prod(1-(u >> j & 1) for j in range(b)) for u in x)
        check(root_sum(map(spike, cube)), (len(cube), 0), "unpunctured spike")
        for i in range(2):
            check(root_sum(spike(x[:i]+(0,)+x[i+1:]) for x in cube), (0, len(cube)), "hole")
    check([((1-x)-x) % 3 for x in (0, 1)], [1, 2], "odd shift fails")


# Loop 4. All F2 truth tables on three variables, including repeated directions.
def degree(values):
    a = list(values)
    for j in range((len(a)-1).bit_length()):
        for i in range(len(a)):
            if i >> j & 1:
                a[i] ^= a[i ^ (1 << j)]
    return max((i.bit_count() for i, v in enumerate(a) if v), default=-1)


def diff(values, directions):
    a = tuple(values)
    for v in directions:
        a = tuple(a[x] ^ a[x ^ v] for x in range(len(a)))
    return a


def masks():
    dist = Counter()
    for table in range(256):
        values = tuple(table >> i & 1 for i in range(8))
        d = degree(values)
        dist[d] += 1
        for r in range(3):
            zero = all(not any(diff(values, vs))
                       for vs in combinations((1, 2, 4), r+1))
            check(zero, d <= r, "ANF cancellation iff")
    check(dist, {-1: 1, 0: 1, 1: 14, 2: 112, 3: 128}, "degree histogram")
    full = tuple(int(i == 7) for i in range(8))
    for vs in product(range(8), repeat=3):
        span = {xor_sum(vs[i] for i in subset) for subset in subsets(3)}
        check(diff(full, vs), (int(len(span) == 8),)*8, "full derivative")
    # Guards are sets of required ones. Payload allows overlapping firing terms.
    guards = (3, 12, 48)
    hist = Counter()
    for z, stars in product(range(64), repeat=2):
        firing = [g for g in guards if g & z == g and parity(z ^ g)]
        deleted = [g for g in guards if stars & g == g]
        kept = [g for g in firing if g not in deleted]
        hist[len(firing), len(kept), bool(firing and firing[0] in deleted)] += 1
        check(bool(firing and not kept) <= bool(firing and firing[0] in deleted),
              True, "first successful guard")
    expected = Counter()
    # Count inputs with odd parity by number of satisfied guards.
    for n, count in enumerate((14, 12, 6, 0)):
        for ds in subsets(n):
            expected[n, n-len(ds), 0 in ds] += count*3**(n-len(ds))*4**(3-n)
    expected[0, 0, False] += 32*64
    check(hist, expected, "joint guard histogram")
    return hist


def rank(rows):
    pivots = {}
    for y in rows:
        x = y
        while x:
            pos = x.bit_length()-1
            if pos not in pivots:
                pivots[pos] = x
                break
            x ^= pivots[pos]
    return len(pivots)


def frame():
    rows = [sum(((i >> j) & 1) << i for i in range(8)) for j in range(3)]
    rows.append(xor_sum(rows) ^ 1)
    check(rank(rows), 4, "row rank")
    combos = tuple(xor_sum(rows[j] for j in S) for S in subsets(4))
    check(combos[-1], 1, "low level survivor")
    check(Counter((x ^ y).bit_count() for x, y in combinations(rows, 2)),
          {4: 3, 5: 3}, "near-orthogonal generators")
    for y, z in product(range(16), range(256)):
        val = sum((-1)**(parity(u & y) ^ parity(z & v)) for u, v in enumerate(combos))
        syndrome = sum(parity(z & row) << i for i, row in enumerate(rows))
        check(val, 16*int(syndrome == y), "signed Walsh inversion")
    # Discarding a private set can remove many independent directions at once.
    projections = Counter()
    for mask in range(256):
        projections[rank([row & mask for row in rows])] += 1
        for order in ((7, 248), (240, 15)):
            pre, post = order
            check((mask & pre) | (mask & post), mask, "private exposure order")
    # Repeated samples are taken with replacement on the votes.
    for ones in range(6):
        for u in range(1, 5):
            prob = F(sum(all(j < ones for j in draw) for draw in product(range(5), repeat=u)),
                     5**u)
            check(prob, F(ones, 5)**u, "bulk repeats")
    return projections


# Loop 6. Two packed bits are evaluations at 0 and 1, over F8 with Z^3=Z+1.
def mult8(x, y):
    v = xor_sum(x << i for i in range(3) if y >> i & 1)
    for i in (4, 3):
        if v >> i & 1:
            v ^= 11 << (i-3)
    return v


def pack(a):
    return (a & 1) + 2*parity(a)


def unpack(a):
    return (a % 2) + 2*((a + (a >> 1) + (a >> 2)) % 2)


def evaluate(a, z):
    v, w = pack(a & 3), pack(a >> 2)
    return v ^ mult8(z, v ^ w)


def grid(a, b):
    left = sum(parity(a & i) << (i-1) for i in range(1, 8))
    right = sum(parity(b & j) << (j-1) for j in range(1, 8))
    return sum(right << (7*i) for i in range(7) if left >> i & 1)


def packing():
    check(len({mult8(x, y) for y in range(1, 8) for x in range(1, 8)}), 7, "F8 image")
    for a in range(1, 8):
        check({mult8(a, x) for x in range(8)}, set(range(8)), "F8 permutation")
    for a, b in product(range(4), repeat=2):
        check(unpack(mult8(pack(a), pack(b))), a & b, "packed product")
    check(grid(1, 2) != grid(2, 1), True, "ordered grid")
    skew = grid(1, 2) ^ grid(2, 1)
    check((skew.bit_count(), sum(skew >> (8*i) & 1 for i in range(7))), (24, 0),
          "lost off diagonal")
    generators = []
    for i, j in product(range(4), repeat=2):
        a, b = 1 << i, 1 << j
        block = [(evaluate(a, z), evaluate(b, z)) for z in range(8)]
        generators.append((a & b, tuple(grid(x, y) for x, y in block),
                           tuple(mult8(x, y) for x, y in block)))
    dist = Counter()
    # Enumerate all binary sums in Gray order, with an independent field product.
    data = 0
    words = [0]*8
    values = [0]*8
    for step in range(1, 65536):
        pos = (step & -step).bit_length()-1
        d, w, v = generators[pos]
        data ^= d
        for z in range(8):
            words[z] ^= w[z]
            values[z] ^= v[z]
        decoded = unpack(values[0]) | (unpack(values[1]) << 2)
        check(decoded, data, "systematic product")
        if data:
            wt = sum(w.bit_count() for w in words)
            live = sum(int(bool(c)) for c in values)
            check(live >= 6 and wt >= 16*live, True, "relative block weight")
            dist[live, wt] += 1
    check(sum(dist.values()), 61440, "all data-bearing tensors")
    return dist


def encode(rows, bits):
    return sum(parity(u & bits) << i for i, u in enumerate(rows))


def decode(rows, bits):
    return xor_sum(u for i, u in enumerate(rows) if bits >> i & 1)


def span(gens):
    return {xor_sum(gens[i] for i in s) for s in subsets(len(gens))}


def spaces(left, right):
    n = len(left)
    columns = [encode(left, a) & encode(right, b) for a, b in product((1, 2), repeat=2)]
    code = span(columns)
    offsets = [x for x in range(1 << n) if not decode(right, x)]
    slopes = [x for x in range(1 << n) if all(not parity(x & u) for u in columns)]
    return code, offsets, slopes


def relative():
    left = (1, 2, 1, 2, 1, 2, 1)
    right = (1, 2, 1, 2, 1, 2, 2)
    code, offsets, slopes = spaces(left, right)
    check(len(offsets), 32, "offset dimension")
    check(min(x.bit_count() for x in code if x), 1, "unprotected distance")
    check(min(x.bit_count() for x in code if x & 3), 3, "relative distance")
    bad = []
    for mask in range(128):
        proj = {x & mask for x in slopes}
        hidden = all(d & mask in proj for d in range(4))
        failure = any(v & 3 and not (v & ~mask) for v in code)
        check(hidden, not failure, "projection criterion")
        if not hidden:
            bad.append(mask)
    check(tuple(x for x in bad if x.bit_count() == 3), (21, 42), "exact leaking triples")
    return tuple(bad)


def records(a, h, d0, d1):
    return a ^ d0, a ^ h ^ d1


def trace(left, right, x, pair):
    selectors = encode(left, x)
    gated = (pair[0] & ~selectors, pair[1] & selectors)
    v = gated[0] ^ gated[1]
    # The running syndrome includes every output-chain wire.
    y = 0
    partial = []
    for i, row in enumerate(right):
        if v >> i & 1:
            y ^= row
        partial.append(y)
    return x, selectors, gated, v, tuple(partial), y


def query(v, x, step, previous):
    if step == 0:
        return (v+x) % 9
    if step == 1:
        return (previous[0][0]+1+previous[0][1]) % 9
    if previous[-1][1]:
        return previous[0][0]
    return (previous[-1][0]+3) % 9


def transcript(pair, tag, selectors, v):
    ans = []
    for step in range(3):
        i = query(v, tag, step, ans)
        c = 1-(selectors >> i & 1)
        ans.append((i, pair[c] >> i & 1))
    return tuple(ans)


def oracle(v, x):
    # Different construction: count paths of an ideal table with lazy fair coins.
    i = (v+x) % 9
    for a in range(2):
        j = (i+1+a) % 9
        yield ((i, a), (j, 1), (i, a)), 8
        for c in range(2):
            yield ((i, a), (j, 0), ((j+3) % 9, c)), 4


def upgrades(left, right, masks):
    total = 0
    changes = Counter()
    for a, h in masks:
        for forced, other, i in product(range(2), range(2), range(2)):
            x = forced << i | other << (1-i)
            data = [0, 0]
            data[1-forced] = 1 << i
            old = records(a, h, *data)
            new = records(a, h, 0, 0)
            delta = (old[0] ^ new[0], old[1] ^ new[1])
            check(delta, tuple(data), "exact toggled record")
            check(trace(left, right, x, old), trace(left, right, x, new), "frozen old trace")
            sibling = x ^ (1 << i)
            before = trace(left, right, sibling, old)
            after = trace(left, right, sibling, new)
            check((before[-1], after[-1]), (1 << i, 0), "sibling rejection and acceptance")
            check(before[3] ^ after[3], 1 << i, "sibling selected change")
            check(after[3], a ^ (h & encode(left, sibling)), "sibling certificate")
            changes[delta] += 1
            total += 1
    check(changes, {(1, 0): 8192, (2, 0): 8192, (0, 1): 8192, (0, 2): 8192},
          "upgrade directions")
    return total


def privacy():
    pairs = [(1, 1), (2, 2)] + [p for p in product((1, 2, 3), repeat=2)
                               if p not in ((1, 1), (2, 2))]
    left, right = zip(*pairs)
    code, offsets, slopes = spaces(left, right)
    check((len(code), len(offsets), len(slopes)), (16, 128, 32), "mask dimensions")
    check(min(v.bit_count() for v in code if v & 3), 4, "radius three")
    masks = tuple(product(offsets, slopes))
    laws = entries = 0
    for x, d0, d1 in product(range(4), repeat=3):
        selected = (d0 & ~x) | (d1 & x)
        hist = Counter()
        for a, h in masks:
            pair = records(a, h, d0, d1)
            full = trace(left, right, x, pair)
            v = full[3]
            check(full[-1], selected, "selector output")
            hist[full, transcript(pair, x, full[1], v)] += 1
        want = Counter()
        for v in range(512):
            if decode(right, v) != selected:
                continue
            sx = encode(left, x)
            partial = tuple(decode(right[:i], v) for i in range(1, 10))
            expected = (x, sx, (v & ~sx, v & sx), v, partial, selected)
            for answers, count in oracle(v, x):
                want[expected, answers] += count
        check(hist, want, "entire adaptive law, including repeats")
        check(Counter(hist.values()), {4: 512, 8: 256}, "transcript multiplicities")
        laws += 1
        entries += len(hist)
    return laws, entries, upgrades(left, right, masks)


def shares():
    # Two independent zero-sum tuples of length three, one selected record.
    for selected, hidden in product((0, 1), repeat=2):
        for i, j in combinations(range(3), 2):
            law = Counter()
            for a, b, c, d in product(range(2), repeat=4):
                shown = (a ^ b ^ selected, a, b)
                other = (c ^ d ^ hidden, c, d)
                law[shown, other[i], other[j]] += 1
                toggled = (c ^ d ^ (1-hidden), c, d)
                check(tuple(x ^ y for x, y in zip(toggled, other, strict=True)), (1, 0, 0),
                      "prescribed XOR change")
            check(law, Counter((s, u, v) for s in product(range(2), repeat=3)
                               if sum(s) % 2 == selected for u, v in product(range(2), repeat=2)),
                  "partial hidden tuple")


def data_checks():
    """Numerical witnesses for tools/mutate, with independent first obligations."""
    raw = square_test(False)
    shifted = square_test(True)
    guards = masks()
    weights = packing()
    tensor_profile = tuple((sum(n for (j, _), n in weights.items() if j == i),
                            min(w for j, w in weights if j == i)) for i in (6, 7, 8))
    witness = {
        "field": field_test(),
        "diagonal": raw[-1],
        "cross": shifted[2],
        "binary": envelope(3, 2, True),
        "odd": envelope(3, 2, False),
        "guard": (guards[2, 1, True], guards[2, 1, False], guards[2, 0, True]),
        "rank": tuple(frame()[i] for i in range(5)),
        "tensor": tensor_profile,
        "grid": (len(weights), sum(w*n for (_, w), n in weights.items())),
        "leaks": relative(),
        "laws": privacy(),
    }
    obligations = {
        "field": lambda w: w["field"] == (27, 54, 54, 108),
        "diagonal": lambda w: w["diagonal"] == (6635520, 165888, -3981312, -5308416, 2820096),
        "cross": lambda w: w["cross"] == (11943936, -2985984, -5971968, -2985984, -5971968),
        "binary": lambda w: w["binary"] == 2**768*3**16,
        "odd": lambda w: w["odd"] == 2**2304*3**16,
        "guard": lambda w: w["guard"] == (72, 72, 24),
        "rank": lambda w: w["rank"] == (1, 8, 35, 120, 92),
        "tensor": lambda w: w["tensor"] == ((22272, 96), (13824, 112), (25344, 128)),
        "grid": lambda w: w["grid"] == (59, 11292672),
        "leaks": lambda w: w["leaks"] == tuple(m for m in range(128)
                                             if m & 21 == 21 or m & 42 == 42),
        "laws": lambda w: w["laws"] == (64, 49152, 32768),
    }
    edits = (
        ("omit double collision", "field", (27, 54, 54, 0)),
        ("remove diagonal", "diagonal", (6635520, 0, -3981312, -5308416, 2820096)),
        ("unshift prefix", "cross", raw[2]),
        ("wrong binary degree charge", "binary", envelope(2, 2, True)),
        ("shift odd field", "odd", envelope(3, 2, True)),
        ("all instead of first", "guard", (144, 0, 24)),
        ("discard singleton direction", "rank", (1, 8, 35, 212, 0)),
        ("square instead of tensor", "tensor", ((22272, 96), (13824, 112), (25344, 64))),
        ("drop one ordered product", "grid", (59, 11292671)),
        ("absolute distance", "leaks", (64,)),
        ("collapse adaptive paths", "laws", (64, 64, 32768)),
        ("skip siblings", "laws", (64, 49152, 0)),
    )
    damaged = {}
    for label, key, value in edits:
        item = deepcopy(witness)
        item[key] = value
        damaged[label] = (key, item)
    return witness, obligations, damaged


def main():
    growth()
    sharpness()
    shares()
    witness, obligations, damaged = data_checks()
    for name, predicate in obligations.items():
        check(predicate(witness), True, name)
    for label, (expected, item) in damaged.items():
        check([name for name, predicate in obligations.items() if not predicate(item)],
              [expected], label)
    print("63X field", witness["field"], "diagonal", witness["diagonal"])
    print("guard", witness["guard"], "rank", witness["rank"], "packed", witness["tensor"])
    print("laws, transcript keys, sibling upgrades", witness["laws"], "controls", len(damaged))


if __name__ == "__main__":
    main()
