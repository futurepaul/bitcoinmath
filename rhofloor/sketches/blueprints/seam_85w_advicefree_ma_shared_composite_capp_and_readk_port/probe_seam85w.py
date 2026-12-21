"""Finite exact replays for Seam 85W. No asymptotic inference from samples."""

from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from operator import xor


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def bits(x, width):
    return tuple((x >> j) & 1 for j in range(width))


def mul(a, b):
    # GF(16) in basis 1, r, r^2, r^3 with r^4 = r + 1.
    value = 0
    for _ in range(4):
        value ^= a * (b & 1)
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return value


def evaluate(x, coeffs):
    value = 0
    for a in reversed(coeffs):
        value = a ^ mul(value, x)
    return value


def first_separator(table):
    for t in range(16):
        labels = tuple(evaluate(t, row) for row in table)
        if len(set(labels)) == len(table):
            return t, labels
    raise RuntimeError("no separator")


def padding():
    out = []
    for a in (Q(1, 5), Q(1, 2), Q(5, 6)):
        for b in (2, 3):
            limit = Q(b) / (b - a)
            for lam in (limit - Q(1, 100), limit, limit + Q(1, 100)):
                out.append((lam * (b - a) < b, lam * (b - a) == b))
    return tuple(out)


def selectors():
    missed = 0
    for tests in product(range(16), repeat=3):
        missed += any(all((s & a).bit_count() % 2 == 0 for a in tests)
                      for s in range(1, 16))
    # Distinct quadratic differences exhaust the possible two-root obstruction.
    roots = [0, 0, 0, 0]
    for a, b in product(range(16), repeat=2):
        roots[sum(evaluate(x, (a, b, 1)) == 0 for x in range(16))] += 1
    return (missed, *roots)


def table_check():
    # Forall u Exists v. (x AND u) OR v, arithmetized before reductions.
    def initial(x, u, v):
        return 1 ^ mul(1 ^ mul(x, u), 1 ^ v)

    def eliminated(x, u):
        return 1 ^ mul(1 ^ initial(x, u, 0), 1 ^ initial(x, u, 1))

    def reduced(x, u):
        return mul(1 ^ x, eliminated(0, u)) ^ mul(x, eliminated(1, u))

    counts = [0, 0, 0, 0]
    for x in range(16):
        counts[0] += mul(reduced(x, 0), reduced(x, 1))
        for u in range(16):
            counts[1] += reduced(x, u)
            a, b = initial(x, u, 0), initial(x, u, 1)
            for v in range(16):
                exact = initial(x, u, v)
                counts[2] += exact == (a ^ mul(v, a ^ b))
                # A false linear reply, with changed endpoint zero.
                counts[3] += exact == (a ^ 1 ^ mul(v, a ^ b ^ 1))
    return tuple(counts)


def compare_hash(z, cut, width):
    # Explicit Walsh sum for every prefix, no approximate real arithmetic.
    if cut < 0:
        return 1
    if cut >= 1 << width:
        return 0

    def eq(i):
        delta = (z ^ cut) >> i
        n = 1 << (width - i)
        return sum((-1) ** ((mask & delta).bit_count()) for mask in range(n)) // n

    return eq(0) + sum(((z >> i) & 1) * (1 - ((cut >> i) & 1)) * eq(i + 1)
                       for i in range(width))


def masked_counts():
    # Seven exceptional threshold outputs sharing one batch slope.
    result = []
    for outside in range(8):
        def exceptional(x):
            return tuple(int(x.bit_count() + ((i ^ outside) % 4) >= i)
                         for i in range(7))

        patterns = sorted(set(map(exceptional, range(16))))
        t, labels = first_separator(patterns)
        total = 0
        for i, pattern in enumerate(patterns):
            cut = 9 - sum(a * b for a, b in zip(pattern, (2, -3, 4, 2, -1, 3, 1)))
            for x in range(16):
                h = exceptional(x)
                match = prod(1 ^ b for b in bits(evaluate(t, h) ^ labels[i], 4))
                vote = 4 * ((sum(h) + (x & 3)) % 6 == 0) + 3 * (x > outside)
                total += match * compare_hash(vote, cut, 5)
        result.append((len(patterns), total))
    return tuple(result)


def direct_counts():
    result = []
    for y in range(8):
        entries = []
        accepted = 0
        for x in range(16):
            weight = sum(bits(x, 4))
            h = [int(weight >= i - ((i ^ y) & 3)) for i in range(7)]
            entries.append(tuple(h))
            a, b, c, d, e, f, g = h
            total = 2*a - 3*b + 4*c + 2*d - e + 3*f + g
            total += 4 * ((sum(h) + x % 4) in (0, 6)) + 3 * (y < x)
            accepted += total >= 9
        result.append((len(set(entries)), accepted))
    return tuple(result)


def distances():
    # Distances after all signed rows, classified by support difference.
    columns = []
    for x in range(16):
        columns.append(tuple(int(2*(x & y).bit_count() >= x.bit_count())
                             for y in range(16)))
    return tuple(min(sum(a != b for a, b in zip(columns[x], columns[y]))
                     for x, y in combinations(range(16), 2) if (x ^ y).bit_count() == d)
                 for d in range(1, 5))


def carried(columns):
    q, r = zip(*(divmod(a, 8) for a in columns + (0,)))
    base = [r[i] + q[i - 1] for i in range(len(q))]
    correction = [reduce(xor, (int(base[j] >= 8) * prod(x == 7 for x in base[j+1:i+1])
                               for j in range(i+1)), 0) for i in range(len(q))]
    return sum(((a + correction[i-1]) % 8) << (3*i) for i, a in enumerate(base))


def carry_replay():
    ok = 0
    for cols in product(range(15), repeat=3):
        ok += carried(cols) == cols[0] + 8*cols[1] + 64*cols[2]
    return ok, carried((14, 14, 6, 7, 7, 7)), carried((11, 7, 7, 7, 7, 7))


def residue_lift():
    digits = phases = lifted = 0
    for w in range(128):
        z = sum((comb(w, 1 << j) % 2) << j for j in range(7))
        digits += z == w
        # Repeated slots in MOD six produce all three cubic phases.
        phase = reduce(xor, (a * int((2*w + 2*((3-j) % 3)) % 6 == 0)
                             for j, a in enumerate((1, 6, 7))))
        acc = 1
        for _ in range(w):
            acc = mul(acc, 6)
        phases += phase == acc
        for p in range(1, 8):
            lifted += sum((-2)**(j-1)*comb(w, j) for j in range(1, p+2)) % (2 << p) == w % 2
    return digits, phases, lifted


def tensor():
    # Evaluate polynomial coefficient arrays through degree three.
    def polynomial(*factors):
        out = [1, 0, 0, 0]
        for row in factors:
            out = [sum(out[i-j]*row[j] for j in range(min(len(row), i+1)))
                   for i in range(4)]
        return out

    x, y, z = (2, -3, 5, 1), (3, 7, -1, 4), (-2, 1, 3, -6)
    a, b, c = (v[0] for v in (x, y, z))
    terms = [polynomial((0, 1), (a, i), (b, j), (c, k))
             for i, j, k in zip(x[1:], y[1:], z[1:])]
    neg = polynomial(*((v[0], 0, sum(v[1:])) for v in (x, y, z)))
    pos = polynomial((1, -3), (a,), (b,), (c, 0, 0, 9))
    return tuple(sum(t[i] for t in terms) - neg[i] + pos[i] for i in range(4))


def truth(x):
    i, j, k = bits(x, 3)
    g = (i | j) & (k | (1 ^ i))
    h = (j & (1 ^ k)) | ((1 ^ j) & i)
    return g & h, g, h


BIAS = (Q(1, 3), Q(2, 5), Q(3, 7))


def probability(x):
    return prod(p if b else 1-p for p, b in zip(BIAS, bits(x, 3)))


def masses(x):
    return tuple(1-p if b else p for p, b in zip(BIAS, bits(x, 3)))


def directed():
    out = []
    for i in range(3):
        charges = [sum(m * abs(truth(x)[i] - truth(x ^ (1 << j))[i])
                       for j, m in enumerate(masses(x))) for x in range(8)]
        out.extend(sum(probability(x) * charges[x] for x in range(8)
                       if truth(x)[i] == b) for b in (0, 1))
        out.append(sum(probability(x) * charges[x]**8 for x in range(8)))
    return tuple(out)


def edge_reference():
    out = []
    for i in range(3):
        charge = [Q(0)] * 8
        one = Q(0)
        for a, b in combinations(range(8), 2):
            if (a ^ b).bit_count() == 1 and truth(a)[i] != truth(b)[i]:
                left, right = probability(a), probability(b)
                cost = left*right/(left+right)
                charge[a] += cost/left
                charge[b] += cost/right
                one += cost
        out.extend((one, one, sum(probability(x)*charge[x]**8 for x in range(8))))
    return tuple(out)


def refresh():
    # D and R for two overlapping bottoms with signed weights.
    u = Q(1, 3)
    def dist(x, y):
        a, b = truth(x), truth(y)
        return Q(2*abs(a[0]-b[0]) + abs(a[1]-b[1]), 12)

    ds, rs = [], []
    for x in range(8):
        row = [prod((u*m if b else 1-u*m) for b, m in zip(bits(x ^ y, 3), masses(x)))
               for y in range(8)]
        require(sum(row) == 1, "transition")
        ds.append(2*sum(m * dist(x, x ^ (1 << j)) for j, m in enumerate(masses(x))))
        rs.append(sum(row[y]*dist(x, y) for y in range(8)))
        for mask in range(8):
            def centered(y):
                return prod(Q(b)-p for j, (p, b) in enumerate(zip(BIAS, bits(y, 3)))
                            if mask & (1 << j))
            require(sum(row[y]*centered(y) for y in range(8)) ==
                    centered(x)*(1-u)**mask.bit_count(), "refresh spectrum")
    ans = []
    for power in (1, 2, 8):
        a, b = (sum(probability(x)*v[x]**power for x in range(8)) for v in (ds, rs))
        require(b <= u**power*a, "moment transfer")
        ans.extend((a, b))
    return tuple(ans)


def floor_plus(square, extra):
    low = isqrt(square.numerator // square.denominator)
    return 2 + low + int(square >= (low + 1 - extra)**2)


def rounding():
    # Straddle integer boundaries on both sides using rational square inputs.
    out = []
    for i in range(5):
        for step in range(-2, 3):
            root = abs(i + Q(step, 100))
            out.append(floor_plus(root**2, Q(1, 100)))
    return tuple(out)


def ceilq(a):
    return -(-a.numerator // a.denominator)


def clog(a):
    return (ceilq(a) - 1).bit_length()


def budgets():
    out = []
    for delta, eps in ((Q(1, 2), Q(1, 4)), (Q(2, 3), Q(1, 8)), (Q(7, 8), Q(1, 7))):
        e = eps/1000
        m = ceilq(64/delta)
        r = 10*clog(1/e)
        K = m*r
        u = e/(300*K)
        d = ceilq(clog(100*K/e)/u)
        # Integrate the power tail, using pi < 22/7.
        bound = m*delta/(2*(2*r-1))*(Q(88, 7)/(m*delta))**(2*r)
        require(bound < e, "kernel tail")
        require(4*K*(12*u + 2*e/(100*K)) < e, "evolution error")
        out.append((m, r, d))
    # Small Taylor instances, geometric majorant for the factorial tail.
    for size in (1, 2, 8):
        tau = Q(1, 10**7*size)
        j = 32*size + 4*clog(1/tau) + 1
        require(Q(2*(3*size)**j, factorial(j)) <= tau, "Taylor remainder")
    return tuple(out)


def indicator_extrema():
    # Lower and upper tests at extremal values allowed by one-sided errors.
    e = Q(1, 1000)
    count = 0
    for a, b, near_a, near_b in product(range(2), repeat=4):
        def values(bit, near, upper):
            if near:
                return 1 if upper else 0
            return (1 if bit else e) if upper else ((1-e) if bit else 0)
        def pair(up):
            return sum(values(a ^ i, near_a, up)*values(b ^ (1-i), near_b, up)
                       for i in range(2))
        lo, hi = pair(False) - 44*e, pair(True) + 44*e
        count += lo <= (a ^ b) <= hi and hi-lo <= 100*e + 2*(near_a+near_b)
    return count


def comparison():
    return (sum(compare_hash(z, c, 5) == int(z >= c)
                for z in range(32) for c in range(-1, 34)),)


def kernel():
    # Squared Fourier multiplier at m=4, r=3 as a sorted autocorrelation.
    a = [1]
    for _ in range(3):
        a = [sum(a[j] for j in range(len(a)) if 0 <= i-j < 4)
             for i in range(len(a) + 3)]
    return tuple(sum(x*y for x, y in zip(a, a[i:])) for i in range(len(a)))


def projection():
    # A two-literal AND in series with an extra return edge.
    # Circulation projection sends all coordinates to their weighted mean.
    results = []
    for left, right in product(range(2), repeat=2):
        v = (Q(0), Q(0), Q(1))
        total = [Q(0)]*3
        for _ in range(28):
            total = [x+y for x, y in zip(total, v)]
            reflection = (v[0]+v[1]+2*v[2])/2
            v = tuple((2*b-1)*(reflection-x) for x, b in zip(v, (left, right, 1)))
        a, b, c = (t/28 for t in total)
        score = (a*a + b*b)/2 + c*c
        require(score >= Q(1, 2) if left and right else score <= Q(1, 256), "flow gap")
        results.append(score)
    return tuple(results)


def moment_constants():
    # beta > 2/7 and beta - 1/8 > 1/7, all exponents cleared.
    out = []
    for k in (1, 2, 5, 64):
        m = (4096*k)**7
        star = 256*(4096*k)**5
        require((64*k)**56 < m**9, "absorption")
        require(256**7 * m**5 <= star**7, "moment constant")
        out.append((8*k*star)**40)
    return tuple(out)


def data_checks():
    unit = (8*256*4096**5)**40
    # Each tuple is a separate certificate. Recompute the reference independently
    # or use the enumerated counts from a fixed finite domain.
    tests = {
        "strict_padding": (padding(), ((True, False), (False, True), (False, False))*6),
        "isolation": (selectors(), (4096, 120, 16, 120, 0)),
        "sum_check": (table_check(), (16, 256, 4096, 256)),
        "pattern_mask": (masked_counts(), direct_counts()),
        "columns": (distances(), (3, 3, 5, 5)),
        "carry": (carry_replay(), (15**3, 8**6-2, 8**6+3)),
        "digit_phase_lift": (residue_lift(), (128, 128, 896)),
        "walsh": (comparison(), (32*35,)),
        "tensor": (tensor(), (0, 0, 0, 54 + 44 + 18 - 40)),
        "directed_edges": (directed(), edge_reference()),
        "resampling": (refresh(), (
            Q(3842, 11025), Q(1651, 33075), Q(3439, 22050), Q(2343977, 750141000),
            Q(3180124034644231, 270163281150000000),
            Q(2587505397532666619800007, 1595222367231850089397056000000000))),
        "read_discount": (moment_constants(), tuple(unit*j**240 for j in (1, 2, 5, 64))),
        "outward_floor": (rounding(), (2,)*6 + (3,)*5 + (4,)*5 + (5,)*5 + (6,)*4),
        "kernel": (kernel(), (580, 546, 456, 336, 216, 120, 56, 21, 6, 1)),
        "series_flow": (projection(), (Q(0), Q(1, 392), Q(1, 392), Q(1, 2))),
        "tolerances": (budgets(), ((128, 120, 608256000000),
                                   (96, 130, 1018368000000), (74, 130, 666666000000))),
        "endpoints": ((indicator_extrema(),), (16,)),
    }
    witness = {key: pair[0] for key, pair in tests.items()}
    obligations = {key: (lambda w, k=key: w[k] == tests[k][1]) for key in tests}
    changes = {
        "allow_equality": ("strict_padding", 1, (True, True)),
        "unseen_family": ("isolation", 0, 4095),
        "two_bad_roots": ("sum_check", 3, 512),
        "missing_pattern": ("pattern_mask", 0, (1, 5)),
        "merged_buckets": ("columns", 0, 0),
        "lost_propagation": ("carry", 2, 3),
        "wrong_cubic_phase": ("digit_phase_lift", 1, 42),
        "short_lift": ("digit_phase_lift", 2, 895),
        "dropped_equality": ("walsh", 0, 1088),
        "extra_coefficient": ("tensor", 2, 1),
        "one_endpoint": ("directed_edges", 0, Q(0)),
        "wrong_moment": ("directed_edges", 2, Q(1)),
        "missing_half": ("resampling", 1, Q(3302, 33075)),
        "missing_k": ("read_discount", 1, unit*2**200),
        "downward_round": ("outward_floor", 6, 2),
        "wrong_kernel_mass": ("kernel", 0, 576),
        "drop_return_edge": ("series_flow", 3, Q(0)),
        "floor_m": ("tolerances", 2, (73, 130, 666666000000)),
        "zero_tie": ("endpoints", 0, 15),
    }
    broken = {}
    for name, (key, pos, value) in changes.items():
        items = list(witness[key])
        items[pos] = value
        broken[name] = (key, {**witness, key: tuple(items)})
    return witness, obligations, broken


def main():
    witness, checks, cases = data_checks()
    for name, predicate in checks.items():
        require(predicate(witness), name)
    for label, (expected, altered) in cases.items():
        failed = [key for key, test in checks.items() if not test(altered)]
        require(failed == [expected], label)
    print("85W", len(checks), "certificates", len(cases), "targeted checks")
    print("isolation", witness["isolation"], "carry", witness["carry"],
          "kernel", witness["kernel"], "PASS")


if __name__ == "__main__":
    main()
