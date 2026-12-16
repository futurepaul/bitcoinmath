"""Finite checks for the two seams. Run with assertions and the report's resource limits."""

import itertools
import math
import os
from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import xor


def parity(x):
    return x.bit_count() & 1


def linear(cols, x):
    out = 0
    while x:
        low = x & -x
        out ^= cols[low.bit_length() - 1]
        x -= low
    return out


def pivots(cols):
    rows = {}
    ker = []
    for i, col in enumerate(cols):
        e = 1 << i
        while col:
            j = col.bit_length() - 1
            if j not in rows:
                rows[j] = col, e
                break
            v, change = rows[j]
            col ^= v
            e ^= change
        if not col:
            ker.append(e)
    return rows, ker


def invert(cols, y):
    rows, _ = pivots(cols)
    x = 0
    while y:
        v, change = rows[y.bit_length() - 1]
        x ^= change
        y ^= v
    return x


def rank(cols):
    return len(pivots(cols)[0])


def span(cols):
    values = [0]
    for c in cols:
        values += [x ^ c for x in values]
    return values


def bitsets(n, k):
    for c in itertools.combinations(range(n), k):
        yield sum(1 << i for i in c)


def multiply(x, y, modulus):
    top = modulus.bit_length() - 1
    ans = 0
    while y:
        if y & 1:
            ans ^= x
        y >>= 1
        x <<= 1
        if x >> top:
            x ^= modulus
    return ans


def power(x, n, mod):
    result = 1
    while n:
        if n & 1:
            result = multiply(result, x, mod)
        x = multiply(x, x, mod)
        n >>= 1
    return result


def trace(x, mod):
    t = 0
    for _ in range(mod.bit_length() - 1):
        t ^= x
        x = multiply(x, x, mod)
    assert t in (0, 1)
    return t


def test_table():
    def unpack(x, w, count):
        return [(x >> (w * i)) & ((1 << w) - 1) for i in range(count)]
    w = 2
    distinct = sum(len(set(unpack(x, 2*w, 1 << w))) == 1 << w for x in range(65536))
    assert distinct == 16 * 15 * 14 * 13
    m = 4
    checks = 0
    for x in range(1 << (4 + 2*m)):
        addr = unpack(x >> 4, m, 2)
        j = parity(addr[0]) + 2 * parity(addr[1])
        leaves = unpack(x, 1, 4)
        for word in addr:
            leaves = [leaves[i + parity(word)] for i in range(0, len(leaves), 2)]
        assert leaves == [(x >> j) & 1]
        checks += 1
    print("tables", distinct, "distinct lists,", checks, "Andreev mux checks")


def test_frontier():
    # Onto relaxation after forgetting one consistency check.
    for n in range(1, 10):
        real = {x | (parity(x) << n) for x in range(1 << n)}
        loose = {x | (bit << n) for x in range(1 << n) for bit in (0, 1)}
        assert len(real) * 2 == len(loose) == 2 << n
        # Count prefix witnesses across both *consistent* affine branches.
        pref = 0
        for j in range(n + 1):
            prefixmask = (2 << j) - 1
            count = [sum((y & prefixmask) == (pref | (b << j)) for y in real)
                     for b in (0, 1)]
            pref |= (count[1] < count[0]) << j
        assert pref not in real

    # The first six columns generate an orthogonal array of strength three.
    r = 6
    n = 2*r
    m = n + 1
    forms = [32 ^ i for i in [0, 1, 2, 4, 8, 16, 3, 5, 7, 9, 11, 13, 15]]
    cols = [sum(((f >> i) & 1) << j for j, f in enumerate(forms)) for i in range(r)]
    assert rank(cols) == r
    for i in range(m):
        if rank(cols + [1 << i]) > len(cols):
            cols.append(1 << i)
    assert len(cols) == m
    for i in range(r, m):
        cols[i] ^= cols[5] ^ cols[i % 5]
    assert rank(cols) == m

    def hidden(x):
        a, b = x >> r, x & 63
        v = int(a & 7 == 7)
        return b | ((a & b) << r) | (v << n)

    image = {linear(cols, hidden(x)) for x in range(1 << n)}
    tests = 0
    for mask in bitsets(m, 3):
        assert len({y & mask for y in image}) == 8
        tests += 1
    assert rank(image) == m and 0 in image
    rare = ((1 << r) - 1) << r
    survivors = [x for x in range(1 << n) if hidden(x) & rare == rare]
    assert survivors == [(1 << n) - 1]
    target = linear(cols, rare)
    assert invert(cols, target) == rare and target not in image
    print("frontiers", tests, "full triples, affine rank", m, "image", len(image),
          "rare fiber", len(survivors), "hole", hex(target))


def test_matching():
    # I has two marks. Count the exact Vandermonde-evaluation transcript weights.
    q = 8
    a = (0, 1)
    g = f = successes = total = 0
    for r in itertools.product(range(q), repeat=2):
        if r[0] >> 1 == r[1] >> 1:
            continue
        g += 1
        for u in itertools.product(range(q), repeat=2):
            if u[0] == u[1] or set(u).intersection(a):
                continue
            f += 1
            for v in itertools.product(range(q), repeat=2):
                total += 1
                successes += max(v) < q // 2
    assert (g, f, total, successes) == (48, 1440, 92160, 23040)
    assert Fraction(successes, q**6) == Fraction(6, 8)*Fraction(6*5, 8**2)/4
    # Two independent polynomials of degree <4 over F8. Test every relevant control set.
    mod = 0b1011
    charts = 0
    for controls in itertools.combinations(range(q), 4):
        coords = [sum(multiply(1 << b, power(x, j, mod), mod) << (3*i)
                      for i, x in enumerate(controls)) for j in range(4) for b in range(3)]
        assert rank(coords) == 12
        charts += 1
    widths = 0
    for n in (1024, 4096, 65536, 10**6, 10**9):
        for s in (n, n*n, n**3):
            def budget(t):
                return t*(2*n+t+1)+n+t+1
            A = budget(s) + budget(n) + 1
            d = (32*A - 1).bit_length()
            count = 1 << d
            assert 32*A <= count < 64*A and 2*count <= max(128*A, 4096*n*n)
            assert 32*count*count < 1 << min(n//2, 512)
            widths += 1
    print("matching", successes, "/", q**6, "good-control constant-mask paths,",
          charts, "Vandermonde charts,", widths, "budgets")


def raw_chart(a, b, mod):
    def ev(x):
        return multiply(a, x, mod) ^ multiply(b, multiply(x, x, mod), mod)
    return [ev(1 << j) for j in range(mod.bit_length() - 1)]


def repair(cols):
    n = len(cols)
    _, ker = pivots(cols)
    if not ker:
        return cols
    if len(ker) == n:
        return [1 << j for j in range(n)]
    assert len(ker) == 1
    i = (ker[0] & -ker[0]).bit_length() - 1
    j = next(j for j in range(n) if rank(cols + [1 << j]) == n)
    out = cols.copy()
    out[i] ^= 1 << j
    assert rank(out) == n
    return out


def interleave(x):
    return sum(1 << (3*i) for i in range(x.bit_length()) if (x >> i) & 1)


def split(y, h):
    return tuple(sum(((y >> (3*i+j)) & 1) << i for i in range(h)) for j in range(3))


def cyclo(n):
    return (1 << n) | (1 << (n // 2)) | 1


def test_hyperplane():
    # H_z = {(a,za,b)}. The flat theta+U is completely outside K.
    h = 6
    m = 3*h
    field = cyclo(m)
    subfield = cyclo(h)
    flat = [2 ^ interleave(i) for i in range(16)]
    charts = 0
    checksets = []
    for z in range(1 << h):
        ez = interleave(z)
        basis = [(1 << (3*i)) ^ multiply(ez, 2 << (3*i), field) for i in range(h)]
        basis += [4 << (3*i) for i in range(h)]
        assert rank(basis) == 2*h
        for x in flat:
            xx = multiply(x, x, field)
            points = [multiply(c, t, field) for c in basis for t in (x, xx)]
            assert rank(points) == m
            charts += 1
        def syndrome(x):
            a, b, _ = split(x, h)
            return b ^ multiply(a, z, subfield)
        checks = [syndrome(1 << j) for j in range(m)]
        assert all(linear(checks, v) == 0 for v in basis)
        checksets.append(set(span([sum(((c >> i) & 1) << j
                                       for j, c in enumerate(checks)) for i in range(h)])) - {0})
        for a, b in zip(basis, reversed(basis)):
            raw = raw_chart(a, b, field)
            ys = [linear(raw, x) for x in flat]
            assert len({syndrome(y) for y in ys}) == 1
    assert len(set.union(*checksets)) == (1 << h)*((1 << h)-1)
    print("hyperplanes", charts, "full-rank point marginals,",
          len(set.union(*checksets)), "disjoint nonzero dual characters")


def test_missed_flat():
    # Three shifted copies. All possible mark images are checked for selected actual charts.
    h = 18
    m = 3*h
    mod = cyclo(m)
    u0 = 2
    w = 12
    d = 13
    flat = [u0 ^ interleave(i) for i in range(1 << d)]
    samples = []
    for i, j in itertools.product(range(3), repeat=2):
        gamma = 1 ^ (2 << (3*i)) ^ (4 << (3*j))
        # Solve for alpha=gamma*a, beta=gamma*b setting all available triple syndromes.
        basis = [multiply(gamma, 1 << (3*t), mod) for t in range(h)]
        def syndrome(y):
            a, b, c = split(y, h)
            run = h//2-max(i, j)
            def shorten(v):
                mask = (1 << run)-1
                return (v & mask) | (((v >> (h//2)) & mask) << run)
            return shorten(a ^ (b >> i)) | (shorten(a ^ (c >> j)) << h)
        assert not any(syndrome(v) for v in basis)
        sy = [syndrome(multiply(c, t, mod)) for t in (u0, 4) for c in basis]
        size = h-2*max(i, j)
        assert rank(sy) == 2*size
        for s in range(1, 128):
            target = ((1 << size) - 1) | ((s & ((1 << size)-1)) << h)
            ab = invert(sy, target)
            a, b = linear(basis, ab & ((1 << h)-1)), linear(basis, ab >> h)
            if a and b:
                break
        assert a and b
        raw = raw_chart(a, b, mod)
        fixed = repair(raw)
        assert rank(raw) == m-1 and rank(fixed) == m
        assert syndrome(linear(raw, u0)) == target
        weights = [(linear(raw, x).bit_count(), linear(fixed, x).bit_count()) for x in flat]
        assert all(x >= size and abs(x-y) <= 1 and y > w for x, y in weights)
        samples.append((min(x for x, _ in weights), min(y for _, y in weights)))
    print("shifted triples", len(samples), "repaired charts,", len(samples)*len(flat),
          "point checks, worst minima", tuple(map(min, zip(*samples))))


def test_padding():
    # One bit for every allowed local pattern. Compare exact counts on all examples.
    families = [
        (3, [[1, 2, 3], [-1, 2, -3], [1, -2, 3]]),
        (3, [[1], [-1], [2, 3]]),
        (4, [[1, 2], [-2, 3], [2, -3, 4], [1, -4]]),
    ]
    counts = []
    for n, clauses in families:
        def sat(c, x):
            return any(((x >> (abs(lit)-1)) & 1) == int(lit > 0) for lit in c)
        blocks = []
        for c in clauses + [[i, -i] for i in range(1, n+1)]:
            mask = sum(1 << j for j in {abs(lit)-1 for lit in c})
            blocks.append([(mask, y) for y in range(1 << n) if y & ~mask == 0 and sat(c, y)])
        actual = sum(all(sat(c, x) for c in clauses) for x in range(1 << n))
        solutions = 0
        for chosen in itertools.product(*blocks):
            word = reduce(int.__or__, (y for _, y in chosen))
            if all(word & mask == y for mask, y in chosen):
                solutions += 1
        assert actual == solutions
        counts.append(actual)
    print("parsimonious minimum-layer encoding", counts)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n)+1))


def parameters(n):
    r = 3*(n-1).bit_length()
    m = n-r-2
    if m < 32:
        raise ValueError("Width below the range of this finite parameter test")
    # Largest prime R satisfying (2R)^5 <= m^2.
    R = math.isqrt(m)
    while (2*R)**5 > m*m or not prime(R):
        R -= 1
    p = (m+R-1)//R
    while not prime(p):
        p += 1
    t = math.isqrt(2*R-1)+1
    H = t + (R-2+t)//t
    threshold = (p+t-1)//t + 4*R
    k = H*p+(R-H)*threshold+1
    assert t*(H-t) >= R-1 and H < R and threshold < p and k < m
    # Check the polynomial-method coefficient for H rich indices.
    low, extra = divmod(R-1, t)
    exps = [i+low+int(i >= t-extra) for i in range(t)]
    assert max(exps) < H and sum(exps) == R-1+t*(t-1)//2
    disc = math.prod(b-a for a, b in itertools.combinations(exps, 2)) % R
    assert disc != 0
    return r, m, R, p, t, H, threshold, k


def color_dp(bits, R, t):
    # In the prime subfield every nonempty power is the identity.
    # Store subset-sum parity vectors as cyclic bitsets.
    levels = [1] + [0]*t
    mask = (1 << R)-1
    for i in range(R):
        if bits >> i & 1:
            for j in range(t, 0, -1):
                v = levels[j-1]
                levels[j] ^= ((v << i) & mask) ^ (v >> (R-i))
    return parity(levels[t] & bits)


def header(i, n):
    assert 0 <= i < n
    return sum(7 << (3*j) for j in range((n-1).bit_length()) if i >> j & 1)


def perm_subfield(x, n, params):
    # Full on this test domain. Header and target are unrestricted.
    r, m, R, p, t, _, _, _ = params
    hd = x & ((1 << r)-1)
    idx = sum(int(((hd >> (3*j)) & 7).bit_count() >= 2) << j for j in range(r//3))
    if idx >= n:
        return x
    diff = hd ^ header(idx, n)
    if diff and (idx >= r or diff != 1 << idx):
        return x
    data = x >> r
    if idx >= r:
        q = idx - r
        data = (data & ((1 << q)-1)) | ((data >> (q+1)) << q)
    data &= (1 << m)-1
    # Read the actual field blocks, including the padded tail, in little-endian radix.
    blocks = data.to_bytes((p*R+7)//8, 'little')
    bits = 0
    for j in range(R):
        v = int.from_bytes(blocks[j*p//8:((j+1)*p+7)//8], 'little') >> (j*p % 8)
        v &= (1 << p)-1
        assert v in (0, 1)
        bits |= v << j
    return x ^ (color_dp(bits, R, t) << idx)


def test_uniform():
    n = 509*65537+77
    params = parameters(n)
    r, m, R, p, t, H, threshold, k = params
    assert m == p*R and p % 2 == 1
    bound = n-1 + m-k + (m+1)//2
    assert 3*bound > 7*n
    yes = next(((1 << t)-1) << a for a in range(R-t+1) if color_dp(((1 << t)-1) << a, R, t))
    pattern = sum(1 << (i*p) for i in range(R) if (yes >> i) & 1)
    for i in (0, r-1, r, n//2, n-1):
        for value in (0, 1):
            z = pattern if value else 0
            if i >= r:
                q = i-r
                z = (z & ((1 << q)-1)) | ((z >> q) << (q+1))
            x = (z << r) | header(i, n)
            y = perm_subfield(x, n, params)
            assert y == x ^ (value << i)
            assert perm_subfield(y, n, params) == x
            unused = n-1-int(i == n-1)
            mate = 1 << unused
            assert perm_subfield(x ^ mate, n, params) == y ^ mate
    print("uniform", n, "parameters", params, "clean >=", bound, "margin 3T-7N",
          3*bound-7*n, "30 permutation calls")

    cases = 0
    for R in (5, 7, 11, 13):
        t = 3
        H = t + (R-2+t)//t
        for support in bitsets(R, H):
            labels = [i for i in range(R) if support >> i & 1]
            combos = Counter(sum(J) % R for J in itertools.combinations(labels, t))
            assert len(combos) == R
            assert color_dp(support, R, t) == sum(combos[i] for i in labels) % 2
            cases += 1
    print("small color tests", cases)


def moore(values, mod):
    # Product of each new vector's differences from the previous span.
    v = 1
    for j, x in enumerate(values):
        for z in span(values[:j]):
            v = multiply(v, x ^ z, mod)
    return v


def test_isolation():
    # Test the mixed derivative with a smaller degree schedule.
    R = 5
    t = 2
    mod = 0b10000011
    exponents = (10, 8, 6, 4, 2)
    I = (2, 4)
    a = sum(I) % R
    assert a == 1
    terms = [(i, j, (i+j) % R) for i, j in itertools.combinations(range(R), t)]
    powers = [[power(x, (1 << e)-1, mod) for x in range(128)] for e in exponents]
    def function(x):
        acc = 0
        for i, j, b in terms:
            acc ^= multiply(x[b], multiply(powers[i][x[i]], powers[j][x[j]], mod), mod)
        return parity(acc & trace_mask)
    trace_mask = sum(trace(1 << i, mod) << i for i in range(7))
    base = (17, 18, 103, 12, 45)
    outcomes = Counter()
    for j in range(1, 18):
        shifts = [[0, 0, 1 << i, (i*27+j) % 128, (i*19+3*j) % 128] for i in range(6)]
        shifts.extend([[0, 0, 0, 0, j], [0, 0, 0, 0, j+1]])
        inc = [sum(v << (7*i) for i, v in enumerate(d)) for d in shifts]
        points = [tuple(x[i] ^ ((u >> (7*i)) & 127) for i in range(R))
                  for u in span(inc) for x in [base]]
        m1 = moore([s[2] for s in shifts[:6]], mod)
        m2 = moore([s[4] for s in shifts[6:]], mod)
        for j2 in range(1, 6):
            h = [((i+1)*j*j2) % 127 + 1 for i in range(R)]
            observed = reduce(xor, (function(p) ^ function([x ^ y for x, y in zip(p, h)])
                                    for p in points))
            predicted = trace(multiply(h[a], multiply(m1, m2, mod), mod), mod)
            assert observed == predicted
            outcomes[observed] += 1
    assert min(outcomes.values()) > 10 and len(outcomes) == 2
    print("mixed derivative", dict(outcomes))


def main():
    assert __debug__ and os.sched_getaffinity(0) == {7}
    test_table()
    test_frontier()
    test_matching()
    test_hyperplane()
    test_missed_flat()
    test_padding()
    test_uniform()
    test_isolation()
    test_joint()


def test_joint():
    # Toy parameters M=8, two quadratic label bits, w=3, r=7, N=10.
    # This instance tests the exact covering and interpolation implications.
    def label(x):
        a, b = x & 15, x >> 4
        return parity(a & b) | (parity(a & multiply(2, b, 0b10011)) << 1)

    field = 0x11b
    N = 10
    charts = [repair(raw_chart(a, b, field)) for a, b in ((3, 7), (1, 2), (15, 5), (11, 23))]
    ball = sorted((i for i in range(256) if i.bit_count() <= 3), key=lambda i: (i.bit_count(), i))
    groups = []
    for i, cols in enumerate(charts):
        group = []
        for z in ball:
            x = invert(cols, z)
            assert linear(cols, x) == z
            group.append(x | ((label(x) ^ i) << 8))
        groups.append(group)
    points = list(itertools.chain.from_iterable(groups))
    assert len(points) == len(set(points)) == 372
    hit_counts = []
    for group in (groups[0], groups[3]):
        full = (1 << len(group))-1
        masks = [sum(parity(x & mask) << j for j, x in enumerate(group))
                 for mask in range(1 << N)]
        count = 0
        smallest = len(group)
        for a in range(1, len(masks)):
            for b in range(a+1, len(masks)):
                if b >= (a ^ b):
                    continue
                v, u = masks[a], masks[b]
                parts = (v & u, v & ~u, u & ~v, full ^ (v | u))
                smallest = min(smallest, *(part.bit_count() for part in parts))
                count += 4
        assert count == 4*1023*1022//6 and smallest > 0
        hit_counts.append((count, smallest))
    mono = [v for v in range(1 << N) if v.bit_count() <= 7]
    mat = [sum(int((x & v) == v) << i for i, v in enumerate(mono)) for x in points]
    assert rank(mat) == len(points)

    H, S, E0 = groups[0], groups[1]+groups[2], groups[3]
    order = S[len(H)-1:] + E0 + [H[0]]
    for x, y in zip(S, H[1:]):
        order.extend((x, y))
    cycles = [order[:-2], order[-2:]]
    P = list(range(1 << N))
    for cycle in cycles:
        for u, v in zip(cycle, cycle[1:]+cycle[:1]):
            P[u] = v
    assert sorted(P) == list(range(1 << N))
    assert not sum(len(c)-1 for c in cycles) % 2
    print("joint chart flats/min hits", hit_counts, "rank", len(points),
          "cycles", list(map(len, cycles)))


if __name__ == '__main__':
    main()
