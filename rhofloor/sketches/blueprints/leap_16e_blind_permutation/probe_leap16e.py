"""Blind permutation checks. Python standard library, assertions required."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import log2


def ln_bounds(x):
    """Bound ln(x) by the atanh series, with a geometric remainder."""
    scale = 0
    while x < 1:
        x *= 2
        scale -= 1
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(16))
    hi = lo + 2 * z**33 / (33 * (1 - z**2))
    if scale:
        a, b = ln_bounds(Q(2))
        lo += scale * b
        hi += scale * a
    return lo, hi


def entropy_bounds(x):
    lo, hi = ln_bounds(Q(2))
    a, b = ln_bounds(x)
    c, d = ln_bounds(1 - x)
    return (-(x*b + (1-x)*d) / hi, -(x*a + (1-x)*c) / lo)


def rates():
    p, s, b = Q(602, 1000), Q(1469, 10000), Q(1643, 10000)
    threshold, gamma = Q(60201, 100000), Q(793, 1000)
    a, r = Q(34085, 100000), Q(3409, 10000)
    u = 1 - 2*s
    lows = [entropy_bounds(s)[0], s + u*entropy_bounds(b)[0]]
    high = s + u*entropy_bounds(2*b)[1]
    radius = s + u*2*b*(1-b)
    assert min(lows) > threshold > p
    assert high < gamma
    assert 1 - gamma/2 > threshold + (1-threshold)/1000
    assert radius < s + (radius-s)*Q(100000, 99999) < a < r < 1-p
    assert p - r == Q(2611, 10000)
    assert entropy_bounds(p)[0] > entropy_bounds(r)[1]
    print("certified", *(round(float(x), 10) for x in
                          (*lows, high, radius, 2+p-r)))
    # Numerical comparison at the simultaneous equalities.
    def entropy(x):
        return -x*log2(x) - (1-x)*log2(1-x)

    def inverse(x):
        left, right = 0., .5
        for _ in range(60):
            mid = (left+right)/2
            if entropy(mid) < x:
                left = mid
            else:
                right = mid
        return (left+right)/2

    left, right = .60, .62
    for _ in range(50):
        k = (left+right)/2
        t = inverse(k)
        v = 1-2*t
        z = inverse((k-t)/v)
        if k + (t + v*entropy(2*z))/2 < 1:
            left = k
        else:
            right = k
    print("equalities only", *(round(x, 9) for x in
                                (k, t, z, 2+k-t-v*2*z*(1-z))))


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def permutations(n, cycles):
    f = list(range(1 << n))
    inv = f.copy()
    used = set()
    for words in cycles:
        assert words and used.isdisjoint(words) and len(words) == len(set(words))
        used.update(words)
        for x, y in zip(words, words[1:]+words[:1]):
            f[x], inv[y] = y, x
    assert (len(used)-len(cycles)) % 2 == 0
    assert all(inv[f[x]] == x == f[inv[x]] for x in range(1 << n))
    assert all((x in used) == (x != f[x]) for x in range(1 << n))
    return f


def moment_system(f, tests, d):
    """Direct parity sums on the whole graph, including fixed points."""
    cols = [j for j in range(1, len(f)) if j.bit_count() <= d]
    out = [sum(1 << i for i, j in enumerate(cols) if y & j == j) for y in f]
    mat = []
    for test in tests:
        v = 0
        for x, word in enumerate(out):
            if x & test == test:
                v ^= word
        mat.append(v)
    return cols, out, mat


def lower_elimination(cols, mat, d):
    """Return full kernel and the measurements after killing columns below d."""
    lo = sum(1 << i for i, c in enumerate(cols) if c.bit_count() < d)
    pivots = {}
    calibrated = []
    for i, v in enumerate(mat):
        mask = 1 << i
        while v & lo:
            key = (v & lo).bit_length()-1
            if key not in pivots:
                pivots[key] = (v, mask)
                break
            u, w = pivots[key]
            v ^= u
            mask ^= w
        if not v & lo:
            calibrated.append((v, mask))
    basis = {}
    for v in mat:
        while v:
            j = v.bit_length()-1
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    null = [0]
    for i in range(len(cols)):
        if i not in basis:
            v = 1 << i
            for j in sorted(basis):
                v |= ((v & basis[j]).bit_count() % 2) << j
            assert all((u & v).bit_count() % 2 == 0 for u in mat)
            null += [u ^ v for u in null]
    assert rank(v for v, _ in calibrated) + len(pivots) == len(basis)
    return null[1:], calibrated, lo


def check_cancellation(f, cycles, tests, out, calibrated, lo):
    """Two independent dense rows. Track changes under actual successive swaps."""
    live = [i for i, y in enumerate(f) if i != y]
    at_word = [0] * len(f)
    for x, y in enumerate(f):
        at_word[y] = out[x]
    chosen = []
    for v, mask in calibrated:
        if not v or (chosen and v == chosen[0][0]):
            continue
        truth = [sum((mask >> j) & 1 for j, m in enumerate(tests) if x & m == m) % 2
                 for x in range(len(f))]
        # Complementing costs degree zero and has zero moment on every column.
        if 2*sum(truth[i] for i in live) < len(live):
            truth = [a ^ 1 for a in truth]
        evalu = 0
        for i, bit in enumerate(truth):
            if bit:
                evalu ^= out[i]
        assert evalu == v and not evalu & lo
        points = {x for x in live if truth[x]}
        if chosen and len(points & chosen[0][1]) < len(live)//8:
            continue
        perm = list(range(len(f)))
        intermediate = failed = 0
        for cycle in cycles:
            for a, b in zip(cycle, cycle[1:]):
                if truth[a] ^ truth[b]:
                    u = at_word[perm[a]] ^ at_word[perm[b]]
                    intermediate ^= u
                    failed += bool(u & lo)
                perm[a], perm[b] = perm[b], perm[a]
        assert perm == f and intermediate == v and failed
        chosen.append((v, points, failed))
        if len(chosen) == 2:
            break
    assert len(chosen) == 2
    coverage = [len(t[1]) for t in chosen]
    assert sum(coverage) > len(live)
    return coverage, len(chosen[0][1] & chosen[1][1]), [t[2] for t in chosen]


def small_kernels():
    for n in range(6, 11):
        d = 2 if n == 6 else 3
        words = [x for x in range(1, 1 << n) if x.bit_count() <= d]
        cycles = [words]
        if len(words) % 2 == 0:
            split = {x for x in words if x.bit_count() == d and x & 1}
            cycles = [[x for x in words if x not in split], sorted(split)]
        f = permutations(n, cycles)
        cols, out, mat = moment_system(f, words, d)
        null, cal, lo = lower_elimination(cols, mat, d)
        assert len(null) == (1 << len(cycles))-1
        ranks = []
        for mask in null:
            top = [m for k, m in enumerate(cols)
                   if mask >> k & 1 and m.bit_count() == d]
            ranks.append(rank(sum(1 << (m ^ bit) for m in top if m & bit)
                              for bit in (1 << i for i in range(n))))
        assert min(ranks) > d  # cheap at d-1 products implies a blade at degree d
        coverage, common, failures = check_cancellation(f, cycles, words, out, cal, lo)
        print("punctured", n, d, len(words), rank(mat), ranks,
              "coverage", coverage, "overlap", common, "lower changes", failures)
        if n == 8:
            def adversary(y):
                return int(y & 3 == 3) ^ int(y & 12 == 12)

            bad = [[x for x in words if adversary(x) == b] for b in (0, 1)]
            g = permutations(n, bad)
            assert all(adversary(x) == adversary(y) for x, y in enumerate(g))
            _, _, broken = moment_system(g, words, d)
            cheap = (1 << cols.index(3)) | (1 << cols.index(12))
            assert not any((v & cheap).bit_count() & 1 for v in broken)
            assert any((v & cheap).bit_count() & 1 for v in mat)
            assert rank(broken) == rank(mat)
            print("two-product evasion", list(map(len, bad)), "rank", rank(broken))


def scaled_matching():
    n, d, r = 10, 3, 6
    h = [x for x in range(1 << n) if x.bit_count() <= d]
    xset = [x for x in range(1 << n) if d < x.bit_count() <= r]
    centers = [x for x in xset if x.bit_count() == d+1][:len(h)-1]
    taken = set(centers)
    master = [x for x in xset if x not in taken]
    cycle = master + [h[0]]
    for x, y in zip(centers, h[1:]):
        cycle.extend([x, y])
    cycles = [cycle] if len(cycle) & 1 else [cycle[:-2], cycle[-2:]]
    f = permutations(n, cycles)
    cols, out, mat = moment_system(f, xset, d)
    null, cal, lo = lower_elimination(cols, mat, d)
    assert not null
    # Here each monomial already vanishes on H, so q_x can be one.
    moved = sum(1 << x for x in cycle)
    evaluations = [sum(1 << x for x in cycle if x & t == t) for t in xset]
    common_eval = common_syn = 0
    dual = []
    for x in xset:
        delta = value = 0
        for j, t in enumerate(xset):
            if x & t == x:
                delta ^= mat[j]
                value ^= evaluations[j]
        assert value == 1 << x
        assert delta == (
            sum(1 << j for j, t in enumerate(cols) if x & t == t) ^ out[x])
        common_eval ^= value
        common_syn ^= delta
        dual.append((value, delta))
    dense = [common_eval ^ value for value, _ in dual]
    assert common_eval == sum(1 << x for x in xset)
    assert all((row & moved).bit_count() == 671 for row in dense)
    assert all((v & w).bit_count() == 670 for v, w in combinations(dense, 2))
    assert rank(common_syn ^ delta for _, delta in dual) == len(cols)
    returns = {f[y] for y in h}
    assert returns == taken | {master[0]}
    for j, t in enumerate(cols):
        parity = sum((y & t) == t for y in h + sorted(returns)) % 2
        assert parity == (common_syn >> j) & 1
    coverage, common, failures = check_cancellation(f, cycles, xset, out, cal, lo)
    # Check every parity-check matrix on the 4 inside + 6 outside bits,
    # modulo the shortcut of testing all six distinct nonzero columns as sets.
    cases = 0
    for outside in combinations(range(1, 8), 6):
        pair_sums = {a ^ b for a, b in combinations(outside, 2)}
        triple = any(a ^ b ^ c == 0 for a, b, c in combinations(outside, 3))
        for inside in product(range(8), repeat=4):
            assert any(a in pair_sums or (a == 0 and triple) for a in inside)
            cases += 1
    print("scaled", len(h), len(centers), len(master), list(map(len, cycles)),
          rank(mat), coverage, common, failures, "reduced flat cases", cases)


def pairing_check():
    # Three consecutive groups of three bits, one center bit per group.
    # Two paired choices, five residual bits. Check every pair of samples.
    count = 0
    for i, j, k in product(range(3), repeat=3):
        positions = [i, j+3, k+6]
        center = sum(1 << a for a in positions)
        partners = [next(a for a in range(start, start+3) if a not in positions)
                    for start in (3, 6)]
        pairs = [(1 << a) | (1 << b) for a, b in zip(positions, partners)]
        free = [1 << a for a in range(9) if a not in positions + partners]
        samples = [(z ^ u, z) for z in [0]+free
                   for u in (0, pairs[0], pairs[1], pairs[0] ^ pairs[1])]
        for (u, a), (v, b) in combinations(samples, 2):
            y = center ^ u ^ v
            assert y.bit_count() == 3 + (a ^ b).bit_count()
            assert any((y & (7 << i)).bit_count() != 1 for i in (0, 3, 6))
            count += 1
    print("paired center checks", count)


def local_check():
    # A six-bit quadratic map. Each integer packs six ANF coefficients,
    # indexed by monomials of degree at most two in increasing mask order.
    coeff = [23, 30, 30, 18, 26, 14, 28, 0, 26, 54, 42,
             45, 16, 15, 40, 14, 0, 18, 19, 52, 21, 42]
    masks = [i for i in range(64) if i.bit_count() <= 2]
    values = [0]*64
    for m, a in zip(masks, coeff, strict=True):
        for x in range(64):
            if x & m == m:
                values[x] ^= a
    z = [6-v.bit_length() for v in values]
    assert z[0] <= 3
    for j in range(7):
        assert sum(d >= 6-j for d in z) <= 1 << (j+3)
        cheap = [x for x in range(64) if z[x] >= 3-j]
        if j >= 3:
            assert len(cheap) == 64
            continue
        for equations in combinations(range(1, 64), j):
            assert len({tuple((x & m).bit_count() % 2 for m in equations)
                        for x in cheap}) == 1 << j
    good = families = tests = 0
    for i, j in product(range(3), range(3, 6)):
        x = (1 << i) | (1 << j)
        pair = (1 << i) | (1 << next(k for k in range(3, 6) if k != j))
        free = [1 << k for k in range(6) if not ((x | pair) >> k & 1)]
        directions = [v for v in range(1, 64) if v & pair in (0, pair)
                      and not v & (1 << j) and sum(bool(v & a) for a in free) <= 2]
        assert len(directions) == 13
        # Zero savings can only increase rank when appended.
        positive = [v for v in directions if z[x ^ v]]
        valid = z[x] <= 3
        for h in range(1, len(positive)+1):
            for subset in combinations(positive, h):
                families += 1
                valid &= 1000*sum(z[x ^ v] for v in subset) <= 793*6*rank(subset)
        if not valid:
            continue
        good += 1
        samples = [v ^ p for v in free for p in (0, pair)]
        for draws in product(samples, repeat=4):
            savings = sum(z[x ^ v ^ w] for v in draws for w in draws if v != w)
            assert 2000*savings <= 793*6*16
            tests += 1
    assert 2*good >= 9
    print("local list", good, "of 9 centers", families, "subsets", tests, "draws")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions")
    rates()
    small_kernels()
    scaled_matching()
    pairing_check()
    local_check()


if __name__ == "__main__":
    main()
