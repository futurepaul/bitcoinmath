"""Small exact checks for Seam 17A. No search over a global large cube."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, log2, sqrt


def log_interval(x):
    """Enclose ln(x) by range reduction and an atanh series."""
    e = 0
    while x < 1:
        x *= 2
        e -= 1
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 48, 2))
    hi = lo + 2 * z**49 / (49 * (1-z*z))
    if e:
        a, b = log_interval(Q(2))
        lo, hi = lo + e*b, hi + e*a
    return lo, hi


def entropy(x):
    a, b = log_interval(x)
    c, d = log_interval(1-x)
    lo, hi = log_interval(Q(2))
    return -(x*b+(1-x)*d)/hi, -(x*a+(1-x)*c)/lo


def rates():
    p, tau, s, b, gamma, a, rho = map(
        Q, ('.6332', '.6332003', '.159537', '.187219', '.634', '.366769', '.36677'))
    u = 1-2*s
    assert p < tau < entropy(s)[0]
    assert tau < s + u*entropy(b)[0] < s + u*entropy(b)[1] < gamma
    assert tau+(1-tau)/1000 < 1-Q('.576')*gamma
    radius = s + u*2*b*(1-b)*Q(1000000, 999999)
    assert radius < a < rho < 1-p
    assert 2+p-rho == Q('2.26643')
    # For fixed p>1/2 the inverse b(p,s) increases with s.
    def endpoint(p, s, b, upper):
        if upper:
            assert entropy(s)[0] > p
            assert s + (1-2*s)*entropy(b)[0] > p
        else:
            assert entropy(s)[1] < p
            assert s + (1-2*s)*entropy(b)[1] < p
        return s+(1-2*s)*2*b*(1-b)

    lo, hi = Q('.6332180669628'), Q('.6332180669630')
    # Lower p needs an upper radius. Upper p needs a lower radius.
    assert lo+endpoint(lo, Q('.15954421940204'), Q('.18723279298375'), True) < 1
    assert hi+endpoint(hi, Q('.15954421940212'), Q('.18723279298389'), False) > 1
    assert Q('1.576')*hi < 1
    assert endpoint(Q('.64'), Q('.162392'), Q('.192824'), True) < Q('.373')
    assert (Q('.373')-(1-hi))/(Q('.64')-hi) < 1
    e = .5 + .35*(61-sqrt(1001))/136
    assert Q(1, 2)+Q(7, 20)*Q('.216') < Q('.576')
    assert 2*(1-Q('.216'))**2/(3-4*Q('.216')) < Q('.576')
    print('referee', float(2+p-rho), 'distinct radius', float(radius),
          'E envelope', e, 'optimal rate in', float(1+2*lo), float(1+2*hi))
    l, h = Q('.2270921952193'), Q('.2270921952194')
    assert entropy(l)[1]+l < 1 < entropy(h)[0]+h
    for n in range(1, 120):
        size = 0
        for r in range(n+1):
            size += comb(n, r)
            assert size * 2**(n-r) <= 3**n
    print('interpolation ceilings', 2+log2(1.5), float(3-l-h), 'uniform limit', 7/3)


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            pivot = v.bit_length()
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return len(basis)


def draw_checks():
    for m in range(1, 9):
        for points in combinations(range(8), m):
            r = rank(a ^ points[0] for a in points)
            mult = Counter(a ^ b for a, b in combinations(points, 2))
            assert max(mult.values(), default=0) <= m-r
            assert 4*r*(m-r) <= m*m
    patterns = Counter()
    for draws in product(range(8), repeat=4):
        r = rank(a ^ draws[0] for a in draws)
        mult = Counter(a ^ b for a, b in combinations(draws, 2) if a != b)
        assert r*max(mult.values(), default=0) <= (3 if r == 3 else 4)
        assert (r != 3) == (len(set(draws)) < 4 or
                            draws[0] ^ draws[1] ^ draws[2] ^ draws[3] == 0)
        patterns[r] += 1
    # All empirical laws of seven draws on four distinct points.
    for masses in product(range(8), repeat=4):
        if sum(masses) != 7:
            continue
        sigma = sum(x*x for x in masses)
        conv = [sum(masses[i]*masses[i ^ v] for i in range(4)) for v in range(4)]
        assert sum(z*z for z in conv) <= 49*sigma
        assert max(conv) == sigma
    print('sample subsets', 255, 'four draws by affine rank', dict(sorted(patterns.items())))


def evaluation_rank(n, words, d):
    monomials = [i for i in range(1 << n) if i.bit_count() <= d]
    return rank(sum(1 << j for j, mask in enumerate(monomials) if x & mask == mask)
                for x in words)


def interpolation():
    # A non-Hamming local grade with two labeled graphs and a dual basis.
    n = 5
    exceptional = {0, 1, 2, 4, 8, 16}
    assert evaluation_rank(n, exceptional, 1) == len(exceptional)
    grades = [5 if x in exceptional else 3 for x in range(32)]
    for label in range(2):
        shift = 5 ^ label
        for prefix in range(8):
            if (prefix ^ shift).bit_count() <= 1:
                suffix = (prefix & 3 == 3) ^ label
                point = label*16 + prefix*2 + suffix
                if point in exceptional:
                    continue
                grades[point] = 2
    assert len({grades[x] for x in range(32) if x.bit_count() == 2}) > 1
    for d in (2, 3, 5):
        words = [x for x in range(32) if grades[x] <= d]
        assert evaluation_rank(n, words, d) == len(words)
    results = []
    for d in (4, 5, 6):
        words = [x for x in range(1024) if grades[x >> 5]+grades[x & 31] <= d]
        assert evaluation_rank(2*n, words, d) == len(words)
        results.append((d, len(words)))
    print('local grades', dict(sorted(Counter(grades).items())), 'tensor ranks', results)


def hybrids():
    # A block is a linear image of many previous 3-bit choices. The next
    # sampling law depends on the running sum. Exact integer DP, no draws.
    maps = [(1, 2, 4)]*11 + [(1, 3, 2), (3, 1, 0), (1, 0, 0), (1, 0, 0)]
    def apply(cols, value):
        x, y, z = cols
        return (x if value & 1 else 0) ^ (y if value & 2 else 0) ^ (z if value & 4 else 0)

    def law(cut):
        state = Counter({0: 1})
        for i, cols in enumerate(maps):
            updated = Counter()
            for w, mass in state.items():
                for v in range(8):
                    weight = 1 + int(i < cut and v == ((3*w+i) % 8))
                    updated[w ^ apply(cols, v)] += mass * weight
            state = updated
        return [Q(state[i], state.total()) for i in range(8)]

    prev = law(0)
    assert prev == [Q(1, 8)]*8
    charged = changed = 0
    for i in range(len(maps)):
        columns = [v for cols in maps[i+1:] for v in cols]
        step = rank(columns+list(maps[i])) > rank(columns)
        curr = law(i+1)
        tv = sum(abs(a-b) for a, b in zip(prev, curr, strict=True))/2
        assert tv <= Q(7, 72)*step
        charged += step
        changed += bool(tv)
        prev = curr
    assert 0 < changed <= charged <= 3
    print('adaptive hybrids', len(maps), 'charged', charged, 'changed', changed)


def matching_checks():
    # Independent random function values on two 2-bit words. Track XOR
    # differences of the ordered pair under three alternating shears.
    def triple(start):
        counts = Counter({start: 1})
        for left in (True, False, True):
            next_counts = Counter()
            for diff, mass in counts.items():
                control = diff & 3 if left else diff >> 2
                for value in range(4):
                    toggle = (value << 2 if left else value) if control else 0
                    next_counts[diff ^ toggle] += mass
            counts = next_counts
        return counts

    rows = [triple(i) for i in range(1, 16)]
    smallest = min(sum(a[i]*b[i] for i in range(1, 16)) for a, b in product(rows, repeat=2))
    assert Q(smallest, 64**2)*15 >= Q(1, 2)

    # GF(16) mod X^4 + X + 1. Sum last orientation bit via parity.
    def mul(a, b):
        result = 0
        for _ in range(4):
            if b & 1:
                result ^= a
            a = (a << 1) ^ (19 if a & 8 else 0)
            b >>= 1
        return result

    orientations = []
    for z, v in product(range(16), repeat=2):
        a, mask = v, 0
        for i in range(7):
            mask |= (a & 1) << i
            a = mul(a, z)
        mask |= (mask.bit_count() & 1) << 7
        assert mask.bit_count() % 2 == 0
        orientations.append(mask)
    biases = [sum((-1)**((mask & choice).bit_count()) for mask in orientations)
              for choice in range(256)]
    assert biases[0] == biases[-1] == 256
    assert max(map(abs, biases[1:-1])) <= 6*16
    for mask in set(orientations):
        perm = [i ^ (mask >> (i >> 1) & 1) for i in range(16)]
        assert all(perm[perm[i]] == i for i in range(16))
        for a, b in product(range(1, 16), repeat=2):
            f = [int(i & a == a) for i in range(16)]
            h = [int(i & b == b) for i in range(16)]
            active = sum(((f[i] ^ f[i+1]) & (h[i] ^ h[i+1])) << (i//2)
                         for i in range(0, 16, 2))
            delta = sum(f[i]*(h[i] ^ h[perm[i]]) for i in range(16))
            assert delta % 2 == (mask & active).bit_count() % 2
    assert Q('.89')/Q('.9') + Q('.001')/Q('.9')**2 < 1
    assert Q('.996')/Q('.998') + Q('.0001')/Q('.998')**2 < 1
    assert (1-Q('.49')/2)/Q('.8') + Q('.001')/Q('.8')**2 < 1
    assert Q('.9')**32 < Q(1, 16)
    assert Q('.998')**2048 < Q(1, 16)
    assert Q('.8')**32 < Q(1, 1024)
    print('two-word mixing ratio', Q(15*smallest, 64**2), 'orientation laws',
          len(orientations), 'max proper bias', Q(max(biases[1:-1]), 256))


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    rates()
    draw_checks()
    interpolation()
    hybrids()
    matching_checks()


if __name__ == '__main__':
    main()
