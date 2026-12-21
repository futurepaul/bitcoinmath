"""Finite witnesses for the six loops. No probabilistic tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def subsets(s):
    s = tuple(s)
    for size in range(len(s) + 1):
        yield from combinations(s, size)


def private_data():
    # The entire additive construction, including common ballast.
    k, u, b = 4, 3, 2
    ys = set(range(k))
    core = {k*i for i in range(u)}
    ballast = {k*(u+j) for j in range(1, b+1)}
    A = {y: core | {z-y for z in ballast} for y in ys}
    B = {y: {x+y for x in A[y]} for y in ys}
    Z = set.union(*B.values())
    X = set.union(*A.values())
    holes = []
    outer = set()
    sizes = Counter()
    for y in ys:
        D = {}
        for x in A[y]:
            rivals = ys - {y}
            forbidden = set().union(*(B[v] for v in rivals if x in A[v]))
            D[x] = B[y] - forbidden
        for x, choices in D.items():
            check(x+y in choices, 'assigned outside private list')
            sizes[len(choices)] += 1
            for z in choices:
                check((x, z) not in outer, 'duplicate private pair')
                outer.add((x, z))
        for U in subsets(A[y]):
            check(len(set().union(*(D[x] for x in U))) >= len(U), 'Hall')
    for I in subsets(ys):
        missing = Z - set().union(*(B[y] for y in I))
        holes.append(len(I)*len(missing))
    core_areas = []
    for U in subsets(X):
        r = sum(set(U) <= A[y] for y in ys)
        core_areas.append(len(U)*(r*r//4))
    check(max(core_areas) == max(holes), 'sharp core cap')
    return max(holes), len(outer), sorted(sizes.items())


def incidence(b):
    neighborhoods = []
    for u, t in product(range(1 << b), range(2)):
        neighborhoods.append({(v, t ^ ((u & v).bit_count() % 2))
                              for v in range(1 << b)})
    return Counter(len(a & c) for a in neighborhoods for c in neighborhoods)


def incidence_product():
    data = Counter()
    for (s, m), (t, n) in product(incidence(2).items(), incidence(3).items()):
        data[s*t] += m*n
    return sorted(data.items())


def squares():
    # All Latin squares of order four, with a two-cell cylinder count.
    rows = list(permutations(range(4)))
    disjoint = {r: [s for s in rows if all(a != b for a, b in zip(r, s))]
                for r in rows}
    total = fixed = 0
    boxes = Counter()
    for r in rows:
        for s in disjoint[r]:
            for t in disjoint[s]:
                if t in disjoint[r]:
                    last = tuple(6-a-b-c for a, b, c in zip(r, s, t))
                    check(last in rows, 'completion')
                    total += 1
                    fixed += r[0] == 0 and s[1] == 1
                    boxes[sum(x < 2 for x in r[:2]+s[:2])] += 1
    # Conditional on j of 15 cells already exposed, both blockers
    # survive for a different symbol in exactly these subsets.
    reveal = Counter()
    for earlier in subsets(range(1, 16)):
        j = len(earlier)
        reveal[j] += sum(a not in earlier and b not in earlier
                         for a, b in ((1, 4), (2, 8), (3, 12)))
    for j in range(16):
        check(reveal[j] == 3*comb(13, j), 'priority blockers')
    return total, fixed, sorted(boxes.items())


def mul(x, y):
    # Binary field with polynomial X^10 + X^3 + 1.
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & 1024:
            x ^= 1033
        y >>= 1
    return out


def power(x, e):
    r = 1
    while e:
        if e & 1:
            r = mul(r, x)
        x = mul(x, x)
        e >>= 1
    return r


def field_data():
    q = 32
    check(len({power(2, i) for i in range(1023)}) == 1023, 'field generator')
    trace = [power(t, q) ^ t for t in range(1024)]
    small = {t for t, a in enumerate(trace) if not a}
    check(set(Counter(trace).values()) == {q}, 'splitting counts')
    right = Counter()
    for t, a in enumerate(trace):
        if a:
            f = mul(power(t, q+1), power(a, 1022))
            check(f in small and f != 0, 'exceptional branch')
            check(mul(f, 1 ^ power(t, q-1)) == power(t, q), 'tower equation')
            right[f] += 1
    # Four polynomials of degree 63 on the base line with disjoint roots.
    good = sorted(set(range(1024)) - small)
    zeros = 0
    for t in good:
        value = 1
        for j in range(4):
            for x in good[j*63:(j+1)*63]:
                value = mul(value, t ^ x)
        zeros += value == 0
    return len(small), len(right), sorted(set(right.values())), zeros


def tower_data():
    q = 32
    # Zero branch tree. Positive clock counts pending translated splits.
    states = Counter({'zero': 1})
    cost = 0
    sample = []
    for i in range(10):
        poles = states[0]
        check(poles == sum((q-1)*q**k for k in range(1, i//2+1)),
              'pole multiplicity')
        cost = q*cost + (q-1)*poles
        check(cost <= q**(i+1), 'determinant budget')
        if i in (2, 4, 8):
            sample.append((poles, cost))
        new = Counter({'zero': 1, i+1: q-1, 0: poles})
        for clock, count in states.items():
            if clock not in ('zero', 0):
                new[clock-1] += count*q
        states = new
    # Information positions and character budget, in bits per d.
    return sample, 9*128*64//4-10*992, F(512, 992)**2


def doubled_phase():
    # Four-bit words interpreted as two independent F_4 coordinates.
    # One-coordinate cancellation first, then tensorize.
    def g(a, b):
        p = (a if b & 1 else 0) ^ (2*a if b & 2 else 0)
        return p ^ 7 if p & 4 else p

    values = Counter()
    for y, Y, z, Z in product(range(4), repeat=4):
        c = g(y ^ Y, z ^ Z)
        total = sum((-1)**(g(x, c) & 1) for x in range(4))
        check(total == 4*(y == Y or z == Z), 'doubled character')
        values[total] += 1
    return sorted(values.items()), F(values[4], sum(values.values()))**2


def padded_slots():
    # Arbitrary table sign with genuinely mixed main coordinates.
    labels = list(product(range(4), repeat=2))

    def sign(X, Y, Z):
        x, a = X
        y, b = Y
        z, c = Z
        phase = (x & b) ^ (y & a) ^ (z & (a ^ b)) ^ (c & (x ^ y))
        phase ^= x & y & z
        return (-1)**phase.bit_count()

    grams = Counter()
    for axis in range(3):
        for fixed in labels:
            rows = []
            for x in labels:
                row = []
                for y in labels:
                    inputs = [x, y]
                    inputs.insert(axis, fixed)
                    row.append(sign(*inputs))
                rows.append(row)
            for a, b in product(rows, repeat=2):
                grams[sum(x*y for x, y in zip(a, b))] += 1
    return sorted(grams.items())


def insert(basis, x):
    while x:
        p = x.bit_length()
        if p not in basis:
            basis[p] = x
            return True
        x ^= basis[p]
    return False


def parity(x):
    return x.bit_count() & 1


def directions():
    # Nested odd blocks. A candidate within each new family deliberately
    # duplicates an earlier direction, forcing a rank check.
    basis = {}
    families = []
    for width, need in ((81, 1), (9, 9), (1, 81)):
        groups = [((1 << width)-1) << start for start in range(0, 162, width)]
        if families:
            old = families[-1][0]
            groups = [old]+[g for g in groups if not g & old]
        check(sum(groups) == (1 << 162)-1, 'family partition')
        kept = []
        for x in groups:
            if insert(basis, x):
                kept.append(x)
                if len(kept) == need:
                    break
        check(len(kept) == need and all(map(parity, kept)), 'direction packing')
        families.append(kept)
    # Larger supports killed on coarser scales by paired touches.
    scores = []
    large = [i+j for i in (0, 9, 18, 81, 90, 99) for j in range(4)]
    for positions in ((0,), (100,), (1, 2), (0, 9, 81, 90), large):
        f = sum(1 << i for i in positions)
        hits = tuple(sum(parity(g & f) for g in fam) for fam in families)
        cost = sum(F(t, 3*len(fam)) for t, fam in zip(hits, families))
        for hit, cutoff in zip(hits, (2, 18, 162)):
            check(hit == 0 if len(positions) > cutoff else hit <= len(positions),
                  'scale designation')
        scores.append((hits, cost))
    return len(basis), scores


def fourier_test():
    # Eight direction bits, unequal heights and a ternary residue test.
    weights = (3, 3, 1, 1, 1, 1, 1, 1)
    labels = range(256)
    characters = (1, 12, 48, 192)
    truth = []
    for x in labels:
        s = sum(parity(x & f) for f in characters)
        truth.append(1 if s % 3 == 0 else -1)
    spectrum = {f for f in labels if sum(truth[x]*(-1)**parity(x & f)
                                        for x in labels) % 3}
    allowed = {a ^ b for a in (0,)+characters for b in (0,)+characters}
    check(spectrum <= allowed, 'quadratic score support')
    heights = [sum(w*(-1)**((x >> i) & 1) for i, w in enumerate(weights))
               for x in labels]
    good = {f for f in labels if heights[f] > 0 and
            all(heights[f ^ s] >= 0 for s in spectrum)}
    errors = sum(truth[x] != (-1)**parity(x) for x in labels)
    check(all(heights[f ^ 255] < 0 for f in good), 'complement')
    check(len(good) <= errors, 'projected rank')
    return len(spectrum), len(good), errors


def residuals():
    # All 3 by 3 matrices. Sum matching certificates across principal minors.
    indices = range(3)
    counts = Counter()
    for rows in product(range(8), repeat=3):
        all_edges = [(i, j) for i in indices for j in indices if rows[i] >> j & 1]
        loops = sum(i == j for i, j in all_edges)
        bound = (1+7*F(2, 3))**loops * (1+7*F(4, 9))**(len(all_edges)-loops)
        rank_sum = certificate = 0
        for S in combinations(indices, 2):
            mask = sum(1 << i for i in S)
            basis = {}
            for i in S:
                insert(basis, rows[i] & mask)
            counts[len(basis)] += 1
            rank_sum += 1 << len(basis)
            edges = [(i, j) for i, j in all_edges if i in S and j in S]
            for J in subsets(edges):
                if sum(len(set(e)) for e in J) == len(set().union(*J)):
                    certificate += 7**len(J)
        check(rank_sum <= certificate <= 3*bound, 'rank matching polynomial')
    return sorted(counts.items())


def walsh():
    # Twice each bracket identity before averaging, in basis 1, omega.
    roots = [(1, 0), (0, 1), (-1, -1)]
    values = Counter()
    for t, score in product((-1, 1), range(3)):
        u = int(t == 1 and score != 0)
        v = int(t == -1 and score == 0)
        w = u*(1 if score == 1 else -1)
        a, b = roots[score], roots[-score]
        z = (2*(a[0]+b[0])-1-3*t, 2*(a[1]+b[1]))
        check(z == (6*(v-u), 0), 'zero identity')
        for eps, (c, d) in ((1, a), (-1, b)):
            # sqrt(-3) = 1+2 omega
            lhs = ((1+t)*(c-1), (1+t)*d)
            check(lhs == (-3*u+eps*w, 2*eps*w), 'orientation')
            values[lhs] += 1
    margin = 1-F(231, 1000)/F(49, 100)**2-F(1, 2**15)
    check(margin >= F(1, 32), 'orientation probability')
    return sorted(values.items()), margin


def collect():
    return dict(
        private=private_data(),
        incidence=incidence_product(),
        latin=squares(),
        field=field_data(),
        tower=tower_data(),
        phase=doubled_phase(),
        slots=padded_slots(),
        scales=directions(),
        spectrum=fourier_test(),
        rank=residuals(),
        walsh=walsh(),
    )


def all_columns():
    # Affine in the first bit after freezing the others. All monomials
    # up to width w are coordinates, and their arbitrary XORs obey the
    # same cancellation. Include a full product as final coordinate.
    totals = []
    for w in range(1, 6):
        q = 1 << w
        options = []
        for frozen in range(q):
            row = 0
            for mask in range(q):
                value = 1
                for j in range(w):
                    if mask >> j & 1:
                        value *= frozen >> j & 1
                row |= value << mask
            options.append(row)
        total = 0
        for row in options:
            total ^= row
        check(total == 1 << (q-1), 'column cancellation')
        totals.append(sum(a.bit_count() for a in options))
    return totals


def templates():
    # Two full-rank templates and one parity matrix before quotienting.
    # Exhaust all target diagonals on a twelve-bit sample.
    rows = [0b000000111111, 0b111111000000]
    basis = {}
    low = (1 << 12)-1
    for x in rows:
        for v in (x, ((x << 1) & low) | (x >> 11), x & 0b010101010101):
            insert(basis, v)
    dual = [v for v in range(4096) if all(not parity(b & v) for b in basis.values())]
    check(len(dual) == 1 << (12-len(basis)), 'annihilator size')
    dims = Counter()
    for z in range(4096):
        ext = basis.copy()
        for x in rows:
            insert(ext, x & z)
        dims[len(ext)-len(basis)] += 1
        if len(ext)-len(basis) == 2:
            images = {tuple(parity(r & z & v) for r in rows) for v in dual}
            check(len(images) == 4, 'dual columns')
    return len(basis), sorted(dims.items())


def witnesses():
    data = collect()
    data['columns'] = all_columns()
    data['templates'] = templates()
    return data


EXPECTED = {
    'private': (12, 76, [(3, 12), (5, 8)]),
    'incidence': [(0, 2944), (8, 10752), (16, 2560), (32, 128)],
    'latin': (576, 32, [(0, 16), (1, 64), (2, 416), (3, 64), (4, 16)]),
    'field': (32, 31, [32], 252),
    'tower': ([(992, 30752), (32736, 33488928), (33554400, 35184304980000)],
              8512, F(256, 961)),
    'phase': ([(0, 144), (4, 112)], F(49, 256)),
    'slots': [(0, 11520), (16, 768)],
    'scales': (91, [((1, 0, 1), F(82, 243)), ((0, 1, 0), F(1, 27)),
                    ((0, 0, 2), F(2, 243)), ((0, 2, 3), F(7, 81)),
                    ((0, 0, 13), F(13, 243))]),
    'spectrum': (10, 15, 128),
    'rank': [(0, 96), (1, 864), (2, 576)],
    'walsh': ([((-4, -2), 2), ((-2, 2), 2), ((0, 0), 8)], F(425641, 11239424)),
    'columns': [3, 9, 27, 81, 243],
    'templates': (5, [(0, 16), (1, 496), (2, 3584)]),
}


def mutations(w):
    damaged = {
        'omit a reserve': ('private', (11, 76, w['private'][2])),
        'invent singleton': ('incidence', [(1, 2944)]+w['incidence'][1:]),
        'wrong partial multiplicity': ('latin', (576, 31, w['latin'][2])),
        'lose a split root': ('field', (32, 31, [31], 252)),
        'drop ramified branches': ('tower', (w['tower'][0][1:], 8512, F(256, 961))),
        'alter character mass': ('phase', (w['phase'][0], F(1, 4))),
        'cross slice leak': ('slots', [(0, 11519), (2, 1), (16, 768)]),
        'dependent directions': ('scales', (90, w['scales'][1])),
        'overstate projection': ('spectrum', (10, 16, 128)),
        'wrong minor rank': ('rank', [(0, 96), (1, 863), (2, 577)]),
        'wrong weighted margin': ('walsh', (w['walsh'][0], F(1, 32))),
        'skip a full monomial': ('columns', [3, 9, 26, 81, 243]),
        'lose a dual vector': ('templates', (5, [(0, 16), (1, 497), (2, 3583)])),
    }
    return {label: (name, dict(w, **{name: value}))
            for label, (name, value) in damaged.items()}


def data_checks():
    w = witnesses()
    tests = {name: (lambda data, key=name: data[key] == EXPECTED[key])
             for name in EXPECTED}
    return w, tests, mutations(w)


def main():
    w, tests, controls = data_checks()
    check(w.keys() == tests.keys(), 'witness coverage')
    for name, test in tests.items():
        check(test(w), name)
        print(name, w[name])
    for label, (name, candidate) in controls.items():
        failed = [k for k, test in tests.items() if not test(candidate)]
        check(failed == [name], label)


if __name__ == '__main__':
    main()
