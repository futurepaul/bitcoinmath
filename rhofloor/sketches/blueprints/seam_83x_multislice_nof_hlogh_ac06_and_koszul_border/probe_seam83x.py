"""Finite certificates for Seam 83X. Computations are exact."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def equal(actual, expected):
    if actual != expected:
        raise ValueError((actual, expected))


def sign(a):
    return 1 - 2 * (a & 1)


def chi(a, b):
    return sign((a & b).bit_count())


def gram():
    # Latin graph of C4 x C4, marked according to the first factor.
    points = [(x, y, ((x // 4 + y // 4) % 4) * 4 + (x + y) % 4)
              for x, y in product(range(16), repeat=2)]
    for i, j in combinations(range(3), 2):
        equal(len({(t[i], t[j]) for t in points}), 256)
    marked = {(x, y) for x, y, z in points if (x // 4 - y // 4) % 4 in (0, 1)}
    # Tilt by a rank-one kernel without changing any column mean.
    tilt = Q(1, 4**10)
    columns = [[2 * int((x, y) in marked) + tilt * sign(x + y)
                for x in range(16)] for y in range(16)]
    equal({sum(c) for c in columns}, {16})
    retained = [v for v in range(16) if v % 4 != 3]
    within = []
    for v, w in product(retained, repeat=2):
        if v != w and v // 4 == w // 4:
            h = sum(a * b for a, b in zip(columns[v], columns[w])) / 16
            equal((v, w, h), (v, w, 2 + sign(v + w) * tilt**2))
            within.append(h)
    return len(marked), len(within), sum(t**5 for t in within) / 256


def mul(a, b):
    # GF(4), t^2=t+1.
    u = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return u ^ (7 if u & 4 else 0)


def slices():
    k = range(4)
    n = range(16)
    pairs = list(product(k, repeat=2))
    table = []
    for a, b in pairs:
        rows = []
        for c, d in pairs:
            row = []
            for e, f in pairs:
                value = (mul(a, d) ^ mul(b, c) ^ mul(a, f) ^ mul(b, e)
                         ^ mul(c, f) ^ mul(d, e) ^ mul(mul(a, c), e))
                row.append(sign(value))
            rows.append(row)
        table.append(rows)
    for x, y, z in product(n, repeat=3):
        equal(table[x][y][z], table[z][x][y])
        equal(table[x][y][z], table[y][x][z])
    for rows in table:
        for i, j in product(n, repeat=2):
            equal(sum(a*b for a, b in zip(rows[i], rows[j])), 16 * int(i == j))
    # Arbitrary common pair signs. Check all normalized rectangles.
    modulated = [[[table[x][y][z] * sign(x*z + (y | z).bit_count())
                   for z in n] for y in n] for x in n]
    varying = 0
    for x, u, y, v in product(n, repeat=4):
        a, b = pairs[x ^ u]
        c, d = pairs[y ^ v]
        coef = mul(a, c)
        base = mul(a, d) ^ mul(b, c)
        rows = modulated[x][y], modulated[u][v], modulated[x][v], modulated[u][y]
        actual = [p*q*r*s for p, q, r, s in zip(*rows)]
        equal(actual, [sign(base ^ mul(coef, e)) for e, f in pairs])
        varying += int(sum(actual) == 0)
    # Best additive fit to the multiplication table, optimizing columns.
    fits = []
    for tail in product(k, repeat=3):
        alpha = (0,) + tail
        counts = [[mul(a, c) ^ alpha[a] for a in k] for c in k]
        fits.append(sum(max(row.count(v) for v in k) for row in counts))
    return varying, max(fits), sum(fits), sum(sum(map(sum, row)) for row in table)


def squared(exponents):
    # Sixth roots in the basis (1/2, i sqrt(3)/2).
    roots = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
    x, y = zip(*(roots[e % 6] for e in exponents))
    return Q(sum(x)**2 + 3 * sum(y)**2, 4)


def phases():
    paired_arg = 0
    opposite = 0
    single = 0
    count = 0
    # All signed exponent differences. The eight possible signs on
    # the quotient have even weight and preserve this enumeration.
    for diffs in product(range(6), repeat=4):
        if sum(diffs) % 2:
            count += 1
            single = max(single, squared(diffs))
            paired_arg = max(paired_arg, squared(diffs + tuple(-e for e in diffs)))
            opposite = max(opposite, squared(diffs + tuple(3-e for e in diffs)))
    theta2 = (Q(1) + 7 * Q(7, 8)) / 8
    equal(Q(13, 16)**16 * 4 < 1, True)
    return count, single / 16, paired_arg / 64, opposite / 64, theta2


def footprints():
    gates = []
    for level in range(1, 5):
        w = 2**level
        gates.extend(((1 << w)-1) << start for start in range(0, 16, w))
    slack = []
    for mask in range(1, 1 << 16):
        active = sum((g & mask).bit_count() >= 2 for g in gates)
        slack.append(active - mask.bit_count() + 1)
    sums = []
    for w in range(1, 33):
        charges = [min(Q(2**k), Q(w*w, 2**k)) for k in range(12)]
        sums.append(sum(charges) / w)
    return len(gates), sum(g.bit_count() for g in gates), min(slack), sum(slack), max(sums)


def frequency():
    # Exhaust affine guesses for two products.
    guesses = []
    for a, b, c in product(range(16), range(16), range(4)):
        hits = 0
        for y, z in product(range(4), repeat=2):
            u = y + 4*z
            t = ((u & a).bit_count() % 2) + 2*((u & b).bit_count() % 2)
            equal((sign(t), sign(t//2)), (chi(a, u), chi(b, u)))
            hits += int((t ^ c) == (y & z))
        guesses.append(hits)
    # All nonzero ternary scores on two bits, and every disjoint shift.
    scores = events = tight = 0
    for values in product(range(3), repeat=4):
        if any(values):
            scores += 1
            spec = {u for u in range(4)
                    if sum(chi(x, u)*v for x, v in enumerate(values)) % 3}
            support = sum(v != 0 for v in values)
            equal(len(spec) * support >= 4, True)
            for t in range(4):
                if spec.isdisjoint({u ^ t for u in spec}):
                    for direction in (1, -1):
                        events += 1
                        count = sum((1 + direction * chi(t, x)) * v % 3 != 0
                                    for x, v in enumerate(values))
                        equal(2 * len(spec) * count >= 4, True)
                        tight += int(2 * len(spec) * count == 4)
    return max(guesses), sum(guesses), scores, events, tight


def interpolate():
    # A shifted window, integer probabilities over 4096 triples.
    n = 4096
    center = n // 8
    start = center - 320
    values = [r % 2 for r in range(start, center + 321)]
    coeff = []
    for _ in range(len(values)):
        coeff.append(values[0])
        values = [(b-a) % 3 for a, b in zip(values, values[1:])]
    equal(values, [])
    for _ in range(start):
        for i in reversed(range(len(coeff)-1)):
            coeff[i] = (coeff[i] - coeff[i+1]) % 3
    # Independent replay using the Pascal recurrence.
    basis = [1] + [0] * (len(coeff)-1)
    checks = 0
    for row in range(center + 321):
        if row >= start:
            equal(sum(a*b for a, b in zip(coeff, basis)) % 3, row % 2)
            checks += 1
        basis = [1] + [(a+b) % 3 for a, b in zip(basis, basis[1:])]
    return checks, sum(coeff), sum(i*a for i, a in enumerate(coeff))


def residue():
    # Compare twice the real and imaginary/sqrt(3) coordinates exactly.
    rows = []
    for tau, score in product((-1, 1), range(3)):
        x, y = ((2, 0), (-1, 1), (-1, -1))[score]
        u = int(tau == 1 and score != 0)
        v = int(tau == -1 and score == 0)
        w = u * y
        e0 = 2*x - 1 - 3*tau
        ep = (1+tau)*(x-2), (1+tau)*y
        equal(e0, 6*(v-u))
        equal(ep, (-6*u, 2*w))
        rows.append((e0, *ep))
    cost = Q(1, 1024) + Q(231, 1000) / Q(49, 100)**2
    equal(cost < Q(31, 32), True)
    equal(Q(1, 2) - Q(7, 1024) > Q(49, 100), True)
    weighted = []
    for a, b in product(range(2), repeat=2):
        weighted.append(Q(4, 3)*(-3+3*(a+b))**2 + 9 + 12*(a-b)**2)
    return tuple(rows), cost, max(weighted)


def moments():
    # A two-bit row, ordinary labels (bit,bit), one exceptional
    # quadratic with a pure column term and a separate local phase.
    n = range(4)
    labels = tuple((x % 2, x // 2) for x in n)
    tuples = [(a, b, c, d) for a, b, c, d in product(n, repeat=4)
              if all((labels[a][i] + labels[b][i] - labels[c][i]
                      - labels[d][i]) % 3 == 0 for i in range(2))]
    total = 0
    direct = 0
    guesses = 0
    for y, z in product(n, repeat=2):
        pure = (y & z).bit_count() % 2
        target = [chi(x, y & z) for x in n]
        for bit in (0, 1):
            phases = [(x & z).bit_count() + (bit ^ ((x & y).bit_count() % 2))
                      for x in n]
            m = 0
            for u, v in product(range(3), repeat=2):
                e = [2*(phases[x]+i*u+j*v) for x, (i, j) in enumerate(labels)]
                f = [a + (3 if b == -1 else 0) for a, b in zip(e, target)]
                equal([c-a for c, a in zip(f, e)], [3*(1-b)//2 for b in target])
                m += squared(e) * squared(f)
            guesses += m
            if bit == pure:
                direct += m
                for a, b, c, d in tuples:
                    power = phases[a]+phases[b]-phases[c]-phases[d]
                    total += target[b]*target[d]*(2 if power % 3 == 0 else -1)
    equal(direct, Q(total*9, 2))
    equal(guesses >= direct, True)
    norm = 16*9*4**4
    return len(tuples), direct / norm, guesses / norm


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i, x in enumerate(v):
            if x:
                if i not in pivots:
                    inv = pow(x, -1, p)
                    pivots[i] = [inv * a % p for a in v]
                    break
                v = [(a-x*b) % p for a, b in zip(v, pivots[i])]
    return len(pivots)


def polars():
    # Enumerate every mixed block of two disjoint three-spaces.
    counts = [0]*4
    for data in product(range(2), repeat=9):
        matrix = [data[i:i+3] for i in range(0, 9, 3)]
        counts[rank(matrix, 2)] += 1
    walsh = [sum(chi(x, y) * sign(x == 7) for x in range(8)) for y in range(8)]
    costs = []
    for m in range(256, 513):
        t = m // 2
        costs.append(8*(m-t)*(m-t-1) - m*m)
    return tuple(counts), Q(sum(map(abs, walsh)), 8), min(costs)


def multiply(a, b, p):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j == 0:
                out[i | j] = (out.get(i | j, 0) + x*y) % p
    return {i: x for i, x in out.items() if x}


def intersection():
    # Common annihilator by matched perturbation, even at a zero product.
    ans = []
    for p in (2, 3, 5):
        x, y, z = {1: 1}, {2: 1}, {4: 1}
        u = {1: 1, 2: 1}
        v = {1: 1, 2: p-1}
        equal(multiply(u, v, p), {})
        a = multiply(u, y, p)
        b = multiply(x, v, p)
        equal((a[3] + b[3]) % p, 0)
        top = multiply(x, y, p)
        equal(a, top)
        equal(multiply(v, y, p), top)
        # Three forms confined to x,y. A last one projects to z.
        full = multiply(top, z, p)
        for factor in (u, v, x, {1: 1, 4: 1}):
            equal(any(multiply(factor, {i: 1}, p) == full for i in (3, 5, 6)), True)
        ans.append((b[3], tuple(full)))
    return tuple(ans)


def products():
    # Mixed bases over several characteristics. The stacked matrix
    # tests every possible multiplier, including after deleting columns.
    tests = []
    for p in (2, 3, 5):
        basis = [[int(i == j) for j in range(6)] for i in range(6)]
        for i, j in [(0, 4), (3, 2), (2, 0), (1, 5), (4, 3), (5, 4), (0, 1)]:
            basis[i] = [(a+b) % p for a, b in zip(basis[i], basis[j])]
        equal(rank(basis, p), 6)
        forms = [{1 << i: a for i, a in enumerate(row) if a} for row in basis]
        columns = [multiply(x, y, p) for x in forms[:3] for y in forms[3:]]
        profile = []
        for e in range(3):
            src = [i for i in range(64) if i.bit_count() == e]
            dest = [i for i in range(64) if i.bit_count() == e+2]
            maps = []
            for col in columns:
                images = [multiply({i: 1}, col, p) for i in src]
                maps.append([[g.get(j, 0) for g in images] for j in dest])
            ranks = []
            for omit in combinations(range(9), 2-e):
                stack = [row for i, block in enumerate(maps) if i not in omit for row in block]
                ranks.append(rank(stack, p))
            equal(set(ranks), {comb(6, e)})
            profile.append((len(ranks), sum(ranks)))
        tests.append((sum(map(len, columns)), tuple(profile)))
    return tuple(tests)


CASES = (gram, slices, phases, footprints, frequency, interpolate,
         residue, moments, polars, intersection, products)


def witness():
    return {case.__name__: case() for case in CASES}


def reference():
    r = Q(1, 4**20)
    # Per three-column fiber, two ordered pairs agree in sign, four disagree.
    gram5 = (8*(2+r)**5 + 16*(2-r)**5) / 256
    zero = (0, 0, 0)
    error = ((6, 0, 0), zero, zero, zero, (-6, -6, 2), (-6, -6, -2))
    injective = ((36, 36), (9, 54), (1, 15))
    return {
        'gram': (128, 24, gram5),
        'slices': (36864, 9, 544, -128),
        'phases': (648, Q(13, 16), Q(49, 64), Q(3, 4), Q(57, 64)),
        'footprints': (15, 64, 0, 44526, Q(189, 64)),
        'frequency': (9, 4096, 80, 144, 144),
        'interpolate': (641, 744, 256844),
        'residue': (error, Q(338263, 351232), 21),
        'moments': (36, Q(25, 256), Q(25, 128)),
        'polars': ((1, 49, 294, 168), Q(5, 2), 64512),
        'intersection': ((1, (7,)), (2, (7,)), (4, (7,))),
        'products': ((66, injective), (69, injective), (69, injective)),
    }


def data_checks():
    data = witness()
    checks = {name: (lambda w, k=name, target=value: w[k] == target)
              for name, value in reference().items()}
    faults = {}
    for label, case, path, replacement in (
        ('retain-diagonal', 'gram', (1,), 36),
        ('drop-cubic', 'slices', (0,), 0),
        ('extra-incidence', 'slices', (1,), 10),
        ('omit-affine-flip', 'phases', (3,), 1),
        ('lose-shift-zero', 'phases', (4,), Q(7, 8)),
        ('miss-ancestor', 'footprints', (2,), -1),
        ('affine-overfit', 'frequency', (0,), 10),
        ('empty-error-spectrum', 'frequency', (3,), 0),
        ('short-window', 'interpolate', (0,), 640),
        ('swap-orientation', 'residue', (0, 4, 2), -2),
        ('drop-orthogonality', 'moments', (0,), 256),
        ('remove-pure-guess', 'moments', (2,), Q(25, 256)),
        ('singular-count', 'polars', (0, 3), 167),
        ('drop-top', 'intersection', (1, 1, 0), 0),
        ('kernel-mod-two', 'products', (0, 1, 2, 1), 14),
        ('kernel-mod-three', 'products', (1, 1, 1, 1), 53),
    ):
        def change(values, route):
            if not route:
                return replacement
            i = route[0]
            return values[:i] + (change(values[i], route[1:]),) + values[i+1:]
        edit = change(data[case], path)
        node = edit
        for index in path:
            node = node[index]
        equal(node, replacement)
        faults[label] = (case, {**data, case: edit})
    return data, checks, faults


if __name__ == '__main__':
    certificate, predicates, changes = data_checks()
    equal(len(changes), 16)
    for category, changed in changes.values():
        equal([k for k, test in predicates.items() if not test(changed)], [category])
    equal(certificate, reference())
    print("83X exact replay OK", len(certificate), "families", len(changes), "data checks")

