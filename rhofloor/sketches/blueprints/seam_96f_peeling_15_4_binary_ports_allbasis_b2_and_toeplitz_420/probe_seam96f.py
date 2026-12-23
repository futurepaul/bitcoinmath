"""Finite exact checks for the six arguments in 96F."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, isqrt, prod


def rank(words):
    pivots = {}
    for word in words:
        while word:
            i = word.bit_length()
            if i in pivots:
                word ^= pivots[i]
            else:
                pivots[i] = word
                break
    return len(pivots)


def clock():
    # Aggregate binary shapes with a repeated test x. Values 0,1
    # are constants, 2 denotes a surviving tree. Include gate signs.
    # (leaf count, product count, internal count, value)
    unit = (1, 0, 0, 2)
    zero = (0, 0, 0, 0)
    one = (0, 0, 0, 1)

    def join(left, right, mul):
        a, b, c, x = left
        d, e, f, y = right
        if x == 2 and y == 2:
            return a+d, b+e+mul, c+f+mul*int(b+e != 0), 2
        if mul and min(x, y) == 0:
            return zero
        if x == 2:
            return left
        if y == 2:
            return right
        return (zero, one)[(x*y if mul else x^y)]

    # Each state carries original, restricted, count of x,
    # actual signed excess of absorptions, direct x in XOR, literal flag.
    pool = {1: {(unit, unit, 0, 0, 0, 0),
                (unit, zero, 1, 0, 1, 1),
                (unit, one, 1, 0, 1, 1)}}
    for n in range(2, 7):
        items = set()
        for split in range(1, n):
            for left, right in product(pool[split], pool[n-split]):
                v, w, m, h, ax, lx = left
                r, s, k, g, ay, ly = right
                for gate in range(2):
                    if gate and (lx*k+ly*m):
                        continue
                    if not gate and ax+ay > 1:
                        continue
                    charge = h+g+gate*(lx*(1-2*w[3])+ly*(1-2*s[3]))
                    new = join(w, s, gate)
                    for signed in ((new,) if new[3] == 2 else (zero, one)):
                        items.add((join(v, r, gate), signed, m+k,
                                   charge, (1-gate)*(ax+ay), 0))
        pool[n] = items

    def price(node):
        leaves, gates, internal, value = node
        return 11*leaves-4*gates+2*internal

    result = []
    for states in pool.values():
        gaps = [price(v)-price(w)-11*m-4*h
                for v, w, m, h, direct, lit in states if m]
        result.append((len(gaps), min(gaps), gaps.count(0), sum(gaps)))
    return tuple(result)


def powers(values, order):
    basis = {0, 15}
    for x in values:
        basis.update((x, x^15))
    vectors = []
    for x in basis:
        row = 1
        for step in range(order):
            width = 5**step
            row = sum(row << (width*i) for i in range(5)
                      if (16+x) >> i & 1)
        vectors.append(row)
    return rank(vectors)-2


def wedge(n, monomials):
    return rank(sum(1 << (m|x) for m in monomials if not m&x)
                for x in range(1 << n))


def geometry():
    tables = (1, 2, 4, 8)
    stats = []
    for j in range(1, 4):
        a = powers(tables, j)
        b = powers((3, 5), j)
        outcomes = []
        for gate in range(16):
            values = [sum(((gate >> (((x >> i & 1) << 1)
                                     + (y >> i & 1))) & 1) << i
                          for i in range(4))
                      for x, y in product(tables, (3, 5))]
            outcomes.append(powers(values, j))
        stats.append((a, b, max(outcomes), sum(outcomes), a+b+2*a*b))
    blocks = (3, 12, 48, 192)
    ranks = tuple(wedge(8, blocks[:j]) for j in range(1, 5))
    # (x1 x2 + x3 x4)(x5 x6 + x7 x8)
    mixed = wedge(8, tuple(x|y for x, y in product(blocks[:2], blocks[2:])))
    return tuple(stats), ranks, mixed


def polar():
    # Failure of a successive bit is membership in the later-row span.
    rows = (1,)
    erasures = (Q(1, 2),)
    for j in range(3):
        n = len(rows)
        rows = tuple(item for r in rows for item in (r, r^(r << n)))
        erasures = tuple(v for z in erasures for v in (2*z-z*z, z*z))
    n = len(rows)
    counts = []
    for i in range(n):
        counts.append(sum(rank(r&mask for r in rows[i:]) ==
                          rank(r&mask for r in rows[i+1:])
                          for mask in range(1 << n)))
    selected = [r for r, z in zip(rows, erasures) if z <= Q(1, 4)]
    lost = sum(rank(r&mask for r in selected) != len(selected)
               for mask in range(1 << n))
    return rows, tuple(counts), tuple(z*(1 << n) for z in erasures), lost


def inner():
    # Six-column instance. Exact conditional expectation by enumerating
    # choices of the remaining nonzero-combination bits column by column.
    n = 6
    def charge(cols):
        result = Q(0)
        for mask in range(1 << n):
            if mask.bit_count() < 3:
                result += 1
                continue
            for a in (1, 2, 3):
                if any((a&v).bit_count() & 1 for i, v in enumerate(cols)
                       if mask >> i & 1):
                    continue
                result += Q(1, 1 << (mask >> len(cols)).bit_count())
        return result

    cols = ()
    trace = [charge(cols)]
    for step in range(n):
        best, col = min((charge(cols+(v,)), v) for v in range(4))
        cols += (col,)
        trace.append(best)
    failures = sum(rank(v for i, v in enumerate(cols) if mask >> i & 1) < 2
                   for mask in range(1 << n))
    return cols, tuple(trace), failures

def markers():
    # Test the two-kill argument including the derivative case, and a
    # separate prime circle for the simultaneous progression cover.
    g, r = 64, 16
    gamma = 7*g+5
    end = (r+5)*g
    keep = set(range(0, g, 16))
    profile = []
    for marks in ((0, 1, 3), (0, 1)):
        live = {s+m for s, m in product(keep, marks)}
        hits = [sum(j+m in live for m in (0, 1, 3))
                for j in range(-gamma, 4*g-3) if j not in keep]
        profile.append((len(hits), sum(hits), max(hits), len(live)))
    counts = [sum(end <= j+(5+u)*g and j+(6+u)*g <= end+gamma
                  for u in range(r)) for j in range(4*g-3, end)]
    prime = 1009
    sets = [{i for i in range(prime) if min(t*i % prime, -t*i % prime) <= 113}
            for t in range(1, 10)]
    return (tuple(profile), (min(counts), max(counts), sum(counts)),
            len(set.union(*sets)), len(set.intersection(*sets)))


def expbounds(x):
    partial = sum(Q(x)**i * Q(1, factorial(i))
                  for i in range(33))
    return partial, partial+2*Q(x)**33*Q(1, factorial(33))


def budgets():
    primes = tuple(p for p in range(3, 1622, 2)
                   if all(p%d for d in range(2, isqrt(p)+1)))
    den = sum(Q(1, p*p) for p in primes)
    _, upper = expbounds(2)
    # Natural-log margins certified by positive rational differences.
    margins = [Q(21, 100)-den, expbounds(Q(16, 23))[0]-2,
               expbounds(Q(661, 500))[0]-Q(15, 4),
               expbounds(Q(7, 10))[0]-2]
    for t, u, rate, delta, support in (
            (Q(11, 25), 1, Q(43, 2000), 420, 420),
            (Q(47, 100), 3, Q(137, 1000), 2400, 50)):
        mgf = Q(1, 2)+(u-1+Q(1, expbounds(u)[0]))*Q(1, u*u)
        margins.extend((1-mgf*expbounds(rate+u*(1-2*t))[1],
                        256*6*(Q(1, 2)-t)**2-Q(7, 10)-Q(1600, delta),
                        256*rate-u*Q(21, 100)-Q(14, 10)-Q(1600, support)))
    margins.extend((expbounds(Q(94, 100)-Q(154, 1000))[0]-(upper-3)*Q(1, 2),
                    256*Q(154, 1000)-2*upper*Q(21, 100)-Q(14, 10)-32))
    return len(primes), prod(primes).bit_length(), tuple(int(x*10**6) for x in margins)


def mul(a, b):
    result = 0
    while b:
        if b&1:
            result ^= a
        a <<= 1
        if a&16:
            a ^= 19
        b >>= 1
    return result


def power(a, n):
    result = 1
    for i in range(n):
        result = mul(result, a)
    return result


def fourier():
    p = 5
    w = power(2, 3)
    def flags(order):
        a = [[power(w, i*j) for j in order] for i in range(p)]
        pivots = []
        for x in range(p):
            col = [r[x] for r in a]
            inv = power(col[x], 14)
            if mul(inv, col[x]) != 1:
                raise ValueError("singular leading minor")
            part = [[mul(z, mul(inv, v)) for v in a[x]] for z in col]
            pivots.append(part)
            a = [[z^v for z, v in zip(r, s)] for r, s in zip(a, part)]
        return pivots

    left, right = flags(range(p)), flags(range(p-1, -1, -1))
    def outside(i, j, x, y):
        return x > i or y > j or x+y >= p

    violations = sum(outside(i, j, x, y)
                     for i, j, x, y in product(range(p), repeat=4))
    if violations != 625-sum((p-x)*(p-y) for x in range(p) for y in range(p-x)):
        raise ValueError("triangular complement")
    # Every spectral singleton, using the reverse frequency column.
    count = 0
    for i, j, z in product(range(p), repeat=3):
        total = 0
        for x, y in product(range(p), repeat=2):
            term = mul(left[x][i][z], right[y][j][p-1-z])
            if term:
                if outside(i, j, x, y):
                    raise ValueError("outside flags")
                count += 1
                total ^= term
        if total != power(w, (i+j)*z):
            raise ValueError("sum kernel")
    # Two-digit support bound, using integer midpoint scores in tenths.
    indices = tuple(product((1, 3, 5, 7, 9), repeat=2))
    high = [v for v in indices if sum(v) >= 9]
    pairs = [(x, y) for x, y in product(high, repeat=2)
             if all(a+b <= 10 for a, b in zip(x, y))]
    support = set()
    for x, y in pairs:
        for i, j in product(indices, repeat=2):
            if all(a <= b for a, b in zip(x+y, i+j)):
                support.add((i, j))
    envelope = {(i, j) for i, j in product(indices, repeat=2)
                if sum(max(0, 10-a-b) for a, b in zip(i, j)) <= 2}
    return w, count, len(high), len(pairs), len(support), len(envelope), len(support-envelope)


def routing():
    # Eight chunks with two features each, five slots.
    graph = tuple(combinations(range(5), 3))[:8]
    ways = []
    for a, b in combinations(graph, 2):
        ways.append(sum(len(set(slots)) == 4
                        for slots in product(a, a, b, b)))
    cover = [sum(bool(set(slots).intersection(chunk)) for chunk in graph)
             for slots in combinations(range(5), 2)]
    rms = []
    for reads in ((0, 1, 2, 3), (0, 1, 0, 1), (2, 2, 2, 2)):
        rms.append(Q(sum(sum(values[i] for i in reads)**2
                         for values in product((-1, 1), repeat=4)), 256))
    return len(ways), min(ways), sum(ways), tuple(cover), tuple(rms)

def finish():
    # All bottom/internal shapes through eight products.
    # Dummy affine masks make every attempted internal query fair.
    shapes = {0: {(0, 0, ((0, 0, 1),))}}
    summary = []
    for n in range(1, 9):
        states = set()
        for a in range((n-1)//2+1):
            b = n-1-a
            for (bl, il, left), (br, ir, right) in product(shapes[a], shapes[b]):
                if b == 0:
                    states.add((1, 0, ((1, 0, 1),)))
                    continue
                kernel = {}
                for c, d, mass in left:
                    # Absorb or pass. The centered passage noise is d/2.
                    key = (c+1, d-1)
                    kernel[key] = kernel.get(key, 0)+mass*2**ir
                    for h, k, other in right:
                        key = (c+h+1, d+k+1)
                        kernel[key] = kernel.get(key, 0)+mass*other
                law = tuple(sorted((c, d, wt) for (c, d), wt in kernel.items()))
                states.add((bl+br, il+ir+1, law))
        shapes[n] = states
        minimum = min(2*bottom+internal+d-2*c
                      for bottom, internal, law in states for c, d, wt in law)
        means = [Q(sum(c*wt for c, d, wt in law), 2**internal)
                 for bottom, internal, law in states]
        summary.append((len(states), minimum, max(means)))
    return tuple(summary)


def data_checks():
    """The fixed finite certificates are independent of the recomputations."""
    witness = {
        "peel": ((2, 0, 2, 0), (4, 0, 2, 6), (14, 0, 5, 64),
                 (51, 0, 12, 367), (148, 0, 27, 1434), (396, 0, 53, 4914)),
        "finish": ((1, 0, 1), (1, 0, Q(3, 2)), (2, 0, Q(5, 2)), (3, 0, Q(11, 4)),
                   (6, 0, Q(13, 4)), (11, 0, Q(15, 4)), (24, 0, Q(19, 4)),
                   (47, 0, Q(39, 8))),
        "geometry": (((3, 2, 3, 40, 17), (7, 4, 8, 92, 67), (8, 4, 10, 104, 76)),
                     (64, 96, 112, 120), 36),
        "polar": ((1, 17, 5, 85, 3, 51, 15, 255),
                  (255, 225, 207, 81, 175, 49, 31, 1),
                  (255, 225, 207, 81, 175, 49, 31, 1), 67),
        "inner": ((1, 2, 3, 1, 2, 3),
                  (Q(2107, 64), Q(247, 8), Q(445, 16), 25, Q(97, 4), 23, 22), 10),
        "markers": (((702, 24, 1, 12), (702, 16, 1, 8)),
                    (2, 7, 5789), 1009, 25),
        "budgets": (256, 2300, (7824, 5016, 915, 13752, 202, 1020076,
                                84476, 791, 15733, 1042000, 72, 2920596)),
        "fourier": (8, 546, 15, 5, 155, 345, 0),
        "routing": (28, 8, 332, (8, 8, 7, 7, 7, 7, 7, 7, 7, 7),
                    (Q(1, 4), Q(1, 2), 1)),
    }
    methods = {"peel": clock, "finish": finish, "geometry": geometry,
               "polar": polar, "inner": inner, "markers": markers,
               "budgets": budgets, "fourier": fourier, "routing": routing}

    def make_check(name, compute):
        actual = compute()
        def check(candidate):
            return candidate[name] == actual
        return check

    obligations = {name: make_check(name, fn) for name, fn in methods.items()}
    changes = (
        ("slack", "peel", (5, 1), -1),
        ("omitted-bottom", "finish", (1, 2), 2),
        ("mixed-rank", "geometry", (2,), 35),
        ("successive", "polar", (1, 4), 174),
        ("live-mask", "inner", (2,), 11),
        ("derivative", "markers", (0, 1, 2), 2),
        ("prime-count", "budgets", (0,), 255),
        ("rank-budget", "budgets", (2, 8), -1),
        ("opposite-columns", "fourier", (6,), 1),
        ("slot-cover", "routing", (3, 3), 6),
        ("alias", "routing", (4, 2), Q(1, 4)),
    )
    mutations = {}
    def alter(value, path, new):
        if not path:
            return new
        i = path[0]
        return value[:i]+(alter(value[i], path[1:], new),)+value[i+1:]
    for label, name, path, new in changes:
        copy = witness.copy()
        copy[name] = alter(witness[name], path, new)
        mutations[label] = (name, copy)
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for name, predicate in obligations.items():
        if predicate(witness) is not True:
            raise ValueError(name)
        print("PASS", name, witness[name])
    for label, (expected, damaged) in mutations.items():
        for name, predicate in obligations.items():
            if predicate(damaged) is not (name != expected):
                raise ValueError((label, name))
        print("PASS", label, expected)
    print("PASS all", len(obligations), len(mutations))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
