"""Small exact instances of the six arguments. No external dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def vectors(p, n):
    return product(range(p), repeat=n)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rank(rows, p):
    piv = {}
    for v in rows:
        w = tuple(a % p for a in v)
        for i in piv:
            w = tuple((a-w[i]*b) % p for a, b in zip(w, piv[i], strict=True))
        if any(w):
            k = next(i for i, a in enumerate(w) if a)
            piv[k] = tuple(a*pow(w[k], -1, p) % p for a in w)
    return len(piv)


def walk():
    u = F(17, 16)
    floor = u**2
    gaps = []
    for i, j in vectors(7, 2):
        x, y = u**i, u**j
        upper = u**5-floor + u**3*max(0, x-floor) + u*x*max(0, y-floor)
        gaps.append(upper-max(0, u*x*y-floor))
    rate = F(0)
    for _ in range(3):
        rate = u**4*rate + u**4 - 1
    return (min(gaps), max(gaps), rate, (u**4-1)-(u**5-floor),
            (u-1)*(u+1-u**4), tuple(4*w*w*(w+3)*w for w in (2, 3, 4)))


def closure():
    basis = [v for v in vectors(2, 4)]
    spaces = {frozenset([basis[0]])}
    for z in basis:
        spaces |= {s | frozenset(tuple(a^b for a, b in zip(x, z)) for x in s)
                   for s in spaces}
    def close(s):
        def val(j):
            dim = sum(all(j[i] or not x[i] for i in range(4))
                      for x in s).bit_length()-1
            return 2*dim-sum(j)
        mask = max(vectors(2, 4), key=lambda j: (val(j), sum(j)))
        return frozenset(tuple(a^b for a, b in zip(x, z)) for x in s for z in basis
                         if all(m or not b for m, b in zip(mask, z)))
    c = {s: close(s) for s in spaces}
    return len(c), sum(map(len, c.values())), sum(not c[x] <= y
                for x in c for y in set(c.values()) if x <= y)


def gadget():
    fibers = [[v for v in vectors(2, 6) if dot(v[:3], v[3:]) % 2 == z]
              for z in range(2)]
    def stats(xs):
        bias = max(abs(sum((-1)**dot(x, a) for x in xs))
                   for a in vectors(2, 6) if any(a))
        spans = tuple(rank([tuple(a-b for a, b in zip(x, xs[0])) for x in xs], p)
                      for p in (2, 3))
        return len(xs), bias, spans
    # Sixth roots in the integral basis (1, exp(pi*i/3)).
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    def norm(z):
        x, y = z
        return x*x+x*y+y*y
    return (tuple(map(stats, fibers)), tuple(norm((a+1, b)) for a, b in roots),
            (1+2*F(19, 20)**128)**8 < F(3, 2))


def score():
    # Conditional formal miss scores on a rank-two mixed pattern.
    pts = list(product(range(2), range(3)))
    miss = {x for x in pts if not all(x)}
    def at(x, cols):
        cell = [y for y in pts if all(x[i] == y[i] for i in cols)]
        return F(len(miss.intersection(cell)), len(cell))
    gains = []
    for order in permutations(range(2)):
        for i in range(2):
            for x in pts:
                cell = [y for y in pts if all(x[k] == y[k] for k in order[:i])]
                old = at(x, order[:i])
                new = [at(y, order[:i+1]) for y in cell]
                if sum(new) != len(cell)*old:
                    return ()
                if old:
                    gains.append(max(new)*F(old.denominator, old.numerator))
    return at((0, 0), ()), max(gains), len(gains)


def pivots():
    # Each row has a guard bit and three possible fresh pivot positions.
    # A later pivot is chosen after matching earlier successful columns.
    rows = [(0,1,1,0, 0,1,0,0, 0,1,0,0),
            (0,1,0,1, 0,1,1,0, 0,0,1,0),
            (0,0,1,0, 0,1,0,0, 0,1,1,1)]
    distribution = Counter()
    for choices in product(list(product(range(4), range(2))), repeat=3):
        chosen, piv = [], []
        for i, (survivor, pin) in enumerate(choices):
            trial = chosen+[rows[i]]
            fresh = [j for j in (4*i+1, 4*i+2, 4*i+3) if
                     rank([[row[k] for k in piv+[j]] for row in trial], 3) == len(trial)]
            if not fresh:
                return ()
            j = fresh[0]
            if 4*i+survivor == j and pin == i % 2:
                chosen.append(rows[i])
                piv.append(j)
        if rank([[row[k] for k in piv] for row in chosen], 3) != len(chosen):
            return ()
        distribution[len(chosen)] += 1
    return tuple(distribution[i] for i in range(4))


def clones():
    counts = []
    for keep in range(4):
        for pins in vectors(2, 3):
            vals = [pins[:keep]+(b ^ (sum(pins) % 2),)+pins[keep:] for b in range(2)]
            counts.append(tuple(sum(x) % 2 for x in vals))
    # For a prescribed pair in one group, the specified third pivot must live.
    return len(counts), len(set(counts)), counts[0], sum(1 for keep in range(4)
              for pins in vectors(2, 3) if keep == 2 and pins[:2] == (1, 0))


def mask():
    # Two mask rows in each field and two non-coordinate memories.
    histories = []
    for a, b in permutations(range(6), 2):
        d = 0
        for p in (2, 3):
            rows = [tuple(int(k == i)-int(k == z+2) for k in range(8))
                    for i, z in enumerate((a, b))]
            h = [tuple(int(k == 0)-int(k == 2) for k in range(8)),
                 tuple(int(k == 1)-int(k == 3) for k in range(8))]
            d += 4-rank(rows+h, p)
        histories.append(4**d)
    hits = sum((z % 2 != 0 and (z-1) % 3 != 0) for z in range(2))
    return hits, F(sum(histories), len(histories)), max(histories)


def packing():
    # Joint increments with a binary and a ternary projection.
    cols = [(1, 1), (1, 2), (0, 1), (1, 0)]*2
    sums = Counter()
    for v in vectors(2, len(cols)):
        sums[tuple(sum(x*y[j] for x, y in zip(v, cols)) % p
                   for j, p in enumerate((2, 3)))] += 1
    return tuple(sums[x] for x in sorted(sums)), (1+2*F(3, 4)**16)**4 < 2


def triggers():
    out = []
    for p in (2, 3):
        tab = [[int(any((x+a) % p and (x+b) % p for x in range(p)))
                for b in range(p)] for a in range(p)]
        const = [[(x+a) % p for x in range(p)] for a in range(p)]
        out.append((rank(tab, p), sum(map(sum, tab)), rank(const, p)))
    return tuple(out)


def cover():
    # Spans, rather than the sizes of minimal activity covers, pay per round.
    tests = [({0, 1}, (1, 0, 0)), ({2}, (1, 0, 0)), ({0, 2}, (0, 1, 0)),
             ({1, 2}, (0, 0, 1)), ({1}, (0, 1, 1))]
    spans, record = [], []
    while True:
        pool = [i for i, (_, v) in enumerate(tests)
                if rank(spans+[v], 2) > rank(spans, 2)]
        if not pool:
            break
        def union(ids):
            return set().union(*(tests[i][0] for i in ids))
        for i in reversed(pool.copy()):
            if union(set(pool)-{i}) == union(pool):
                pool.remove(i)
        private = [min(tests[i][0]-union(set(pool)-{i})) for i in pool]
        spans.extend(tests[i][1] for i in pool)
        record.append((tuple(pool), tuple(private), rank(spans, 2)))
    return record


def crt():
    def val(p, s, d):
        a, keep = 1, 1
        while a*a <= s:
            keep *= 1-pow(comb(d, a), p-1, p)
            a *= p
        return keep
    hits = tuple(tuple(d for d in range(s+1) if val(2, s, d)*val(3, s, d))
                 for s in range(1, 101))
    return sum(map(len, hits)), sum(map(sum, hits)), tuple(
           sum(val(p, 16, j) for j in range(17)) for p in (2, 3))


def private():
    # One private coordinate per copy, tested against non-coordinate spaces.
    e = list(zip(*[tuple(int(i == j) for i in range(6)) for j in range(6)]))
    menus = [[e[0], e[3]], [e[1], e[5]], [e[2], (0, 1, 0, 0, 1, 0)]]
    missed = []
    for a, b in product(range(3), range(3, 6)):
        missed.append(sum(rank(h+[e[a], e[b]], 2) > 2 for h in menus))
    return tuple(missed), sum(v == len(menus) for v in missed)


def graph():
    # Start with a cycle and take the other permutations to be identities.
    arcs = [(i, (i+1) % 6) for i in range(6)]
    exits = tuple(min(sum((a in s) != (b in s) for a, b in arcs)
                      for s in combinations(range(6), k)) for k in (1, 2, 3))
    # Add a second copy to meet the three-set condition.
    charges = Counter(sum((v[i-1]^v[i]) != (i == 0) for i in range(6))
                      for v in vectors(2, 6))
    return tuple(2*a for a in exits), tuple(sorted(charges.items())), 2**14-16*9*2


def sparse():
    n, u = 7, 3
    choices = list(combinations(range(n), u))
    common = Counter(len(set(a) & set(b)) for a, b in product(choices, repeat=2))
    rects = []
    for p in (2, 3):
        rows = []
        for d in range(n-1):
            def val(i, j):
                return int((j-i) % n == d)
            rows.append([val(i, j)-val(i, 0)-val(0, j)+val(0, 0)
                         for i, j in product(range(1, n), repeat=2)])
        rects.append(rank(rows, p))
    starters = tuple(F(comb(n, k)*comb(n, k)*factorial(k), 1)
                     for k in range(n+1))
    return tuple(sorted(common.items())), tuple(rects), tuple(
           starters[i+1]*F(1, starters[i]) for i in range(3, 7))


def cancellation():
    # Cancel CRT residuals with two independent switch banks per surviving row.
    a = [[3, 0, 2], [1, 3, 5], [3, 5, 4], [0, 2, 1]]
    count = 0
    for k in range(4):
        for rows in combinations(range(4), k):
            for cols in permutations(range(3), k):
                edges = list(zip(rows, cols))
                rem = lambda i, j: a[i][j]-a[0][j]-a[i][0]+a[0][0]
                total = sum(a[i][j] for i, j in edges)
                missing = sum(a[i][0] for i in range(4) if i not in rows)
                missing += sum(a[0][j]-a[0][0] for j in range(3) if j not in cols)
                base = sum(row[0] for row in a)+sum(a[0])-3*a[0][0]
                for i, j in edges:
                    h = -rem(i, j)
                    total += 3*(h % 2) + 4*(h % 3)
                if (total+missing-base) % 6:
                    return ()
                count += 1
    return count, base


def layers():
    # First count mod 2 with a common dense summand. Its unary outputs are
    # inputs to mod 3 and mod 6. Check full and all prefix recursions.
    results = Counter()
    for perm in permutations(range(5)):
        dense = sum((i+1)*(j+1) for i, j in enumerate(perm))
        correction = (-dense) % 2
        args = [int((dense+correction+int(i == j)) % 2 == 0)
                for i, j in enumerate(perm)]
        if args != [int(i != j) for i, j in enumerate(perm)]:
            return ()
        amount = sum(args)
        for p in (3, 6):
            for k in range(1, 6):
                for r in range(p):
                    left = sum(args[:k]) % p == r
                    right = sum(args[:k-1]) % p == (r-args[k-1]) % p
                    if left != right:
                        return ()
        results[amount % 6] += 1
    return tuple(sorted(results.items()))


def vacancy():
    # A surplus-six board. A linear vacancy combination is constant iff
    # row and column weights are opposite constants.
    out = []
    for p in (2, 3, 6):
        pairs = [(a, b) for a, b in vectors(p, 2) if (a+b) % p == 0]
        out.append((len(pairs), sum((8*a+2*b) % p for a, b in pairs)))
    return tuple(out)


def design():
    # Realize the color lift on each isolated root for gap six.
    sizes = []
    for p in (2, 3):
        roots = 6//p
        colors = range(p+1)
        mass = 0
        free = Counter()
        for word in product(colors, repeat=roots):
            mass += 1
            for i, c in enumerate(word):
                for j in colors:
                    free[i, j] += int(j != c)
        sizes.append((mass % p, sum(x % p for x in free.values()),
                      roots*(p+2), roots*p))
    return tuple(sizes)


def signed():
    sums = Counter()
    for a in permutations(range(4)):
        sign = (-1)**sum(a[i] > a[j] for i, j in combinations(range(4), 2))
        for k in range(4):
            for sub in combinations(enumerate(a), k):
                sums[sub] += sign
    live = [s for s in sums if sums[s]]
    wt = lambda s: sum((4-i)*(4-j) for i, j in s)
    return len(live), min(map(len, live)), min(map(wt, live)), min(live, key=wt)


def insert(v):
    table, record = [], []
    for a in v:
        h = 0
        while h < len(table):
            row = table[h]
            pos = next((j for j, b in enumerate(row) if b > a), len(row))
            if pos == len(row):
                row.append(a)
                break
            a, row[pos] = row[pos], a
            h += 1
        else:
            table.append([a])
        record.append(h)
    return tuple(map(len, table)), tuple(record)


def overlap():
    # Count the two expressions for first-row extension probability.
    tables = {}
    for n in (4, 6):
        nrec = {}
        for v in permutations(range(n)):
            shape, rec = insert(v)
            nrec.setdefault(shape[1:], set()).add(rec)
        tables[n] = {key: len(val) for key, val in nrec.items()}
    joint = sum(x*tables[6].get(key, 0) for key, x in tables[4].items())
    count = sum(insert(v)[1][-2:] == (0, 0) for v in permutations(range(6)))
    return joint, count, tuple(sum(x*x for x in t.values()) for t in tables.values())


def good():
    m, n = 5, 4
    profile = Counter()
    for k in range(n+1):
        for a in combinations(range(m), k):
            for b in permutations(range(n), k):
                hs = []
                for i in range(k):
                    h = 1+max((hs[j] for j in range(i) if b[j] < b[i]), default=0)
                    hs.append(h)
                left = all(a[i]-i >= h and b[i]-sum(c < b[i] for c in b) >= h
                           for i, h in enumerate(hs))
                if left:
                    profile[k] += 1
    return tuple(sorted(profile.items())), sum(profile.values())**2 <= factorial(m)*factorial(n)



def errors():
    result = []
    for x, y, z in vectors(2, 3):
        if z-x*y != z*(1-x)+z*x*(1-y)-x*y*(1-z):
            return ()
    for p in (2, 3):
        totals = []
        for f in vectors(2, 3):
            count = 0
            for s in vectors(p, 2):
                windows = []
                for r in vectors(p, 2):
                    z = all((f[0]*i+j*f[1]+f[2]) % p == 0 for i, j in zip(r, s))
                    windows.append(f[0]*z)
                if sum(windows) > 1:
                    return ()
                count += sum(windows)
            totals.append(count)
        result.append(tuple(totals))
    return tuple(result)


def prefix():
    # Z on a prefix, and the telescoping of the error budget.
    checks = 0
    for p in (2, 3):
        for f in vectors(2, 4):
            for r in vectors(p, 4):
                z = [int(dot(f[:i], r[:i]) % p == 0) for i in range(5)]
                err = [any(f[:j]) and z[j] for j in range(5)]
                for j in range(1, 5):
                    a, b = z[j-1], z[j]
                    if a-b != a*(1-b)-b*(1-a):
                        return ()
                    if err[j] != any(y*b for y in f[:j]):
                        return ()
                    checks += 1
    return checks


def towers():
    # Degree-two color test. Single old objects vanish after summing colors.
    return tuple(tuple(sum(prod(int(a != i) for i in ids)
                           for a in range(p+1)) % p for ids in ((0,), (0, 0), (0, 1)))
                 for p in (2, 3))


def grid():
    # The common z direction and all 3 x 8 pairs in dimension two per prime.
    grid_rows = [(a, b) for a in vectors(2, 2) for b in vectors(3, 2) if any(a) and any(b)]
    costs = []
    for subset in vectors(2, 3):
        left = {x for x, bit in zip(sorted(set(a for a, _ in grid_rows)), subset) if bit}
        right = {b for a, b in grid_rows if a not in left}
        costs.append(len(left)+len(right))
    return len(grid_rows), min(costs), max(costs)


def fibers():
    # Old joint syndrome, a pure extra bit and a ternary test.
    points = [v for v in vectors(2, 4) if dot(v[:2], v[2:]) % 2 == 1]
    freq = Counter()
    for x, y, z in product(points, repeat=3):
        syn = ((x[0]+y[0]+z[0]) % 2, (x[1]+y[1]+z[1]) % 3)
        freq[syn, x[2], (y[2]+z[3]) % 3] += 1
    law = Counter()
    for (key, b, c), count in freq.items():
        law[key] += count
    return tuple(sorted(law.values())), max(F(count, law[k]) for (k, b, c), count in freq.items())


def quad():
    # Vertex-disjoint square changes, recomputed from both perfect matchings.
    costs = [(1, 0, 0, 4), (0, 2, 1, 4), (3, 4, 1, 1), (0, 0, 0, 2)]
    changes = [a+d-b-c for a, b, c, d in costs]
    totals = {sum(row[0]+row[3] if bit else row[1]+row[2]
                  for bit, row in zip(v, costs)) % 6 for v in vectors(2, 4)}
    return tuple(changes), tuple(sorted(totals))


CASES = [
    (grid, (24, 3, 10)),
    (fibers, ((24, 24, 32, 40, 48, 48), F(1, 2))),
    (quad, ((5, 1, -1, 2), (0, 1, 2, 3, 4, 5))),
    (walk, (0, F(236113, 1048576), F(301147260519105, 281474976710656),
            F(51647, 1048576), F(51647, 1048576), (160, 648, 1792))),
    (closure, (67, 579, 0)),
    (gadget, (((36, 4, (6, 6)), (28, 4, (6, 6))), (4, 3, 1, 0, 1, 3), True)),
    (score, (F(2, 3), 3, 24)),
    (pivots, (343, 147, 21, 1)),
    (clones, (32, 1, (0, 1), 2)),
    (mask, (0, 14, 256)),
    (packing, ((42, 44, 42, 42, 44, 42), True)),
    (triggers, ((2, 2, 2), (1, 9, 2))),
    (cover, [((0, 1), (0, 2), 1), ((2, 3), (0, 1), 3)]),
    (crt, (100, 0, (3, 2))),
    (private, ((2, 3, 3, 3, 3, 2, 3, 3, 3), 7)),
    (graph, ((4, 4, 4), ((1, 12), (3, 40), (5, 12)), 16096)),
    (sparse, (((0, 140), (1, 630), (2, 420), (3, 35)), (6, 6),
              (4, F(9, 5), F(2, 3), F(1, 7)))),
    (cancellation, (73, 3)),
    (layers, ((0, 1), (2, 10), (3, 20), (4, 45), (5, 44))),
    (vacancy, ((2, 0), (3, 0), (6, 0))),
    (design, ((1, 0, 12, 6), (1, 0, 10, 6))),
    (signed, (96, 3, 10, ((1, 3), (2, 2), (3, 1)))),
    (overlap, (74, 74, (24, 720))),
    (good, (((0, 1), (1, 12), (2, 28), (3, 4)), True)),
    (errors, ((0, 0, 0, 0, 4, 4, 4, 4), (0, 0, 0, 0, 9, 9, 9, 9))),
    (prefix, 6208),
    (towers, ((0, 0, 1), (0, 0, 2))),
]


def damaged(x):
    if isinstance(x, (list, tuple)):
        return type(x)([damaged(x[0]), *x[1:]])
    return x+1


def data_checks():
    """Triple for mutate --data-checks."""
    samples = {f.__name__: f() for f, _ in CASES}
    obligations = {f.__name__: (lambda d, k=f.__name__, v=v: d[k] == v)
                   for f, v in CASES}
    changes = {k+'-entry': (k, dict(samples, **{k: damaged(x)}))
               for k, x in samples.items()}
    return samples, obligations, changes


def main():
    failed = []
    for fn, value in CASES:
        ok = fn() == value
        print(fn.__name__, 'PASS' if ok else 'FAIL')
        if not ok:
            failed.append(fn.__name__)
    return int(bool(failed))


if __name__ == '__main__':
    raise SystemExit(main())

