"""Finite checks for Seam 91S. Coordinates and field elements are integers."""
from itertools import combinations, product
from math import comb
from fractions import Fraction


def equal(x, y):
    if x != y:
        raise RuntimeError((x, y))


def grid(p, n):
    return list(product(range(p), repeat=n))


def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b, strict=True)) % p


def lin(rows, point, p):
    return tuple(dot(row, point, p) for row in rows)


def rank(rows, p):
    pivots = {}
    for raw in rows:
        r = [x % p for x in raw]
        for i, x in enumerate(r):
            if x:
                if i not in pivots:
                    pivots[i] = [y*pow(x, -1, p) % p for y in r]
                    break
                r[:] = [(y-x*z) % p for y, z in zip(r, pivots[i], strict=True)]
    return len(pivots)


def directed():
    # Two parents. Include arbitrary prime field approximants.
    counts = []
    for p in (2, 3):
        count = 0
        for w, c, a, b in grid(p, 4):
            for x, y, z in grid(2, 3):
                if x*y > z:
                    continue
                tests = (w*a, w*b, w*c*z, w*c*(1-x)*(1-a), w*c*(1-y)*(1-b))
                if not any(h % p for h in tests):
                    equal(w*c % p, 0)
                    count += 1
                if a in (0, 1):
                    equal(w*a*(1-a) % p, 0)
        counts.append(count)
    return counts


def markings(terminal):
    # Two old hits. All side-premise hits and the outgoing old guard
    # must be marked. Examine every remaining marking, including supersets.
    rows = []
    for u, v in product(range(2), range(3)):
        for x, y, old, new, s in grid(2, 5):
            side = (1-old, u*int(v == 1), new*s*(1-terminal))
            f = u*int(v != 0)
            rows.append(((x, y), old, any(side), (x, y, f, new)))
    valid = []
    for left in grid(2, 2):
        for right in grid(2, 4-terminal):
            ok = all(not ((old or sum(i*j for i, j in zip(left, prev))) and side)
                     or any(i*j for i, j in zip(right, out))
                     for prev, old, side, out in rows)
            expect = right[2:] == (1,)*(2-terminal) and all(x <= y for x, y in zip(left, right))
            equal(ok, expect)
            if ok:
                valid.append((left, right))
                # Guarded point, arbitrary old approximant killed on prefix hits.
                for x, y, f, a, c in grid(2, 5):
                    ma = int(any(i*j for i, j in zip(left, (x, y))))
                    mc = int(any(i*j for i, j in zip(right, (x, y, f, 0))))
                    if not (a*x or a*y or c*mc or c*(1-ma)*(1-a)):
                        equal(c*max(x, y, f), 0)
    equal(len(valid), 9)


def guard_copies():
    # Four signed guards give a partition. On every nonzero affine input
    # at least one guarded restriction remains nonzero.
    bits = grid(2, 2)
    columns = [[(1-(x ^ i))*(1-(y ^ j)) for i, j in bits] for x, y in bits]
    equal([sum(row) for row in columns], [1]*4)
    for p in (2, 3):
        equal(rank(columns, p), 4)
        for w in grid(p, 3):
            values = [dot(w, (1, *b), p) for b in bits]
            equal(any(dot(v, values, p) for v in columns), any(w))


def project():
    # All selections of affine forbid tables on a two-dimensional virtual binary group.
    # Minimal covers never need more than four hits.
    space = grid(2, 2)
    tests = [frozenset(x for x in space if dot(x, row, 2) == v)
             for row in space for v in range(2)]
    hist = [0]*5
    for active in grid(2, len(tests)):
        sets = [s for s, a in zip(tests, active) if a]
        forced = all(any(x in s for s in sets) for x in space)
        covers = [k for k in range(1, 5) if any(
            len(set().union(*t)) == 4 for t in combinations(sets, k))]
        equal(bool(covers), forced)
        hist[min(covers, default=0)] += 1
    for a, b, c, d in grid(3, 4):
        truth = [((a == 0 and not r) or (b == 0 and r) or
                  (c == 0 and not s) or (d == 0 and s))
                 for r, s in space]
        equal(all(truth), a == b == 0 or c == d == 0)
    return hist


def truncation():
    # Four requests on three free bits. Every proper sublist can miss.
    violations = [(*x, 1 ^ (sum(x) % 2)) for x in grid(2, 3)]
    equal(len(set(violations)), 8)
    for k in range(5):
        for idx in combinations(range(4), k):
            n = sum(not any(r[j] for j in idx) for r in violations)
            equal(n, 8 >> k)
    for r in violations:
        z = r[0] ^ r[1]
        equal(z ^ r[2] ^ r[3], 1)
        equal((max(*r[:2], 1-z), max(*r[2:], z)), (1, 1))
        equal(any(r), True)


def steering():
    # Two binary and one ternary row on the same seven bit slots.
    rows = ((1, 0, 1, 1, 0, 1, 1), (0, 1, 1, 0, 1, 1, 0), (1,)*7)
    words = grid(2, 7)
    table = {v: tuple(dot(v, row, p) for row, p in zip(rows, (2, 2, 3)))
             for v in words}
    equal(len(set(table.values())), 12)
    # Check every pinned subset and every syndrome, not just single pins.
    good = []
    for mask in words:
        free = [i for i, b in enumerate(mask) if b]
        actual = {table[x] for x in words if all(i <= j for i, j in zip(x, mask))}
        if len(actual) == 12:
            good.append(len(free))
            for x in words[:4]:
                seen = {}
                for v in words:
                    if any(i > j for i, j in zip(v, mask)):
                        continue
                    t = tuple(i ^ j for i, j in zip(x, v))
                    delta = tuple(j*(1-2*i) for i, j in zip(x, v))
                    key = tuple((a+dot(r, delta, p)) % p
                                for r, a, p in zip(rows, table[x], (2, 2, 3)))
                    equal(key, table[t])
                    seen.setdefault(key, v)
                equal(len(seen), 12)
    return min(good), len(good)


def interpolate():
    for p in (2, 3):
        points = grid(p, 4)
        pairs = list(combinations(range(4), 2))
        for z in points:
            cols = []
            for pair in pairs:
                x = [(v+int(i in pair)) % p for i, v in enumerate(z)]
                cols.append([1, *x, *(x[i]*x[j] for i, j in pairs)])
            equal(rank(cols, p), 6)
        # Degree-one interpolation at three targets of a two-coordinate map.
        x = grid(p, 3)
        base = [(1, *v) for v in x]
        rows = [(a+b, b+c) for a, b, c in x]
        ranks = {t: rank([v for v, h in zip(base, rows)
                          if tuple(i % p for i in h) == t], p) for t in grid(p, 2)}
        equal(set(ranks.values()), {2})
        for a, b in ranks:
            ts = [(a, b), ((a+1) % p, b), (a, (b+1) % p)]
            equal(sum(ranks[t] for t in ts) <= rank(
                ([1, *v, *(v[i]*v[j] for i, j in combinations(range(3), 2))]
                 for v in x), p), True)


def spectra(q, bins):
    # Whether the sum of bins times powers of a primitive q-th root
    # is nonzero in characteristic 5-q. For q=3 use X^2+X+1.
    return len({x % (5-q) for x in bins}) > 1


def support(q, pts, indicator):
    good = [x for x in pts if indicator(x)]
    ans = set()
    for v in pts:
        bins = [0]*q
        for x in good:
            bins[dot(v, x, q)] += 1
        if spectra(q, bins):
            ans.add(v)
    return ans


def code(q):
    return ((1, 0, 1, 1, 0, 1), (0, 1, 1, 0, 1, 1))


def distance(rows, q):
    return min(sum(v != 0 for v in lin(zip(*rows), a, q))
               for a in grid(q, len(rows)) if any(a))


def translations(q):
    # Explicit disjoint Fourier balls at t=1 on six foreign blocks.
    rows = code(q)
    equal(distance(rows, q), 4)
    points = grid(q, 6)
    zero = [x for x in points if lin(rows, x, q) == (0, 0)]
    equal(len(zero), q**4)
    balls = [x for x in points if sum(bool(i) for i in x) <= 1]
    shifts = {lin(zip(*rows), h, q) for h in grid(q, 2)}
    equal(support(q, points, set(zero).__contains__), shifts)
    translates = {tuple((x+y) % q for x, y in zip(c, b))
                  for c in shifts for b in balls}
    equal(len(translates), len(shifts)*len(balls))
    # Restriction to the kernel is injective on constant and one-site terms.
    reduced = [[1]+[int(a == v) for a in x for v in range(1, q)] for x in zero]
    equal(rank(reduced, 5-q), len(balls))
    # A small actual dictionary can block at most one translation per center.
    for size in range(3):
        j = tuple(range(size))
        group = [v for v in grid(q, 2) if all(v[i] == 0 for i in range(size, 2))]
        # All subdictionaries in the two-dimensional syndrome space.
        for selected in grid(2, q*q):
            if sum(selected) >= q**len(j):
                continue
            banned = {v for b, v in zip(selected, grid(q, 2)) if b}
            for v in grid(q, 2):
                choices = {tuple((a+b) % q for a, b in zip(v, h)) for h in group}
                equal(len(choices-banned) >= len(group)-len(banned), True)
                equal(bool(choices-banned), True)


def hash_checks(q):
    pts = grid(q, 3)
    matrices = list(product(pts, repeat=2))
    eps = Fraction(1, q*q)
    for x in pts:
        successes = sum(lin(m, x, q) == (0, 0) for m in matrices)
        equal(successes, q**4 if any(x) else q**6)
        equal(Fraction(successes, len(matrices)), eps if any(x) else 1)
    for m in matrices:
        kernel = [x for x in pts if lin(m, x, q) == (0, 0)]
        r = rank(m, q)
        equal(len(kernel), q**(3-r))
        equal(any(any(x) for x in kernel), True)
        span = {lin(zip(*m), h, q) for h in grid(q, 2)}
        equal(len(span), q**r)
        equal(support(q, pts, set(kernel).__contains__), span)
    for mask in grid(2, 3):
        freq = support(q, pts, lambda x: not any(i*j for i, j in zip(mask, x)))
        equal(freq, {v for v in pts if all(not j or i for i, j in zip(mask, v))})
    for h in range(4):
        n = 2*h+1
        mass = sum(eps**sum(b)*(1-eps)**(n-sum(b)) for b in grid(2, n)
                   if sum(b) > h)
        equal(mass, sum(comb(n, i)*eps**i*(1-eps)**(n-i)
                        for i in range(h+1, n+1)))
        equal(mass <= comb(n, h+1)*eps**(h+1), True)


def locator(q):
    # Fourier annihilators on a three-coordinate slice. Impose ANY hit subset.
    pts = grid(q, 3)
    tally = 0
    for a in grid(2, 3):
        for mask in grid(2, 3):
            required = tuple(x*y for x, y in zip(a, mask))
            spectrum = support(q, pts, lambda x: dot(
                tuple(int(j != 0) for j in x), required, 7) == 0)
            equal(len(spectrum), q**sum(required))
            for v in spectrum:
                shifted = {tuple((i+j) % q for i, j in zip(w, v)) for w in spectrum}
                equal(shifted, spectrum)
            tally += len(spectrum)
    equal(tally, (3+q)**3)


def affine_rank(p):
    # Check the rank argument on every affine weight on a 3+3 toggle grid.
    pts = grid(2, 3)
    changes = tuple(tuple(1-i for i in x) for x in pts)
    mask = [[all(i <= j for i, j in zip(s, r)) for r in pts] for s in pts]
    equal(rank(mask, p), 8)
    count = 0
    minimum = 8
    for coeff in grid(p, 7):
        if not dot(coeff, (1, 1, 1, 1, 0, 0, 0), p):
            continue
        matrix = [[int(keep)*dot(coeff, (1, *x, *y), p) for keep, y in zip(row, changes)]
                  for row, x in zip(mask, pts)]
        diag = sum(bool(row[i]) for i, row in enumerate(matrix))
        r = rank(matrix, p)
        equal(4 <= diag <= r, True)
        minimum = min(minimum, r)
        count += 1
    equal((count, minimum), ((p-1)*p**6, 4))
    # Mixed difference on a fixed full native row, foreign active-set variables.
    delta = [int(not any(z)) for z in pts]
    equal(sum((-1)**sum(z)*y for z, y in zip(pts, delta)) % p, 1)
    # One default active assignment and all neighbors detect every affine form.
    for c in grid(p, 4):
        near = [dot((1, *z), c, p) for z in pts if sum(z) >= 2]
        equal(any(near), any(c))


def crt():
    for x, y in grid(6, 2):
        a, b = 3*x % 6, 4*y % 6
        equal((a*b % 6, a % 2, b % 3), (0, x % 2, y % 3))
        equal(((a+b) % 2, (a+b) % 3), (x % 2, y % 3))
    equal((3*3 % 6, 4*4 % 6), (3, 4))


def star(q):
    # Split both coefficient evaluations into duals killing a prescribed
    # local character or 1. Value-dependent charts can interchange the bits.
    roots = [1, 2, 3][:q]
    field = range(q+1)

    def add(x, y):
        return x ^ y if q == 3 else (x+y) % 3

    def mul(x, y):
        if q == 2:
            return x*y % 3
        if x*y == 0:
            return 0
        return roots[(x+y-2) % 3]

    def response(d, v):
        return add(mul(d[0], v[0]), mul(d[1], v[1]))

    def total(v):
        s = 0
        for x in v:
            s = add(x, s)
        return s

    for a, b in grid(q, 2):
        equal(mul(roots[a], roots[b]), roots[(a+b) % q])
    # Two words of length seven. At least three matches even with
    # one initial slot exempted.
    prescriptions = [1, 1, 1, q-1, q-1, q-1, 1]
    for swap in range(2):
        for char in range(1, q):
            v = (roots[char*swap], roots[char*(1-swap)])
            splits = []
            for z in prescriptions:
                u = (roots[z*swap], roots[z*(1-swap)])
                pair, = [r for r in product(field, repeat=2)
                         if response(r, u) == 0 and add(*r) == 1]
                rest, = [r for r in product(field, repeat=2)
                         if tuple(map(add, r, pair)) == (1, 0)]
                equal(add(*rest), 0)
                splits.append((pair, rest))
            for slot in range(7):
                near, far = [], []
                for mask in grid(2, 7):
                    a, b = 1, 1
                    for i, (pair, j) in enumerate(zip(splits, mask)):
                        test = (1, 0) if i == slot else (1, 1)
                        a = mul(a, response(pair[j], test))
                        b = mul(b, response(pair[j], tuple(map(mul, test, v))))
                    near.append(a)
                    if sum(mask) > 1:
                        equal(a, 0)
                    else:
                        far.append(b)
                equal((total(near), set(far)), (1, {0}))


def paired_pin():
    # Charged vertex with two outgoing edges. Modulo the one gradient
    # use (u,v) -> (u-v, v) for class and phase. The full legal pin
    # is recovered by summing shifts of any attainable label score.
    for x, y in grid(5, 2):
        for j in range(5):
            bins = [0]*5
            for u, v in grid(5, 2):
                if (u-v) % 5 == j:
                    bins[(v-u*x-v*y) % 5] += 1
            expected = [1]*5
            if (x+y) % 5 == 1:
                expected = [0]*5
                expected[(-j*x) % 5] = 5
            equal(bins, expected)
    for p in (2, 3):
        for target in range(p):
            for fixed in grid(p, 2):
                matches = [s for s in range(p) if (sum(fixed)+s) % p == target]
                equal(matches, [(target-sum(fixed)) % p])


def legal_marks(pair):
    # Subject f, guard new, old guard old. No shared prefix in this fixture.
    for old, new, s, u in grid(2, 4):
        for v in range(3):
            if old and (u*(v == 1) or new*s):
                if not (pair[0]*u*(v != 0) or pair[1]*new):
                    return False
    return True


def cover(rows):
    return all(any(dot(a, x, 2) != b for a, b in rows) for x in grid(2, 3))


def data_checks():
    req = [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((1, 1, 1), 1)]
    kernel = [(0, 0), (1, 1)]
    choices = [(0, 0), (1, 0), (0, 1)]
    hist = [1, 1, 0]
    cases = {
        "incoming": ((1, 1), (0, 1), legal_marks),
        "guard": ((1, 1), (1, 0), legal_marks),
        "projection": (req, req[:3], cover),
        "guard_partition": (grid(2, 2), choices, lambda masks: all(
            sum((1-(x ^ i))*(1-(y ^ j)) for i, j in masks) == 1 for x, y in grid(2, 2))),
        "interpolation": (choices, choices[:2]+[(1, 0)],
                          lambda v: rank([(1, *x) for x in v], 2) == 3),
        "steer": ((1, 2, 3), (1, 1, 1), lambda cols: len({
            sum(a*b for a, b in zip(cols, v)) % 6 for v in grid(2, 3)}) == 6),
        "dual": ((2, 2), (2, 1), lambda v: dot(v, (1, 2), 3) == 0
                 and sum(v) % 3 == 1),
        "pin": ((2, 4), (2, 3), lambda v: sum(v) % 5 == 1),
        "distance2": (code(2), (code(2)[0],)*2, lambda r: distance(r, 2) > 2),
        "distance3": (code(3), (code(3)[0], (0, 1, 0, 0, 0, 0)),
                      lambda r: distance(r, 3) > 2),
        "shift": (choices, choices+[(1, 1)], lambda v: bool(set(grid(2, 2))-set(v))),
        "hash": (kernel, kernel[:1], lambda v: set(v) ==
                 {x for x in grid(2, 2) if dot(x, (1, 1), 2) == 0}),
        "character": (hist, [1, 1, 1], lambda v: spectra(3, v)),
        "majority": (2, 1, lambda t: all((sum(x) >= t) == (sum(x) > 1)
                                        for x in grid(2, 3))),
        "locator": ((1, 0, 0), (0, 0, 0), lambda z: bool(dot(z, (1, 1, 0), 3))),
        "diagonal": ([(1, 1), (0, 1)], [(1, 1), (1, 1)],
                     lambda m: all(rank(m, p) == 2 for p in (2, 3))),
        "idempotents": ((3, 4), (3, 2), lambda pair: all(
            (x*pair[0]+y*pair[1]) % 6 == z
            for z in range(6) for x, y in [(z % 2, z % 3)]))
    }
    base = {k: good for k, (good, _, _) in cases.items()}
    tests = {k: (lambda d, k=k, f=f: f(d[k])) for k, (_, _, f) in cases.items()}
    edits = {k: (k, dict(base, **{k: value})) for k, (_, value, _) in cases.items()}
    return base, tests, edits


if __name__ == "__main__":
    equal(directed(), [63, 203])
    markings(0)
    markings(1)
    guard_copies()
    equal(project(), [46, 128, 74, 8, 0])
    truncation()
    print("directed, 9 markings per step type, projection, XOR cutoff passed")
    interpolate()
    equal(steering(), (5, 23))
    paired_pin()
    crt()
    for q in (2, 3):
        star(q)
        translations(q)
        hash_checks(q)
        locator(q)
        affine_rank(q)
        print("dual, code, hash, translations and rank passed", q)
    base, tests, edits = data_checks()
    for key, test in tests.items():
        equal((test(base), test(edits[key][1])), (True, False))
    print("targeted negative controls", len(tests))
