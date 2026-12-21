"""Exact finite instances and independent identities for the six sections."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from operator import xor
from functools import reduce


def require(condition, name):
    if not condition:
        raise ValueError(name)


def parity(x):
    return x.bit_count() & 1


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            j = value.bit_length()
            if j in pivots:
                value ^= pivots[j]
            else:
                pivots[j] = value
                break
    return len(pivots)


def cut_counts(n):
    result = []
    for left in combinations(range(2*n), n):
        b = sum(i in left for i in range(n))
        splits = [sum((i in left) != (n+(i+s)%n in left)
                      for i in range(n)) for s in range(n)]
        require(sum(splits) == b*b+(n-b)**2, "split sum")
        result.append(max(splits))
    return tuple(result.count(i) for i in range(n+1))


def mask_test():
    # All affine masks through zero, then a genuine quadratic.
    total = 0
    for m in range(1 << 8):
        rows = [sum((1 ^ parity((x | (y << 4)) & m)) << y
                    for y in range(16)) for x in range(16)]
        diag = [row & (1 << x) for x, row in enumerate(rows)]
        require(rank(rows) <= 2, "separated affine")
        require(rank(diag) >= 8, "diagonal survivors")
        total += rank(diag)
    rows = [sum((1 ^ parity(x & y)) << y for y in range(16))
            for x in range(16)]
    return total, rank(rows), rank([r & (1 << i) for i, r in enumerate(rows)])


def mixed():
    # Each of two blocks has two arrays of length two. Arbitrary bilinear
    # coefficients on a pair of coordinates plus an affine term on each side.
    bad = [x for x in range(16) if (x >> 2) != (x & 3)]
    diagonal = [x for x in range(16) if x not in bad]
    lengths = [0]*5
    for matrix, a, b in product(range(16), repeat=3):
        x = next(x for x in bad if parity(x & a) == 0)
        # The remaining affine section still goes through zero.
        linear = b ^ (matrix & 3 if x & 1 else 0) ^ (matrix >> 2 if x & 2 else 0)
        section = [y for y in range(16) if parity(y & linear) == 0]
        require(len(section) >= 8, "joint extension")
        lengths[sum(y in diagonal for y in section)] += 1
        y = next(y for y in bad if y in section)
        cross = sum((matrix >> (2*i+j)) & (x >> i) & (y >> j) & 1
                    for i in range(2) for j in range(2))
        require((parity(x & a) ^ parity(y & b) ^ (cross % 2)) == 0, "original transcript")
    return tuple(lengths)


def profiles():
    # Balanced parity descent on four positions.
    groups = {}
    for a, b in product(range(16), repeat=2):
        if parity(a) == 1 and parity(b) == 0:
            live = [0, 1, 2, 3]
            transcript = []
            while len(live) > 1:
                h = len(live)//2
                mask = sum(1 << j for j in live[:h])
                x, y = parity(a & mask), parity(b & mask)
                transcript.extend((x, y))
                live = live[:h] if x != y else live[h:]
            i, = live
            require((a ^ b) & (1 << i), "strong output")
            groups.setdefault(tuple(transcript), []).append((a, b, i))
    sizes = []
    for group in groups.values():
        A, B, labels = map(set, zip(*group))
        require(len(A)*len(B) == len(group), "rectangle")
        require(len(labels) == 1, "commitment")
        edges = sum((a ^ b).bit_count() == 1 for a, b, i in group)
        require(edges <= min(len(A), len(B)), "matching")
        sizes.append(edges)
    return len(groups), sum(sizes), min(sizes)


def enlargement(h):
    # States (first profile bit, observed prefix) on each side.
    states = list(product(range(2), range(1 << h)))
    mass = [0, 0]
    for a, b in product(states, repeat=2):
        for_side = lambda s, t: s[0] == t[0] and (a[0] != b[0] or s[1] == t[1])
        mass[a[0] ^ b[0]] += prod(sum(for_side(s, t) for s in states) for t in (a, b))
    require(2*mass[0] == len(states)**2, "unobserved block mass")
    return Q(sum(mass), len(states)**2)


def accounts(base, steps):
    n, debt = base, 0
    saved = []
    for j in range(steps):
        a = Q(256, 256+j)
        A = a*n
        p = A//16
        slope = a/8
        l = n+p
        R = A//2
        N = 2*l+1
        parent = Q(256, 257+j)
        def cost(t):
            return A+slope*(p-t)+max(0, debt+p-t)
        def bound(t):
            return parent*(N-Q(t, 8))+max(0, debt+p-t)
        require(debt*8 <= A, "carry")
        require(debt+p <= R, "test residual")
        require(cost(l) >= R+1, "constant branch")
        # All integer breakpoints of the piecewise linear comparisons.
        knots = (0, p, debt+p, R, l)
        require(knots == tuple(sorted(knots)), "residual interval order")
        for t in knots:
            require(cost(R)+max(R+1, cost(t)) <= bound(t), "pass")
            require(cost(t) <= bound(l+1+t), "retain")
        saved.append((p, R, N))
        n, debt = N, debt+p
    return saved[-1]+(debt,)


def quadratic():
    # Compare polar rank to maximal dimension carrying an affine restriction.
    masks = [(1 << i) | (1 << j) for i, j in combinations(range(4), 2)]
    spaces = {frozenset([0])}
    for i in range(4):
        spaces.update(U | {v ^ x for x in U} for U in tuple(spaces)
                      for v in range(1, 16))
    histogram = [0, 0, 0]
    for coeff in range(64):
        vals = [sum((coeff >> j) & 1 for j, m in enumerate(masks)
                    if x & m == m) % 2 for x in range(16)]
        def polar(x, y):
            return vals[x ^ y] ^ vals[x] ^ vals[y]
        r = rank([sum(polar(1 << i, 1 << j) << j for j in range(4))
                  for i in range(4)])
        best = max(len(U) for U in spaces if all(polar(x, y) == 0
                                                 for x in U for y in U))
        require(best*best*(1 << r) == 256, "polar dimension")
        histogram[r//2] += 1
    return tuple(histogram)


def directed():
    ps = [Q(1, 3), Q(1, 2), Q(2, 5), Q(3, 4), Q(1, 5)]
    def chips(x):
        a, b, c, d, e = [(x >> j) & 1 for j in range(5)]
        return a & (b | (c & a)), (1-a) | (d & (a | c)), b ^ 1, e
    def stop(x):
        C = chips(x)
        j = next(i for i in range(4) if i == 3 or C[i] == i%2)
        return j, C[j]
    sides = [0, 0]
    moment = 0
    for x in range(32):
        rates = [1-p if (x >> i) & 1 else p for i, p in enumerate(ps)]
        mass = prod(1-v for v in rates)
        j, bit = stop(x)
        W = 0
        for i, rate in enumerate(rates):
            y = x ^ (1 << i)
            l, other = stop(y)
            if bit != other:
                require(chips(x)[min(j, l)] != chips(y)[min(j, l)], "first divergence")
                W += rate
        sides[bit] += mass*W
        moment += mass*W**8
    require(sides[0] == sides[1], "oriented balance")
    return sides[0], moment


def overlap():
    # Cycle of chips with incidence two. Check product bound and factorial tails.
    count = [0]*13
    for x in range(1 << 12):
        vals = [(x >> i) & 1 for i in range(12)]
        count[sum(b & vals[j-1] for j, b in enumerate(vals))] += 1
    for y in range(1, 6):
        lhs = sum(n*y**j for j, n in enumerate(count))
        require(Q(lhs, 4096)**2 <= Q(3+y*y, 4)**12, "read product")
    return tuple(count)


def order_bound():
    # Exact maximum of the normalized top-four eighth-power charge on this finite grid.
    best = equalities = 0
    for xs in product(range(4), repeat=6):
        power = sum(x**8 for x in xs)
        if power:
            s = sum(sorted(xs, reverse=True)[:4])
            best = max(best, Q(s**8, power))
            equalities += s**8 == 4**7*power
    return best, equalities


def kernel():
    # Binary Fejer product computed again by averaging Walsh signs.
    lam = Q(1, 3)
    L, r = 6, 2
    columns = [1 << j for j in range(L)]
    sums = [reduce(xor, I) for I in combinations(columns, r)]
    direct = sum(lam**(x ^ y).bit_count() for x, y in product(sums, repeat=2))
    spectral = 0
    for h in range(1 << L):
        w = h.bit_count()
        coeff = ((1-lam)/2)**w*((1+lam)/2)**(L-w)
        spectral += coeff*sum((-1)**parity(h & x) for x in sums)**2
    require(direct == spectral, "Walsh average")
    require(direct <= len(sums)*(1+lam)**L, "distinct sums")
    return direct / len(sums)**2


def axes():
    # Two orthogonal non-coordinate axes. Integer squared projection units.
    cols = [(2, 2, 0, 0), (4, 4, 1, -1), (0, 1, 2, -2),
            (0, 0, -1, 2), (1, 0, 0, 0), (2, 2, 2, -2)]
    def squares(x):
        a, b, c, d = x
        return (a+b)**2, (c-d)**2, (a-b)**2+(c+d)**2
    def add(group):
        return tuple(map(sum, zip(*group)))
    pop = add(cols)
    result = []
    for r in range(1, 7):
        n = len(cols)
        centered = [tuple(n*x-y for x, y in zip(X, pop)) for X in cols]
        sums = [add(g) for g in combinations(centered, r)]
        total = add(map(squares, sums))
        for x, y in zip(total, add(map(squares, centered))):
            require(x*n*(n-1) == y*r*(n-r)*comb(n, r), "finite population")
        result.append(sum(total))
    return tuple(result)


def options(i, earlier):
    result = []
    for y, z in product(range(2), repeat=2):
        a = (y & z) << 2
        b = ((i & 1) ^ y ^ (earlier & 1)) << 1
        c = z ^ parity(earlier)
        result.append(a+b+c)
    return result


def representations():
    hits = [0]*5
    for indices in product(range(4), repeat=4):
        cols = []
        state = 0
        span = {0}
        for i, choice in enumerate(indices):
            opts = options(i, state)
            require(reduce(xor, opts) == 4, "four options")
            if 4 not in span:
                require(any(v not in span for v in opts), "next mark")
            state = 4*state+choice
            cols.append(opts[choice])
            span = span | {x ^ cols[-1] for x in span}
        length = min((r for r in range(1, 5) for G in combinations(cols, r)
                      if reduce(xor, G) == 4), default=0)
        require((length != 0) == (4 in span), "direction")
        hits[length] += 1
    return tuple(hits)


def endpoint():
    # All choices of one live coordinate in each of three pairs.
    w = [1, 3, 0, 4, 2, 0]
    active = sum(1 << i for i, a in enumerate(w) if a)
    lo, hi = [0]*64, [0]*64
    for pick in product(range(2), repeat=3):
        mask = sum(1 << (2*i+j) for i, j in enumerate(pick))
        for x in range(64):
            lo[x & ~mask & active] += 1
            hi[(x | mask) & active] += 1
    base = sum(hi)//(1 << active.bit_count())
    variance = 0
    survival = 0
    upper = 0
    for x in range(64):
        if x & ~active:
            continue
        scores = [sum(2*((x >> i) & 1)-1 for i in (j, j+1) if w[i])
                  for j in range(0, 6, 2)]
        for sign, cells in ((1, hi), (-1, lo)):
            require(cells[x] == base*prod(1+Q(sign*s, 2) for s in scores), "endpoint law")
        variance += (hi[x]-base)**2
        if sum(a*((x >> i) & 1) for i, a in enumerate(w)) >= 6:
            survival += hi[x]-lo[x]
            upper += hi[x]
    return Q(variance, base*sum(hi)), Q(survival, sum(hi)), Q(upper, sum(hi))


def address():
    # Three disjoint pairs, each direction has zero signal and target one.
    tables = set()
    for shifts in range(8):
        order = []
        for live in range(8):
            assignment = [((live >> i) & 1, ((live ^ shifts) >> i) & 1)
                          for i in range(3)]
            signal = sum((a ^ b) << i for i, (a, b) in enumerate(assignment))
            require(signal == shifts, "frozen mask")
            order.append(sum(b << i for i, (a, b) in enumerate(assignment)))
        require(len(set(order)) == 8, "address permutation")
        for data in range(256):
            tables.add(sum(((data >> x) & 1) << j for j, x in enumerate(order)))
    return len(tables)


def sparse():
    # Enumerate the sparse support union estimate before exponential relaxation.
    rows, degree = 6, 2
    opts = [sum(1 << i for i in G) for G in combinations(range(rows), degree)]
    counts = []
    for s in range(1, 5):
        count = 0
        cap = s*degree//2
        for G in product(opts, repeat=s):
            if reduce(xor, G) == 0:
                require(reduce(int.__or__, G).bit_count() <= cap, "even row multiplicity")
                count += 1
        require(count <= comb(rows, cap)*comb(cap, degree)**s, "union bound")
        counts.append(count)
    return tuple(counts)


def evaluate():
    return {
        "cut": cut_counts(4),
        "mask": mask_test(),
        "outer": profiles(),
        "joint": mixed(),
        "projection": tuple(enlargement(i) for i in range(4)),
        "residual": accounts(64, 10),
        "quadratic": quadratic(),
        "directed": directed(),
        "incidence": overlap(),
        "top": order_bound(),
        "kernel": kernel(),
        "axes": axes(),
        "triangular": representations(),
        "survival": endpoint(),
        "permutation": address(),
        "sparse": sparse(),
    }


def data_checks():
    w = evaluate()
    tests = {
        "cut": lambda x: sum(x["cut"]) == comb(8, 4) and x["cut"][:2] == (0, 0),
        "mask": lambda x: x["mask"] == (16*16+240*8, 5, 8),
        "joint": lambda x: x["joint"] == (0, 0, 3072, 0, 1024),
        "outer": lambda x: x["outer"] == (4**2, 4*8, 2),
        "projection": lambda x: all(y*2 == 4**i+1 for i, y in enumerate(x["projection"])),
        "residual": lambda x: x["residual"] == (3416, 27330, 119999, 6476),
        "quadratic": lambda x: x["quadratic"] == (1, 35, 28),
        "directed": lambda x: x["directed"] == (Q(8423, 36000),
                                               Q(24553010759915033, 2799360000000000)),
        "incidence": lambda x: sum(x["incidence"]) == 4096 and
                                sum(i*y for i, y in enumerate(x["incidence"])) == 12*1024,
        "top": lambda x: x["top"] == (4**7, 3*comb(6, 4)),
        "kernel": lambda x: x["kernel"] == (1+8*Q(1, 9)+6*Q(1, 81))/15,
        "axes": lambda x: x["axes"] == tuple(3012*comb(4, i) for i in range(6)),
        "triangular": lambda x: x["triangular"] == (134, 43, 57, 22, 0),
        "survival": lambda x: x["survival"] == (Q(3, 2)*Q(5, 4)**2-1, Q(11, 16), Q(51, 64)),
        "permutation": lambda x: x["permutation"] == 1 << (1 << 3),
        "sparse": lambda x: x["sparse"] == (0, 15, 6*comb(6, 3), 1725),
    }
    return w, tests, negative_controls(w)


def negative_controls(w):
    edits = {
        "cut": ("missing balanced cut", (0, 0, 15, 0, 54)),
        "mask": ("lost diagonal point", (2176, 5, 7)),
        "joint": ("shifted affine section", (0, 0, 3072, 1, 1023)),
        "outer": ("missing matching edge", (16, 31, 2)),
        "projection": ("one sided inflation", (1, Q(3, 2), Q(5, 2), Q(9, 2))),
        "residual": ("forget the root product", (3416, 27330, 119998, 6476)),
        "quadratic": ("rank classes swapped", (1, 28, 35)),
        "directed": ("count both endpoints", (2*w["directed"][0], w["directed"][1])),
        "incidence": ("extra active chip", (321, 661)+w["incidence"][2:]),
        "top": ("wrong conjugate exponent", (4**6, 45)),
        "kernel": ("drop disjoint pairs", (1+8*Q(1, 9))/15),
        "axes": ("sample with replacement", (3012, 15060, 30120, 30120, 15060, 3012)),
        "triangular": ("one false singleton", (133, 44, 57, 22, 0)),
        "survival": ("omit density centering", (Q(75, 32), Q(11, 16), Q(51, 64))),
        "permutation": ("identify complements", 128),
        "sparse": ("ignore ordered triples", (0, 15, 20, 1725)),
    }
    return {label: (key, {**w, key: value}) for key, (label, value) in edits.items()}


def main():
    witness, tests, controls = data_checks()
    require(set(witness) == set(tests), "coverage")
    for name, check in tests.items():
        require(check(witness), name)
        print(name, witness[name])
    for label, (expected, damaged) in controls.items():
        fails = [name for name, check in tests.items() if not check(damaged)]
        require(fails == [expected], label)


if __name__ == "__main__":
    main()

