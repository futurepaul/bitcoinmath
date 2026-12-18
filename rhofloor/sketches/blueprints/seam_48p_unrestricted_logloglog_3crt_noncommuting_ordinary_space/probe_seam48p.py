"""Exact finite checks for Seam 48P. Checks remain active under optimization."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def affine_restrictions():
    # Three OR pairs. Inactive pairs take 01, 10, 11. Restrict two
    # independent affine equations on separate pivot pairs, with arbitrary
    # coefficients of the two partner bits and an extra active pair.
    count = 0
    tight = False
    for u, v in product(range(16), repeat=2):
        a = 1 | ((u & 1) << 1) | ((u & 2) << 2) | ((u & 12) << 2)
        b = 4 | ((v & 1) << 1) | ((v & 2) << 2) | ((v & 12) << 2)
        for free in range(4):
            hits = Counter()
            for left, right in product((1, 2, 3), repeat=2):
                x = left | (right << 2) | (free << 4)
                hits[(a & x).bit_count() % 2, (b & x).bit_count() % 2] += 1
            check(sum(hits.values()) == 9 and max(hits.values()) <= 4,
                  "inactive pivot probabilities")
            tight |= max(hits.values()) == 4
            count += 4
    check(tight, "missing tight pivot bound")
    # A large symbolic choice with h rows and at most n^(1/4) terms
    # per affine form. Bound the two union-bound terms by exact fractions.
    n, r, h, d = 2 ** 128, 2 ** 32, 2048, 8
    loss = n ** 2 * (comb(h * r, d) * Fraction(r, n) ** d +
                     (1 << (2 * d)) * Fraction(2, 3) ** (h // 2 - d))
    check(0 < loss < 1 and 2 * d * 2 ** (2 * d) < 2 * r, "affine menu scale")
    print("affine pivot fibres and tight case", count, int(tight))


def sparse_and_stack():
    # All possible restrictions on four pairs, including monomials that
    # contain both members of a pair. An inactive pin is fixed to zero.
    trials = 0
    for n in (3, 4):
        for r in range(1, n):
            masks = [sum(1 << (2 * i + c) for i, c in zip(rows, choices))
                     for rows in combinations(range(n), r)
                     for choices in product(range(2), repeat=r)]
            for term in range(1, 1 << (2 * n)):
                a = term.bit_count()
                hits = sum(term & y == term for y in masks)
                check(Fraction(hits, len(masks)) <= Fraction(r, 2 * n) ** a,
                      "restriction probability")
                trials += 1
    # A polynomial-size mixed menu. The obvious first restriction fails.
    n, r, d = 16384, 128, 2
    menu = [tuple((2 * (i + u)) % (2 * n) for u in range(3 + i % 9))
            for i in range(n)] + [tuple(range(0, 2 * n, 2))]
    check(len(menu) * r ** (d + 1) < (2 * n) ** (d + 1), "union bound")
    degrees = []
    for mask in (set(range(0, 2 * r, 2)), set(range(0, 2 * n, 256))):
        check(len(mask) == r, "survivor count")
        degrees.append(max([1] + [len(a) for a in menu if mask.issuperset(a)]))
    check(degrees[0] > d >= degrees[1] and r > d * 2 ** (2 * d), "degree cut")
    # A valid (dirty, fully reversible) k-ary invocation tree. A phase
    # computed from just the low digit and the banks really collides.
    k, g, banks = 4, 4, 16
    full, rotating = set(), Counter()

    def descend(depth, path, word):
        if not depth:
            full.add((path, word))
            rotating[path % k, word] += 1
            return word ^ 3
        for digit in range(k):
            word = descend(depth - 1, path * k + digit, (word + digit) % banks)
        return word

    images = {descend(g, 0, initial) for initial in range(banks)}
    check(len(images) == banks and len(full) == banks * k ** g, "injection")
    check(set(rotating.values()) == {k ** (g - 1)}, "omitted phases")
    print("restriction cases, surviving degrees, boundary states", trials, degrees,
          len(full))


def crt_and_histories():
    primes = (2, 3, 5)

    def score(i, j):
        return next(a for a in range(30) if all(
            a % p == (((i ^ j) >> h) & 1) * (1 + i % (p - 1))
            for h, p in enumerate(primes)))

    rows = [tuple(score(i, j) for j in range(8)) for i in range(8)]
    check(all((rows[i][j] == 0) == (i == j)
              for i, j in product(range(8), repeat=2)), "matching")
    check(any(rows[i][j] != rows[j][i] for i, j in combinations(range(8), 2)),
          "asymmetry")
    check(all(any(a % p and all(a % q == 0 for q in primes if p != q)
                  for row in rows for a in row) for p in primes), "essential factors")
    check(all({a % p for row in rows for a in row} == set(range(p)) for p in primes),
          "noncanonical residues")

    def plus(x, y):
        return tuple((v + w) % 30 for v, w in zip(x, y))

    sums = {plus(x, y) for x, y in product(rows, repeat=2)}
    tested = 0
    for x, y in permutations(sorted(sums), 2):
        inv = tuple(-v % 30 for v in x)
        j = next(i for i in range(8) if x[i] != y[i])
        check(plus(x, inv)[j] == 0 != plus(y, inv)[j], "signed distinction")
        tested += 1
    check(tested > 100, "too few extensions")
    # On an actual quotient, one tA contains a translate of A. Successive
    # quotient cardinalities multiply as the stated pullback argument needs.
    sizes = []
    for mod in (30, 6, 2, 1):
        aa = {tuple(x % mod for x in row) for row in rows}
        bb = {tuple(z % mod for z in plus(x, y)) for x, y in product(aa, repeat=2)}
        check(len(aa) <= len(bb), "translate of A")
        sizes.append((len(aa), len(bb)))
    check(sizes[0] > sizes[1] > sizes[2] > sizes[3], "quotients")
    # Integer PW bound, using both odd projections separately on fixed
    # rows of the other projection. 2^budget > 2^b in every test.
    contradictions = 0
    for b in (4096, 8192, 16384):
        for budget in (b + 1, 5 * b // 4):
            t = 8
            losses = []
            for p in (3, 5):
                ceil_log_h = ((budget + 1) ** (p - 1) - 1).bit_length()
                losses.append(Fraction(budget, t) + (2 * t - 1) * ceil_log_h
                              + 2 * ((2 * t).bit_length() - 1))
            check(budget > b and all(0 < f < b for f in losses), "PW range")
            check(2 * b - sum(losses) > budget, "two distinct projections")
            contradictions += 1
    # Binary alphabets at several large primes. Four-fold sums with
    # repetitions have no wrap and really distinguish 5^4 histories.
    grid = list(product(range(2), repeat=4))
    cur = {(0,) * 4}
    for _ in range(4):
        cur = {tuple((u + v) % p for u, v, p in zip(a, b, (5, 7, 11, 13)))
               for a, b in product(cur, grid)}
    check(len(cur) == 5 ** 4 and len(cur) > 2 ** 9, "external sums")
    print("CRT suffixes, quotient sizes, strict contradictions, grid",
          tested, sizes, contradictions, len(cur))


def quotient_growth():
    # The test uses actual sumsets in Z/30 and checks a nontrivial kernel
    # pullback and a translated sumset after each projection.
    a = {0, 1, 6, 12, 18, 24}
    logs = []
    for mod, quotient in ((30, 6), (6, 2), (2, 1)):
        original = {x % mod for x in a}
        image = {x % quotient for x in original}
        left = {0}
        right = {0}
        kernel = set(range(0, mod, quotient))
        for _ in range(8):
            left = {(x + y) % mod for x, y in product(left, original)}
            old = right
            right = {(x + y) % quotient for x, y in product(old, image)}
            check(old <= right and {x % quotient for x in left} == right,
                  "image sumset")
        cover = {(x + y) % mod for x, y in product(right, kernel)}
        check(left <= cover and len(cover) == len(kernel) * len(right),
              "coset pullback")
        logs.append((len(left), len(right)))
        a = image
    check(logs == [(30, 6), (6, 2), (2, 1)], "quotient chain")

    # Unequal sample differences need not share a direction. Check every
    # ordered nonzero difference list through k = p over three small fields.
    cases = tight = 0
    for p in (2, 3, 5):
        for k in range(1, p + 1):
            l = k // 2
            for differences in product(range(1, p), repeat=k):
                counts = Counter(sum(d for d, bit in zip(differences, bits) if bit) % p
                                 for bits in product(range(2), repeat=k))
                maximum = max(counts.values())
                check(maximum <= 2 ** (k - 1), "one fair bit")
                rhs = comb(2 * l, l) * 2 ** k
                lhs = 4 ** l * maximum
                check(lhs <= rhs, "central coefficient bound")
                tight += lhs == rhs and l > 0
                cases += 1
    check(tight > 0 and cases > tight, "concentration range")
    print("coset pullbacks, fair sums, tight sums", logs, cases, tight)


def sweep_comparison():
    # Two synchronized heads, with both tapes counted by the old rule.
    # The outer cap ends each full window, even at a turnaround.
    cases = 0
    for pace in ((1,), (1, -1, 1)):
        steps = pace * 240
        trace = []
        pos = 0
        for delta in steps + tuple(-u for u in steps):
            trace.append(pos)
            pos += delta
        check(pos == 0, "turnaround")
        for b in (6, 12, 24):
            length = b * len(pace)
            visited = [set(trace[i:i + length]) for i in range(0, len(trace), length)]
            half = len(visited) // 2
            old = {}
            height = [0]
            large = 0
            for i, cells in enumerate(visited, 1):
                sources = [old[c] for c in cells if c in old]
                local = [j for j in sources if (j > half) == (i > half)]
                remote = [j for j in sources if j not in local]
                check(len(local) <= 1, "adjacent-window overlap")
                large += len(remote) >= b - 1
                height.append(max([height[-1]] + [height[j] + 1 for j in remote]))
                old.update(dict.fromkeys(cells, i))
            check(height[-1] == 1 and large >= half - 1, "pass path count")
            for g in (2, 4, 8):
                centers = [v // b for v in trace[::b]]
                triples = [{(tape, c + z) for tape in range(2) for z in (-1, 0, 1)}
                           for c in centers]
                previous = set()
                cuts = []
                i = 0
                while i < len(triples):
                    start = i
                    current = set()
                    while i < min(start + g, len(triples)):
                        trial = current | triples[i]
                        if len(trial & previous) > 6:
                            break
                        current = trial
                        i += 1
                    check(i > start, "greedy progress")
                    previous.update(current)
                    cuts.append(i)
                # A window overlapping the turn may still hold fresh
                # blocks. Every late return window has one center only.
                first = next(t for t in cuts if t > len(triples) // 2)
                tail = [(u, v) for u, v in zip(cuts, cuts[1:]) if u >= first]
                check(len(tail) >= half // 2, "old schedule revisits")
                check(all(len(set(centers[u:v])) == 1 and v - u <= len(pace)
                          for u, v in tail), "late return center change")
                cases += 1
    print("sweep comparisons", cases)


def mul(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def comm(a, b):
    return mul(mul(a, b), inverse(mul(b, a)))


def actions():
    e = tuple(range(5))
    invol = [p for p in permutations(e) if mul(p, p) == e]
    count = 0
    # C_i is forced by A_i B_i C_i = 1 at both singleton inputs.
    pairs = [(a, b, mul(b, a)) for a, b in product(invol, repeat=2)
             if mul(a, b) == mul(b, a)]
    for u, v in product(pairs, repeat=2):
        if not all(mul(a, b) == mul(b, a) for a, b in zip(u, v)):
            continue
        a, b, c = [mul(i, j) for i, j in zip(u, v)]
        check(mul(mul(a, b), c) == e, "S5 three-stage defect")
        count += 1
    check(count > 1000, "S5 census")

    def abc(x):
        a = tuple(i ^ x for i in range(8))
        b = tuple(i ^ (4 * ((((i & 1) * (x >> 1)) ^
                             (((i >> 1) & 1) * (x & 1))))) for i in range(8))
        c = tuple(i ^ (4 * (x == 3)) for i in mul(b, a))
        return a, b, c

    for x, y in product(range(4), repeat=2):
        check(tuple(mul(u, v) for u, v in zip(abc(x), abc(y))) == abc(x ^ y),
              "additive Pauli actions")
    for x, v, state in product(range(4), range(4), range(8)):
        start = (state, v)
        for axis in (2, 1, 0):
            state = abc(v)[axis][state]
            v ^= x
            state = abc(v)[axis][state]
            v ^= x
        check((state, v) == (start[0] ^ (4 * (x == 3)), start[1]), "dirty action")

    goal = (1, 2, 3, 4, 0)
    other = (4, 2, 3, 0, 1)
    flip = mul(goal, other)
    check(len({e, goal, mul(goal, goal), other, flip}) == 5,
          "different permutations")
    check(mul(flip, flip) == e and flip != e, "output involution")
    even = {p for p in permutations(e)
            if sum(p[i] > p[j] for i, j in combinations(e, 2)) % 2 == 0}
    check(len(even) == 60 and other in even and
          any(mul(p, goal) == mul(other, p) for p in permutations(e)), "conjugacy")
    for start in even:
        for bit in (0, 1):
            now = mul(flip, start) if bit else start
            color = (start < mul(flip, start)) ^ (now < mul(flip, now))
            check(color == bit and (mul(flip, now) if bit else now) == start,
                  "regular-action color and undo")
    choices = {(2, 2): ("04321", "21043"), (2, 5): ("04321", "23401"),
               (5, 2): ("20413", "10432"), (5, 5): ("20413", "24310")}

    def order(p):
        z = p
        for j in range(1, 7):
            if z == e:
                return j
            z = mul(z, p)
        raise AssertionError("order")

    for orders, codes in choices.items():
        a, b = [tuple(map(int, s)) for s in codes]
        check((order(a), order(b)) == orders and comm(a, b) == goal, "templates")
        check(all(sum(i == j for i, j in enumerate(p)) == 1
                  for p in (a, b) if order(p) == 2), "double transposition")
    costs = [0, 1]
    for n in range(2, 129):
        d = n.bit_length() - 1
        costs.append(2 * min(costs[i] + costs[n - i] for i in range(1, n)))
        check(costs[-1] == (1 << d) * (3 * n - (2 << d)), "commutator optimum")

    def program(offset, n, target):
        if n == 1:
            return [(offset, target)]
        a, b = n // 2, n - n // 2
        perm = next(p for p in permutations(e) if mul(p, goal) == mul(target, p))
        pair = choices[2 if a == 1 else 5, 2 if b == 1 else 5]
        i, j = [mul(mul(perm, tuple(map(int, u))), inverse(perm)) for u in pair]
        left, right = program(offset, a, i), program(offset + a, b, j)
        return left + right + left[::-1] + right[::-1]

    words = 0
    for n in range(2, 10):
        word = program(0, n, goal)
        check(len(word) == costs[n], "word length")
        for bits in product(range(2), repeat=n):
            result = e
            for j, a in word:
                if bits[j]:
                    result = mul(result, a)
            check(result == (goal if all(bits) else e), "commutator word")
            words += 1
    print("S5 triples, eight-state runs, AND words, cost at 128", count, 128,
          words, costs[-1])


# X^4 + X + 1. The fixture uses single-bit grid coordinates and larger
# extension-field masks, with the same scaled-bank procedure as the proof.
def times(x, y):
    value = 0
    while x:
        if x & 1:
            value ^= y
        y = (y << 1) ^ (19 if y & 8 else 0)
        x >>= 1
    return value


table = [[times(i, j) for j in range(16)] for i in range(16)]
reciprocal = [None] + [table[i].index(1) for i in range(1, 16)]


def interpolation(d):
    points = (1, 2, 4, 8, 3, 6, 12)[:d + 1]
    weights = []
    for z in points:
        w = 1
        for y in points:
            if y != z:
                w = table[w][table[y][reciprocal[y ^ z]]]
        weights.append(w)
    check(len(points) == d + 1 and min(weights) and max(weights) > 1,
          "nontrivial weights")
    for i in range(d + 1):
        s = 0
        for z, w in zip(points, weights):
            for _ in range(i):
                w = table[w][z]
            s ^= w
        check(s == (i == 0), "interpolation moment")
    return tuple(zip(points, weights))


rules = {d: interpolation(d) for d in range(1, 6)}


def xor_words(v, w):
    return tuple(i ^ j for i, j in zip(v, w, strict=True))


def block_runs():
    # One writable tape. The first two windows produce old data. The
    # third has both a recent and a distant read, the fourth reenters it.
    windows = ((0,), (1,), (1, 0), (0,))
    # Effective transitions below perform the specified walk, and update
    # two bits (finite control, failure) plus the last versions of cells.
    stats = Counter()
    outcomes = set()
    critical = set()
    for init in product(range(2), repeat=3):
        for bad in (None, 1):
            ctrl = init[0]
            cells = list(init[1:])
            imports = []
            records = []
            recent = {}
            for i, window in enumerate(windows):
                small = [(i - 1, 0), (i - 1, 1)] if i else []
                large = []
                for cell in window:
                    if cell in recent:
                        j = recent[cell]
                        (small if i - j == 1 else large).append((j, cell + 2))
                    recent[cell] = i
                imports.append((small, large))
                failed = bad is not None and bad <= i
                for cell in window:
                    ctrl ^= cells[cell]
                    cells[cell] ^= 1
                records.append((0, 1, 0, 0) if failed else
                               (ctrl, 0, *(cells[j] if j in window else 0
                                           for j in range(2))))

            def local(i, near, far):
                small, large = imports[i]
                args = dict(zip(small + large, near + far, strict=True))
                if i == bad or args.get((i - 1, 1), 0):
                    return (0, 1, 0, 0)
                u = args.get((i - 1, 0), init[0])
                out = [0, 0]
                for c in windows[i]:
                    v = next((v for (_, slot), v in args.items() if slot == c + 2),
                             init[1 + c])
                    u ^= v
                    out[c] = 1 ^ v
                return (u, 0, *out)

            def actual(descriptors):
                return tuple(records[j][slot] for j, slot in descriptors)

            if bad is None:
                outcomes.add(records[-1][0])
                small, large = imports[2]
                q, r = actual(small), actual(large)
                check(len(q) == 3 and len(r) == 1, "mixed imports")
                for slot in (0, 2, 3):
                    w = list(q + r)
                    w[slot] ^= 1
                    check(local(2, tuple(w[:3]), tuple(w[3:]))[0] != records[2][0],
                          "irrelevant read")
                critical.add((q[0], q[2], r[0]))

            banks = [[1, 1, 0, 1], [1, 0, 1, 0], [9, 13, 2, 11], [7, 4, 15, 3]]

            def snapshot():
                return tuple(map(tuple, banks))

            def unchanged(start, what, index=None, change=()):
                expected = list(start)
                if index is not None:
                    expected[index] = xor_words(expected[index], change)
                check(snapshot() == tuple(expected), (what, start, expected, banks))
                stats[what] += 1

            def visit(i, target):
                start = snapshot()

                def fill(kind):
                    before = snapshot()
                    pin = banks[2 + kind]
                    links = imports[i][kind]
                    source = 1 - target
                    for j in sorted({j for j, _ in links}):
                        for _ in range(2):
                            for slot, (owner, p) in enumerate(links):
                                if owner == j:
                                    pin[slot] ^= banks[source][p]
                            visit(j, source)
                    unchanged(before, "pins", 2 + kind,
                              actual(links) + (0,) * (len(pin) - len(links)))

                def service(kind, fn):
                    start_service = snapshot()
                    links = imports[i][kind]
                    dim = len(links)
                    if not dim:
                        value = fn(())
                        banks[target][:] = xor_words(banks[target], value)
                    else:
                        buf = banks[2 + kind]
                        for z, weight in rules[dim]:
                            before = snapshot()
                            for j in range(dim):
                                buf[j] = table[z][buf[j]]
                            fill(kind)

                            def addition(trial):
                                acc = [0] * 4
                                for x in product(range(2), repeat=dim):
                                    coeff = weight
                                    for k, bit in enumerate(x):
                                        coeff = table[coeff][buf[k] ^ (1 - bit)]
                                    digit = fn(x) if kind else local(i, x, trial)
                                    for k, v in enumerate(digit):
                                        if v:
                                            acc[k] ^= coeff
                                return tuple(v & 1 for v in acc)

                            if kind:
                                delta = addition(())
                                banks[target][:] = xor_words(banks[target], delta)
                            else:
                                delta = addition(actual(imports[i][1]))
                                service(1, addition)
                            fill(kind)
                            for j in range(dim):
                                buf[j] = table[reciprocal[z]][buf[j]]
                            unchanged(before, "points", target, delta)
                    wanted = (fn(actual(links)) if kind else
                              local(i, actual(links), actual(imports[i][1])))
                    unchanged(start_service, "far" if kind else "near", target, wanted)

                if i:
                    service(0, None)
                else:
                    banks[target][:] = xor_words(banks[target], local(0, (), ()))
                unchanged(start, "calls", target, records[i])
                stats["target" + str(target)] += 1

            start = snapshot()
            visit(3, 0)
            check(banks[0][1] ^ start[0][1] == (bad is not None), "failure path")
            visit(3, 0)
            check(snapshot() == start, "full restoration")
    check(outcomes == {0, 1} and len(critical) == 8, "varied live inputs")
    check(min(stats[key] for key in ("near", "far", "target0", "target1")) > 100,
          "reentry")
    print("sensitive tuples, recursive calls, pins, points, far, near", len(critical),
          *(stats[k] for k in ("calls", "pins", "points", "far", "near")))


def paths():
    # Unit-speed block-aligned passes. The turn interval may visit a
    # singleton instead of a full block. Check the abstract support forest
    # here, independently of the record fixture above.
    accepted = rejected = 0
    for n in range(4, 10):
        for directions in product((-1, 1), repeat=n):
            x = 0
            last = {}
            height = [0]
            edges = []
            for i, step in enumerate(directions, 1):
                cell = min(x, x + step)
                x += step
                h = height[-1]
                if cell in last:
                    j = last[cell]
                    edges.append((j, i))
                    h = max(h, height[j] + 1)
                height.append(h)
                last[cell] = i
            # A control edge permits arbitrary gaps. Compare the recurrence
            # to all subsets of data edges, including chains sharing a node.
            best = max(len(s) for r in range(len(edges) + 1)
                       for s in combinations(edges, r)
                       if all(a[1] <= b[0] for a, b in zip(s, s[1:])))
            turns = sum(a != b for a, b in zip(directions, directions[1:]))
            check(height[-1] == best <= turns, "nonoverlapping edge count")
            if best <= 1:
                accepted += 1
            else:
                rejected += 1
    check(accepted > 10 and rejected > 10, "path filter")
    print("accepted and rejected path descriptions", accepted, rejected)


if __name__ == "__main__":
    affine_restrictions()
    sparse_and_stack()
    crt_and_histories()
    quotient_growth()
    actions()
    block_runs()
    paths()
    sweep_comparison()
    print("48P exact checks passed")
