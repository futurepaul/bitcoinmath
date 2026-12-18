"""Finite exact checks for 53W. No optimization-dependent checks or randomness."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


class Failure(RuntimeError):
    pass


def check(ok, label):
    if not ok:
        raise Failure(label)


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


def masks(n, k):
    return [sum(1 << j for j in a) for a in combinations(range(n), k)]


def majority(x, shift):
    return int((x ^ shift).bit_count() >= 4)


def dense(bug=""):
    # Two partitions disagree on the two fixed coordinates.
    banks = []
    for h in (15, 23):
        gates = {}
        for home in (h, h ^ 255):
            outside = [j for j in range(8) if not bit(home, j)]
            pairs = [sum(1 << j for j in outside[i:i+2]) for i in (0, 2)]
            for s in range(256):
                if all(s & p in (0, p) for p in pairs):
                    gates[s] = (home, pairs)
        banks.append(gates)
    table = [sum(majority(x, s) << s for s in range(256)) for x in range(256)]
    expected = (0, 70, 70, 110, 110, 146, 146, 186, 186)
    subset = sum(1 << s for s in banks[0])
    changes = []
    for x, y in combinations(range(256), 2):
        diff = table[x] ^ table[y]
        check(diff.bit_count() == expected[(x ^ y).bit_count()], "distance-table")
        changes.append((diff & subset).bit_count())
    check([len(b) for b in banks] == [112, 112] and min(changes) == 14
          and min(expected[1:]) > 64, "separation")
    functions = {tuple(bit(row, s) for row in table) for s in range(256)}
    check(len(functions) == 256, "distinct")
    for s in range(256):
        for j in range(8):
            check(any(bit(table[x] ^ table[x ^ (1 << j)], s)
                      for x in range(256)), "essential")
    values = []
    for bank_id, bank in enumerate(banks):
        weights = {s: (-1)**(s % 3 + bank_id) * (2*s + 11 + 18*bank_id)
                   for s in bank}
        direct = [sum(weights[s] * bit(table[x], s) for s in bank)
                  for x in range(256)]
        values.append(direct)
        private = [1, 42, 85, 150]
        repairs = [5, -9, 13, -17]
        for x in range(256):
            left, right = 0, 0
            for s, (home, pairs) in bank.items():
                subtotal = ((x ^ s) & home).bit_count()
                for p in pairs:
                    count = (x & p).bit_count()
                    subtotal += 2-count if s & p and bug != "orientation" else count
                check(subtotal == (x ^ s).bit_count(), "dense-gate")
                pred = int(subtotal > 4 if bug == "cut" else subtotal >= 4)
                check(pred == bit(table[x], s), "dense-tie")
                if home & 7:
                    left += weights[s]*pred
                else:
                    right += weights[s]*pred
            check((left-right if bug == "side" else left+right) == direct[x], "side-sum")
            a = [majority(x, s) for s in private]
            b = [bit(x, j) for j in range(4)]
            plus = [i for i in range(4) if a[i] and not b[i]]
            minus = [i for i in range(4) if b[i] and not a[i]]
            for cap in range(5):
                valid = len(plus)+len(minus) <= cap
                if bug == "clip":
                    valid = len(plus)+len(minus) < cap
                check(valid == (sum(u != v for u, v in zip(a, b)) <= cap), "overflow")
                if valid:
                    got = left+right+sum(w*z for w, z in zip(repairs, b))
                    got += sum(repairs[j] for j in plus)
                    got -= sum(repairs[j] for j in minus) * (-1 if bug == "subtract" else 1)
                    check(got == direct[x]+sum(w*z for w, z in zip(repairs, a)), "correction")
    # Condition on both partial messages. Match every row to precisely one class.
    def signature(x):
        return tuple((x & p).bit_count() for bank in banks
                     for p in sorted({p for _, pair in bank.values() for p in pair}))

    out = {}
    thresholds = [values[0][73], values[1][73]]
    for fixed in (0, 8, 16, 24):
        def classes(xs):
            d = defaultdict(list)
            for x in xs:
                d[signature(x)].append(x)
            return d

        for (a, us), (b, vs) in product(classes(range(8)).items(),
                                        classes(range(0, 256, 32)).items()):
            u0, v0 = us[0], vs[0]
            def xy(u, v):
                return fixed | u | v
            for u, v in product(us, vs):
                x = xy(u, v)
                check(signature(x) == tuple(r+s+t for r, s, t in zip(a, b, signature(fixed))),
                      "class-key")
                for w in values:
                    check(w[x] == w[xy(u, v0)] + w[xy(u0, v)] - w[xy(u0, v0)], "mixed-difference")
                check(x not in out, "selector")
                out[x] = tuple(int(w[x] >= t) for w, t in zip(values, thresholds))
            # Sweep first coordinate, then binary search by second. Verify per U.
            vlist = sorted(((values[0][xy(u0, v)], values[1][xy(u0, v)]) for v in vs),
                           reverse=True)
            for u in us:
                need = [t-w[xy(u, v0)]+w[xy(u0, v0)] for w, t in zip(values, thresholds)]
                for v in vs:
                    got_bits = tuple(int(w[xy(u0, v)] >= t) for w, t in zip(values, need))
                    if bug == "predicate":
                        got_bits = got_bits[::-1]
                    check(got_bits == out[xy(u, v)], "pair-entries")
                active = sorted(y for x, y in vlist if x >= need[0])
                got = len(active)-bisect_left(active, need[1] + int(bug == "dominance"))
                check(got == sum(out[xy(u, v)] == (1, 1) for v in vs), "dominance-tie")
    check(set(out) == set(range(256)), "coverage")
    check(tuple(sum(z == k for z in out.values()) for k in product(range(2), repeat=2))
          == (42, 56, 124, 34), "pair-populations")
    return len(banks[0]), min(changes), tuple(sum(z == k for z in out.values())
                                             for k in product(range(2), repeat=2))


def quadratic(x):
    return (x.bit_count() >> 1) & 1


def fibers(bug=""):
    n = 8
    bits = range(256)
    # Two independently supplied maps, with a private exception in the function.
    f = [quadratic(x ^ 1) ^ (bit(x, 6) & bit(x, 7)) for x in bits]

    def key(x, t, joint=False):
        second = parity(x & t & 85) if joint and bug != "joint" else 0
        return x & ~t, (x & t).bit_count() % 4, second

    def partition(t, joint=False):
        cells = defaultdict(list)
        for x in bits:
            cells[key(x, t, joint)].append(x)
        return list(cells.values())

    def energy(cell):
        z = sum(f[x] for x in cell)
        return F(2*z*(len(cell)-z), len(cell))

    def energy_table(t):
        result = [F(0)]*256
        for cell in partition(t):
            for x in cell:
                result[x] = F(sum(f[x] != f[y] for y in cell),
                              len(cell) + int(bug == "normalization"))
                possible = [x ^ z for z in bits if z & ~t == 0 and
                            (x ^ z).bit_count() % 4 == x.bit_count() % 4]
                check(result[x] == F(sum(f[x] ^ f[y] for y in possible), len(possible)),
                      "uniform-fiber")
        return result

    old = masks(n, 6)
    young = masks(n, 3)
    energies = {t: energy_table(t) for t in old+young}
    total = sum(sum(energies[t]) for t in old)/len(old)
    grouped, tails = 0, 0
    for t in old:
        refined = partition(t, True)
        e = sum(energy(c) for c in refined)
        check(e <= sum(energies[t]), "refine")
        anchor_costs = defaultdict(lambda: [0]*4)
        for cell in refined:
            x0 = cell[0]
            expected = [x for x in bits if (x ^ x0) & ~t == 0 and
                        (x.bit_count()-x0.bit_count()) % 4 == 0 and parity((x ^ x0) & 85) == 0]
            check(cell == expected, "joint-fiber")
        for cell in refined:
            for j in range(0, len(cell), 4):
                group = cell[j:j+4]
                if len(group) < 4:
                    tails += len(group)
                    continue
                grouped += 4
                costs = []
                for a in group:
                    row = [f[x] - f[a] for x in group]
                    if bug == "anchor":
                        row = [-v for v in row]
                    check([f[a]+v for v in row] == [f[x] for x in group], "anchor-sign")
                    costs.append(sum(v != 0 for v in row))
                check(F(sum(costs), 4) == energy(group), "anchor-average")
                key0 = tuple(x & t for x in group)
                for index, cost in enumerate(costs):
                    anchor_costs[key0][index] += cost
        # One partial string is chosen across all outside assignments.
        after = 0
        for z, costs in anchor_costs.items():
            choice = costs.index(min(costs))
            direct = [sum(f[u | b] != f[a | b] for u in z for b in bits if not b & t)
                      for a in z]
            check(costs == direct and costs[choice] == min(direct), "fixed-anchor")
            after += costs[choice]
        check(after <= e, "anchoring")
    check(grouped+tails == len(old)*256 and grouped and tails, "leftovers")

    restrictions = 0
    for d in masks(n, 6)+masks(n, 4):
        sub = [s for s in young if s & d == s]
        by_pin = defaultdict(F)
        for x in bits:
            by_pin[x & ~d] += sum(energies[s][x] for s in sub)/len(sub)
        for pin, value in by_pin.items():
            direct = sum(energy(c) for s in sub for c in partition(s)
                         if c[0] & ~d == pin)/len(sub)
            check(value == direct, "pin-law")
            restrictions += 1
        # The four-coordinate case has a nonempty failure event.
        good = [t for t in old if (d & t).bit_count() >= 3]
        pi = F(len(good), len(old))
        check(pi == (1 if d.bit_count() == 6 else F(11, 14)), "intersection-probability")
        distribution = defaultdict(F)
        for t in good:
            eligible = [s for s in sub if s & t == s]
            check(eligible == [s for s in sub if not s & ~t], "contained")
            for s in eligible:
                distribution[s] += F(1, len(good) * (1 if bug == "intersection" else len(eligible)))
                check(sum(energies[s]) <= sum(energies[t]), "nested")
        check(all(distribution[s] == F(1, len(sub)) for s in sub), "thin-uniform")
        check(pi*sum(by_pin.values()) <= total, "restriction")
    return restrictions, grouped, tails, str(total/256)


def times(a, b):
    # Binary polynomial basis modulo X^4 + X + 1.
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a = (a << 1) ^ (19 if a & 8 else 0)
    return z


def polar(x, full):
    return x ^ (full if parity(x) else 0)


def field_and_motions(bug=""):
    for a, b in product(range(16), repeat=2):
        poly = 0
        for j in range(4):
            if bit(b, j):
                poly ^= a << j
        while poly >= 16:
            poly ^= 19 << (poly.bit_length()-5)
        check(times(a, b) == poly, "field")
    check(all({times(a, b) for b in range(16)} == set(range(16))
              for a in range(1, 16)), "permutation")
    # Rows of an extended Hamming check matrix. Short masks have nonzero syndrome.
    rows = [255, 170, 204, 240]
    centers = [polar(sum(1 << j for j in range(8) if
                         parity(sum(bit(r, j) << i for i, r in enumerate(rows)) & z)), 255)
               for z in range(16)]
    out = [sum(quadratic(x ^ u) << j for j, u in enumerate(centers)) for x in range(256)]
    zeros = []
    for v in range(1, 256):
        syndrome = tuple(parity(v & r) for r in rows)
        expect = (8 if any(syndrome) else 16*quadratic(v))
        for x in range(256):
            diff = out[x] ^ out[x ^ v]
            predicted = sum((quadratic(v) ^ parity((x ^ u) & polar(v, 255))) << j
                            for j, u in enumerate(centers))
            check(diff == predicted, "short-table")
            check(diff.bit_count() == (expect if any(syndrome) else
                  16*(quadratic(v) ^ parity(x & polar(v, 255)))), "syndrome")
        if not any(syndrome):
            zeros.append(v)
        check(sum(quadratic(x) != quadratic(x ^ v) for x in range(256)) == 128, "xor")
    check(min(z.bit_count() for z in zeros) == 4, "distance-four")
    # The 12-bit all-move obstruction. Pack each column to check every row.
    shifts = []
    for a, b, c in product(range(16), range(16), range(2)):
        word = a | (b << 4) | (c << 8)
        power = b
        for j in range(9, 12):
            word |= bit(times(a, power), 0) << j
            power = times(power, b)
        tail = sum(bit(times(a, w), 0) << i for i, w in enumerate(
            (b, times(b, b), times(b, times(b, b)))))
        check(word == a+16*b+256*c+512*tail, "field-tail")
        shifts.append(word)
    check(len(set(shifts)) == 512, "tag-injective")
    base = sum(quadratic(u) << j for j, u in enumerate(shifts))
    full = (1 << len(shifts))-1
    distances = []
    for v in range(1, 4096):
        m = v if bug == "polar" else polar(v, 4095)
        linear = sum(parity(u & m) << j for j, u in enumerate(shifts))
        row = sum(quadratic(v ^ u) << j for j, u in enumerate(shifts))
        check(row == base ^ linear ^ (full if quadratic(v) else 0), "polar-table")
        d = linear.bit_count()
        check(208 <= d <= 304, "all-move-bounds")
        distances.append(min(d, 512-d))
    return len(zeros), min(distances)


def chains(bug=""):
    weights = (1,)*6 + (5,)*3 + (9,)*3
    top = sum(weights)
    cuts = range(2, top+1, 2)
    scores = [sum(w*bit(x, i) for i, w in enumerate(weights)) for x in range(4096)]
    words = []
    for x, s in enumerate(scores):
        word = tuple(int(s >= j) for j in cuts)
        check(word == (1,)*(s//2)+(0,)*(top//2-s//2), "nested-cuts")
        z = sum((1 if j % 4 == 2 or bug == "alternation" else -1)*v
                for j, v in zip(cuts, word))
        check(z == quadratic(x), "alternating-word")
        words.append(word)
    for k, j in enumerate(cuts):
        for i in range(12):
            check(any(row[k] != words[x ^ (1 << i)][k] for x, row in enumerate(words)),
                  "pivotal")
        x = scores.index(j)
        sign = 1 if j % 4 == 2 else -1
        check((quadratic(x)-sign >= 1) != bool(quadratic(x)), "relevance")
    return len(cuts), top


def fingerprints(bug=""):
    # Exact term tables for a deliberately small field, including false positives.
    def evaluation(x, z, j):
        value = 0
        for i in range(4, j, -1):
            value = times(value, z) ^ bit(x, i)
        return value

    table = {}
    bad = 0
    for x, y in product(range(32), repeat=2):
        vector = []
        for z in range(16):
            total = 0
            for j in range(-1, 5):
                flag = evaluation(x, z, j) == evaluation(y, z, j)
                p, value = 1, 0
                for i in range(j+1, 5):
                    if bit(x ^ y, i):
                        value ^= p
                    p = times(p, z)
                check(flag == (value == 0), "prefix-table")
                eligible = j < 0 or bit(x, j) and not bit(y, j)
                if bug == "prefix" and j == -1:
                    eligible = False
                correct = j < 0 or ((x >> j) % 2 == 1 and (y >> j) % 2 == 0)
                check(int(flag and eligible) == int(value == 0 and correct), "equality-term")
                total += int(flag and eligible)
            vector.append(total)
        # At point X in this basis the only possible nonzero vanishing prefix
        # is the entire difference polynomial X^4 + X + 1.
        check(vector[2] == int(x >= y)+int(x ^ y == 19), "field-point")
        check(sum(abs(v-int(x >= y)) for v in vector) <= 5*6, "prefix-error")
        bad += sum(v > 1 for v in vector)
        table[x, y] = vector
    check(bad > 0, "non-boolean")
    for x, y in table:
        for u, v in zip(table[x, y], table[31-x, 31-y]):
            xor = u+v-2*u*v if bug != "xor" else u+v+2*u*v
            check(xor == u*(1-v)+(1-u)*v, "xor-product")
    return bad


def histogram(length, r, separate=False, bug=""):
    # Auxiliary modulus 8. With separate flags, recover the omitted bin by subtraction.
    rows = [[int(x % 8 == a) for x in range(length)] for a in range(8)]
    for p in (3, 5):
        for a in range(p):
            base = [int(x % p == a) for x in range(length)]
            if separate:
                selected = [[v*int(x % r == c) for x, v in enumerate(base)]
                            for c in range(r-1)]
                last = [v + (1 if bug == "complement" else -1)*sum(col)
                        for v, col in zip(base, zip(*selected))]
                check(last == [int(x % p == a and x % r == r-1)
                               for x in range(length)], "flag-subtraction")
                rows.extend(selected+[last])
            else:
                rows.extend([[v*int(x % r == c) for x, v in enumerate(base)]
                             for c in range(r)])
    return rows


def eliminate(rows, target):
    n = len(rows[0])
    a = [list(map(F, r))+[F(b)] for r, b in zip(rows, target)]
    h = 0
    for j in range(n):
        pivot = next((i for i in range(h, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[h], a[pivot] = a[pivot], a[h]
        scale = a[h][j]
        a[h] = [z/scale for z in a[h]]
        for i in range(len(a)):
            if i != h and a[i][j]:
                s = a[i][j]
                a[i] = [z-s*w for z, w in zip(a[i], a[h])]
        h += 1
    check(all(not any(row) for row in a[h:]), "consistency")
    check(h == n and all(row[:-1] == [int(i == j) for j in range(n)]
                         for i, row in enumerate(a[:h])), "full-rank")
    return [row[-1] for row in a[:h]]


def mixed(bug=""):
    widths = []
    for r, separate in ((4, True), (8, False)):
        length = 8+6*r
        a = histogram(length, r, separate, bug)
        truth = [13*x+2+(x*x % 11) for x in range(length)]
        obs = [sum(v*w for v, w in zip(row, truth)) for row in a]
        raw = [sum(truth[i::8]) for i in range(8)]
        for p in (3, 5):
            for i in range(p):
                for j in range(r):
                    raw.append(sum(truth[x] for x in range(i, length, p) if x % r == j))
        check(obs == raw, "raw-labels")
        recovered = eliminate(a, raw)
        if bug == "entry":
            recovered[7], recovered[9] = recovered[9], recovered[7]
        check(recovered == truth, "hist-entries")
        # Degree-(8+6r) collision, checked against the original observation labels.
        diff = [0]*(length+1)
        for i, j in product(range(3), range(5)):
            diff[(i+j)*r] -= 1
            diff[(i+j)*r+8] += -1 if bug == "root" else 1
        for p in (3, 5, 8):
            bins = defaultdict(int)
            for x, v in enumerate(diff):
                bins[x % p, 0 if p == 8 else x % r] += v
            check(all(v == 0 for v in bins.values()), "root-collision")
        check(diff[0] == -1 and diff[-1] == 1 and sum(diff[1:]) == 1, "tail-gap")
        mass = sum(max(0, v) for v in diff)
        check(mass == (6 if separate else 3), "collision-mass")
        widths.append((length, mass))
    return tuple(widths)


def box(bug=""):
    # Four right sides packed into one integer. Each true entry is below radix.
    points = list(product(range(14), repeat=2))
    primes = (3, 5, 7, 11, 13)
    colors = list(product(range(2), repeat=2))
    base = 2048
    truth = {(i, j): 1+28*i+j for i, j in product(range(28), repeat=2)}
    bins = defaultdict(int)
    for (i, j), value in truth.items():
        for p in primes:
            bins[p, i % p, j % p, (i % 2, j % 2)] += value
    a, b = [], []
    for p in primes:
        for i, j in product(range(p), repeat=2):
            row = [int(x % p == i and y % p == j) for x, y in points]
            # On each parity slice pull a bin back by x = 2z + color.
            words = [bins[p, (2*i+u) % p, (2*j+v) % p, (u, v)] for u, v in colors]
            if bug == "color":
                words.reverse()
            a.append(row)
            b.append(sum(w*base**k for k, w in enumerate(words)))
    recovered = {}
    for (i, j), val in zip(points, eliminate(a, b)):
        check(val.denominator == 1 and 0 <= val < base**4, "packed-word")
        for k, (u, v) in enumerate(colors):
            recovered[2*i+u, 2*j+v] = (int(val)//base**k) % base
    check(recovered == truth, "box-entries")
    return len(recovered)


def sparse(bug=""):
    # Literal sign changes from two centers. Preserve both partial signed sums.
    tests = [(s, e) for s in (0, 85) for e in masks(8, 2)]
    checked = 0
    for t in masks(8, 4):
        cells = defaultdict(list)
        for x in range(256):
            if x & ~t == 0:
                cells[tuple(((x ^ s) & t).bit_count() for s in (0, 85))].append(x)
        outside = [b for b in range(256) if b & t == 0]
        for cell in cells.values():
            for x, y in combinations(cell, 2):
                for s, e in tests:
                    shift = s ^ e
                    d = (t & e).bit_count()
                    delta = ((y ^ shift) & t).bit_count() - ((x ^ shift) & t).bit_count()
                    if bug == "deviation":
                        delta = -delta
                    correct = 2*((x ^ s) & t & e).bit_count()-2*((y ^ s) & t & e).bit_count()
                    check(delta == correct and abs(delta) <= 2*d, "deviation-sign")
                    lo = 4-((x ^ shift) & t).bit_count()
                    hi = lo+delta if bug == "window" else lo-delta
                    exact = sum(comb(4, j) for j in range(5) if min(lo, hi) <= j < max(lo, hi))
                    changed = [majority(x | b, shift) ^ majority(y | b, shift) for b in outside]
                    by_level = [int(min(lo, hi) <= ((b ^ shift) & ~t & 255).bit_count()
                                    < max(lo, hi)) for b in outside]
                    check(changed == by_level and sum(changed) == exact, "outside-rows")
                    check(exact <= 2*d*comb(4, 2), "small-ball")
                    checked += 1
    return checked


def interpolate(nodes, values, x):
    return sum(v*prod(F(x-b, a-b) for b in nodes if a != b)
               for a, v in zip(nodes, values))


def polytest(bug=""):
    def alternant(nodes):
        return [interpolate(nodes, [(-1)**j for j in range(6)], x) for x in range(91)]

    best = (1, 10, 32, 59, 81, 90)
    nearest = (1, 9, 32, 59, 82, 90)
    y = alternant(nearest)
    check([(x, y[x]) for x in range(1, 91) if abs(y[x]) > 1] ==
          [(10, F(-4334479, 4333499)), (81, F(4334479, 4333499))], "nearest")
    z = alternant(nearest if bug == "rounding" else best)
    check(z[0] == F(3255889, 2015761) and max(map(abs, z[1:])) == 1, "or-nodes")
    e = F(2015761, 5271650)
    errors = [1-e*v-int(x > 0) for x, v in enumerate(z)]
    check(max(map(abs, errors)) == e and
          [errors[j] for j in (0,)+best] == [(-1)**i*e for i in range(7)], "or-error")

    pts = (1, 33, 75, 91)
    e2 = F(4525744, 4965309)
    values = [1-(-1)**j*e2 for j in range(3)]
    if bug == "odd":
        values[1] = 1-e2
    def odd(x):
        return x*interpolate([i*i for i in pts[:3]], [v/i for v, i in zip(values, pts)], x*x)
    residual = {x: odd(x)-(1 if x > 0 else -1) for x in range(-91, 92, 2)}
    check([residual[j] for j in pts] == [-e2, e2, -e2, e2], "majority-alternate")
    for x in range(1, 92, 2):
        check(residual[x] == -residual[-x] and abs(residual[x]) <= e2, "majority-profile")
    for d in range(1, 10):
        nodes = [1+5*j*j for j in range(d+1)]
        weights = [prod(F(y, y-x) for y in nodes if y != x) for x in nodes]
        for k in range(d+1):
            check(sum(w*x**k for x, w in zip(nodes, weights)) == int(k == 0), "lagrange")
        for j in range(1, d+1):
            ratio = 2*F(comb(2*d, d-j), comb(2*d, d))/nodes[j]
            check(abs(weights[j]) == weights[0]*ratio, "squares")
    return str(e), str(e2)


def gadget(bug=""):
    rows = []
    for a in product((0, 1), repeat=3):
        scores = []
        for t in (0, 1):
            terms = list(a)+[t]+[int(not (x and y)) for x, y in combinations(a, 2)]
            terms += [int(x or (t if bug == "gadget" else not t)) for x in a]
            s = sum(a)
            check(sum(terms) == s+t+3-comb(s, 2)+3*(1-t)+s*t, "gadget-sign")
            scores.append(sum(terms))
        check(max(scores) == 6+int(any(a)), "gadget-max")
        rows.append(scores.index(max(scores)))
    return tuple(rows)


def main():
    for run in (dense, fibers, sparse, field_and_motions, chains, fingerprints, mixed, box,
                polytest, gadget):
        print(run.__name__, run())
    controls = [
        (dense, "orientation", "dense-gate"),
        (dense, "cut", "dense-tie"),
        (dense, "side", "side-sum"),
        (dense, "clip", "overflow"),
        (dense, "subtract", "correction"),
        (dense, "predicate", "pair-entries"),
        (dense, "dominance", "dominance-tie"),
        (fibers, "normalization", "uniform-fiber"),
        (fibers, "anchor", "anchor-sign"),
        (fibers, "joint", "joint-fiber"),
        (fibers, "intersection", "thin-uniform"),
        (sparse, "window", "outside-rows"),
        (sparse, "deviation", "deviation-sign"),
        (field_and_motions, "polar", "polar-table"),
        (chains, "alternation", "alternating-word"),
        (fingerprints, "prefix", "equality-term"),
        (fingerprints, "xor", "xor-product"),
        (mixed, "complement", "flag-subtraction"),
        (mixed, "entry", "hist-entries"),
        (mixed, "root", "root-collision"),
        (box, "color", "box-entries"),
        (polytest, "rounding", "or-nodes"),
        (polytest, "odd", "majority-alternate"),
        (gadget, "gadget", "gadget-sign"),
    ]
    check(len({name for _, name, _ in controls}) == len(controls) ==
          len({label for _, _, label in controls}), "unique-controls")
    for run, name, label in controls:
        try:
            run(name)
        except Failure as exc:
            check(str(exc) == label, "unexpected:"+name+":"+str(exc))
        else:
            raise Failure("undetected:"+name)
    print("caught", len(controls), "unique named faults")


if __name__ == "__main__":
    main()
