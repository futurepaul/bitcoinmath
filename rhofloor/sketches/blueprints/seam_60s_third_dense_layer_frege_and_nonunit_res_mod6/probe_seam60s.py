#!/usr/bin/env python3
"""Finite checks for 60S. Only integers and rational numbers are used."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def words(p, k):
    return product(range(p), repeat=k)


def rank(rows, p):
    pivots = {}
    for row in rows:
        w = [a % p for a in row]
        for j in range(len(w)):
            a = w[j]
            if a:
                if j not in pivots:
                    pivots[j] = [v*pow(a, -1, p) % p for v in w]
                    break
                w = [(u-a*v) % p for u, v in zip(w, pivots[j], strict=True)]
    return len(pivots)


def boundary(edges, word, n):
    ans = [0]*n
    for (x, y), a in zip(edges, word, strict=True):
        ans[x] += a
        ans[y] -= a
    return tuple(a % 5 for a in ans)


def transport():
    # K4, charge on layer 1 at base vertex 2, nonzero triangle circulations.
    base = [(0, 1), (2, 0), (0, 3), (1, 2), (3, 1), (2, 3)]
    horiz = [(3*u+i, 3*v+i) for u, v in base for i in range(3)]
    vert = [(3*u+i, 3*u+(i+1) % 3) for u in range(4) for i in range(3)]
    sign = tuple(1 if j % 4 in (0, 3) else -1 for j in range(30))
    edges = [(x, y) if s == 1 else (y, x) for (x, y), s in
             zip(horiz+vert, sign, strict=True)]
    check(edges == [(0, 3), (4, 1), (5, 2), (6, 0), (7, 1), (2, 8),
                    (9, 0), (1, 10), (2, 11), (6, 3), (7, 4), (5, 8),
                    (9, 3), (4, 10), (5, 11), (6, 9), (7, 10), (11, 8),
                    (1, 0), (1, 2), (2, 0), (4, 3), (5, 4), (5, 3),
                    (6, 7), (8, 7), (6, 8), (9, 10), (10, 11), (9, 11)],
          "every oriented edge")
    check((len(set(edges)), sign[:6], sign[-3:]) ==
          (30, (1, -1, -1, 1, 1, -1), (1, 1, -1)), "orientation domain")
    shifts = [(u, v, (-u-v) % 5) for u, v in base]
    check(shifts == [(0, 1, 4), (2, 0, 3), (0, 3, 2),
                     (1, 2, 2), (3, 1, 1), (2, 3, 0)], "shift rows")
    all_alpha = {(x, y, (1-x-y) % 5) for x, y in words(5, 2)}
    check(all_alpha == {a for a in words(5, 3) if sum(a) % 5 == 1}, "all splits")
    charges = tuple(int(i == 7) for i in range(12))
    check(charges == (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0), "original charge location")
    h0 = tuple(x for triple in shifts for x in triple)
    cost = Counter()
    for alpha in sorted(all_alpha):
        div = boundary(horiz, h0, 12)
        target = tuple((charges[j]-int(j//3 == 2)*alpha[j % 3]-div[j]) % 5
                       for j in range(12))
        tri = []
        for u in range(4):
            c = u+1
            a, b, d = target[3*u:3*u+3]
            check((a+b+d) % 5 == 0, "vertical balance")
            tri.extend(((a+c) % 5, (a+b+c) % 5, c))
        check(boundary(vert, tri, 12) == target, "each vertical witness")
        check(tri[2::3] == [1, 2, 3, 4], "individual triangle circulations")
        for col in range(6):
            for z in range(5):
                word = [z*int(e == col) for e in range(6)]
                copy = [(alpha[i]*word[e]+shifts[e][i]) % 5
                        for e in range(6) for i in range(3)]
                oriented = tuple(s*v % 5 for s, v in zip(sign, copy+tri, strict=True))
                check(oriented == tuple((val if j % 4 in (0, 3) else -val) % 5
                                        for j, val in enumerate(copy+tri)), "oriented witnesses")
                got = boundary(edges, oriented, 12)
                out, inc = base[col]
                for j in range(12):
                    u, i = divmod(j, 3)
                    delta = z*(int(u == out)-int(u == inc))-int(u == 2)
                    check((got[j]-charges[j]) % 5 == alpha[i]*delta % 5,
                          "pointwise column and charge")
                for e in range(6):
                    block = copy[3*e:3*e+3]
                    check(sum(block) % 5 == word[e], "copy conserves label")
                    check([(v-w) % 5 for v, w in zip(block, shifts[e], strict=True)] ==
                          [word[e]*a % 5 for a in alpha], "individual layer")
                cost[col, z] += 1
    check(cost == {(j, x): 25 for j in range(6) for x in range(5)}, "basis domain")
    # All 216 coefficient triples, on every label. Reversal handled before folding.
    zero = set()
    for mult in words(6, 3):
        table = [sum(c*int((2*x) % 5 == 3) for c in mult) % 6 for x in range(5)]
        check(table == [0, 0, 0, 0, sum(mult) % 6], "folded table")
        if not any(table):
            zero.add(mult)
    check(zero == {(a, b, (-a-b) % 6) for a, b in words(6, 2)}, "all cancellations")
    check(((1, 1, 4) in zero, (1, 1, 1) in zero) == (True, False), "mixed masks")
    return len(cost), sum(cost.values()), len(zero)


def prefixes():
    # One short order and four disjoint toggle lists. The initial mask is dense.
    toggles = (1, 2, 0, 3, 4, 2, 0, 1, 3, 4, 0)
    support = 11
    path = [support]
    for j in toggles:
        if j:
            support ^= 1 << (j-1)
        path.append(support)
    check(path == [11, 10, 8, 8, 12, 4, 6, 6, 7, 3, 11, 11], "prefix sequence")
    for j in range(4):
        times = [0]+[i+1 for i, t in enumerate(toggles) if t == j+1]+[len(path)]
        check(times == ([0, 1, 8, 12], [0, 2, 6, 12],
                        [0, 4, 9, 12], [0, 5, 10, 12])[j], "toggle times")
        for c in (0, 1):
            diff = sum((s >> j & 1) != c for s in path)
            check(diff == ((5, 7), (8, 4), (5, 7), (7, 5))[j][c], "fixed-bit gaps")
    large = {s for s in path if s.bit_count() >= 2}
    check(large == {3, 6, 7, 10, 11, 12}, "distinct large characters")
    rows = [[(x & s).bit_count() % 2 for x in range(16)] for s in path]
    for x in range(16):
        current = ((x & 1)+((x >> 1) & 1)+(x >> 3)) % 2
        for u in range(12):
            check(rows[u][x] == current, "every prefix truth")
            if u < 11 and toggles[u]:
                current = (current + ((x >> (toggles[u]-1)) & 1)) % 2
    local = [[1]*16]+[[x >> j & 1 for x in range(16)] for j in range(4)]
    check(rank(local+rows, 3) == 11, "ternary rank")
    # Enumerate every binary subspace in dimension four by adjoining units or sums.
    spaces = {frozenset({0})}
    for x in range(1, 16):
        spaces.update([w.union(y ^ x for y in w) for w in spaces])
    check(Counter(len(w) for w in spaces) == {1: 1, 2: 15, 4: 35, 8: 15, 16: 1},
          "all binary spaces")
    def fits(touched, w):
        return len(touched) <= 3*(len(w).bit_length()-1)
    # A toggle of the middle bit between errors 1 and 4 admits change 7.
    check([fits(set(range(j)), {0, 7}) for j in (2, 3, 4)] == [True, True, False],
          "tight three-coordinate bound")
    covers = Counter()
    for w in spaces:
        balls = {s: {u for u in w if (u ^ s).bit_count() <= 1} for s in set(path)}
        oracle = {s: w & {s, s ^ 1, s ^ 2, s ^ 4, s ^ 8} for s in set(path)}
        check(balls == oracle, "each admissible approximant")
        if not all(balls.values()):
            continue
        covers[len(w)] += 1
        trace = [min(balls[s]) for s in path]
        changes = [v ^ u for u, v in zip(trace[:-1], trace[1:], strict=True)]
        touched = set()
        for d in changes:
            bits = {i for i in range(4) if d >> i & 1}
            check(sum(2**i for i in bits) == d, "individual change coordinates")
            touched.update(bits)
        admissible = {d for d in range(16) if d in w and d.bit_count() <= 3}
        check(admissible == w.difference({15}), "all accepted and rejected changes")
        check(set(changes).issubset(admissible), "change supports")
        check([u ^ v for u, v in zip(trace, path, strict=True)] ==
              [min(oracle[s]) ^ s for s in path], "pointwise residual choices")
        check(fits(touched, w), "basis union")
        check(sum((s ^ u).bit_count() for s, u in zip(path, trace, strict=True)) <= 12,
              "total stage error")
    check(covers == {4: 10, 8: 15, 16: 1}, "cover census")
    return tuple(sorted(large)), tuple(sorted(covers.items()))


def crt():
    # Independent coefficient oracle, including zeros, units and both nonunit ideals.
    mod2 = (0, 1, 0, 1, 0, 1)
    mod3 = (0, 1, 2, 0, 1, 2)
    histogram = Counter()
    for k in (1, 2, 3, 4):
        cases = {}
        for coeff in words(6, k):
            a = tuple(i for i, c in enumerate(coeff) if c % 2)
            b = tuple(i for i, c in enumerate(coeff) if c % 3)
            cases[coeff] = (a, b)
            kind = ("empty" if not a and not b else "only3" if not a else
                    "only2" if not b else "equal" if a == b else
                    "disjoint" if set(a).isdisjoint(b) else
                    "binary_inside" if set(a) < set(b) else
                    "ternary_inside" if set(b) < set(a) else "crossing")
            u = {i for i in range(k) if coeff[i] in (1, 5)}
            d = {i for i in range(k) if coeff[i] == 3}
            t = {i for i in range(k) if coeff[i] in (2, 4)}
            reference = ("empty", "only3", "only2", "disjoint",
                         "equal", "binary_inside", "ternary_inside", "crossing")
            index = 4*bool(u)+2*bool(d)+bool(t)
            check((set(a), set(b), kind) == (u.union(d), u.union(t), reference[index]),
                  "individual CRT class")
            histogram[k, kind] += 1
            if k == 3:
                domain = []
                for x in words(6, 3):
                    domain.append(36*x[0]+6*x[1]+x[2])
                    left = (1+sum(x[i] for i in a)) % 2
                    right = (2+sum(mod3[coeff[i]]*mod3[x[i]] for i in b)) % 3
                    z = (5+coeff[0]*x[0]+coeff[1]*x[1]+coeff[2]*x[2]) % 6
                    check((left, right) == (mod2[z], mod3[z]), "shifted CRT point")
                check(domain == list(range(216)), "all shifted input words in order")
        oracle = {tuple(j//6**i % 6 for i in range(k)) for j in range(6**k)}
        check(set(cases) == oracle, "exact tuple domain")
    check({k: sum(n for (r, _), n in histogram.items() if r == k) for k in range(1, 5)}
          == {1: 6, 2: 36, 3: 216, 4: 1296}, "arity domain")
    full = Counter()
    for mask in range(64):
        table = {(j % 2, j % 3) for j in range(6) if mask >> j & 1}
        check(table == {(i, j) for i, j in product(range(2), range(3))
                        if mask >> ((3*i+4*j) % 6) & 1}, "acceptance cells")
        flags = []
        for axis, p in enumerate((2, 3)):
            counts = [sum(w[axis] == i for w in table) for i in range(p)]
            oracle = [sum(mask >> z & 1 for z in range(i, 6, p)) for i in range(p)]
            check(counts == oracle, "ordered fibers")
            flags.append(min(counts) > 0)
            essential = any(0 < sum(w[1-axis] == j for w in table) < p for j in range(6//p))
            step = 6//p
            check(essential == any((mask >> z & 1) != (mask >> ((z+step) % 6) & 1)
                                   for z in range(6)), "only essential primes")
        full[tuple(flags)] += 1
    check(full == {(False, False): 13, (True, False): 24, (False, True): 2,
                   (True, True): 25}, "projection counts")
    return sum(histogram.values()), histogram[3, "crossing"], tuple(sorted(full.items()))



def guards():
    # A six-cycle of light pairs, each with the same additional guard token.
    parts = [(0, j+1, (j+1) % 6+1) for j in range(6)]
    check(parts == [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5),
                    (0, 5, 6), (0, 6, 1)], "owner domain")
    degree = Counter(i for part in parts for i in part)
    check(degree == {0: 6, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2}, "all incidences")
    bands = [{j for j, part in enumerate(parts) if
              any(d < degree[i] <= 2*d for i in part)} for d in (1, 2, 4, 8, 16, 32)]
    check(bands == [set(range(6)), set(), set(range(6)), set(), set(), set()], "bands")
    chosen = next(j for j, s in enumerate(bands) if len(s)*2 <= len(parts))
    # Include the band endpoints and the gap interior, even when thinning discarded them.
    degree.update({7: 3, 8: 4, 9: 5})
    heavy = {i for i in degree if degree[i] > 2**(chosen+1)}
    check(heavy == {0, 9}, "strict upper endpoint of gap")
    core = heavy.intersection(range(7))
    check((chosen, core) == (1, {0}), "first gap and heavy core")
    lights = [tuple(i-1 for i in part if i not in core) for part in parts]
    check(lights == [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], "light sets")
    colors = [lights[::2], lights[1::2]]
    check([sorted(sum(c, ())) for c in colors] == [list(range(6))]*2, "color classes")
    totals = []
    for prime in (2, 3):
        for value in range(prime):
            hist = Counter()
            wins = [0]*6
            # -1 denotes an unrevealed token, with probability 1/2.
            for w in product(range(-1, prime), repeat=6):
                weight = prime**w.count(-1)
                hit = {i for i, (x, y) in enumerate(lights) if
                       min(w[x], w[y]) >= 0 and (value+w[x]+w[y]-i) % prime == 0}
                expected = set()
                for i in range(6):
                    a, b = w[i], w[(i+1) % 6]
                    if a != -1 and b == (i-value-a) % prime:
                        expected.add(i)
                check(hit == expected, "winner at each word and core")
                for i in hit:
                    wins[i] += weight
                omitted = hit & {1, 4}
                check(omitted == {j for j in expected if j % 3 == 1}, "pointwise omissions")
                hist[len(hit), len(omitted)] += weight
            den = (2*prime)**6
            check((sum(hist.values()), wins) == (den, [den//(4*prime)]*6), "winner masses")
            # Exact Hölder check using bases 2 and 1/2, two colors.
            moments = []
            for base in (F(2), F(1, 2)):
                for axis, size in enumerate((6, 2)):
                    moment = sum(n*base**pair[axis] for pair, n in hist.items())/den
                    bound = (1+(base**2-1)/(4*prime))**size
                    moments.append((moment, bound))
                    check(moment**2 <= bound, "colored moment")
            oracle = {
                2: [(F(563, 256), F(1771561, 262144)), (F(81, 64), F(121, 64)),
                    (F(22807, 32768), F(594823321, 1073741824)), (F(225, 256), F(841, 1024))],
                3: [(F(6529, 3888), F(15625, 4096)), (F(169, 144), F(25, 16)),
                    (F(779425, 995328), F(11390625, 16777216)), (F(529, 576), F(225, 256))]}
            check(moments == oracle[prime], "exact moment and price domain")
            totals.append((den, hist[0, 0], hist[2, 1]))
    check(totals == [(4096, 2040, 304)]*2+[(46656, 28956, 2160)]*3, "core mass census")
    return tuple(totals)


def partners():
    # Token zero sampled, first pruning adds exactly the direction y1 + y2.
    # The off-sample union includes both 1 and 2 despite rank one.
    record = []
    for prime in (2, 3):
        sample = (1, 0, 0, 0)
        purchase = (0, 1, 1, 0)
        rows = list(words(prime, 4))
        close = {x for x in rows if rank([sample, purchase, x], prime) == 2}
        check(close == {(a, b, b, 0) for a, b in words(prime, 2)}, "all near rows")
        extra = {i for row in close for i in range(1, 4) if row[i]}
        check(extra == {1, 2}, "off-sample union")
        proj = [r[1:] for r in close]
        check(rank(proj, prime) == 1, "off-sample rank")
        tested = 0
        for x in rows:
            decided = all(i == 0 or i in extra or not v for i, v in enumerate(x))
            check(decided == (x[3] == 0), "partner containment per row")
            for w in words(prime, 3):
                vals = [sum(a*b for a, b in zip(x, w+(z,), strict=True)) % prime
                        for z in range(prime)]
                expected = (w[0]*x[0]+w[1]*x[1]+w[2]*x[2]) % prime
                check(vals == [(expected+x[3]*z) % prime for z in range(prime)],
                      "partner at every extension")
                for rhs in range(prime):
                    false = decided and vals[0] != rhs
                    check(false == (rhs not in vals), "discard just decided false partners")
                    tested += 1
        record.append(tested)
    check(record == [256, 6561], "partner domain")
    # False paths in a two-prime disjunction. Residual supports lose a token per batch.
    checked = Counter()
    for x, y, u, v in product(range(2), range(2), range(3), range(3)):
        assignment = (x, y, u, v)
        pieces = [((0, 1), (2,)), ((0,), (2, 3)), ((1,), (3,))]
        truth = (x != y and u == 0, x == 1 and (u+v) % 3 == 0, y == 1 and v == 0)
        read = set()
        for _ in range(5):
            pack = set()
            success = False
            for left, right in pieces:
                a, b = set(left)-read, set(right)-read
                if not a and sum(assignment[i] for i in left) % 2 != 1:
                    continue
                if not b and sum(assignment[i] for i in right) % 3 != 0:
                    continue
                if not a.union(b):
                    success = True
                    break
                if pack.isdisjoint(a.union(b)):
                    pack.update(a, b)
            if not pack or success:
                break
            check(bool(pack), "nonterminal batch makes progress")
            read.update(pack)
        else:
            raise ArithmeticError("missing terminal leaf")
        check(success == any(truth), "branch outcome")
        for word in product(range(2), range(2), range(3), range(3)):
            if all(assignment[i] == word[i] for i in read):
                a, b, c, d = word
                alt = (a != b and c == 0) or (a == 1 and (c+d) % 3 == 0) or (b == 1 and d == 0)
                check(alt == success, "certificate on every compatible word")
        checked[success, len(read)] += 1
    check(checked == {(False, 3): 9, (False, 4): 12, (True, 3): 6, (True, 4): 9},
          "short path costs")
    return tuple(record), tuple(sorted(checked.items()))


def descent():
    # No common survivor. A later step may reintroduce a lost name.
    start = set(range(8))
    path = [start-{i, (i+1) % 8} for i in range(8)]
    missing = [start-s for s in path]
    check(missing == [{0, 1}, {1, 2}, {2, 3}, {3, 4},
                      {4, 5}, {5, 6}, {6, 7}, {7, 0}], "ordered omissions")
    freq = [sum(i in s for s in path) for i in range(8)]
    check((set.intersection(*path), freq) == (set(), [6]*8), "averaging")
    # Old hits from the first two rounds matter again in round four.
    lines = [{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 5}, {2, 6}, {3, 5}, {3, 6}]
    paid = set()
    rounds = []
    for i in range(4):
        rounds.append(tuple(j for j, s in enumerate(lines) if i in s and paid.isdisjoint(s)))
        paid.add(i)
    check(rounds == [(0, 1), (2, 3), (4, 5), (6, 7)], "retain every hit")
    # Prices in powers of R. Independently propagate the tree and sampling recurrences.
    slacks = []
    for k in range(2, 65):
        b = 1024*k**4
        order, high, medium = 2*b+1, b-2, b-100*k*k
        p, ps, f = 4, 128*k*k, b-64*k*k
        tree = 0
        for _ in range(2*k):
            tree += 2*k*ps
        ds = [0]
        for _ in range(2*k):
            ds.append(ds[-1]+8*k)
        check(ds == [8*k*j for j in range(2*k+1)], "all degree thresholds")
        winner = b-k*p
        slack = (b-(order-high-p), b-(order-medium-ps), b-tree,
                 winner-ds[-1]-f, 8*k-k*p,
                 2*b+winner-(b+medium+order-f), 3*b-(b+high+order-b))
        check(slack == (1, 28*k*k-1, 512*k**4, 48*k*k-4*k, 4*k, 36*k*k-4*k-1, 1),
              "both cap and census prices")
        check(min(slack) >= 1, "strict power gains")
        slacks.append(slack)
    check(len(slacks) == 63, "price domain")
    return tuple(rounds), slacks[0], slacks[-1]



def quotient():
    # Scalar coordinates stand for one normalized direction per edge.
    units = [tuple(int(i == j) for i in range(7)) for j in range(7)]
    common = (1, 1, 0, 0, 0, 0, 0)
    bills = []
    for p in (2, 3):
        ledger = [common, units[6]]  # coordinate 6 lost during the initial restore
        slots = [common, units[6], units[5], (1, 1, 0, 0, 0, 1, 0),
                 units[4], units[4], units[4], units[3], units[3]]
        def uncovered(space):
            return [i for i, r in enumerate(slots) if rank(space+[r], p) > rank(space, p)]
        before = uncovered(ledger)
        add = ledger+[units[4]]
        after = uncovered(add)
        price = 2*(rank(add, p)-rank(ledger, p))
        check((before, after, price) == (list(range(2, 9)), [2, 3, 7, 8], 2), "ledger slots")
        check(len(before)-len(after) > price, "strict purchase")
        # Every subset of remaining rows obeys the stopped price, including equality.
        stopped = {}
        for length in range(5):
            for subset in combinations(after, length):
                extension = add+[slots[i] for i in subset]
                gain = len(after)-len(uncovered(extension))
                delta = rank(extension, p)-rank(add, p)
                check(gain == 2*delta, "incremental stopped price")
                stopped[subset] = delta
        check((len(stopped), sum(stopped.values())) == (16, 24), "all enlargements")
        prep = add+[units[5]]  # sample erased coordinate 5
        # Inner graphs share 0,1 and each loses one private direction and coordinate 4.
        pairs = [(x, y, u, v) for x, y, u, v in words(p, 4) if x == u]
        check(set(pairs) == {(x, y, x, v) for x, y, v in words(p, 3)}, "compatible pairs")
        stitches = []
        for x, y, u, v in pairs:
            for erasure in range(p):
                w = (x, x, y, v, erasure, 0, 0)
                check((w[:3], w[3:], w[0]) == ((u, u, y), (v, erasure, 0, 0), x),
                      "each stitched witness")
                stitches.append(w)
        check(set(stitches) == {(a, a, b, c, d, 0, 0) for a, b, c, d in words(p, 4)},
              "stitch domain")
        check(rank(prep+stitches, p)-rank(prep, p) == 2, "private increments")
        # A fresh doubly erased direction is still charged when it was never bought.
        fresh = ledger+[units[5]]
        check(rank(fresh+stitches, p)-rank(fresh, p) == 3, "inner erasure price")
        check((rank(prep, p)-rank(add, p), rank(prep+[common], p)-rank(prep, p))
              == (1, 0), "preparation and empty inner bill")
        bills.append((rank(ledger, p), rank(add, p), rank(prep, p), rank(prep+stitches, p)))
    check(bills == [(2, 3, 4, 6)]*2, "all quotient dimensions")
    sets = [{(0, 2), (1, 3)}, set(), {(0, 2), (1, 2)}, {(0, 2), (1, 3)}]
    loads = Counter(x for s in sets for x in s)
    pairs = {(i, j): sets[i] & sets[j] for i, j in words(4, 2) if i != j}
    check(set(pairs) == {(i, (i+j) % 4) for i in range(4) for j in (1, 2, 3)},
          "ordered off-diagonal domain")
    for (i, j), s in pairs.items():
        expected = set() if 1 in (i, j) else {(0, 2)} if 2 in (i, j) else {(0, 2), (1, 3)}
        check(s == expected, "colored slot intersection")
    masses = sum(loads.values()), sum(v*v for v in loads.values()), sum(map(len, pairs.values()))
    check(masses == (6, 14, 8), "collision count including empty demand")
    return tuple(bills), masses


def main():
    values = []
    for test in (transport, prefixes, crt, guards, partners, descent, quotient):
        outcome = test()
        print(test.__name__, outcome)
        values.append(outcome)
    print("PASS 60S", sha256(repr(values).encode()).hexdigest())


if __name__ == "__main__":
    main()
