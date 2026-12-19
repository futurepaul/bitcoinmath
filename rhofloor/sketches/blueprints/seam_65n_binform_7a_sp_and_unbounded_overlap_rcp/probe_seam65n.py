#!/usr/bin/env python3
"""Seam 65N. Deterministic finite controls with exact integers and rationals."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod

BITS = (0, 1)


def eq(x, y, label):
    if x != y:
        raise ArithmeticError((label, x, y))


def require(test, label):
    if test is not True:
        raise ArithmeticError(label)


def cube(n):
    return product(BITS, repeat=n)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def chi(x, y):
    return (-1)**((x & y).bit_count())


def mean(values):
    values = tuple(values)
    return Q(sum(values), len(values))


def walsh(f):
    return tuple(mean(v*chi(i, j) for i, v in enumerate(f)) for j in range(len(f)))


def projection(f, mask):
    # Compute conditional expectations directly by fibers, without Fourier data.
    fibers = {}
    for i, v in enumerate(f):
        fibers.setdefault(i & mask, []).append(v)
    return tuple(mean(fibers[i & mask]) for i in range(len(f)))


@cache
def diagonals():
    groups = ((1, 2), (4, 8), (16, 32))
    f = tuple(1+2*(z == 0)+(z in (1, 3, 7, 4)) for z in range(64))
    coeff = walsh(f)
    eq(coeff[0], Q(35, 32), "function mean")
    terms = {t: coeff[sum(t)] for t in product(*groups)}
    diag = []
    for mask in range(8):
        frozen = [j for j in range(3) if mask >> j & 1]
        block = sum(sum(groups[j]) for j in frozen)
        gathered = {}
        for key, c in terms.items():
            sub = sum(key[j] for j in frozen)
            gathered[sub] = gathered.get(sub, 0)+c
        restricted = projection(tuple(f[z]*prod(sum(chi(z, bit) for bit in g)
                                for j, g in enumerate(groups) if j not in frozen)
                                for z in range(64)), block)
        actual = walsh(restricted)
        for key, c in gathered.items():
            eq(c, actual[key], ("whole groups", mask, key))
        d = sum(x*x for x in gathered.values())
        energy = mean(x*x for x in restricted)
        eq(energy, sum(v**2 for v in actual), "frozen Parseval")
        require(d <= energy, "Bessel")
        diag.append(d)
    trials = [8*sum(c for t, c in terms.items() if sum(t) & z == sum(t)) for z in range(64)]
    mu = mean(trials)
    eq(mu, Q(1, 8), "split mean fixture")
    eq(mu, sum(terms.values()), "split mean")
    eq(mu**2, diag[0], "empty diagonal")
    eq(mean(x*x for x in trials), sum(diag), "raw second moment")
    eq(mean((x-mu)**2 for x in trials), sum(diag)-diag[0], "centered variance")
    return mu, tuple(diag)


def moments():
    indicators = {m: tuple(int(x & m == 0) for x in range(16)) for m in range(1, 16)}
    spectra = {m: walsh(f) for m, f in indicators.items()}
    total = private = 0
    for a, b, c in combinations(indicators, 3):
        supports = (a, b, c)
        shared = (a & b) | (b & c) | (a & c)
        eq(shared, sum(1 << j for j in range(4)
                       if sum(m >> j & 1 for m in supports) >= 2), "shared coordinates")
        cond = []
        for m in supports:
            p = projection(indicators[m], shared & m)
            for z, u in enumerate(p):
                eq(u, sum(v*chi(z, j) for j, v in enumerate(spectra[m])
                          if j & ~(m & shared) == 0), "projection by spectrum")
            cond.append(p)
        lhs = mean(prod(indicators[m][x] for m in supports) for x in range(16))
        rhs = mean(prod(p[x] for p in cond) for x in range(16))
        eq(lhs, rhs, "first equality of 64N (3)")
        eq(rhs, sum(spectra[a][i]*spectra[b][j]*spectra[c][i ^ j]
                    for i, j in product(range(16), repeat=2)), "zero XOR")
        load = 3 if a & b & c else 2 if shared else 1
        require(lhs**load <= prod(spectra[m][0] for m in supports), "read bound")
        private += int(bool(shared) and any(m & ~shared for m in supports))
        total += 1
    eq(total, 455, "distinct support triples")
    require(private > 0, "both shared and private")
    return total, private


def gate_slacks(a, b, c):
    return c-a, c-b, a+b-c


@cache
def gates():
    # Check all three clauses and both unit failures, not just valid evaluations.
    for a, b, c in cube(3):
        slacks = gate_slacks(a, b, c)
        eq(slacks, tuple(sum(t)-1 for t in ((1-a, c), (1-b, c), (a, b, 1-c))),
           "three OR slacks")
        eq(min(slacks) >= 0, c == (a | b), "gate equivalence")
    grid = (Q(0), Q(1, 3), Q(1))
    for a, b, c in product(grid, repeat=3):
        retained = ((a-1, -c), (b-1, -c), (-a, -b, c-1))
        eq(tuple(v+sum(r) for v, r in zip(gate_slacks(a, b, c), retained, strict=True)),
           (-1, -1, -1), "gate identities")
        eq((-a+(a-1), a-1-a), (-1, -1), "unit identities")
    counts = [0]*4
    for n in range(2, 6):
        for x in cube(n):
            for p in cube(n+1):
                if p[0]:
                    eq(-p[0], -1, "start unit")
                    counts[0] += 1
                elif not p[n]:
                    eq(p[n]-1, -1, "end unit")
                    counts[1] += 1
                else:
                    j = n-1
                    while p[j]:
                        j -= 1
                    eq((p[j], p[j+1]), (0, 1), "transition")
                    if not x[j]:
                        eq(gate_slacks(p[j], x[j], p[j+1])[2], -1, "real OR failure")
                        counts[2] += 1
                    else:
                        eq(x[j], 1, "live selector")
                        counts[3] += 1
    eq(tuple(counts), (1360, 680, 340, 340), "nonempty prefix outcomes")
    return tuple(counts)


def children(g, s):
    return -g-1-s, -g-s, -g-1+s


def guards():
    table = []
    for a, b, g in product(BITS, BITS, range(3)):
        s = a+b-1
        low, mid, high = children(g, s)
        # At fixed a, the first positive answer can isolate the middle if a=0.
        central = -g+s if a == 0 else -g-s
        eq((low, central, high), (-g-a-b, -g-abs(a-(1-b)), -g-2+a+b),
           "fixed-address promises")
        eq(tuple(v >= 0 for v in (low, central, high)),
           tuple(g == 0 and a+b == j for j in range(3)), "rank-one slices")
        if s >= 0:
            eq((mid, high), (-g-(a+b-1), -g-(2-a-b)), "exact positive-cell answers")
            eq((mid >= 0, high >= 0), (g == 0 and a+b == 1, g == 0 and a+b == 2),
               "both exact slices")
        else:
            eq(low, -g, "fixed negative")
        table.append((g, s, low, mid, high, central))
    grid = (Q(0), Q(1, 3), Q(1))
    for a, b in product(grid, repeat=2):
        s = a+b-1
        eq((-1-s, -2*a+s, 2*(a-1)-s, s-1),
           tuple(-abs(a-u)-abs(b-v) for u, v in cube(2)), "late mismatch")
    for f, left, right in product(range(-4, 5), range(5), range(5)):
        values = tuple(f+left*t+right*(-t) for t in (-1, 0, 1))
        eq(max(values[::2]), f+abs(left-right), "middle extrapolation")
    return tuple(table)


def pack():
    for n in range(1, 10):
        for a in cube(n):
            code = sum(bit << j for j, bit in enumerate(a))
            lo, hi = 0, 1 << n
            while hi-lo > 1:
                mid = (hi+lo)//2
                if code < mid:
                    hi = mid
                else:
                    lo = mid
            eq(format(lo, f"0{n}b")[::-1], "".join(map(str, a)), "rank-one decoding")
        for y in cube(n-1):
            z = sum(v << (n-j-2) for j, v in enumerate(y))
            boundaries = [2**(n-1)-2**(n-1-j) for j in range(n)]
            first = sum(z >= t for t in boundaries)
            eq(first, (y+(0,)).index(0)+1, "lex drop on nonmonotone string")
    # Binary partition of an ordered alphabet, with a nonuniform last level.
    c = Q(17, 16)
    for n in range(1, 33):
        todo = [(n, 0)]
        depths = []
        while todo:
            w, d = todo.pop()
            if w == 1:
                depths.append(d)
            else:
                todo.extend(((w//2, d+1), (w-w//2, d+1)))
        h = (n-1).bit_length()
        eq((len(depths), max(depths)), (n, h), "balanced height")
        eq(sum(c**d for d in depths), (2**h-n)*c**(h-1)+(2*n-2**h)*c**h, "tree weight")
    return sum(2**n for n in range(1, 10))


def paths(h):
    return {tuple((i, sum(b[:i])) for i in range(h+1)) for b in cube(h)}


def adversary():
    tried = 0
    for h in range(1, 5):
        points = [(i, j) for i in range(h+1) for j in range(i+1)]
        all_paths = paths(h)
        eq(len(all_paths), 2**h, "all paths")
        for path in all_paths:
            zeros = set(path)
            bad = [v for v in points if v in zeros and
                   (v[0] == h or {(v[0]+1, v[1]), (v[0]+1, v[1]+1)}.isdisjoint(zeros))]
            eq(bad, [path[-1]], "unique source")
        states = {(frozenset(all_paths), frozenset())}
        for i in range(h):
            new = set()
            for alive, blocked in states:
                for v in points:
                    avoid = frozenset(p for p in alive if v not in p)
                    remain = avoid or alive
                    black = blocked | ({v} if avoid else set())
                    eq(remain, {p for p in all_paths if black.isdisjoint(p)}, "responses")
                    require(len({p[-1] for p in remain}) >= h+1-len(black), "tip count")
                    new.add((remain, frozenset(black)))
                    tried += 1
            states = new
    return tried


def weighted_box(parts, cutoff, low_share):
    # A clipped split with epsilon = 1/16. Each side keeps its own minimum.
    alpha = max(Q(1, 16), min(Q(15, 16), low_share))
    pivots = [sorted(p)[-(-len(p)*alpha.numerator//alpha.denominator)-1] for p in parts]
    high = sum(pivots) >= cutoff
    box = tuple(tuple(x for x in p if (x >= v if high else x <= v))
                for p, v in zip(parts, pivots, strict=True))
    return high, box


def restore(words):
    # Fix at most two sites at a time until every remaining pair projects fully.
    w = set(words)
    free = list(range(len(words[0])))
    cost = 0
    while True:
        for pair in combinations(free, min(len(free), 2)):
            classes = {}
            for row in w:
                classes.setdefault(tuple(row[i] for i in pair), set()).add(row)
            if len(classes) == 4**len(pair):
                continue
            old = len(w)
            w = max(classes.values(), key=len)
            free = [i for i in free if i not in pair]
            require(15*4**len(pair)*len(w) >= 16*old, "control density gain")
            cost += 1
            break
        else:
            return w, free, cost


def boxes():
    n = 0
    for flip in cube(7):
        parts = tuple((-3, 0, 1, 1) if b else (0, -2, 0) for b in flip)
        for t, j in product((-1, 0, 1), (1, 8, 16, 24, 31)):
            high, box = weighted_box(parts, t, Q(j, 32))
            share = Q(32-j if high else j, 32)
            need = max(Q(1, 16), share*Q(15, 16))
            require(all(len(y) >= need*len(x) for x, y in zip(parts, box, strict=True)), "quantiles")
            require(sum(map(min, box)) >= t if high else sum(map(max, box)) < t, "box side")
            n += 1
    all_words = tuple(product(range(4), repeat=4))
    types = set()
    for mask in range(1, 16):
        domain = tuple(x for x in all_words if all(x[i] != x[(i+1) % 4]
                       for i in range(4) if mask >> i & 1))
        w, free, steps = restore(domain)
        require(Q(len(domain), 256)*Q(16, 15)**steps <= 1, "density budget")
        for j in free:
            for i in range(4):
                if i == j:
                    continue
                eq({(x[i], x[j]) for x in w}, {(x[i], d) for x in w for d in range(4)},
                   "other case unchanged")
        types.add((steps, len(free)))
    require(any(free for _, free in types), "case switches exercised")
    return n, sorted(types)


def fibers():
    grid = tuple(product(range(3), repeat=2))
    tests = 0
    for mask in range(1, 1 << len(grid)):
        family = {row for j, row in enumerate(grid) if mask >> j & 1}
        while family:
            pins = {tuple((i, x[i]) for i in range(2) if flags[i])
                    for x in family for flags in cube(2)}
            slices = {p: {x for x in family if all(x[i] == j for i, j in p)} for p in pins}
            p = max(sorted(pins), key=lambda t: 2**len(t)*len(slices[t]))
            f = slices[p]
            require(len(f)*2**len(p) >= len(family), "maximizing slice")
            for q in pins:
                if not set(q).isdisjoint(p) or any(i == k for i, j in q for k, v in p):
                    continue
                require(len(f & slices[q])*2**len(q) <= len(f), "free spread")
            family -= f
            tests += 1
    return tests


def hitting():
    # One- and two-bit fragments, both alternatives at the same table cell.
    universe = tuple(range(4))
    small = [frozenset((i, 2+j)) for i, j in cube(2)]
    encodings = 0
    for mask in range(1, 16):
        support = [a for j, a in enumerate(small) if mask >> j & 1]
        for f in support:
            for w in cube(4):
                sample = frozenset(i for i in universe if w[i])
                g = next(a for a in support if a <= f | sample)
                diff = g-sample
                z = diff | sample
                eq(next(a for a in support if a <= z), g, "first support encoded")
                eq(z-diff, sample, "decoded sample")
                require(diff <= f, "fragment containment")
                encodings += 1
        hit = lambda u: any(a <= u for a in support)
        fair = mean(int(hit({i, 2+j})) for i, j in cube(2))
        independent = mean(int(hit({i for i in universe if w[i]})) for w in cube(4))
        require(fair >= independent, "one outcome per cell")
    return encodings


def landmark(t, u, threshold):
    # Every score is in [-1,1]. The public grid includes both endpoints.
    return any(threshold <= Q(i-1, t) and Q(i, t) <= u for i in range(-t, t+1))


def grids():
    t = 4
    values = tuple(Q(i, 8) for i in range(-8, 9))
    covered = residual = 0
    for u, h in product(values, repeat=2):
        for actual in BITS:
            if (h <= u-Q(1, t) and not actual) or (h > u+Q(1, t) and actual):
                continue
            public = landmark(t, u, h)
            eq(public, h <= Q((u*t)//1-1, t), "rounded grid")
            if public:
                eq(actual, 1, "sandwich")
                covered += 1
            elif actual:
                require(-Q(1, t) <= u-h < Q(2, t), "thin band")
                residual += 1
    # Check prefix activation with an arbitrary second order and ties.
    sizes = 0
    for order in ((0, 1, 2, 3), (2, 0, 3, 1)):
        eq(sorted(order), list(range(4)), "permutation of row names")
        for ambient, inner, cut in product(range(5), repeat=3):
            if inner > ambient:
                continue
            first = set(range(ambient))
            points = first & set(order[:cut])
            sorted_rows = [j for j in order if j < inner]+[j for j in order if j >= inner]
            prefix = set()
            for x in sorted_rows:
                if x not in points:
                    break
                prefix.add(x)
            require(points & set(range(inner)) <= prefix <= points, "inner-prefix order")
            sizes += 1
    return covered, residual, sizes


def det2(a, b):
    return a[0]*b[1]-a[1]*b[0]


def overlap():
    # Dense word forms. Check each ordered pair, including antiparallel rows.
    rows = ((1, 1), (1, -1), (-1, -1), (2, 1), (1, 2), (2, -1))
    scale = 16
    values = tuple(product(range(scale), repeat=2))
    images = {v: tuple(dot(v, x) for x in values) for v in rows}
    eq(tuple(images[v][35] for v in rows), (5, -1, -5, 7, 8, 1), "labeled dense scores")
    full = dep = tests = 0
    for a, b in product(rows, repeat=2):
        pairs = tuple(zip(images[a], images[b], strict=True))
        d = det2(a, b)
        eq(dot(a, a)*dot(b, b)-dot(a, b)**2, d*d, "minor square")
        if not d:
            eq(len(set(pairs)), len(set(images[a])), "determined by earlier score")
            require(all(b[0]*u == a[0]*v for u, v in pairs), "exact span message")
            dep += 1
            continue
        eq(len(set(pairs)), scale*scale, "two independent dense scores")
        full += 1
        for x, y in product(range(-4, 17, 4), repeat=2):
            for length in (1, 3, 6):
                hit = sum(x <= u < x+length and y <= v < y+length for u, v in pairs)
                require(hit <= length**2, "integer box")
                require(abs(d)*hit <= (length+sum(map(abs, a)))*(length+sum(map(abs, b))),
                        "thickened volume")
                tests += 1
    eq((full, dep), (28, 8), "all ordered pairs")
    return full, dep, tests


@cache
def masks():
    # Whole-symbol Hamming. Compute both masked pair masses and heavy-center losses.
    bank = ((0, 0, 0, 0), (0, 1, 0, 0), (0, 1, 2, 0), (2, 2, 2, 2), (2, 2, 0, 2))
    law = (6, 4, 3, 2, 1)
    eq(sum(law), 16, "bank mass")
    dist = [[sum(x != y for x, y in zip(a, b, strict=True)) for b in bank] for a in bank]
    count = far = miss = 0
    tau = Q(1, 4)
    for p in (Q(1), Q(1, 2), Q(1, 4)):
        collision = [[0]*5 for _ in bank]
        loss = cost = 0
        for keep in cube(4):
            prob = p**sum(keep)*(1-p)**(4-sum(keep))
            cells = {}
            for i, row in enumerate(bank):
                cells.setdefault(tuple(x for x, b in zip(row, keep, strict=True) if b), []).append(i)
            for ids in cells.values():
                mass = sum(law[i] for i in ids)
                for i, j in product(ids, repeat=2):
                    collision[i][j] += prob
                if mass < tau*16:
                    miss += prob*mass/16
                    continue
                costs = {j: sum(law[i] for i in ids if dist[i][j] > 1) for j in ids}
                j = min(ids, key=lambda i: (costs[i], i))
                require(costs[j]*mass <= sum(costs[i]*law[i] for i in ids), "center average")
                cost += prob*costs[j]/16
                far += prob*costs[j]/16
                loss += prob*sum(costs[i]*law[i] for i in ids)/(16*mass)
            count += 1
        for i, j in product(range(5), repeat=2):
            c = collision[i][j]
            d = dist[i][j]
            eq(c, (1-p)**d, "mask collision")
            require(1-c <= p*d and c*p*d <= 1, "64W mask bounds")
        require(cost <= loss <= (1-p)**2/tau, "heavy buckets")
    require(far > 0 and miss > 0, "nontrivial mask losses")
    # Private refinement of a common code, conditional on that code.
    for query in product(range(3), repeat=3):
        m = [x for x in product(range(3), repeat=3)
             if all(x[i] != query[i] for i in range(3))]
        eq(len(m), 8, "two first-row guesses per vertex")
    return count, far, miss


def prices():
    # Primal and dual for maximizing log(cost)/(h log h) from two pin budgets.
    rows = ((1, -8, 0, 0), (1, 0, -4, 0), (0, 2, 0, 1), (0, 0, 2, 1))
    x = (Q(2), Q(1, 4), Q(1, 2))
    cert = (Q(0), Q(1), Q(0), Q(2))
    require(all(dot(r[:-1], x) <= r[-1] for r in rows), "primal feasibility")
    eq(tuple(dot(cert, col) for col in zip(*rows)), (1, 0, 0, x[0]), "dual optimum")
    require(min(cert) >= 0, "dual signs")
    slack = []
    for a in range(16, 129):
        s = (a+3)//2+1
        slack.append((a-3-(4+1+1), 2*s-a-1))
    eq(tuple(map(min, zip(*slack))), (7, 3), "two exponent margins")
    return x, len(slack)


def crossed():
    grid = (Q(0), Q(1, 3), Q(1))
    for a, b in product(grid, repeat=2):
        t, s = a-b, a+b-1
        eq((-2*a+t, -2*a+s, 2*(a-1)-s, 2*(a-1)-t),
           tuple(-abs(a-u)-abs(b-v) for u, v in cube(2)), "both diagonals")
        fails = ((-1-s)+(-1-t)+2*a, (-1-s)+(t-1)+2*b,
                 (s-1)+(-1-t)+2*(1-b), (s-1)+(t-1)+2*(1-a))
        eq(fails, (-1,)*4, "wrong diagonal real certificates")
    attacks = late = 0
    for a, b in cube(2):
        own = a ^ b
        eq((a-b, a+b-1)[own], 0, "chosen diagonal")
        for f, left, right in product(range(-5, 6), range(4), range(4)):
            alt = [f+(left-right)*(u-v, u+v-1)[own] for u, v in cube(2) if u ^ v != own]
            eq(sorted(alt), [f-abs(left-right), f+abs(left-right)], "opposite pattern")
            if f >= 0:
                require(max(alt) >= 0, "escaping slot")
                attacks += 1
        for vals in cube(4):
            l = sum(vals)
            eq(l-1+sum(-x for x in vals), -1, "aggregate failure branch")
            for coeff, extra, guess in product(range(1, 4), range(3), BITS):
                scalar = -coeff*l-extra*abs(a-guess)
                eq(scalar >= 0, not any(vals) and (not extra or guess == a), "certified late slot")
                late += 1
    # A single late literal is insufficient if left in the store independently.
    eq(sum(int(-z[0] >= 0 and any(z)) for z in cube(4)), 7, "open literals leak")
    return attacks, late


def data_checks():
    w = dict(mean=Q(1, 8), empty=Q(1, 64), centered=Q(7, 128),
             group=projection((1, 0, 0, 0), 1), joint=Q(1, 8),
             child=children(1, 1), fixed=children(0, 0),
             gate=gate_slacks(0, 0, 1), scan=(1360, 680, 340, 340),
             path=((0, 0), (1, 1), (2, 1)), gain=Q(16, 15), sides=7,
             alternate=(0, -1), real=(2, 2, 2, 2), terminal=(-1, -1, -1, -1),
             selected=(1, 0, 1, 1), minor=-2, band=(Q(-1, 4), Q(1, 2)),
             prob=Q(9, 16), far=Q(105, 1024), pivot=(2, 1),
             dual=(Q(0), Q(1), Q(0), Q(2)), sizes=(16, 10))
    checks = {
        "split mean": lambda v: v["mean"] == diagonals()[0],
        "empty square": lambda v: v["empty"] == v["mean"]**2,
        "variance": lambda v: v["centered"] == sum(diagonals()[1])-v["empty"],
        "projection": lambda v: v["group"] == (Q(1, 2), 0, Q(1, 2), 0),
        "joint": lambda v: v["joint"] == mean(prod(projection(tuple(int(z & m == 0)
            for z in range(8)), 1)[i] for m in (3, 5, 1)) for i in range(8)),
        "two children": lambda v: v["child"] == (-3, -2, -1),
        "middle tie": lambda v: v["fixed"] == (-1, 0, -1),
        "gate slacks": lambda v: v["gate"] == (1, 1, -1),
        "prefix exits": lambda v: v["scan"] == gates(),
        "tip": lambda v: v["path"] in paths(2),
        "density": lambda v: v["gain"]*15 == 16,
        "sides": lambda v: v["sides"] == 2+1+2*2,
        "other case": lambda v: v["alternate"] == (0-0, 0+0-1),
        "box weights": lambda v: all(z == 2 for z in v["real"]) and len(v["real"]) == 4,
        "compression": lambda v: all(dot(v["terminal"], x) == -sum(x) for x in cube(4)),
        "alphabet": lambda v: sum(y << j for j, y in enumerate(v["selected"])) == 13,
        "pivot minor": lambda v: v["minor"] == det2((1, 1), (1, -1)),
        "interval": lambda v: v["band"] == (-Q(1, 4), Q(2, 4)),
        "mask": lambda v: v["prob"] == (1-Q(1, 4))**2,
        "Hamming losses": lambda v: v["far"] == masks()[1],
        "independent": lambda v: det2((1, 1), v["pivot"]) != 0,
        "dual": lambda v: tuple(dot(v["dual"], x) for x in
                     ((1, 1, 0, 0), (-8, 0, 2, 0), (0, -4, 0, 2), (0, 0, 1, 1)))
                     == (1, 0, 0, Q(2)),
        "jumps": lambda v: v["sizes"][1] == (v["sizes"][0]+3)//2+1,
    }
    errors = [
        ("cancel split", "split mean", dict(mean=0)),
        ("discard empty", "empty square", dict(empty=0)),
        ("uncentered", "variance", dict(centered=Q(9, 128))),
        ("private leakage", "projection", dict(group=(1, 0, 0, 0))),
        ("multiply marginals", "joint", dict(joint=Q(1, 32))),
        ("wrong -g+s", "two children", dict(child=(-3, 0, -1))),
        ("drop high offset", "two children", dict(child=(-3, -2, 0))),
        ("lose equality", "middle tie", dict(fixed=(-1, -1, -1))),
        ("reverse gate", "gate slacks", dict(gate=(1, 1, 1))),
        ("vacuous gate", "prefix exits", dict(scan=(1360, 680, 0, 680))),
        ("skip edge", "tip", dict(path=((0, 0), (1, 0), (2, 2)))),
        ("no gain", "density", dict(gain=1)),
        ("merge private sides", "sides", dict(sides=5)),
        ("same case", "other case", dict(alternate=(0, 0))),
        ("missing box", "box weights", dict(real=(2, 2, 2, 0))),
        ("keep one literal", "compression", dict(terminal=(-1, 0, 0, 0))),
        ("bit order", "alphabet", dict(selected=(1, 1, 0, 1))),
        ("unsigned", "pivot minor", dict(minor=2)),
        ("sandwich error", "interval", dict(band=(0, Q(1, 4)))),
        ("one difference", "mask", dict(prob=Q(3, 4))),
        ("omit tail", "Hamming losses", dict(far=0)),
        ("collinear", "independent", dict(pivot=(-1, -1))),
        ("wrong price", "dual", dict(dual=(0, 1, 0, Q(1, 3)))),
        ("stop early", "jumps", dict(sizes=(16, 9))),
    ]
    return w, checks, {name: (key, {**w, **patch}) for name, key, patch in errors}


def main():
    mu, ds = diagonals()
    print("split", str(mu), *(str(x) for x in ds), "moments", moments())
    print("prefix", gates(), "children", len(guards()), "packed", pack())
    print("paths", adversary(), "boxes", boxes(), "fibers", fibers(), "hits", hitting())
    print("alternating", crossed(), "landmarks", grids(), "dense", overlap())
    print("Hamming", *(str(x) for x in masks()), "prices", prices())
    w, checks, damages = data_checks()
    eq(len(damages), 24, "damage count")
    eq(damages["wrong -g+s"][1]["child"][1], -1+1, "wrong middle")
    eq(damages["drop high offset"][1]["child"][2], -1+1, "wrong high")
    require(all(test(w) for test in checks.values()), "valid baseline")
    for name, (expected, item) in damages.items():
        eq(next((key for key, test in checks.items() if not test(item)), None), expected, name)
    print("targeted", len(damages))


if __name__ == "__main__":
    main()
