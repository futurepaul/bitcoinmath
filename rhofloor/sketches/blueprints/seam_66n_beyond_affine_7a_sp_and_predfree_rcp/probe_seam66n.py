#!/usr/bin/env python3
"""Seam 66N. Small exact checks for the paper calculations."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb

BITS = (0, 1)


def check(condition, name):
    if condition is not True:
        raise RuntimeError(name)


def same(observed, expected, name):
    if observed != expected:
        raise ValueError((name, observed, expected))


def ceil_div(n, d):
    return -(-n // d)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def ledger():
    # Use half-units times s, with the last charge still unpaid.
    tested = tight = 0
    best = None
    for a in range(16, 129):
        s = (a+3)//2 + 1
        gain = (8*s-2, 4*s-2, s-2)
        toll = (4*s+2, s+2, 4)
        for x, y in zip(gain, toll, strict=True):
            check(13*y <= 7*x, "branch toll")
            tight += int(13*y == 7*x)
        target = (8*a+1)*s  # four times the gain units
        horizon = ceil_div(target, 4*min(gain))
        for i in range(ceil_div(target, 4*gain[0])):
            left = target-4*i*gain[0]
            for j in range(ceil_div(left, 4*gain[1])):
                rem = left-4*j*gain[1]
                # All legal counts of bottom-tier charges for this prefix.
                for l in range(ceil_div(rem, 4*gain[2])):
                    used = 8*s+2+i*toll[0]+j*toll[1]+l*toll[2]
                    check(i+j+l < horizon, "stage cap")
                    check(used < 2*s*(a-3), "sweep volume")
                    if a == 16:
                        best = max(best or 0, used)
                    tested += 1
    same(best, 254, "a=16 maximum")
    return tested, tight, Q(best, 20)


def landmarks(values, n):
    seq = sorted(values)
    return frozenset(seq[ceil_div(j*len(seq), n)-1] for j in range(1, n+1))


def gap(value, marks):
    if value in marks:
        return None
    return sum(m < value for m in marks)


def inside(order, ambient):
    covered = set()
    for row in order:
        if row not in ambient:
            break
        covered.add(row)
    return covered


def public(first, second, cut, other, marks):
    ambient = set(first[:cut]).intersection(second[:other])
    covered = set()
    for m in marks:
        keep = set(first[:m])
        order = sorted(second, key=lambda x: x not in keep)
        covered.update(inside(order, ambient))
    return ambient, covered


def gaps():
    trials = charged = exact = 0
    first = tuple(range(7))
    values = (0, 0, 1, 1, 2, 3, 3, 4, 5, 6, 7)
    for n in (2, 3, 4, 7, 13):
        marks = landmarks(values, n)
        for second in (first, first[::-1], (2, 5, 1, 6, 0, 4, 3)):
            for other in range(8):
                possible = defaultdict(set)
                for cut in values:
                    ambient, covered = public(first, second, cut, other, marks)
                    check(covered <= ambient, "unsafe prefix")
                    for row in ambient-covered:
                        check(not any(row+1 <= m <= cut for m in marks), "missed mark")
                        possible[row].add(gap(cut, marks))
                        charged += 1
                    trials += 1
                for bins in possible.values():
                    same(len(bins), 1, "one gap at a fixed row")
                    check(None not in bins, "marked charge")
                    count = sum(gap(z, marks) in bins for z in values)
                    check(n*count <= len(values), "quantile mass")
                    exact += int(count == ceil_div(len(values), n)-1)
    check(min(charged, exact) > 0, "gap endpoints")
    return trials, charged, exact


def grade(weight, rates):
    for i, rate in enumerate(rates):
        if rate*weight <= 1:
            return i
    return 3


def histories():
    # A public first cut identifies the coarse digit and its own private digit.
    # Posterior samples are grouped by signals alone, never by chosen proposals.
    grid = tuple(product(range(8), range(4), range(8), range(2)))
    first = tuple(4*d+j+1 for d, j, u, v in grid)
    second = tuple(8*d+u+1 for d, j, u, v in grid)
    initial = landmarks(second, 8)
    groups = defaultdict(list)
    for x, y in zip(first, second, strict=True):
        groups[x].append(y)
    before = after = ties = 0
    for x, values in groups.items():
        prior = Counter(gap(v, initial) for v in values)
        fresh = landmarks(values, 4)
        current = Counter(gap(v, fresh) for v in values)
        same(len(values), 16, "signal fiber")
        same(len(fresh), 4, "refresh")
        for y in values:
            if y not in initial:
                bad = Q(prior[gap(y, initial)], len(values))
                same(bad, Q(7, 8), "old heavy gap")
                before += 1
            if y not in fresh:
                mass = Q(current[gap(y, fresh)], len(values))
                same(mass, Q(1, 8), "new gap")
                same(grade(mass, (8, 4, 2)), 0, "top equality")
                after += 1
    for i, n in enumerate((8, 4, 2)):
        same(grade(Q(1, n), (8, 4, 2)), i, "closed mass threshold")
        same(grade(Q(1, n)+Q(1, 64), (8, 4, 2)), i+1, "strict overload")
        ties += 1
    # Full three-step multiplication including conditionally correlated symbols.
    columns = tuple(product(range(8), range(4), range(2)))
    codes = tuple((a, (a+b) % 4, (a+b+c) % 2) for a, b, c in columns)
    paths = 0
    for x in columns:
        pool = codes
        for j, n in enumerate((8, 4, 2)):
            nxt = tuple(y for y in pool if y[j] == x[j])
            same(len(nxt)*n, len(pool), "conditional endpoint")
            pool = nxt
        same(len(pool), 1, "joint endpoint")
        paths += 1
    return len(groups), before, after, ties, paths


def grids():
    covered = residual = left = right = 0
    size = 64
    for rate in (4, 8, 16, 32):
        step = size//rate
        for h in range(-2*step, size+step):
            inside_band = 0
            for z in range(size):
                offset = z-h
                if -step <= offset < 2*step:
                    inside_band += 1
                for shift in (-step, 0, step):
                    if h > z+shift:
                        continue
                    if h <= (z//step-1)*step:
                        covered += 1
                    else:
                        check(-step <= offset < 2*step, "residual strip")
                        residual += 1
                        left += int(offset == -step)
                        right += int(offset == 2*step-2)
                    if offset == 2*step:
                        check(h <= (z//step-1)*step, "open right endpoint")
            if step <= h <= size-2*step:
                same(inside_band, 3*step, "tight grid count")
    check(min(left, right) > 0, "attain extreme residual samples")
    return covered, residual, left, right


DENSE = ((1, 1, 1), (1, -1, 1), (1, 1, -1))


def determinant(rows):
    a, b, c = rows
    return sum(a[j]*(b[(j+1) % 3]*c[(j+2) % 3]-c[(j+1) % 3]*b[(j+2) % 3])
               for j in range(3))


@cache
def triangular():
    # All three tiers read every word. Later centers include earlier dots.
    size = 32
    rates = (16, 16, 16)
    steps = tuple(3*size//n for n in rates)
    same(determinant(((1, 3, 5), (2, -2, 3), (4, 2, 4))), 58, "nonunit determinant")
    same(determinant(DENSE), 4, "dense minor")
    seen = set()
    fibers = [defaultdict(set) for _ in rates]
    volumes = [0, 0, 0]
    endpoints = Counter()
    for point in product(range(size), repeat=3):
        values = tuple(dot(row, point) for row in DENSE)
        check(values not in seen, "integer injectivity")
        seen.add(values)
        a, b, c = values
        centers = (45, 15 + 32*(45-a), 50 + 32*(15-b) + 1024*(45-a))
        for i, (v, h, step) in enumerate(zip(values, centers, steps, strict=True)):
            if not -step <= v-h < 2*step:
                break
            fibers[i][values[:i]].add(v)
            volumes[i] += 1
            endpoints[i, "lo"] += int(v-h == -step)
            endpoints[i, "hi"] += int(v-h == 2*step-1)
    same(tuple(map(len, fibers)), (1, 3, 3), "multiple translated fibers")
    upper = 1
    for i, step in enumerate(steps):
        check(all(len(v) <= 3*step for v in fibers[i].values()), "fiber length")
        upper *= 3*step
    check(0 < volumes[2] < volumes[1] < volumes[0] < len(seen), "strict descent")
    check(volumes[2] <= upper < len(seen), "joint probability")
    check(endpoints[0, "lo"]*endpoints[0, "hi"] > 0, "minor endpoints")
    return len(seen), tuple(volumes), upper, tuple(map(len, fibers))


def distance(x, y):
    return sum(a != b for a, b in zip(x, y, strict=True))


def intersection_counts(law, center):
    n = len(center)
    sums = []
    for j in range(n+1):
        total = 0
        for mask in combinations(range(n), j):
            total += sum(m for p, m in law.items()
                         if all(p[i] == center[i] for i in mask))
        sums.append(total)
    return tuple(sum((-1)**(j-i)*comb(j, i)*sums[j] for j in range(i, n+1))
                 for i in range(n+1))


@cache
def tubes():
    points = {"000000": 14, "000001": 4, "110000": 4, "110001": 2,
              "111111": 11, "011111": 3, "101111": 2}
    costs = Counter()
    terminal = []

    def split(law, levels, path):
        if not levels:
            for z, m in law.items():
                patch = {i: c for i, c in enumerate(z) if c != path[-1][i]}
                check(len(patch) <= 1, "one correction")
                same("".join(patch.get(i, c) for i, c in enumerate(path[-1])),
                     z, "packet decoder")
                terminal.append((path, z, m))
                costs["changed"] += m*len(patch)
            return
        rest = dict(law)
        cap = levels[0]
        while rest:
            for center in sorted(rest):
                hist = intersection_counts(rest, center)
                hit = sum(hist[len(center)-cap:])
                direct = {p: m for p, m in rest.items() if distance(center, p) <= cap}
                same(hit, sum(direct.values()), "intersection inversion")
                check(min(hist) >= 0, "histogram positivity")
                costs["centers"] += 1
                if hit*4 >= sum(law.values()):
                    costs["nodes"] += 1
                    costs["edge"] += int(hit*4 == sum(law.values()))
                    for p in direct:
                        del rest[p]
                    split(direct, levels[1:], path+(center,))
                    break
            else:
                costs["left"] += sum(rest.values())
                break
    split(points, (4, 1), ())
    same(sum(m for path, z, m in terminal)+costs["left"], 40, "exact mass")
    same(len(set(z for path, z, m in terminal)), len(terminal), "no duplicated symbols")
    check(min(costs[k] for k in ("changed", "left", "nodes", "edge")) > 0, "nontrivial removal")
    # Two ordered independent draws, including nonzero far loss in a proper bucket.
    bucket = {"000": 2, "001": 1, "111": 1}
    far = moment = pairs = 0
    for x, m in bucket.items():
        for y, n in bucket.items():
            pairs += 1
            d = distance(x, y)
            far += m*n*(d > 1)
            moment += 2*d*m*n
    mass = Q(sum(bucket.values()), 16)
    same(Q(far, 16**2)/mass**2, Q(3, 8), "two bucket denominators")
    same(Q(moment, 16**2)/mass**2, Q(5, 2), "one-hot squared distance")
    return tuple(costs[k] for k in ("centers", "nodes", "left", "changed", "edge")), pairs, far


def diffuse():
    # A repeated socket alone kills a product estimate, independently of the tail.
    sample = tuple((i, i, *tail) for i in range(4) for tail in product(BITS, repeat=6))
    joint = sum(x[0] == x[1] == 2 for x in sample)
    same(Q(joint, len(sample)), Q(1, 4), "repeated column")
    balls = Counter()
    for x in sample:
        balls[x] = sum(distance(x, y) <= 1 for y in sample)
    same(max(balls.values()), 7, "diffuse one-ball")
    # A full coarse block at each of three vertices. Each order serves one socket.
    names = tuple(range(4))
    guesses = tuple(combinations(names, 2))
    checked = successes = 0
    for choices in product(guesses, repeat=3):
        hits = 0
        for y in product(names, repeat=3):
            hits += int(all(d in opts for d, opts in zip(y, choices, strict=True)))
            checked += 1
        same(hits, 8, "sharp order obstruction")
        successes += hits
    return len(balls), joint, checked, successes


@cache
def fractional():
    rows = (0, 1, 2)
    perms = tuple(permutations(rows))
    serves = {p: frozenset(i for i in rows
              if i in inside(p, set(rows)-{(i+1) % 3})) for p in perms}
    charts = tuple(p for p in perms if len(serves[p]) == 2)
    same(len(charts), 3, "cyclic covers")
    check(all(len(s) <= 2 for s in serves.values()), "fractional dual")
    for i in rows:
        same(sum(Q(1, 2) for p in charts if i in serves[p]), 1, "fractional primal")
    same(min(j for j in (1, 2, 3) for pp in combinations(perms, j)
             if set().union(*(serves[p] for p in pp)) == set(rows)), 2, "integral price")
    trials = marked = saved = partial = 0
    for pattern in product(BITS, repeat=9):
        debt = Counter()
        failures = 0
        for j, order in enumerate(charts):
            for i in rows:
                if debt[i] < 1 and pattern[3*j+i]:
                    debt[i] += Q(1, 2)
                    failures += 1
        excluded = {i for i in rows if debt[i] >= 1}
        check(2*len(excluded) <= failures, "weighted marks")
        for i in set(rows)-excluded:
            witnesses = tuple(j for j, p in enumerate(charts)
                              if i in serves[p] and not pattern[3*j+i])
            check(bool(witnesses), "surviving demand")
            same(witnesses, tuple(j for j in range(3) if not pattern[3*j+i]
                                 if charts[j].index(i) < charts[j].index((i+1) % 3)),
                 "exact demand witnesses")
            saved += 1
            partial += int(debt[i] == Q(1, 2))
        marked += len(excluded)
        trials += 1
    return trials, marked, saved, partial


def bin_ok(lo, cut, hi, scale, n):
    return lo <= cut <= hi and (hi-lo)*16*scale <= n


def clipping():
    # Retest the 65N block argument at sizes where clipping changes actual ranks.
    h, scale = 256, 9
    eps = Q(1, h)
    check((1+Q(1, 8*scale))*(1-eps)**2 >= 1, "retention budget")
    trials = clipped = tight = changed = bin_edges = 0
    same(tuple(bin_ok(*b, scale, 576) for b in ((0, 4, 4), (0, 4, 5), (0, 5, 4))),
         (True, False, False), "hole budget boundary")
    for n in (512, 768, 1024):
        for numerator in (1, 2, 3, 127, 256, 509, 510, 511):
            f = Q(numerator, 512)
            alpha = min(max(f, eps), 1-eps)
            rank = ceil_div(n*alpha.numerator, alpha.denominator)
            raw = ceil_div(n*f.numerator, f.denominator)
            clipped += int(alpha != f)
            changed += int(rank != raw)
            blocks = [tuple((x*(j+1)+j)//3 for x in range(n)) for j in range(7)]
            levels = tuple(z[rank-1] for z in blocks)
            for threshold in (sum(levels)-1, sum(levels)):
                low = sum(levels) <= threshold
                target = max(eps, (1-eps)*(f if low else 1-f))
                tails = [tuple(x for x in z if (x <= u if low else x >= u))
                         for z, u in zip(blocks, levels, strict=True)]
                extremum = sum((max if low else min)(v) for v in tails)
                same(extremum <= threshold, low, "quantile ties")
                for tail in tails:
                    check(len(tail) >= n*target, "block retention")
                    tight += int(len(tail) == n*target)
                    trials += 1
        width = max(1, n//(16*scale))
        for cut in range(n+1):
            lo = cut//width*width
            hi = min(n, lo+width-1)
            check(bin_ok(lo, cut, hi, scale, n), "rounded hole")
            bin_edges += int(cut == hi)
    check(min(clipped, changed, tight) > 0, "clipped endpoint")
    return trials, clipped, changed, tight, bin_edges


def partitions():
    identities = cases = separated = optimal = 0
    for a, b in product((Q(-1, 2), 0, Q(1, 3), 1, Q(3, 2)), repeat=2):
        t, u = a-b, a+b-1
        sums = (-1-u-1-t+2*a, -1-u+t-1+2*b, u-1-1-t+2*(1-b), u-1+t-1+2*(1-a))
        same(sums, (-1,)*4, "extreme contradictions")
        for j, (x, y) in enumerate(product(BITS, repeat=2)):
            neg = (-2*a+t, -2*a+u, 2*(a-1)-u, 2*(a-1)-t)[j]
            same(neg, -(a if not x else 1-a)-(b if not y else 1-b), "late mismatch")
            identities += 1
    points = tuple(product(BITS, repeat=6))
    for split in product(BITS, repeat=6):
        def proj(x, side):
            return tuple(z for z, flag in zip(x, split, strict=True) if flag == side)
        for control in range(16):
            def active(x):
                return bool(control >> (2*x[0]+x[1]) & 1) and not any(x[2:])
            truth = {(proj(x, 0), proj(x, 1)) for x in points if active(x)}
            union = set()
            for bit in BITS:
                region = tuple(x for x in points if active(x) and x[0] == bit)
                left = {proj(x, 0) for x in region}
                right = {proj(x, 1) for x in region}
                union.update(product(left, right))
            same(union, truth, "two control rectangles")
            if split[0] != split[1] and control in (6, 9):
                same(len({x for x, y in truth}), 2, "diagonal rows")
                same(len({y for x, y in truth}), 2, "diagonal columns")
                same(len(truth), 2, "diagonal induced matching")
                optimal += 1
            cases += 1
    for literals in product(BITS, repeat=5):
        total = sum(literals)
        same(total-1-sum(literals), -1, "aggregate failure")
        same(-total >= 0, not any(literals), "aggregate truth")
        separated += 1
    return identities, cases, optimal, separated


def data_checks():
    witness = dict(gains=(78, 38, 8), tolls=(42, 12, 4), stop=129,
                   marks=(2, 4), rank=(1, 2, 0), level=1,
                   coarse=Q(7, 8), fresh=Q(1, 8), strip=(-3, 6),
                   matrix=DENSE, centers=(45, 47, 1106), joins=16,
                   hist=(0, 1, 2, 4), lost=2, patch=17, pair=Q(3, 8),
                   repeated=Q(1, 4), guesses=8, weights=(Q(1, 2),)*3,
                   marks_at=1, live=576, cutoff=Q(1, 256),
                   gain=Q(73, 72), boxes=(2, 2, 2, 2), diagonal=(0, 3),
                   aggregate=(-1,)*5)
    rules = {
        "charges": lambda w: w["gains"] == tuple(x-2 for x in (80, 40, 10)),
        "next sweep": lambda w: w["tolls"] == tuple(x+2 for x in (40, 10, 2)),
        "surplus": lambda w: Q(w["stop"], 8) == 16+Q(1, 8),
        "landmarks": lambda w: w["marks"] == tuple(sorted(landmarks((1, 2, 3, 4), 2))),
        "prefix": lambda w: inside(w["rank"], {1, 2}) == {1, 2},
        "mass tie": lambda w: w["level"] == grade(Q(1, 4), (8, 4, 2)),
        "conditioning": lambda w: 8*w["coarse"] == 7,
        "new gap": lambda w: 8*w["fresh"] == 1,
        "strip": lambda w: tuple(range(*w["strip"])) == tuple(z for z in range(-12, 13)
                                                         if -3 <= z < 6),
        "minor": lambda w: determinant(w["matrix"]) == 4,
        "triangular": lambda w: w["centers"] == (45, 15+32*(45-dot(DENSE[0], (14, 15, 15))),
            50+32*(15-dot(DENSE[1], (14, 15, 15)))+1024),
        "lattice": lambda w: w["joins"] == triangular()[1][2],
        "intersections": lambda w: w["hist"] == intersection_counts(
            {"000": 4, "100": 2, "110": 1}, "000"),
        "residual": lambda w: w["lost"] == tubes()[0][2],
        "corrections": lambda w: w["patch"] == tubes()[0][3],
        "pair mass": lambda w: w["pair"] == Q(tubes()[2], 4**2),
        "copy": lambda w: w["repeated"] == Q(sum(x == 2 for x in range(4)), 4),
        "order capacity": lambda w: w["guesses"] == sum(max(y) < 2 for y in product(range(4), repeat=3)),
        "weights": lambda w: len(w["weights"]) == 3 and all(x+y == 1 for x, y in combinations(w["weights"], 2)),
        "debt": lambda w: w["marks_at"] == 2*min(w["weights"]),
        "saved": lambda w: w["live"] == fractional()[3],
        "clip": lambda w: w["cutoff"]*256 == 1,
        "block cost": lambda w: 72*(w["gain"]-1) == 1,
        "inconsistent": lambda w: w["boxes"] == (2,)*4,
        "control": lambda w: w["diagonal"] == tuple(i for i in range(4) if i//2 == i % 2),
        "private": lambda w: all(dot(w["aggregate"], z) == -sum(z) for z in product(BITS, repeat=5)),
    }
    changes = [
        ("unpaid target", "charges", "gains", (80, 40, 10)),
        ("repeat large sweep", "next sweep", "tolls", (42, 42, 4)),
        ("equality with row entropy", "surplus", "stop", 128),
        ("round down", "landmarks", "marks", (1, 3)),
        ("append first", "prefix", "rank", (0, 1, 2)),
        ("open threshold", "mass tie", "level", 2),
        ("use prior", "conditioning", "coarse", Q(7, 64)),
        ("stale orders", "new gap", "fresh", Q(7, 8)),
        ("include right", "strip", "strip", (-3, 7)),
        ("reuse direction", "minor", "matrix", (DENSE[0], DENSE[1], DENSE[0])),
        ("drop earlier score", "triangular", "centers", (45, 15, 1106)),
        ("round lattice", "lattice", "joins", 10),
        ("omit inversion", "intersections", "hist", (7, 17, 14, 4)),
        ("renormalize residual", "residual", "lost", 0),
        ("forget corrections", "corrections", "patch", 0),
        ("one denominator", "pair mass", "pair", Q(3, 32)),
        ("assume independent", "copy", "repeated", Q(1, 16)),
        ("serve three", "order capacity", "guesses", 12),
        ("underprice", "weights", "weights", (Q(1, 2), Q(1, 2), 0)),
        ("early removal", "debt", "marks_at", Q(1, 2)),
        ("ignore partial marks", "saved", "live", 0),
        ("unclipped", "clip", "cutoff", 0),
        ("free child", "block cost", "gain", 1),
        ("wrong box", "inconsistent", "boxes", (2, 2, 0, 2)),
        ("other copy", "control", "diagonal", (1, 2)),
        ("retain a literal", "private", "aggregate", (-1, 0, 0, 0, 0)),
    ]
    return witness, rules, {name: (key, {**witness, field: value})
                            for name, key, field, value in changes}


def main():
    print("prefixes", *ledger(), "orders", gaps(), "conditional", histories())
    print("grid", grids(), "dense", triangular())
    print("tubes", tubes(), "diffuse", diffuse())
    print("fractional", fractional(), "clipped", clipping(), "stores", partitions())
    good, rules, damage = data_checks()
    same(len(damage), 26, "corruptions")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in damage.items():
        same(next((k for k, test in rules.items() if not test(obj)), None), key, name)
    print("targeted", len(damage))


if __name__ == "__main__":
    main()
