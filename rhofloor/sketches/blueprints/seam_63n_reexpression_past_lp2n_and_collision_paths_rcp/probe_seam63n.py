"""Finite checks for Seam 63N. Run with Python 3.11+ from any directory."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod


def eq(got, expected, what):
    if got != expected:
        raise ArithmeticError((what, got, expected))


def need(ok, what):
    if not ok:
        raise ArithmeticError(what)


def gap(a, b):
    return a < 0 and b < 0 and 1+a+b >= 0


def support_change(old, new):
    return old != new and 0 in old and min(new) > 0


def local():
    # Check the real identities on the half-grid, including both inactive levels.
    grid = (0, Q(1, 2), 1)
    eq(tuple(2*x for x in grid), (0, 1, 2), 'half-grid alphabet')
    count = 0
    for a, b, t, w, l, r in product(grid, repeat=6):
        s, g = a+b-1, 1-l+r
        eq(-g, l-1-r, "two retained guards")
        for z, d, raw in ((s, t-1, 1-2*t-s+2*g), (-s, -t, 2*t-1+s+2*g)):
            eq(z+2*d-2*g+raw, -1, "main identity")
            for e, f in ((w-1, 1-w), (-w, w)):
                eq(2*(-1-z-g+e)+(z+2*f+g)+(1+z+g), -1, "padded repair")
                need(1+z+g >= 0, "box padding")
        count += 1
    eq(count, 729, "affine grid")
    for s, t, u, v, g in product((-1, 0, 1), grid, grid, grid, range(3)):
        slacks = (1-2*t-s+2*g, 2*t-1+s+2*g, s+2*u+g, s+2*(1-u)+g,
                  -s+2*v+g, -s+2*(1-v)+g)
        feasible = (g > 0 or (s == 0 and t == Q(1, 2))
                    or (s == 1 and t == 0 and v == Q(1, 2))
                    or (s == -1 and t == 1 and u == Q(1, 2)))
        eq(min(slacks) >= 0, feasible, "exact active section and inactive box")
    for old, new in (((1, 0), (3, 2)), ((0, 1), (5, 6))):
        need(support_change(old, new), "support changed")
        for s in (-1, 0, 1):
            eq((new[0]-new[1])*s, old[0]*s-old[1]*s, "kernel")
    for p, w in (((1, 0), (2, 0)), ((1, 2), (2, 3)), ((1, 0), (1, 0))):
        eq(support_change(p, w), False, "reject unchanged support")
    # All strict child projections, including arbitrary positive rescalings
    # and both retained old directions after the main split.
    rows = [Q(i, 12) for i in range(1, 12)]
    ties = total = 0
    for a, b in product(rows, repeat=2):
        hits = set()
        for s, t in ((1, 0), (-1, 1)):
            x, y = a*s+t-1, -b*s-t
            eq(1+x+y, (a-b)*s, "parent at guard zero")
            need(x < 0 and y < 0, "strict child projections")
            if gap(x, y):
                hits.add(s)
        eq(hits, {1, -1} if a == b else {1} if a > b else {-1}, "gap signs")
        ties += len(hits) == 2
        total += len(hits)
    eq((ties, total), (11, 132), "closed boundary")
    cnt = 0
    for x, y, t in product(range(-8, 9), range(-8, 9), range(-3, 3)):
        a, b = Q(x, 4), Q(y, 4)
        # Compare integer bins after clearing the common positive divisor.
        safe = x*y >= 0 or x-4*(x//4)+y-4*(y//4) < 4
        eq(safe, a*b >= 0 or a % 1 + b % 1 < 1, "linear sign/carry alternatives")
        if gap(a+t, b-1-t):
            need(not safe, "unsafe at every gap")
            cnt += 1
    eq(cnt, 24, "quarter-grid gap count")


def costs():
    # Every subset of selected address comparisons, all staircase histories
    # and every subset of classes a single compiled leaf could meet.
    checks = 0
    for n in range(1, 11):
        best = {}
        for mask in range(1 << (n-1)):
            cuts = [i for i in range(1, n) if mask >> (i-1) & 1]
            hist = Counter(tuple(int(j < i) for j in cuts) for i in range(1, n+1))
            sizes = list(hist.values())
            eq(sizes, [y-x for x, y in zip([0]+cuts, cuts+[n])], "staircase classes")
            for bits in product((0, 1), repeat=len(sizes)):
                met = [d for d, bit in zip(sizes, bits, strict=True) if bit]
                need(sum(2**d for d in met) <= 2**sum(met), "one leaf's charge")
                checks += 1
            k = len(cuts)+1
            cost = sum(1 << d for d in sizes)
            best[k] = min(best.get(k, cost), cost)
        for k in range(1, n+1):
            a, r = divmod(n, k)
            eq(best[k], (k+r)*2**a, "optimal placement")
        eq((best[1], best[n]), (2**n, 2*n), "two endpoint policies")
    eq(checks, 59048, "all charge subsets")
    return checks


def bands(h):
    lo, hi = -(h//2), (h-1)//2
    seq = []
    for j in range(h):
        seq.append((lo, hi))
        if j % 2:
            hi -= 1
        else:
            lo += 1
    return seq


def sink_miss(z, edges):
    return sum(hit and all(not z[j] for i, j in edges if i == k)
               for k, hit in enumerate(z))


def minor(z, bound):
    return 1-prod(1-Q(z, j) for j in range(1, bound+1))**2


def paths():
    m, h, t = 256, 5, 4
    levels = bands(h)
    eq(levels, [(-2, 2), (-1, 2), (-1, 1), (0, 1), (0, 0)], "different intervals")
    tags = range(m)
    safe = set(tags)
    prices, gates = [], []
    for j, (a, b) in enumerate(levels):
        # Sound for every integer score, including non-crossing assignments.
        if j+1 < h:
            c, d = levels[j+1]
            peel = next(iter(set(range(a, b+1))-set(range(c, d+1))))
            for score in range(-2*m, 2*m+1):
                eq(int(c <= score <= d)+int(score == peel), int(a <= score <= b),
                   "binary semantic cover and strict siblings")
        witnesses = list(range(0, m, b-a+1))
        for x, y in combinations(witnesses, 2):
            need(not a <= x-y <= b and not a <= y-x <= b, "both crossed pairs")
        prices.append(len(witnesses))
        current = set(tags)
        cuts = ([min(m, u+b+1) for u in tags], [min(m, m-u-a) for u in tags])
        events = []
        for side, sample in enumerate(cuts):
            landmarks = {sorted(sample)[s*m//t-1] for s in range(1, t+1)}
            # The sorted row order is reversed on side 1.
            rows = []
            for x in tags:
                rank = m-x if side else x+1
                hit = {u for u, k in enumerate(sample) if rank <= k
                       and all(not rank <= l <= k for l in landmarks)}
                need(len(hit)*t <= m, "landmark marginal")
                if x not in hit:
                    current.discard(x)
                rows.append(hit)
            events.append(rows)
            # First row of each landmark order (other coordinate first).
            first = [m-k if side else k-1 for k in landmarks]
            for z in first:
                current -= {u for u in tags if a <= z-u <= b}
        for k in range(t):
            z = (31*j+57*k) % m
            current -= {u for u in tags if a <= z-u <= b}
        need(len(current) >= m-3*t*(b-a+1), "public first rows")
        safe &= current
        gates.append([left & right for left, right in zip(*events, strict=True)])
    eq(prices, [52, 64, 86, 128, 256], "price certificates")
    need(len(safe) >= m-3*t*h*(h+1)//2, "surviving columns")
    for x in safe:
        eq(set.intersection(*(g[x] for g in gates)), {x}, "common row atom")
        for i, j in combinations(range(h), 2):
            need(x in gates[i][x] & gates[j][x], "all two-step atoms")
    x = min(safe)
    p = [Q(len(g[x]), m) for g in gates]
    need(Q(1, m) > Q(1, t**h) >= prod(p), "independent reference fails")
    edges = list(combinations(range(h), 2))
    # Full product error, recomputed by the exact clique expansion.
    miss = [{i for i, g in enumerate(gates) if u not in g[x]} for u in tags]
    error = norm = 0
    for k in range(1, h+1):
        for s in combinations(range(h), k):
            actual = Q(sum(set(s) <= f for f in miss), m)
            reference = prod(1-p[i] for i in s)
            error += (-1)**(k+1)*(actual-reference)
            norm += 1
    eq((norm, error), (31, prod(p)-Q(1, m)), "full inclusion-exclusion cost")
    for z in product((0, 1), repeat=h):
        eq(sink_miss(z, edges), int(any(z)), "clique sink")
    for bits in product((0, 1), repeat=6):
        need(set(bits) <= {0, 1}, 'binary graph mask')
        graph = [e for e, on in zip(combinations(range(4), 2), bits, strict=True) if on]
        values = [sink_miss(z, graph) for z in product((0, 1), repeat=4)]
        bound = max(values)
        for z, v in zip(product((0, 1), repeat=4), values, strict=True):
            eq(minor(v, bound), int(any(z)), "bounded sink interpolation")
        need(minor(bound+1, bound) <= 1, "minorant outside range")
    eq((len(safe), x, [v*m for v in p]), (175, 3, [3, 3, 3, 2, 1]), "public-order replay")
    return len(safe), x, p


def fixture():
    root = (-7, 4, 3)
    blocks = ((1, 2, 3), (-1, 4, 5), (-2, -4, 6), (-3, -5, -6))
    chains = (((1, -7, 3),), ((-1, 4, -2),),
              ((3, 5, -7), (-2, 5, 6)), ((1, -2, -7), (4, -7, -6)))
    out = [tuple(-x for x in root)]

    def add(g, d):
        for v in g:
            if v not in d:
                out.append((v,)+tuple(-x for x in d))

    for chain, end in zip(chains, blocks, strict=True):
        row = (root,)+chain+(end,)
        for g, d in zip(row, row[1:]):
            add(g, d)
    for z in product((8, -8), (9, -9), (10, -10)):
        i = 2*int(z[0]*z[1] == -72)+int(z[0]*z[2] == -80)
        add(blocks[i], tuple(-x for x in z))
    eq(len(set(map(frozenset, out))), 40, "60N antichain")
    return out


def quotient(words, i, j):
    out = set()
    for w in words:
        z = frozenset(j if t == i else -j if t == -i else t for t in w)
        if all(-t not in z for t in z):
            out.add(z)
    return [tuple(sorted(z)) for z in sorted(out, key=sorted) if not any(u < z for u in out)]


def seeds(names):
    for k in range(3):
        for support in combinations(names, k):
            yield from product(*((i, -i) for i in support))


def solver(names, words):
    # The base mask for pins P forbids every short word, and the union
    # of the incident quartics for the absolute coordinates of P.
    full = (1 << (1 << len(names)))-1
    bit = {}
    for k, i in enumerate(names):
        bit[-i] = full//(1+(1 << (1 << k)))
        bit[i] = full ^ bit[-i]
    incident = dict.fromkeys(names, 0)
    base, extras = full, {}
    for j, w in enumerate(words):
        points = full
        for t in w:
            points &= bit[t]
        if len(w) < 4:
            base &= ~points
        else:
            eq(len(w), 4, "only quartics beyond base")
            extras[j] = points
            for t in w:
                incident[abs(t)] |= points

    def run(seed, b):
        pins = frozenset(seed)
        passes = []
        while True:
            models, face = base, full
            for t in pins:
                face &= bit[t]
                models &= ~incident[abs(t)]
            models &= face
            queries = {}
            keys = [(j,) for j, u in extras.items() if not any(t in pins or -t in pins for t in words[j])] if b else []
            for key in keys or [()]:
                m = models & ~extras[key[0]] if key else models
                queries[key] = frozenset(-t for t in bit if not bit[t] & m)-pins if m else "empty"
            gain = frozenset().union(*(s for s in queries.values() if s != "empty"))
            reason = ("unsat" if "empty" in queries.values() else
                      "clash" if any(-t in gain for t in gain) else
                      "again" if gain else "stable")
            passes.append((queries, gain, reason))
            if reason != "again":
                return passes
            need(gain.isdisjoint(pins) and not any(-t in pins for t in gain), "progress")
            pins |= gain
    return run


def independent(names, words):
    # Explicit tuples in the reverse bit order. Recompute residual sizes
    # even on the last failing pass. Never conflate empty and no gain.
    cube = [frozenset(p) for p in product(*((i, -i) for i in names))]
    rows = list(map(frozenset, words))
    bad = [(p, {j for j, w in enumerate(rows) if w <= p}) for p in cube]
    need(all(v for _, v in bad), "no formal model")

    def run(seed, b):
        pins = set(seed)
        history = []
        while True:
            visible, large = set(), []
            for j, w in enumerate(rows):
                if any(-x in pins for x in w):
                    continue
                if len(w-pins) <= 3:
                    visible.add(j)
                elif b:
                    large.append((j,))
            pool = [(p, u) for p, u in bad if pins <= p and u.isdisjoint(visible)]
            tests, gained = {}, set()
            for key in large or [()]:
                sat = [p for p, u in pool if u.isdisjoint(key)]
                if not sat:
                    tests[key] = "empty"
                else:
                    tests[key] = frozenset.intersection(*sat)-pins
                    gained.update(tests[key])
            end = "again" if gained else "stable"
            if gained.intersection(-x for x in gained):
                end = "clash"
            if any(a == "empty" for a in tests.values()):
                end = "unsat"
            history.append((tests, frozenset(gained), end))
            if end != "again":
                return history
            need(gained-pins, "explicit fresh import")
            pins.update(gained)
    return run


def batches(words, ns, b, reference):
    packed = solver(ns, words)
    failed, stats = [], Counter()
    for seed in seeds(ns):
        if any(set(w) <= set(seed) for w in words):
            continue
        t = packed(seed, b)
        eq(t, reference(seed, b), ("all queries, imports and reasons", seed, b))
        reason = t[-1][2]
        stats[len(t), reason] += 1
        if reason != "stable":
            failed.append(seed)
    return failed, stats


def replay():
    base = fixture()
    ns = tuple(range(1, 11))
    check = independent(ns, base)
    f0, s0 = batches(base, ns, 0, check)
    f1, s1 = batches(base, ns, 1, check)
    eq((len(f0), len(f1)), (0, 89), "original learned bans")
    eq(s0, {(1, "stable"): 139, (2, "stable"): 61, (3, "stable"): 1}, "W0")
    eq(s1, {(1, "stable"): 85, (2, "stable"): 27, (1, "clash"): 6,
            (2, "clash"): 8, (2, "unsat"): 69, (3, "unsat"): 6}, "W1")
    eq([(g, r) for _, g, r in check((3, 9), 1)],
       [({5, -10, -8, -4, -2}, "again"), (set(), "unsat")], "delayed failure")
    summary = []
    for i, j in combinations(ns, 2):
        for y in (i, -i):
            words = quotient(base, j, y)
            ids = tuple(k for k in ns if k != j)
            direct = independent(ids, words)
            failures, stats = batches(words, ids, 0, direct)
            learned = words+failures
            end = solver(ids, learned)((), 0)
            eq(end, independent(ids, learned)((), 0), "post-learning full transcript")
            eq(end[-1][2], "unsat", "one batch closes")
            summary.append((j, y, sum(stats.values()), len(failures), len(end)))
    eq(len(summary), 90, "all signed identifications")
    counts = tuple(sum(row[i] for row in summary) for i in (2, 3, 4))
    eq(counts, (14667, 7818, 90), "contraction totals")
    eq(sha256(str(summary).encode()).hexdigest(),
       "2034d7fb161b463c21a60cb56ce255b6b26ac9d316e5362bfbed8730479435de",
       "ordered 90 contraction summaries")
    return counts


def four():
    # Residual after a width-four conclusion is pinned false.
    pairs = [(a, b) for a in range(1, 5) for b in range(5, 9)]
    neg = [(-1, -2, -3, -4), (-5, -6, -7, -8)]
    for b in (0, 1):
        words = pairs+neg
        ns = tuple(range(1, 9))
        hist = solver(ns, words)((), b)
        eq(hist, independent(ns, words)((), b), "two hidden predecessors")
        if b:
            eq(hist[0][1], set(range(-8, 0)), "opposite block forced off")
            eq([p[2] for p in hist], ["again", "unsat"], "one extra suffices")
        else:
            eq(hist, [({(): set()}, set(), "stable")], "binary witnesses alone")
    # Width 4 uses distinct faces of a four-cube. A color is an antipodal pair.
    cube = list(product((0, 1), repeat=4))
    color = {x: min(i, 15-i) for i, x in enumerate(cube)}
    eq(Counter(color.values()), dict.fromkeys(range(8), 2), "antipodes")
    cases = 0
    for j in range(1, 5):
        for pins in combinations(range(4), 4-j):
            for val in product((0, 1), repeat=len(pins)):
                face = [x for x in cube if tuple(x[i] for i in pins) == val]
                eq(len(set(color[x] for x in face)), min(2**j, 8), "color spread")
                for blocked in combinations(range(8), j-1):
                    good = [x for x in face if color[x] not in blocked]
                    for i in range(4):
                        eq({x[i] for x in good}, {x[i] for x in face}, "payload variation")
                    for other in range(8):
                        need(any(color[x] != other for x in good), "reserve one more chain")
                    cases += 1
    eq(cases, sum(comb(4, j)*2**(4-j)*comb(8, j-1) for j in range(1, 5)),
       "all maximal faces")
    # Independent reachability for a chain with arbitrary selected links.
    histogram = Counter()
    for h in (1, 2, 3):
        for mask in range(1 << (4*h)):
            states = set(range(1, 16))
            for i in range(h):
                active = (mask >> (4*i)) & 15
                states = {z for w in states for z in range(16) if z or not w & active}
            eq(0 in states, mask.bit_count() < 4*h, "last zero iff a missing link")
            histogram[h, 0 in states] += 1
    eq(sorted(histogram.values()), [1, 1, 1, 15, 255, 4095], "chain histograms")
    # First batch disallows distance <= 1. Every one-free face then loses
    # at least one endpoint, and its remaining corner fails deterministically.
    deficit = {x for x in cube if color[x] == 0}
    layers = []
    for _ in range(2):
        deficit = {x for x in cube if any(sum(u != v for u, v in zip(x, y, strict=True)) <= 1
                                          for y in deficit)}
        layers.append(len(deficit))
    eq(layers, [10, 16], "one promoted block, two rounds")
    return cases, sum(histogram.values())


def data_checks():
    # Damaged data must fail its intended obligation, in order.
    real = solver(tuple(range(1, 11)), fixture())((3, 9), 1)
    sample = dict(inherited=(1, 0), new=(3, 2), divisor=2, child=(Q(-1, 2), Q(-1, 2)),
                  price=52, norm=31, exponent=6, split=(3, 3, 2),
                  chain=12, steps=real)
    checks = {
        "zero occurrence": lambda z: z["inherited"] == (1, 0),
        "kernel": lambda z: min(z["new"]) > 0 and z["new"][0]-z["new"][1] == 1,
        "answer normalization": lambda z: z["divisor"] == z["new"][1],
        "closed gap": lambda z: gap(*z["child"]) and sum(z["child"]) == -1,
        "packing": lambda z: z["price"] == len(range(0, 256, 5)),
        "coefficient cost": lambda z: z["norm"] == sum(comb(5, i) for i in range(1, 6)),
        "joint exponent": lambda z: 3*(z["exponent"]-1) < 16+2 <= 3*z["exponent"],
        "balanced cuts": lambda z: sum(z["split"]) == 8 and sum(2**i for i in z["split"]) == 20,
        "all links": lambda z: z["chain"] == 3*len(range(4)),
        "pass count": lambda z: len(z["steps"]) == 2,
        "queries": lambda z: [x[0] for x in z["steps"]] == [x[0] for x in real],
        "imports": lambda z: [x[1] for x in z["steps"]] == [{5, -10, -8, -4, -2}, set()],
        "termination": lambda z: [x[2] for x in z["steps"]] == ["again", "unsat"],
    }
    a, b = real
    errors = [
        ("replace inherited coordinates", "zero occurrence", "inherited", (3, 2)),
        ("unequal affine form", "kernel", "new", (4, 2)),
        ("use old divisor", "answer normalization", "divisor", 0),
        ("lose tie", "closed gap", "child", (Q(-1, 2), Q(-2, 3))),
        ("short packing", "packing", "price", 51),
        ("only linear terms", "coefficient cost", "norm", 5),
        ("floor too low", "joint exponent", "exponent", 5),
        ("uneven cuts", "balanced cuts", "split", (4, 2, 2)),
        ("lost link", "all links", "chain", 11),
        ("early failure", "pass count", "steps", [b]),
        ("missing query", "queries", "steps", [a, ({}, b[1], b[2])]),
        ("dropped import", "imports", "steps", [(a[0], a[1]-{5}, a[2]), b]),
        ("wrong stop", "termination", "steps", [a, (b[0], b[1], "clash")]),
    ]
    return sample, checks, {label: (name, {**sample, field: val}) for label, name, field, val in errors}


def main():
    local()
    print("LP | 729 half-grid points, 132 forced gaps, charge subsets", costs())
    print("Intervals | survivors, first row, event masses", paths())
    print("Oracle | eligible quotient trials, failures, post-learning passes", replay())
    print("Width 4 | face checks, link subsets", four())
    sample, checks, edits = data_checks()
    need(all(f(sample) for f in checks.values()), "positive data witness")
    eq(len(edits), 13, "targeted controls")
    for why, (expected, z) in edits.items():
        eq(next((k for k, f in checks.items() if not f(z)), ""), expected, why)


if __name__ == "__main__":
    main()
