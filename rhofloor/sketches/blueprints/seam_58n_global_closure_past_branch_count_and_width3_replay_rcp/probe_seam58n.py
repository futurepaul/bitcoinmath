"""Finite certificates for 58N. Run with Python 3, no project imports."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def eq(actual, expected, what):
    if actual != expected:
        raise ArithmeticError((what, actual, expected))


def subsets(seq, cap=None):
    seq = tuple(seq)
    for j in range(1 + (len(seq) if cap is None else min(cap, len(seq)))):
        yield from combinations(seq, j)


def signed(names, cap):
    for s in subsets(names, cap):
        yield from product(*((i, -i) for i in s))


def partition(rows, pins, weight, r):
    left = set(rows)
    answer = {}
    k = len(next(iter(rows))) if rows else len(pins)
    while len(left) > weight * r ** (k-len(pins)):
        candidate = {frozenset(t) for x in left for t in subsets(x-pins)}
        slices = {t: {x for x in left if t <= x} for t in candidate}
        key = lambda t: (len(slices[t]) * r**len(t), tuple(sorted(t)))
        choice = max(candidate, key=key)
        core = pins | choice
        check(core not in answer, "pin recovery")
        answer[core] = slices[choice]
        left -= answer[core]
    return answer, left


def pools():
    grid = [frozenset(enumerate(x)) for x in product(range(3), repeat=2)]
    counts = Counter()
    for pin in (frozenset(), frozenset({(0, 1)})):
        universe = [x for x in grid if x >= pin]
        for rows in subsets(universe):
            for weight in (1, 2):
                blocks, rest = partition(rows, pin, weight, 2)
                # Independent greedy replay, including all cells absent from this slice.
                left = set(rows)
                for core, block in blocks.items():
                    check(pin <= core and len(core) < 2, "proper core")
                    eq(block, {x for x in left if core <= x}, "whole slice")
                    check(len(block) > weight*2**(2-len(core)), "strict threshold")
                    for t in subsets(sorted(set.union(*map(set, grid))-core), 2):
                        n = sum(set(t) <= x for x in block)
                        check(n*2**len(t) <= len(block), "spread")
                    left -= block
                eq(rest, left, "partition remainder")
                check(len(left) <= weight*2**(2-len(pin)), "budget")
                counts[len(blocks)] += 1
    # Two different new pins in the same partition. The first removes a
    # crossing cell, which cannot appear twice under the second core.
    more = {frozenset(enumerate((i, j))) for i in range(6) for j in range(6) if i*j == 0}
    result, leftover = partition(more, frozenset(), 1, 2)
    eq([tuple(k) for k in result], [((1, 0),), ((0, 0),)], "distinct pins and tie")
    eq([len(v) for v in result.values()], [6, 5], "overlap removed")
    eq(leftover, set(), "double removal")
    return sorted(counts.items())


# Fixed incoming edges, including some with no demand on a particular row.
CH = ((), (), (0,), (0, 1), (), (2, 4), (3, 4), (5, 6))
X = frozenset(range(5))
AMB = tuple(map(frozenset, ({0, 2, 3, 4}, {1}, {0, 2, 3}, {1, 2},
                           {2, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, X)))
ROUTE = ({}, {}, {0: 0, 2: 0, 3: 0}, {1: 1, 2: 0}, {},
         {0: 2, 2: 4, 3: 2, 4: 4}, {1: 3, 2: 4, 3: 4, 4: 4},
         {0: 5, 1: 6, 2: 6, 3: 6, 4: 5})
ALL = frozenset(range(8))


def entrance(nodes):
    return {v for v in nodes if v == 7 or any(v in CH[u] for u in ALL-nodes)}


def admitted(nodes, x):
    return (any(x in AMB[v] for v in entrance(nodes))
            and all(x not in ROUTE[v] or ROUTE[v][x] in nodes for v in nodes))


def choices(nodes, early, x):
    late = nodes-early
    left = any(x in AMB[v] for v in entrance(early))
    right = (any(x in AMB[v] for v in entrance(late))
             and not any(ROUTE[v].get(x) in early for v in late))
    return left, right


def split_control():
    eq({i for i in ALL if not CH[i]}, {0, 1, 4}, "exits")
    for v in ALL:
        eq(set(ROUTE[v]), set(AMB[v]) if CH[v] else set(), "full domain")
        for x, u in ROUTE[v].items():
            check(u in CH[v] and u < v and x in AMB[u], "edge membership")
    fixed = frozenset(range(4))
    eq(entrance(fixed), {2, 3}, "two inherited entrances")
    eq(entrance(ALL-fixed), {7}, "start")
    eq([choices(ALL, fixed, x) for x in sorted(X)],
       [(True, False), (True, False), (True, True), (True, False), (False, True)],
       "right, optional and mandatory crossings")
    # Every down-set is checked afresh within each current set, including sets
    # which would have different index orders at different columns.
    seen = set()
    hist = Counter()

    def visit(nodes, x):
        if (nodes, x) in seen:
            return
        seen.add((nodes, x))
        check(admitted(nodes, x), "inherited row")
        if len(nodes) == 1:
            check(not CH[next(iter(nodes))], "singleton exit")
            return
        tested = 0
        for a in combinations(sorted(nodes), len(nodes)//2):
            left = frozenset(a)
            right = nodes-left
            if any(set(CH[v]) & right for v in left):
                continue
            tested += 1
            opt = choices(nodes, left, x)
            eq(opt, (admitted(left, x), admitted(right, x)), "child admission")
            check(any(opt), "no fork")
            hist[opt] += 1
            for part, take in zip((left, right), opt):
                if take:
                    visit(part, x)
        check(tested, "balanced down-set")

    for row in sorted(X):
        visit(ALL, row)
    # Independent traversal by all compatible linear orders. At each
    # level keep every admissible piece below an admitted parent.
    oracle = set()
    orders = 0
    for order in permutations(range(8)):
        if any(order.index(w) > order.index(v) for v in ALL for w in CH[v]):
            continue
        orders += 1
        for x in X:
            stack = [order]
            while stack:
                seq = stack.pop()
                ns = frozenset(seq)
                inside = {i for i in seq if x in AMB[i]}
                sources = {7} | {j for v in ALL-ns for j in CH[v]}
                if not inside & sources or any(ROUTE[i].get(x, i) not in ns for i in inside):
                    continue
                oracle.add((ns, x))
                if len(seq) > 1:
                    stack.extend((seq[:len(seq)//2], seq[len(seq)//2:]))
    eq(seen, oracle, "visited sets and all rows")
    eq({(next(iter(s)), x) for s, x in seen if len(s) == 1},
       {(0, 0), (1, 1), (0, 2), (4, 2), (0, 3), (4, 4), (0, 4), (4, 3)}, "exit witnesses")
    return orders, len(seen), sorted(hist.items())


def compatible(pattern, decision):
    return all(b == '*' or b == c for b, c in zip(pattern, decision, strict=True))


def traces():
    partial = ("00*", "10*", "11*")
    bits = lambda d: tuple(map(''.join, product("01", repeat=d)))
    eq([{b for b in bits(3) if compatible(p, b)} for p in partial],
       [{"000", "001"}, {"100", "101"}, {"110", "111"}], "both bit polarities")
    # One symbol per slot. The two rows of a block have identical traces.
    columns = bits(4)
    rows = tuple(range(8))
    slot = lambda x: x//2
    trace = lambda y, x: y[slot(x)]
    hist = Counter()
    for d in range(1, 9):
        for sub in combinations(rows, d):
            restrictions = {''.join(trace(y, x) for x in sub) for y in columns}
            distinct = {slot(x) for x in sub}
            eq(len(restrictions), 2**len(distinct), "exact labels")
            if restrictions != set(bits(d)):
                check(len(distinct) < d, "duplicate slot")
                continue
            hist[d] += 1
            code = []
            for j in range((d-1).bit_length()):
                pattern = ''.join(str(i >> j & 1) for i in range(d))
                witnesses = [y for y in columns if ''.join(trace(y, x) for x in sub) == pattern]
                eq(len(witnesses), 1 << (4-d), "pattern fibers")
                code.append(witnesses[0])
            eq([sum(int(trace(y, x)) << j for j, y in enumerate(code)) for x in sub],
               list(range(d)), "row codes")
    # Positive slot identity alone can repeat if a slot has a moving cut.
    eq(hist, {1: 8, 2: 24, 3: 32, 4: 16}, "all independent choices")
    eq([int(rank <= cut) for rank in (1, 2) for cut in (1, 2)], [1, 1, 0, 1],
       "same slot, different membership")
    # On each six-row domain compare fixed alignment with the option
    # to swap the two halves separately at each column.
    costs = Counter()
    for dom in combinations(rows, 6):
        answers = {y: ''.join(trace(y, x) for x in dom) for y in columns}
        for flex in (False, True):
            feasible = []
            for d in bits(6):
                flip = ''.join(str(1-int(b)) for b in d)
                good = {y for y in columns if answers[y] == d or (flex and answers[y] == flip)}
                feasible.append(len(good))
            t = len({slot(x) for x in dom})
            eq(max(feasible), 2**(4-t+int(flex)), "mass with holes")
            costs[t, flex] += 1
    eq(costs, {(3, False): 4, (3, True): 4, (4, False): 24, (4, True): 24}, "domain counts")
    # Independent sweeps whose individually best fibers have disjoint columns.
    groups = (("0", "0", "1", "1"), ("0", "1", "0", "1"))
    eq(max(Counter(zip(*groups)).values()), 1, "joint fibers")
    eq([max(Counter(g).values()) for g in groups], [2, 2], "separate fibers")
    return sorted(hist.items()), sorted(costs.items())


EDGE = ((4, 5, 6), (-4, 5, 7), (-5, 6, 7), (4, -6, 7),
        (-4, -5, -6), (-4, 6, -7), (4, -5, -7), (5, -6, -7))
COLOR = (1, -1, -1, 1, 1, 1, -1, -1)
CUT = ((6, 4), (6, 5), (4, 3), (3, 1), (1, 0), (5, 0), (7, 8),
       (10, 11), (2, 12), (9, 13), (16, 15), (17, 14), (19, 18))
GUARD = (1, 2, 3)


def neg(w):
    return tuple(-i for i in w)


def model(n):
    roots = (GUARD, neg(GUARD))
    steps = []
    if n == 7:
        payload = EDGE
        cuts = CUT
        for z, c in zip(EDGE, COLOR, strict=True):
            steps.append((roots[int(c < 0)], z))
    else:
        check(n in (6, 21), "schema")
        payload = tuple(product(*[(i, -i) for i in range(n-2, n+1)]))
        cuts = tuple((i, i+1) for i in range(0, 14, 2))
        if n == 21:
            roots += ((4, 5, 6), (-4, -5, -6))
            groups = [tuple(range(i, i+3)) for i in range(7, 19, 3)]
            steps.extend((roots[j], neg(g)) for j, g in enumerate(groups))
        for z in payload:
            p = sum(i > 0 for i in z) % 2
            g = roots[p] if n == 6 else groups[2*int(z[0]*z[1] < 0)+int(z[0]*z[2] < 0)]
            steps.append((g, z))
    words = [neg(g) for g in roots] + [(u,)+z for g, z in steps for u in g]
    return roots, steps, payload, cuts, words


class Cube:
    def __init__(self, n):
        self.names = range(1, n+1)
        self.full = (1 << (1 << n))-1
        self.lit = {}
        for i in self.names:
            run = 1 << (i-1)
            pat = (1 << run)-1
            for j in range(i, n):
                pat |= pat << (1 << j)
            self.lit[-i] = pat
            self.lit[i] = self.full ^ self.lit[-i]

    def meet(self, w):
        m = self.full
        for t in w:
            m &= self.lit[t]
        return m

    def clause(self, w):
        return self.full ^ self.meet(neg(w))


def force(cube, m, axes):
    result = set()
    for i in axes:
        if not m & cube.lit[i]:
            result.add(-i)
        if not m & cube.lit[-i]:
            result.add(i)
    return result


def trial(cube, records, seed, mode):
    x = set(seed)
    passes = []
    while True:
        binary = cube.meet(x)
        ternary = {}
        for w, m in records:
            if any(-i in x for i in w):
                continue
            t = frozenset(abs(i) for i in w if i not in x)
            if len(t) <= 2:
                binary &= ~m
            elif len(t) == 3:
                ternary[t] = ternary.get(t, cube.full) & ~m
        tables = [(binary, cube.names)]
        if mode == 'all':
            a = binary
            for m in ternary.values():
                a &= m
            tables = [(a, cube.names)]
        elif mode in ('support', 'export'):
            for t, m in ternary.items():
                tables.append((binary & m, t if mode == 'support' else cube.names))
        else:
            eq(mode, 'binary', "trial mode")
        new = set()
        for a, axes in tables:
            if not a:
                return None
            new.update(force(cube, a, axes))
        if any(-i in new for i in new):
            return None
        delta = new-x
        passes.append(tuple(sorted(delta)))
        if not delta:
            return tuple(passes)
        x.update(delta)


def slow_trial(n, words, seed, mode):
    # Direct restrictions and explicit models, with no bit masks.
    x = frozenset(seed)
    trace = []
    while True:
        family = {frozenset(w)-x for w in words if not any(-i in x for i in w)}
        binary = {w for w in family if len(w) < 3}
        supports = {frozenset(map(abs, w)) for w in family if len(w) == 3}
        free = set(range(1, n+1))-set(map(abs, x))
        allowed = set()
        tests = [(free, binary)]
        if mode == 'all':
            tests = [(free, [w for w in family if len(w) <= 3])]
        if mode in ('support', 'export'):
            for t in supports:
                tests.append((free if mode == 'export' else t,
                              binary | {w for w in family if set(map(abs, w)) == t}))
        for domain, rules in tests:
            options = [set(row) for row in product(*[(i, -i) for i in sorted(free)])
                       if not any(w <= set(row) for w in rules)]
            if not options:
                return None
            allowed |= {i for i in set.intersection(*options) if abs(i) in domain}
        if allowed & set(neg(allowed)):
            return None
        trace.append(tuple(sorted(allowed)))
        if not allowed:
            return tuple(trace)
        x |= allowed


def trials(n, mode):
    cube = Cube(n)
    words = model(n)[-1]
    rules = [(w, cube.meet(w)) for w in words]
    surviving = cube.full
    for _, m in rules:
        surviving &= ~m
    eq(surviving, 0, "unsatisfiable family")
    for i in cube.names:
        eq(cube.lit[i].bit_count(), 1 << (n-1), "balanced mask")
        eq(cube.lit[-i] & cube.lit[i], 0, "opposite masks")
        eq(cube.lit[i] | cube.lit[-i], cube.full, "exhaustive masks")
    count = Counter()
    tested = set()
    failed = set()
    for seed in signed(cube.names, 2):
        check(seed not in tested, "repeated trial")
        tested.add(seed)
        trace = trial(cube, rules, seed, mode)
        if n < 8:
            eq(trace, slow_trial(n, words, seed, mode), ("trial replay", seed, mode))
        if trace is None:
            failed.add(seed)
        else:
            count[len(seed), len(trace)] += 1
            if n == 21 and len(trace) > 1:
                a, b = seed
                if max(abs(a), abs(b)) <= 6:
                    base = 3*((abs(a)-1)//3)
                    eq(trace[0], ((-1 if a > 0 else 1)*(6+3*base-abs(a)-abs(b)),), "sign of root import")
                else:
                    t = 4 + ((abs(a)-4)//3)*3
                    eq(trace[0], (3*t+3+a+b,), "final group import")
    all_seeds = {(i, j) for i in (*cube.names, *neg(cube.names))
                 for j in (*cube.names, *neg(cube.names)) if abs(i) < abs(j)}
    all_seeds |= {(i,) for i in (*cube.names, *neg(cube.names))} | {()}
    eq(tested, all_seeds, "every signed seed")
    if n == 7 and mode == 'export':
        eq(failed, {s for s in all_seeds if len(s) == 2 and min(map(abs, s)) > 3},
           "outside-variable failures")
    elif n == 6 and mode == 'support':
        eq(failed, {s for s in all_seeds if len(s) == 2}, "old pair closure")
    elif (n, mode) == (7, 'all'):
        expected = set()
        for pair in all_seeds:
            if len(pair) == 2:
                a, b = pair
                if abs(a) > 3 or abs(b) <= 3 or (a > 0) == (b % 2 == 1):
                    expected.add(pair)
        eq(failed, expected, "full failures")
    else:
        eq(failed, set(), "stall")
    if n == 21:
        eq(count, {(0, 1): 1, (1, 1): 42, (2, 1): 816, (2, 2): 24}, "all oracle passes")
    return n, mode, len(failed), sorted(count.items())


def affine(g, z):
    # Every assignment on all relevant bits for each partial joint.
    names = sorted(set(map(abs, g+z)))
    eq(len(names), len(g)+len(z), "disjoint inputs")
    for t in product(*[(i, -i) for i in names]):
        d = sum(-i in t for i in z)
        s = sum(i in t for i in g)
        eq(len(g)*d >= s, all(u not in t or d > 0 for u in g), "joint halfspace")


class LocalTests(Cube):
    """A union of subcubes, exhaustive on each inference support."""
    def __init__(self, n, roots, steps, payload):
        self.names = range(1, n+len(roots)+1)
        systems = [g+(n+i+1,) for i, g in enumerate(roots)]
        systems.extend(g+z for g, z in steps)
        systems.append(tuple(sorted(set(map(abs, sum(payload, ()))))))
        rows = {frozenset(w) for s in systems for w in subsets(sorted(set(map(abs, s))))}
        self.full = (1 << len(rows))-1
        self.lit = {}
        for i in self.names:
            self.lit[i] = sum(1 << j for j, w in enumerate(rows) if i in w)
            self.lit[-i] = self.full ^ self.lit[i]
        for s in systems:
            t = sorted(set(map(abs, s)))
            eq(len({tuple(i in w for i in t) for w in rows}), 2**len(t), "full local cube")


def merge_units(gain, fixed):
    combined = gain | fixed
    if any(-i in combined for i in combined):
        return None
    return combined


def verify_proof(n):
    roots, steps, payload, cuts, target = model(n)
    cube = (LocalTests(n, roots, steps, payload) if n == 21 else Cube(n+len(roots)))
    truth = dict(cube.lit)
    used_names = {truth[i] for i in range(1, n+1)} | {truth[-i] for i in range(1, n+1)}
    eq(len(used_names), 2*n, "all initial signed masks")
    eq(used_names, {m for i, m in cube.lit.items() if abs(i) <= n}, "live mask identities")
    lines, inputs, resources = [], [], []
    p = n+len(roots)
    org = set()
    paid = set()
    live = set()

    def line(clause, preds=(), initial=False):
        check(len(clause) <= 3 and len(preds) <= 2, "width or fan-in")
        check(len(clause) == len(set(clause)), "repeated literal")
        live.update(abs(i) for i in clause if abs(i) <= n)
        for w in product(*(lines[j][0] for j in preds)):
            ban = frozenset(neg(clause)+w)
            if not ban & set(neg(ban)):
                org.add(ban)
        if not initial and all(abs(i) in truth for i in clause) and all(
                abs(t) in truth for j in preds for t in lines[j][0]):
            counter = cube.full
            for i in clause:
                counter &= ~truth[i]
            for j in preds:
                m = 0
                for i in lines[j][0]:
                    m |= truth[i]
                counter &= m
            eq(counter, 0, "Boolean inference")
        lines.append((clause, preds))
        return len(lines)-1

    def atom(m=None):
        nonlocal p
        p += 1
        paid.add(p)
        if m is not None:
            check(m not in (cube.full, 0) and m not in used_names, "new paid name")
            used_names.update((m, cube.full ^ m))
            truth[p], truth[-p] = m, cube.full ^ m
        return p

    def flag(c):
        # Cofactors on a private v. Opposite halves have opposite monotonicity.
        a, b = c[:2], c[2:]
        check(len(a) <= 3 and len(b) <= 3, "input size")
        f, g = cube.clause(a), cube.clause(b)
        left, right = (f, cube.full), (cube.full, g)
        check(f != cube.full and g != cube.full and f != (cube.full ^ g), "essential private bit")
        eq((left[0] & right[0]) | (left[1] & right[1]), cube.clause(c), "projection")
        eq((left[0] | left[1], right[0] | right[1]), (cube.full, cube.full), "single inputs")
        ids = (line((atom(),), initial=True), line((atom(),), initial=True))
        inputs.extend(ids)
        return line((atom(f | g),), ids)

    proved = {}
    for k, g in enumerate(roots):
        h = n+1+k
        src = (flag((-h,)), flag((h,)+g))
        resources.extend(truth[lines[j][0][0]] for j in src)
        proved[g] = line(g, src)
    for g, z in steps:
        src = [flag((-u,)+neg(z)) for u in g]
        j = src[0]
        for m in (2, 3):
            affine(g[:m], z)
            joint = cube.clause(neg(z)) | cube.meet(neg(g[:m]))
            eq(joint, truth[lines[j][0][0]] & truth[lines[src[m-1]][0][0]], "joint equality")
            j = line((atom(joint),), (j, src[m-1]))
        resources.append(joint)
        proved[neg(z)] = line(neg(z), (j, proved[g]))
    ids = [proved[neg(w)] for w in payload]
    for a, b in cuts:
        i, j = ids[a], ids[b]
        c, d = map(set, (lines[i][0], lines[j][0]))
        pivots = c & set(neg(d))
        eq(len(pivots), 1, "unique pivot")
        z = tuple(sorted((c | d)-pivots-set(neg(pivots)), key=abs))
        ids.append(line(z, (i, j)))
    eq(lines[-1][0], (), "empty conclusion")
    reachable = {len(lines)-1}
    for j in reversed(range(len(lines))):
        if j in reachable:
            check(all(u < j for u in lines[j][1]), "strict proof order")
            reachable.update(lines[j][1])
    eq(reachable, set(range(len(lines))), "all lines used")
    eq(live, set(range(1, n+1)), "all live names")
    fixed = set()
    while True:
        gain = {-next(iter(w-fixed)) for w in org if not set(neg(w)) & fixed and len(w-fixed) == 1}
        merged = merge_units(gain, fixed)
        check(merged is not None, "unit conflict")
        if merged == fixed:
            break
        fixed = merged
    eq(fixed, paid, "paid names exactly")
    eq(len(used_names), 2*(n+len(paid)-len(inputs)), "joint and flag mask count")
    reduced = {w-fixed for w in org if not set(neg(w)) & fixed}
    eq(reduced, set(map(frozenset, target)), "actual extracted words")
    result = (len(lines), len(inputs), len(live | paid), len(org), len(reduced))
    return result, resources


def saturation():
    n = 7
    result, resources = verify_proof(n)
    cube = Cube(n+2)
    words = model(n)[-1]
    check(len(resources) == len(set(resources)) == 12, "compressed names")
    intersections = []
    for s in subsets(resources, 5):
        m = cube.full
        for t in s:
            m &= t
        intersections.append((len(s), m))
    projected, stat = set(), Counter()
    for w in signed(range(1, n+1), 5):
        m = cube.meet(w)
        for j, s in intersections:
            if j+len(w) <= 5:
                impossible = not m & s
                stat[len(w), impossible] += 1
                if impossible:
                    projected.add(frozenset(w))
    minimal = {w for w in projected if not any(t < w for t in projected)}
    eq(minimal, set(map(frozenset, words)), "saturation antichain")
    for j in range(6):
        eq(stat[j, False]+stat[j, True], comb(7, j)*2**j*sum(comb(12, i) for i in range(6-j)),
           "all compressed evaluations")
    eq(sum(stat.values()), 67890, "evaluation count")
    return result, [stat[j, True] for j in range(6)]


def old_failure():
    # Failed compression using just one initial nonconstant triple.
    zs = tuple(product(*[(i, -i) for i in (16, 17, 18)]))
    blocks = [tuple(range(i, i+3)) for i in range(4, 16, 3)]
    rules = [GUARD, neg(GUARD)]
    for j, b in enumerate(blocks):
        rules.extend((a,)+neg(b) for a in (GUARD if j < 2 else neg(GUARD)))
    for z in zs:
        p = sum(i > 0 for i in z) % 2
        rules.extend((b,)+z for b in blocks[2*p+int(z[p] < 0)])
    cube = Cube(18)
    rec = [(w, cube.meet(w)) for w in rules]
    seeds = [(i, j) for i in (1, 2, 3, -1, -2, -3) for j in (16, -16, 17, -17, 18, -18)]
    fails = {s for s in seeds if trial(cube, rec, s, 'all') is None}
    eq(fails, {(i, j) for i, j in seeds if abs(j) == (17 if i > 0 else 16)}, "rejected grouping")
    return len(fails)


def faces():
    for n in (6, 7, 21):
        _, steps, payload, _, _ = model(n)
        cells = list(product(*[(i, -i) for i in sorted(set(map(abs, sum(payload, ()))))]))
        cover = {z: {x for x in cells if set(z) <= set(x)} for z in payload}
        eq([len(cover[z]) for z in payload], [2 if n == 7 else 1]*8, "edge sizes")
        eq([sum(x in cover[z] for z in payload) for x in cells], [1]*len(cells), "exact cover")
        if n == 21:
            groups = {g: {z for u, z in steps[-8:] if u == g} for g, w in steps[-8:]}
            eq(len(groups), 4, "four groups")
            for a, b in groups.values():
                eq(a, neg(b), "antipodes")
            for p, r in combinations(groups.values(), 2):
                rest = set(payload)-p-r
                eq(len(rest), 4, "two groups")
                eq(set(sum(rest, ())), {19, 20, 21, -19, -20, -21}, "all projections")
    ledger = []
    for d in range(4, 10):
        classes = {}
        for t in range(1 << d):
            c = 0
            for j in range(d):
                if t >> j & 1:
                    c ^= j
            classes.setdefault((t.bit_count() % 2, c), []).append(t)
        check(len(classes) <= 4*d, "group budget")
        distances = [(a ^ b).bit_count() for g in classes.values() for a, b in combinations(g, 2)]
        eq(min(distances), 4, "first possible duplicate")
        ledger.append((d, len(classes)))
    return ledger


def potential(columns, path):
    if not columns:
        return 0
    return sum(len({tuple(y[i] for i in axes) for y in columns if all(y[i] != '*' for i in axes)})
               == 1 << len(axes) for axes in subsets(path))


def path_control():
    # Two coordinates at the root, one in each child. Sum over still available paths.
    paths = ((0, 1, 2), (0, 1, 3))
    stats = Counter()
    for patterns in (("00**", "10*0", "11*1", "*010", "1*01"),
                     tuple(''.join(y) for y in product('01', repeat=4)),
                     ("00*1", "10*0", "11*1", "**0*", "**1*")):
        for target in patterns:
            for dest in range(2):
                family = patterns
                initial = sum(potential(family, p) for p in paths)
                rem = initial
                mistakes = 0
                for axes, active in (((0, 1), paths), ((2+dest,), (paths[dest],))):
                    while True:
                        total = sum(potential(family, p) for p in active)
                        check(1 <= total <= rem, "no reset")
                        predicted = {}
                        for j in axes:
                            masses = [sum(potential([y for y in family if y[j] == b], p)
                                          for p in active) for b in '01']
                            check(sum(masses) <= total, "potential inequality")
                            predicted[j] = str(int(masses[1] > masses[0]))
                        bad_rows = [i for i in axes if target[i] != '*' and target[i] != predicted[i]]
                        if not bad_rows:
                            for i in axes:
                                if target[i] in '01':
                                    eq(predicted[i], target[i], "forced target")
                            rem = total
                            break
                        i = bad_rows[0]
                        family = tuple(y for y in family if y[i] == target[i])
                        mistakes += 1
                        rem = total//2
                check(2**mistakes <= initial, "mistake budget")
                stats[mistakes] += 1
    return sorted(stats.items())


def rounds():
    stats = Counter()
    for n in range(1, 40):
        for b in (1, 2, 5, 10, 16):
            step = max(1, n//b)
            for t in range(n+1):
                lo = (t//step)*step
                hi = min(n, lo+step-1)
                check(lo <= t <= hi and (hi-lo)*b <= n, "rounding loss")
                check(n//step+1 <= 2*b+1, "number of bins")
                for j in range(n):
                    if j < lo or j >= hi:
                        eq(j < t, j < lo, "cut off holes")
                stats[step == 1] += 1
    return sorted(stats.items())


def ledgers():
    rows = 0
    for logq, a, beta, large in product((12, 16, 32), (16, 20), (0, 1, 2), (False, True)):
        q = 1 << logq
        k, H = q+1, logq+1
        A = a*k*H
        D = 3*A if large else a*H
        z = q**beta * A*A
        eq(z, (1 << (logq*beta)) * (a*(q+1)*(logq+1))**2, "quadratic split cost")
        eq(D, a*(logq+1)*(3*(q+1) if large else 1), "depth budget")
        r = (1 << 30)*q*H*(A+D*z)
        R = r//(64*H)
        p = R//(2048*q)
        eq(p, 8192*(A+D*z), "density floors")
        check((4*p+H)*256*q <= R and p >= H, "sample density")
        check(2 + 2*A + D*(z+2) + k*(1+a*logq+D.bit_length()) + 40*A < p//2,
              "path and exits")
        check(r < q**a, "spread range")
        c = 1+Q(1, 8*H)
        check(1-Q(1, 16*H)-1/c > Q(1, 64*H), "coverage")
        # Every extra pin costs a cell and its first level. Ordered encoding
        # allows a stop bit before each new pin and one end marker per level.
        pinbits = k*(a*logq+q.bit_length()+2)+D
        check(pinbits <= 3*A+D, "pin bits")
        check((D+1)*(z+1)+pinbits+40*A < p//2, "joint ledger")
        rows += 1
    return rows


def price(intervals, arrivals):
    # Mutual cross failures on the actual arrivals. Keep optional points
    # when evaluating both crosses.
    def member(i, x):
        a, b = intervals[i]
        return a <= x <= b
    check(all(member(i, x) for i, x in arrivals), "inside both cuts")
    def conflict(left, right):
        i, x = left
        j, y = right
        return not member(i, y) and not member(j, x)
    return max(len(t) for t in subsets(arrivals)
               if all(conflict(i, j) for i, j in combinations(t, 2)))


def slot_control():
    # Three tags in three bands. The moving equality has two offsets
    # per tag. The core multiplier dominates either signed difference.
    tests = 0
    for bits in product((0, 1), repeat=4):
        penalty = sum(1-b for b in bits)
        eq(penalty, bits.count(0), "four individual core bits")
        for x, j in product(range(18), repeat=2):
            sides = (x-j >= 19*penalty, j-x >= 19*penalty)
            eq(sides, (all(bits) and x >= j, all(bits) and x <= j), "penalized sides")
            tests += 1
    columns = list(product(range(3), range(2), range(2), range(2)))
    ranks = range(18)
    prices = []
    for i in range(3):
        trace = {}
        for y in columns:
            j = 3*y[0]+i+9*y[1+i]
            cuts = (sum(x >= j for x in ranks), sum(x <= j for x in ranks))
            eq(cuts, (18-j, j+1), "exact opposite cuts")
            active = {x for x in ranks if x >= 18-cuts[0] and x < cuts[1]}
            eq(active, {j}, "equality arrival")
            trace[y] = j
        expected = {i+3*a+9*b for a in range(3) for b in (0, 1)}
        eq(Counter(trace.values()), {x: 4 for x in expected}, "all repeated fibers")
        # A clique uses at most one member with the same two cuts and row.
        prices.append(price({j: (j, j) for j in expected}, [(j, j) for j in expected]))
    eq(prices, [6, 6, 6], "tag clique prices")
    sections = [(0, 2), (1, 3), (2, 4), (3, 4), (1, 1)]
    demands = [(0, 0), (0, 2), (1, 1), (2, 4), (3, 3), (4, 1)]
    asymmetric = Counter()
    for i, x in demands:
        for j, y in demands:
            if i != j:
                asymmetric[sections[i][0] <= y <= sections[i][1],
                           sections[j][0] <= x <= sections[j][1]] += 1
    eq(asymmetric, {(False, False): 12, (False, True): 5,
                    (True, False): 5, (True, True): 6}, "directed crosses")
    for order in permutations(demands):
        eq(price(sections, order), 2, "optional overlap price")
    return tests, prices, price(sections, demands), sorted(asymmetric.items())


def main():
    pool = pools()
    eq(pool, [(0, 782), (1, 258)], "all grid slices")
    print("slices", pool, "splits", split_control())
    print("slots", slot_control())
    print("codes", traces(), "paths", path_control())
    print("rounding", rounds(), "budgets", ledgers())
    for fresh in subsets((1, -1, 2, -2, 3, -3)):
        for known in signed((1, 2, 3), 3):
            together = set(fresh + known)
            expected = together if len(set(map(abs, together))) == len(together) else None
            eq(merge_units(set(fresh), set(known)), expected, "exact unit merge")
    proofs = (verify_proof(6)[0], saturation(), verify_proof(21)[0])
    eq(proofs, ((117, 56, 106, 126, 26), ((123, 56, 107, 126, 26), [0, 0, 0, 2, 24, 0]),
                (179, 88, 177, 196, 40)), "proof sizes")
    print("proofs", proofs)
    for n, mode in ((6, 'binary'), (6, 'support'), (7, 'support'),
                    (7, 'export'), (7, 'all'), (21, 'all')):
        print(*trials(n, mode))
    print("rejected", old_failure(), "distance groups", faces())
    print("PASS seam 58N")


if __name__ == '__main__':
    main()
