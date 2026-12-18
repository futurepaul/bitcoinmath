"""Finite checks for Seam 56N. No data files or third party libraries."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import chain, combinations, permutations, product
from math import comb

# Pool, sweep, cube and SP regressions adapted from the 55N probe.
W = frozenset
rejected = set()


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def reject(label, test, *args):
    check(label not in rejected, "duplicate label")
    try:
        test(*args)
    except RuntimeError as err:
        check(err.args == (label,), "wrong rejection " + str(err))
        rejected.add(label)
    else:
        raise RuntimeError("missed " + label)


def subsets(s, cap=None):
    s = tuple(sorted(s))
    for j in range(1 + (len(s) if cap is None else min(len(s), cap))):
        yield from map(W, combinations(s, j))


def signed(names):
    return map(W, product(*[(i, -i) for i in names]))


def words(n, j):
    for ids in combinations(range(1, n+1), j):
        yield from signed(ids)


class Cube:
    def __init__(self, n):
        self.all = (1 << (1 << n))-1
        self.bits = {}
        for i in range(1, n+1):
            self.bits[-i] = self.all // (1 + (1 << (1 << (i-1))))
            self.bits[i] = self.all ^ self.bits[-i]

    def meet(self, w):
        m = self.all
        for t in w:
            m &= self.bits[t]
        return m

    def avoid(self, family, mask=None):
        m = self.all if mask is None else mask
        for w in family:
            m &= ~self.meet(w)
        return m


# Every selected slice is uniquely named by its new pins. Independently audit
# all residual pattern frequencies, including patterns on several cells.
def partition(rows, pins, weight, damage=""):
    cells = {x: W(enumerate(x)) for x in rows}
    left, seen = set(rows), {}
    while len(left) > weight * 2**(3-len(pins)):
        count = Counter(t for x in sorted(left) for t in subsets(cells[x]-pins))
        t = max(count, key=lambda u: (count[u] << len(u), tuple(sorted(u))))
        core = pins | t if damage != "core" else pins
        pool = W(x for x in left if core <= cells[x])
        check(core not in seen and len(core) <= 2, "slice key")
        check(len(pool) > weight * 2**(3-len(core)), "slice weight")
        for x in pool:
            for a in subsets(cells[x]-core):
                check(sum(a <= cells[y] for y in pool)*2**len(a) <= len(pool),
                      "joint spread")
        seen[core] = pool
        left -= pool
    check(sum(map(len, seen.values())) + len(left) == len(rows), "slice volume")
    return seen, left


def pools(damage=""):
    rows = list(product(range(3), repeat=3))
    total = 0
    for weight in (1, Fraction(3, 2), 2):
        for j in range(28):
            found, left = partition(rows[:j], W(), weight, damage)
            check(len(left) <= 8*weight, "uncovered cap")
            for pins, sub in found.items():
                again, _ = partition(sub, pins, weight)
                check(again == {pins: sub}, "pin recovery")
            total += len(found)
    return total


def sweeps(damage=""):
    rows = tuple(product(range(3), repeat=3))
    cells = {x: W(enumerate(x)) for x in rows}
    cost = Fraction(17, 16)

    def scan(order, old, fixed, weight):
        fail, offers = [], {}
        for i, x in enumerate(order):
            if x in old and damage != "marks":
                continue
            # Testing slices of the failures so far and this row suffices.
            for extra in subsets(cells[x]-fixed):
                p = fixed | extra
                z = tuple(y for y in fail+[x] if p <= cells[y])
                if len(p) > 2 or len(z) <= weight*2**(3-len(p)):
                    continue
                mass = Counter(t for y in z for t in subsets(cells[y]-p))
                if all(freq*2**len(t) <= len(z) for t, freq in mass.items()):
                    check(W(z) <= W(order[:i+1])-old, "mark protection")
                    for inds in subsets(set(range(3))-set(dict(p))):
                        counts = Counter(tuple(y[j] for j in sorted(inds)) for y in z)
                        check(max(counts.values())*2**len(inds) <= len(z), "pool frequency")
                    offers[x] = (p, z)
                    break
            else:
                fail.append(x)
        check(len(fail) <= weight*2**(3-len(fixed)), "sweep charge")
        check(W(fail) | W(offers) == W(order)-old, "sweep domain")
        return W(fail), offers

    totals = []
    for perm in ((0, 1, 2), (2, 1, 0), (1, 0, 2)):
        order = tuple(sorted(rows, key=lambda x: tuple(x[j] for j in perm)))
        old, _ = scan(order, W(), W(), 1)
        added, calls = scan(order[::-1], old, W(), cost)
        good = 0
        for p, pool in calls.values():
            local, issued = scan(pool[::-1], W(), p, 1)
            check(W(pool).isdisjoint(old) and len(local)+len(issued) == len(pool),
                  "private marks")
            check(Fraction(len(issued), len(pool)) > 1-1/cost, "private coverage")
            good += len(issued)
        totals.append((len(old), len(added), len(calls), good))
    check(len(set(totals)) == 1, "symmetric replay")
    return totals[0]


def residual(rules, fixed):
    return {w-fixed for w in rules if not any(-i in fixed for i in w)}


def trial(cube, rules, seed, damage=""):
    fixed, log = seed, []
    while True:
        rem = residual(rules, fixed)
        ok = cube.avoid((w for w in rem if len(w) <= 2), cube.meet(fixed))
        check(ok == cube.avoid((w for w in rules if len(w-fixed) <= 2), cube.meet(fixed)),
              "trial projection")
        if not ok:
            return False, log
        more = W(i for i in cube.bits if not ok & cube.bits[-i])
        if damage == "positive":
            more = fixed | W(i for i in more if i > 0)
        log.append((fixed, more, ok.bit_count()))
        if more == fixed:
            return True, log
        check(more > fixed, "strict import")
        fixed = more


def negative(damage=""):
    for a, b, c in product((1, -1), (3, -3), (5, -5)):
        chain = {W([u, t, -v]) for u, j, v in ((a, 2, b), (b, 4, c)) for t in (j, -j)}
        end = {w | {c} for w in signed([6, 7])}
        success, trace = trial(Cube(7), chain | end, W([a]), damage)
        check(not success and trace == [(W([a]), W([a, b]), 32),
                                        (W([a, b]), W([a, b, c]), 16)], "signed backbone")
    return 8


def parity(damage=""):
    cube = Cube(8)
    group = [(1, 2, 3), (-1, -2, -3)]
    gates = [W(-i for i in g) for g in group]
    corners = tuple(signed([4, 5, 6]))
    side = {z: sum(t > 0 for t in z) % 2 for z in corners}
    guards = {z | {i} for z in corners for i in group[side[z]]}
    family = guards | set(gates)
    masks = {i: cube.bits[i] for i in range(1, 7)}
    # Split-input functions are represented by their two cofactors and bit id.
    halves, lines, deps, rules, paid = {}, [], [], set(), set()
    fresh = 7

    def val(i):
        return masks[abs(i)] ^ (cube.all if i < 0 else 0)

    def clause(row):
        out = 0
        for i in row:
            out |= val(i)
        return out

    def put(row, prev=(), split=None):
        row = tuple(row)
        check(len(row) <= 3 and len(prev) <= 2 and all(0 <= t < len(lines) for t in prev),
              "width or order")
        check(all(abs(i) in (masks | halves) for i in row), "proof dictionary")
        if prev:
            prem = [lines[t] for t in prev]
            if split is not None:
                left, right = (halves[t[0]] for t in prem)
                check(left[0] == right[0] == split, "split variable")
                check((left[1] & right[1]) | (left[2] & right[2]) == clause(row),
                      "split equivalence")
            else:
                joint = cube.all
                for t in prem:
                    joint &= clause(t)
                check(not joint & ~clause(row), "cube inference")
            for choice in product(*prem):
                w = W(choice) | W(-t for t in row)
                if not any(-i in w for i in w):
                    rules.add(w)
        else:
            check(len(row) == 1 and row[0] in halves, "input identity")
            rules.add(W([-row[0]]))
        lines.append(row)
        deps.append(tuple(prev))
        return len(lines)-1

    def atom(mask):
        nonlocal fresh
        check(mask not in (0, cube.all) and all(t != mask and t != cube.all ^ mask
                                               for t in masks.values()), "name collision")
        i = fresh
        fresh += 1
        paid.add(i)
        masks[i] = mask
        return i

    def flag(d):
        def raw(lits):
            return cube.all ^ cube.meet(-i for i in lits)
        nonlocal fresh
        # (A or u) and (B or not u), d = A or B.
        left, right = d[:2], d[2:]
        check(max(len(left), len(right)) <= 3, "input width")
        i = atom(raw(d))
        u, v = fresh, fresh+1
        fresh += 2
        halves[u] = (i, raw(left), cube.all)
        halves[v] = (i, cube.all, raw(right) if damage != "split" else cube.all)
        paid.update((u, v))
        return put([i], (put([u]), put([v])), i)

    start, dominant = [], []
    for g, h in zip(group, (7, 8), strict=True):
        a, b = flag((-h,)), flag((h, *g))
        dominant.extend([lines[a][0], lines[b][0]])
        start.append(put(g, (a, b)))
    known = {}
    for z in corners:
        j = side[z]
        g = group[j]
        d = tuple(-i for i in sorted(z))
        flags = [flag((-u, *d)) for u in g]
        last = flags[0]
        for count in (2, 3):
            nxt = flags[count-1]
            combined = val(lines[last][0]) & val(lines[nxt][0])
            arithmetic = 0
            for s in signed(range(1, 7)):
                if (count - int(damage == "weight")) * sum(i in s for i in d) >= sum(
                        i in s for i in g[:count]):
                    arithmetic |= cube.meet(s)
            check(arithmetic == combined, "joint inequality")
            last = put([atom(arithmetic)], (last, nxt))
        dominant.append(lines[last][0])
        known[z] = put(d, (start[(1-j) if damage == "gate" else j], last))
    for pivot in (6, 5, 4):
        new = {}
        for z in signed(range(4, pivot)):
            parents = (known[z | {pivot}], known[z | {-pivot}])
            new[z] = put(tuple(-t for t in sorted(z)), parents)
        known = new
    used = {len(lines)-1}
    for v in reversed(range(len(lines))):
        if v in used:
            used.update(deps[v])
    check(len(used) == len(lines) and lines[-1] == (), "proof closure")
    check({abs(i) for line in lines for i in line} == set(range(1, fresh)), "atom usage")
    check(all(a != b for _, a, b in halves.values()), "private dependence")
    for a, b in combinations(halves.values(), 2):
        if a[0] == b[0]:
            check(a[1:] != b[1:] and a[1:] != tuple(cube.all ^ t for t in b[1:]),
                  "opposite halves")
    fixed = W()
    while True:
        rem = residual(rules, fixed)
        units = W(-t for w in rem if len(w) == 1 for t in w)
        if not units:
            break
        fixed |= units
    check(fixed == paid and rem == family, "projected bans")

    # Check domination for every possible fixed-sign resource. For split halves
    # charge the underlying flag when the second half is present or additionally
    # requested. All other halves cost nothing upon existential projection.
    if damage == "dom":
        dominant.pop()
    for i in paid:
        requirement = halves[i][0] if i in halves else i
        check(any(not val(u) & ~val(requirement) for u in dominant), "resource domination")
    tested, projections = 0, set()
    for d in range(6):
        req = []
        for subset in subsets(dominant, 5-d):
            mask = cube.all
            for u in subset:
                mask &= val(u)
            req.append(mask)
        for w in words(6, d):
            x = cube.meet(w)
            tested += len(req)
            failures = [not x & m for m in (req[:-1] if damage == "short" else req)]
            check(len(failures) == len(req), "evaluation count")
            if any(failures):
                projections.add(w)
    space = sum(2**d*comb(6, d)*sum(comb(len(paid), j) for j in range(6-d))
                for d in range(6))
    check(space == 139268860 and len(halves) == 56, "raw candidate space")
    compressed = sum(2**d*comb(6, d)*sum(comb(12, j) for j in range(6-d))
                     for d in range(6))
    check(tested == compressed == 45006, "compressed evaluations")
    check(projections == family, "saturated projection")
    # All single and double trials, including repeated satisfiable imports.
    live = Cube(6)
    check(not live.avoid(family), "formal closure")
    hist = Counter()
    for j in (1, 2):
        for seed in words(6, j):
            ok, trace = trial(live, family, seed)
            check(ok, "pair stalls")
            expected = seed | W(-t for w in gates for t in w if w-{t} <= seed)
            check(trace[-1][1] == expected, "mate import")
            hist[j, len(trace)] += 1
            for fixed, more, count in trace:
                models = [s for s in signed(range(1, 7)) if fixed <= s
                          and all(not w <= s for w in family if len(w-fixed) <= 2)]
                check(len(models) == count and W.intersection(*models) == more,
                      "explicit trial models")
    check({u for u in range(1,7)} == {abs(t) for w in family for t in w}, "live signs")
    # A width-four resolution. For opposite groups resolve neighboring
    # corners directly. Then cut the two remaining payload bits.
    derived = set(gates)
    for u, v in product(*group):
        if u == -v:
            continue
        f = {w for w in guards if u in w or v in w}
        for pivot in (6, 5, 4):
            f = {x | (y-{-pivot}) for a in f if pivot in a for x in [a-{pivot}]
                 for y in f if -pivot in y and not any(-i in x for i in y-{-pivot})}
            check(all(len(w) <= 4 for w in f), "resolution width")
        check(f == {W([u, v])}, "cross exclusion")
        derived |= f
    if damage == "resolve":
        derived.remove(W([1, -2]))
    # Resolve an active literal against all other bits and the opposite OR.
    for u in (1, 2, 3):
        current = W([1, 2, 3])
        for v in (-1, -2, -3):
            if v != -u:
                check(current in derived and W([u, v]) in derived, "resolution premises")
                current = current - {-v}
                derived.add(current)
        check(current == W([u]), "unary result")
    current = W([-1, -2, -3])
    for u in (1, 2, 3):
        check(current in derived and W([u]) in derived, "last premises")
        current = current - {-u}
        derived.add(current)
    check(W() in derived, "resolution closure")
    return len(lines), fresh-1, len(rules), tested, len(projections), sorted(hist.items())


def sp(damage=""):
    family = [W(w) for w in ((1, -2), (2, -3), (3, -1), (1, 2, 3), (-1, -2, -3))]
    nodes = []

    def make(store):
        index = len(nodes)
        nodes.append(None)
        leaf = next((w for w in family if w <= store), None)
        if leaf is not None:
            nodes[index] = store, leaf, ()
        else:
            pivot = len(store)+1
            check(pivot <= 3, "open path")
            nodes[index] = store, None, (make(store | {pivot}), make(store | {-pivot}))
        return index

    make(W())
    if damage == "initial":
        nodes[0] = W([-1]), None, nodes[0][2]
    if damage == "invert":
        s, b, nxt = nodes[0]
        nodes[0] = s, b, nxt[::-1]
    if damage == "forget":
        s, b, nxt = nodes[1]
        nodes[1] = W(), b, nxt
    reached = set()
    for assignment in signed([1, 2, 3]):
        v, prefix = 0, W()
        while True:
            s, leaf, nxt = nodes[v]
            check(s <= assignment, "store satisfaction")
            check(s == prefix, "stored prefix")
            reached.add(v)
            if not nxt:
                check(leaf in family and leaf <= s, "SP exclusion")
                break
            pivot = len(s)+1
            choice = pivot if pivot in assignment else -pivot
            child = nxt[int(choice < 0)]
            check(v < child < len(nodes) and nodes[child][0] <= s | {choice},
                  "store inheritance")
            v, prefix = child, prefix | {choice}
    check(reached == set(range(len(nodes))), "SP reachability")
    half = Fraction(1, 2)
    check({b for _, b, nxt in nodes if not nxt} == set(family), "leaf dictionary")
    for w in family:
        for removed in w:
            prefix = w-{removed}
            x = {i: 1 if i in prefix else 0 if -i in prefix else half for i in (1, 2, 3)}
            for t in family:
                u = sum(1-x[i] if i > 0 else x[-i] for i in t)
                check(u >= half, "proper SP extension")
    count = 0
    for w in family:
        for row in product((0, half, 1), repeat=3):
            u = sum(1-row[i-1] if i > 0 else row[-i-1] for i in w)
            for z in (0, half, 1):
                check((u+z-1)+(u-z)-(1 if damage == "slack" else 2)*u == -1,
                      "slack certificate")
                count += 1
    return len(nodes), sum(not nxt for _, _, nxt in nodes), count


def arrangements(damage=""):
    # Dependence modulo a positive multiplier, one global direction and
    # two sparse offsets. Threshold ties fail in the strict convention.
    scores = [(0, 5), (1, 0), (3, 1), (4, 3), (2, -1)]
    orders = {}
    count = 0
    for z, u, v, a in product(range(-6, 7), (0, 2), (-2, 0), range(-4, 7)):
        b1, b2 = a+u, 2*a+z+v
        f = [(x-u, Fraction(y-z-v, 2)) for x, y in scores]
        signature = tuple((p > t)-(p < t) for p, _ in f for _, t in f)
        order = tuple(sorted(range(len(f)), key=lambda j: (-min(f[j]), j)))
        key = (signature, u, v)
        check(orders.setdefault(key, order) == order, "cell order")
        active = W(i for i, (x, y) in enumerate(scores) if x > b1 and y > b2)
        prefix = W(i for i in order if min(f[i]) > a)
        if damage == "tie":
            prefix = W(i for i in order if min(f[i]) >= a)
        check(active == prefix == W(order[:len(prefix)]), "strict cut")
        count += 1
    return count, len(orders)



# A partial column uses -1 for don't care. Its total extension need not
# be a column which actually occurs.
def disambiguate(cols, damage=""):
    n = len(cols[0])

    @cache
    def shattered(f):
        return W(s for s in subsets(range(n))
                 if len({tuple(y[i] for i in sorted(s)) for y in f
                         if all(y[i] >= 0 for i in s)}) == 2**len(s))

    def visit(f, code):
        sh = shattered(f)
        counts = []
        for i in range(n):
            pair = [shattered(tuple(y for y in f if y[i] == b)) for b in (0, 1)]
            check(len(pair[0])+len(pair[1]) <= len(sh), "potential split")
            counts.append(tuple(map(len, pair)))
        prediction = tuple(int(b > a) ^ int(damage == "minor") for a, b in counts)
        for i, bit in enumerate(prediction):
            sub = tuple(y for y in f if y[i] == 1-bit)
            if sub:
                check(2*len(shattered(sub)) <= len(sh), "minority halving")
                visit(sub, code+(i,))
        choices[code] = prediction

    choices = {}
    visit(cols, ())
    for y in cols:
        key = ()
        while True:
            guess = choices[key]
            bad = [i for i in range(n) if y[i] >= 0 and guess[i] != y[i]]
            if not bad:
                break
            key += (bad[0],)
        check(2**len(key) <= len(shattered(cols)), "mistake count")
    return len(shattered(cols)), len(set(choices.values()))


def partial():
    universe = tuple(product((-1, 0, 1), repeat=3))
    hist = Counter()
    for s in range(1, 5):
        for f in combinations(universe, s):
            p, n = disambiguate(f)
            check(n <= 4**(p.bit_length()-1), "separator count")
            hist[s] += 1
    check(sum(hist.values()) == sum(comb(27, i) for i in range(1, 5)), "partial census")
    return sum(hist.values())


def split_test(damage=""):
    # At the top 2 and 3 enter, 0 and 1 do not. Rows 3 and 4 occur
    # only at nonentrances in the left half. A separate exit erases 4.
    edges = [(), (), (0,), (0, 1), (), (2, 4), (3, 4), (5, 6)]
    amb = [{0, 3}, {1, 4}, {0}, {1}, {2, 3, 4}, {0, 2, 3, 4},
           {1, 2}, {0, 1, 2, 3, 4}]
    routes = {(i, x): next(u for u in out if x in amb[u])
              for i, out in enumerate(edges) if out for x in amb[i]}
    exits = {0: {0, 3}, 1: {1, 4}, 4: {2, 3, 4}}
    if damage == "swap":
        exits[0], exits[1] = exits[1], exits[0]
    check(all(exits[u] == amb[u] for u in exits), "individual terminal sets")

    def entry(a, b):
        ports = {u for v in range(b, 8) for u in edges[v] if a <= u < b}
        if a <= 7 < b:
            ports.add(7)
        if damage == "all":
            ports = set(range(a, b))
        if damage == "inherit" and (a, b) == (0, 2):
            ports = set()
        return set().union(*(amb[u] for u in ports))

    def valid(a, b, x):
        return x in entry(a, b) and all(not (a <= v < b and z == x and u < a)
                                        for (v, z), u in routes.items())

    check(entry(0, 4) == {0, 1} and {3, 4} <= amb[0] | amb[1], "nonentrance rows")
    outputs = {}

    def solve(a, b, x):
        check(valid(a, b, x), "inherited invariant")
        if b == a+1:
            check(a in exits and x in exits[a], "exit membership")
            return {a}
        c = (a+b)//2
        if (a, b, x) == (0, 8, 4):
            protect = {4} if damage != "skip" else {3}
            check(x in protect <= exits[4], "shortcut domain")
            return {4}
        left = x in entry(a, c)
        right = x in entry(c, b) and (damage == "route" or not any(
            c <= v < b and z == x and a <= u < c for (v, z), u in routes.items()))
        check((left, right) == (valid(a, c, x), valid(c, b, x)), "crossing demand")
        check(left or right, "forced split")
        return (solve(a, c, x) if left else set()) | (solve(c, b, x) if right else set())

    for x in sorted(amb[-1]):
        outputs[x] = solve(0, 8, x)
    check(outputs == {0: {0}, 1: {1}, 2: {4}, 3: {4}, 4: {4}}, "partition exits")
    return tuple(min(v) for v in outputs.values())


def cycle_test(damage=""):
    # Three columns, each excluding just one row. Diagonal demands form
    # a directed 3-cycle. Each test also sees the two noncyclic alternatives.
    rows = range(3)
    edges = {(i, (i+1) % 3) for i in rows}
    if damage == "wrap":
        edges.remove((2, 0))
    check(all(((i, j) in edges) == ((j-i) % 3 == 1)
              for i, j in product(rows, repeat=2)), "cyclic adjacency")
    records = [(i, j, int(i == j)) for i in rows for j in (i, (i+1) % 3)]
    pos, neg = [0, 4, 2], [5, 3, 1]
    check(all(Counter(records[k][i] for k in pos) == Counter(records[k][i] for k in neg)
              for i in (0, 1)), "cycle margins")
    check(sum(1-records[i][2] for i in pos)+sum(records[i][2] for i in neg) == 0,
          "cycle error")
    orders = list(permutations(rows))
    serve = [W(i for i, j in edges if o.index(i) < o.index(j)) for o in orders]
    check(max(map(len, serve)) == 2 and any(a | b == W(rows) for a, b in combinations(serve, 2)),
          "three comparison price")
    check(not any((j, i) in edges for i, j in edges), "no mutual pair")


def wide_orders(damage=""):
    ids = tuple(range(3))
    pairs = tuple(combinations(ids, 2))
    hist = Counter()
    # One inequality per row. Entry 0 is failure, 1 optional, 2 demanded.
    for table in chain((None,), product(range(3), repeat=9)):
        extra = table is None
        if extra:
            table = tuple(0 if x < y else 2 if x == y else 1
                          for x, y in product(ids, repeat=2))
        demand = tuple((x, y) for x, y in product(ids, repeat=2) if table[3*x+y] == 2)

        def f(i, p):
            if extra:
                return p[0] if i == 2 else 1
            return int(i != p[0])

        def b(i, p):
            if extra:
                return p[1]-1 if i == 2 else 0
            return -int(table[3*i+p[1]] != 0)

        def arc(p, r, dims):
            return any(f(i, r) <= b(i, p) for i in dims)

        def colors(i, j):
            # p precedes r in the rank relation if its row fails at
            # r on i and r's row fails at p on j.
            ranks = {}
            for p in sorted(demand, key=lambda u: f(i, u)):
                ranks[p] = 1+max([0]+[rank for r, rank in ranks.items()
                                       if f(i, r) <= b(i, p) and f(j, p) <= b(j, r)])
            return ranks

        levels = [colors(*ij) for ij in pairs]
        clusters = {}
        for p in demand:
            col = tuple(l[p] for l in levels)
            clusters.setdefault(col, []).append(p)

        def arrange(seq, dims):
            if not seq:
                return []
            if len(dims) <= 2:
                left, out = set(seq), []
                while left:
                    u = next((p for p in sorted(left)
                              if not any(arc(r, p, dims) for r in left)), None)
                    check(u is not None, "two-coordinate cycle")
                    left.remove(u)
                    out.append(u)
                return [out]
            i = dims[-1]
            vals = sorted({f(i, p) for p in seq})
            mid = vals[len(vals)//2]
            high = arrange([p for p in seq if b(i, p) >= mid], dims)
            low = arrange([p for p in seq if f(i, p) < mid], dims)
            center = arrange([p for p in seq if b(i, p) < mid <= f(i, p)], dims[:-1])
            while len(low) < len(high):
                low.append([])
            while len(high) < len(low):
                high.append([])
            return [h+l if damage != "reverse" else l+h
                    for h, l in zip(high, low, strict=True)] + center

        used = 0
        for seq in clusters.values():
            check(not any(arc(p, r, ids) and arc(r, p, ids) for p, r in combinations(seq, 2)),
                  "rank separation")
            lines = arrange(seq, ids)
            check(len(lines) <= 2 and sorted(p for line in lines for p in line) == sorted(seq),
                  "interval recursion")
            for line in lines:
                order = list(dict.fromkeys([x for x, y in line]+list(ids)))
                for x, y in line:
                    check(all(table[3*z+y] != 0 for z in order[:order.index(x)+1]),
                          "wide prefix")
            used += len(lines)
        if not extra:
            hist[used] += 1
    check(sum(hist.values()) == 3**9, "ambient census")
    return sorted(hist.items())


def wedges(damage=""):
    # 2 coordinates per interval. Even equal intervals can have different
    # demands. Column 0 carries multiple symbols with overlapping fibers.
    intervals = [(0, 2), (0, 2), (0, 2), (1, 2), (0, 3), (3, 4), (4, 4), (1, 1)]
    requests = [{0, 1}, {1, 2}, {0, 1, 2}, {1, 2}, {1, 3}, {3, 4}, {4}, {1}]
    slots, cols = range(2), range(8)
    box, cut, dem = {}, {}, {}
    for i, y in product(slots, cols):
        a, b = intervals[y]
        if i:
            a = b = y % 2
        box[i, y] = W(range(a, b+1))
        cut[i, y] = (5-a, b+1)
        dem[i, y] = W([a]) if i else W(requests[y])
        check(dem[i, y] <= box[i, y], "demand inclusion")
    symbols = sorted({(i, x, *cut[i, y]) for i, y in product(slots, cols) for x in dem[i, y]})
    supports = {}
    for s in symbols:
        i, x, l, r = s
        supports[s] = W(y for y in cols if (damage == "row" or x in dem[i, y])
                        and (damage == "left" or cut[i, y][0] == l)
                        and (damage == "right" or cut[i, y][1] == r))
        expected = W(y for y in cols if x in dem[i, y] and box[i, y] == W(range(5-l, r)))
        check(supports[s] == expected, "fiber "+(damage or "exact"))
    a, b = supports[0, 0, 5, 3], supports[0, 2, 5, 3]
    check(a & b and a-b and b-a, "proper overlap")
    matches, directional = [], Counter()
    for s, v in combinations(symbols, 2):
        i, x, p, r = s
        j, z, u, t = v
        if i != j:
            continue
        forward = x < 5-u or x >= t
        backward = z < 5-p or z >= r
        ok = (forward or damage == "one") and (backward or damage == "two")
        actual = all(x not in box[j, y] and z not in box[i, w]
                     for y in supports[v] for w in supports[s])
        check(ok == actual, "cross "+(damage or "exact"))
        directional[forward, backward] += 1
        if ok:
            check(not supports[s] & supports[v], "disjoint siblings")
            matches.append((s, v))
    check(len(directional) == 4, "asymmetric pairs")

    @cache
    def rank(c, used):
        return max([0]+[1+min(rank(c & supports[s], used | {s[0]}) for s in pair)
                        for pair in matches if pair[0][0] not in used
                        and all(c & supports[s] for s in pair)])

    hist = Counter()
    for c in subsets(cols):
        if not c:
            continue
        depth = rank(c, W())
        hist[depth] += 1
        for i in slots:
            active = [s for s in symbols if s[0] == i and supports[s] & c]
            for threshold in (1, 2, 3):
                viable = [s for s in active if len(supports[s] & c) >= threshold]
                removed = W().union(*(c & supports[s] for s in active if s not in viable))
                check(len(removed) <= (threshold-1)*len(active), "thin fiber loss")
                for s in active:
                    if (c-removed) & supports[s]:
                        check(s in viable, "original support")
                # A survivor in the remainder certifies the full fiber, even
                # when several of its columns were lost in the pruning.
                if i == 0 and len(c) == 8 and threshold == 3:
                    s = (0, 1, 5, 3)
                    kept = c & supports[s]
                    if damage == "prune":
                        kept -= removed
                    check(len(kept) == 3 and len(kept-removed) < 3, "full support")
    return len(symbols), sorted(directional.items()), sorted(hist.items())


def graft(damage=""):
    # Core with two selected cells and two color bits. Each of the three
    # leaves per tag is checked as a separate truth set. X may be outside.
    n, g = 4, 4
    raw = 0
    for pins in product((0, 1), repeat=4):
        bad = 4-sum(pins)
        # On the separate unit control test all four failed inputs, not
        # just their union. Audit also the two halves of the negative branch.
        terminal = tuple(x == 0 for x in pins)
        if damage == "units":
            terminal = terminal[::-1]
        check(all(terminal[i] == (1-pins[i] == 1) for i in range(4)), "unit identity")
        check((bad >= 1) == any(terminal) and all(
            (sum(pins[i:i+2]) < 2) == any(terminal[i:i+2]) for i in (0, 2)), "unit cover")
        for x, z in product(range(-2, n*g+2), range(g+3)):
            raw += 1
            cap = 100
            def segment(a, b):
                return x >= a+cap*bad and x < b-cap*bad

            core = all(pins)
            check((bad == 0) == core == (sum(pins) > 3), "collision axiom")
            lower = x < -cap*bad
            upper = x >= n*g+cap*bad
            # Single-sided public tests are restricted separately by the
            # core before the comparison, via a coefficient on the finite box.
            check(int(lower)+int(upper)+int(segment(0, n*g)) == int(core), "outer split")
            for a, b in ((0, 4), (0, 2), (2, 4)):
                m = g*((a+b)//2)
                check(segment(g*a, g*b) == (segment(g*a, m) or segment(m, g*b)),
                      "binary tags")
            for i in range(n):
                start, stop = i*g, (i+1)*g
                j = start+z
                lo = segment(start, j)
                eq = segment(j, j+1)
                hi = segment(j+1, stop)
                if damage == "leaf":
                    eq, hi = hi, eq
                check((lo, eq, hi) == (core and start <= x < j, core and x == j,
                      core and j < x < stop), "individual graft leaves")
                check((not segment(j, stop) or eq or hi) and
                      (not segment(start, stop) or lo or segment(j, stop)), "tag cover")

    # Verify all code fibers, including every earlier exact cut. The row
    # alphabet covers 3 full bands. Two tags serve as a persistent trace.
    rows = range(3*n*g)
    def node(i, y):
        u, *v = y
        return u*n*g+i*g+v[i]
    def symbol(i, y):
        x = node(i, y)
        return x, len(rows)-x, x+1

    columns = tuple(product(range(3), repeat=n+1))
    # Indices 0..11 are the equality, lower and upper leaves in order.
    # Then four right sides, the seven binary tag vertices and the start.
    out = [() for _ in range(3*n)]
    out.extend((i, 2*n+i) for i in range(n))
    out.extend((n+i, 3*n+i) for i in range(n))
    out.extend([(16, 17), (18, 19), (20, 21), (22,)])
    if damage == "address":
        out[20] = (16, 18)
    check(len(out) == 6*n and all(u < j for j, arcs in enumerate(out) for u in arcs),
          "graft order")
    check({u for v in range(6, 24) for u in out[v] if u < 6} == set(range(6)),
          "graft ports")
    diagonal = {}
    for y in columns:
        base = y[0]*n*g
        bounds = [(node(i, y), node(i, y)+1) for i in range(n)]
        bounds.extend((base+i*g, node(i, y)) for i in range(n))
        bounds.extend((node(i, y)+1, base+(i+1)*g) for i in range(n))
        bounds.extend((node(i, y), base+(i+1)*g) for i in range(n))
        bounds.extend((base+i*g, base+(i+1)*g) for i in range(n))
        bounds.extend([(base, base+2*g), (base+2*g, base+4*g), (base, base+4*g),
                       (base, len(rows))])
        states = [W(range(a, b)) for a, b in bounds]
        demands = [set() for _ in out]
        demands[-1].update(states[-1])
        for v in reversed(range(len(out))):
            check(demands[v] == states[v], "graft arrivals")
            if out[v]:
                for x in states[v]:
                    nxt = [u for u in out[v] if x in states[u]]
                    if v == 23 and x >= base+n*g:
                        check(not nxt, "public exit")
                    else:
                        check(len(nxt) == 1, "graft routing")
                        demands[nxt[0]].add(x)
        for i in range(n):
            x, left, right = symbol(i, y)
            check(demands[i] == {x} and left == sum(r >= x for r in rows)
                  and right == sum(r <= x for r in rows), "code cuts")
        if y[1:] == (1,)*n:
            diagonal[y[0]] = states
    for i in range(23):
        for a in range(3):
            x = min(diagonal[a][i])
            check(all((x in diagonal[b][i]) == (a == b) for b in range(3)),
                  "all private prices")
    check(len({node(0, y) for y in columns}) == 9, "code price")
    for i in range(n):
        for u in range(3):
            y = (u,)+(1,)*n
            for lo, hi in ((0, n*g), (i*g, (i+1)*g), (i*g+1, (i+1)*g),
                           (i*g, i*g+1), (i*g+1, i*g+2), (i*g+2, (i+1)*g)):
                x = u*n*g+lo
                check(all((lo <= x-w*n*g < hi) == (w == y[0]) for w in range(3)),
                      "private matching")
    leaves = []
    def descend(c, path):
        traces = set()
        for y in c:
            for i, old in enumerate(path):
                check(symbol(i, y) == old, "ancestral symbol")
            # First 6 leaves in a 24-node bisection.
            left = {node(i, y) for i in range(n)}
            for i in range(n//2):
                left.update(range(i*g, node(i, y)))
            if damage == "trace":
                left.add(3*g+1)
            traces.add(tuple(i*g+1 in left for i in (2, 3)))
        check(traces == set(product((False, True), repeat=2)), "leaf shattering")
        i = len(path)
        if i == 2:
            leaves.append(c)
            return
        children = {symbol(i, y) for y in c}
        check(len(children) == 3, "branching")
        for s in sorted(children):
            region = W(y for y in c if symbol(i, y) == s)
            if damage == "ancestors" and i == 1:
                region = W(y for y in columns if symbol(i, y) == s and y[0] == 0)
            descend(region, path+[s])
    descend(W(y for y in columns if y[0] == 0), [])
    check(len(leaves) == 9 and sum(map(len, leaves)) == len(W().union(*leaves)) == 81,
          "leaf columns")
    return raw, len(columns), len(leaves)


def static_guards(damage=""):
    groups = ((1, 2, 3), (-1, -2, -3))
    rules = {W(-i for i in g) for g in groups}
    for z in signed([4, 5, 6]):
        rules.update(z | {i} for i in groups[sum(t > 0 for t in z) % 2])
    tested = set()
    winners = []
    for s in subsets(range(1, 7), 3):
        all_lose = True
        for seed in signed(sorted(s)):
            if damage == "sign":
                seed = W(map(abs, seed))
            check(seed not in tested, "distinct signed seeds")
            tested.add(seed)
            fixed = seed
            while True:
                rem = residual(rules, fixed)
                forces = W(-i for w in rem if len(w) == 1 for i in w)
                if W() in rem or any(-i in forces for i in forces):
                    break
                if not forces:
                    all_lose = False
                    break
                fixed |= forces
        if all_lose:
            winners.append(tuple(sorted(s)))
    check(len(tested) == sum(comb(6, j)*2**j for j in range(4)), "trial census")
    check((1, 4, 5) in winners and min(map(len, winners)) == 3, "static threshold")
    return len(tested), len(winners)


def dense(damage=""):
    # Two digit weights per score. Joint uncorrected cut choices for
    # opposite scores. An adaptive span need not have this form.
    weights = (1, 1, 1, 2, 2, 2)
    fibers = Counter()
    for y in product((0, 1), repeat=6):
        total = sum(i*j for i, j in zip(weights, y, strict=True))
        fibers[total] += 1
        if damage == "digit":
            total -= y[-1]
        check(total == sum(y[:3])+2*sum(y[3:]), "base digits")
    for deletion in subsets(range(6), 2):
        values = {sum(y[i]*weights[i] for i in range(6) if i not in deletion)
                  for y in product((0, 1), repeat=6)}
        check(W(range(4)) <= values, "sparse digits")
    # Check the corrected signs on contrasts supported on one cell. A
    # common block contributes 4 and local blocks contribute unit pivots.
    for holes in product(range(6), repeat=3):
        pivot = [next(i for i in range(3) if i != hole) for hole in holes]
        mat = [[sum((4*int(j == 0)+int(j == u))*weights[v]*int(v == pivot[j])
                    for v in range(6) if v != holes[j]) for j in range(3)]
               for u in (1, 2)]
        check(mat == [[4, 1, 0], [4, 0, 1]], "independent contrasts")
    return tuple(sorted(fibers.items()))


def arithmetic(damage=""):
    # With T joint choices a slot pays T^binom(d,2) before the log factor.
    # Independent offsets can use T^2 joint choices.
    cnt = 0
    for d, nu, delta, optimum in ((2, 1, 0, 5), (3, 1, 0, 3),
                                   (3, 1, 1, Fraction(5, 2)), (3, 2, 1, 1)):
        power = (1+nu)*comb(d, 2)
        if damage == "offset":
            power = 2*comb(d, 2)
        dual = (Fraction(1, 2), Fraction(power, 2), Fraction(1, 2))
        rows = ((2, power, 1, 13-delta), (0, -1, 0, -1), (0, 0, -1, -1))
        check(all(sum(x*y for x, y in zip(row[:3], (optimum, 1, 1), strict=True)) == row[3]
                  for row in rows), "offset multiplier")
        check(tuple(sum(a*b for a, b in zip(dual, col, strict=True))
                    for col in zip(*rows, strict=True)) == (1, 0, 0, optimum), "dual equality")
        for k in (4, 5):
            for t in (2, 3, 4):
                z = 13-delta
                boundary = z*k-2*t-power*t
                if boundary > 0:
                    for b in range(boundary-1, boundary+2):
                        accept = (2*t+power*t+b < z*k if damage != "strict" else
                                  2*t+power*t+b <= z*k)
                        check(accept == (2**(2*t)*(2**t)**power*2**b < (2**z)**k),
                              "strict exponent")

    for logq, a, b, beta in product((24, 32, 48), (16, 18), (12, 16), (0, 1)):
        q = 2**logq
        h, k, H = q**beta, q+1, logq+1
        A = a*k*H
        for depth in (1, 3*A):
            J = h*A*A*depth
            r = 2**50*a**3*h*q**3*H**5*depth
            R = r//(64*H)
            p = R//(2048*q)
            check(1 < r < q**b and p > 2**20*J and p >= H, "mass budget")
            check((4*p+H)*256*q <= R, "retry density")
            check(24*(h*A*depth+1)*A < p//16, "branch budget")
            check(3*A >= 2*a*k*logq + 2, "bisection cap")
            cnt += 1
    for t in (2, 4, 8):
        first = {(u, v) for u in range(t) for v in range(t)}
        check(len(first) == t*t and len({(u, -u) for u in range(t)}) == t, "joint offsets")
        for size in (t-1, t, t+1):
            pairs = tuple((i, i) for i in range(size))
            cheap = (len(pairs) <= t if damage != "bound" else len(pairs) < t)
            big = any(True for _ in combinations(pairs, t+1))
            check(cheap != big, "integer threshold")
    return cnt


def higher(d, damage=""):
    # Binary-backbone trials through d-1, with a separate check of the
    # next batch on the payload. At d=3 also test the simultaneous restart.
    groups = ((1, 2, 3), (-1, -2, -3))
    payload = tuple(range(4, d+4))
    corners = set(signed(payload))
    bans = {W(-x for x in u) for u in groups}
    for z in corners:
        bit = sum(i > 0 for i in z) % 2
        if damage == "constant":
            bit = 0
        bans.update(z | {i} for i in groups[bit])
    cube = Cube(d+3)
    seen = set()
    for j in range(d):
        for seed in words(d+3, j):
            check(seed not in seen, "distinct larger trials")
            seen.add(seed)
            ok, _ = trial(cube, bans, seed)
            check(ok == (not any(w <= seed for w in bans)), "only old exclusions")
    check(len(seen) == sum(comb(d+3, i)*2**i for i in range(d)), "trial count")
    for z in corners:
        ok, _ = trial(cube, bans, z)
        check(not ok, "payload failure")
    if d == 3:
        for i in payload:
            for x in (i, -i):
                check(not trial(cube, bans | corners, W([x]))[0], "payload restart")
    return len(seen), len(corners)


def clean_cover(damage=""):
    # Four blocks of two. Test the original clean-entry predicates, the
    # path on their complement, and the fallback at the individual row.
    traces = set()
    count = 0
    for y in product(range(2), repeat=8):
        traced = set()
        for x in range(8):
            entries = []
            for i in range(4):
                faults = sum(y[2*i:2*i+2])
                hit = int(2*i <= x < 2*i+2) - 2*faults >= 1
                entries.append(hit)
            route = next((i for i in range(4) if entries[i]), 4)
            if damage == "fallback" and route == 4:
                route = 0
            expected = x//2 if y[x//2*2:x//2*2+2] == (0, 0) else 4
            check(route == expected, "clean fallback")
            if route < 4:
                traced.add(x//2)
            count += 1
        traces.add(W(traced))
    check(traces == set(subsets(range(4))), "clean traces")
    return count, len(traces)


def main():
    print("pools", pools(), "sweeps", sweeps(), "split", split_test(), "partial", partial())
    cycle_test()
    print("orders", wide_orders(), "affine", arrangements(), "SP", sp())
    print("wedges", wedges())
    print("graft", graft(), "digits", dense())
    print("six", parity(), "static", static_guards(), "chains", negative(), "ledgers", arithmetic())
    print("trials", [higher(d) for d in (3, 4, 5)], "clean", clean_cover())
    cases = (
        (pools, "core", "joint spread"), (sweeps, "marks", "mark protection"),
        (split_test, "all", "nonentrance rows"), (split_test, "inherit", "forced split"),
        (split_test, "route", "crossing demand"), (split_test, "skip", "shortcut domain"),
        (split_test, "swap", "individual terminal sets"),
        (wide_orders, "reverse", "wide prefix"), (cycle_test, "wrap", "cyclic adjacency"),
        (arrangements, "tie", "strict cut"),
        (wedges, "row", "fiber row"), (wedges, "left", "fiber left"),
        (wedges, "right", "fiber right"), (wedges, "one", "cross one"),
        (wedges, "two", "cross two"), (wedges, "prune", "full support"),
        (graft, "address", "graft routing"),
        (graft, "units", "unit identity"), (parity, "short", "evaluation count"),
        (graft, "leaf", "individual graft leaves"), (graft, "trace", "leaf shattering"),
        (graft, "ancestors", "ancestral symbol"), (dense, "digit", "base digits"),
        (parity, "split", "split equivalence"), (parity, "weight", "joint inequality"),
        (parity, "gate", "cube inference"), (parity, "dom", "resource domination"),
        (parity, "resolve", "resolution premises"), (negative, "positive", "signed backbone"),
        (static_guards, "sign", "distinct signed seeds"),
        (sp, "initial", "store satisfaction"), (sp, "invert", "store inheritance"),
        (sp, "forget", "stored prefix"), (sp, "slack", "slack certificate"),
        (arithmetic, "offset", "offset multiplier"), (arithmetic, "strict", "strict exponent"),
        (arithmetic, "bound", "integer threshold"),
    )
    for fn, option, reason in cases:
        reject(reason, fn, option)
    reject("only old exclusions", higher, 4, "constant")
    reject("clean fallback", clean_cover, "fallback")
    reject("minority halving", disambiguate, ((1, 0), (1, 1)), "minor")
    print("distinct rejections", len(rejected))
    print("PASS seam 56N")


if __name__ == "__main__":
    main()
