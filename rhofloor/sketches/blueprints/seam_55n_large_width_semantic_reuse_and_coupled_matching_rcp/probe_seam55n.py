"""Finite checks for Seam 55N. No data files or third party libraries."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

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


def entrances(damage=""):
    # The first four vertices are a connected interval. 2 and 3 are both
    # inherited from above. Neither alone covers the rows reaching it.
    arcs = [(), (), (0,), (0, 1), (), (2, 4), (3, 4), (5, 6)]
    amb = [{0}, {1}, {0}, {1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}]
    root = len(arcs)-1
    demands = [set() for _ in arcs]
    demands[root] = set(amb[root])
    for v, children in enumerate(arcs):
        check(all(0 <= u < v for u in children), "proof order")
        if children:
            for x in amb[v]:
                u = next((u for u in children if x in amb[u]), None)
                check(u is not None, "ambient cover")
                demands[u].add(x)
    check(all(d <= a for d, a in zip(demands, amb, strict=True)), "demand envelope")

    def ports(lo, hi):
        return {u for v in range(hi, len(arcs)) for u in arcs[v] if lo <= u < hi} | (
            {root} if lo <= root < hi else set())

    inherited = ports(0, 4)
    check(inherited == {2, 3} and all(amb[v] < {0, 1} for v in inherited),
          "two essential starts")
    check(set(arcs[2]) & set(arcs[3]), "connected interval")
    result = {}

    def visit(lo, hi, rows):
        if not rows:
            return
        starts = ports(lo, hi)
        if damage == "one" and (lo, hi) == (0, 4):
            starts = {min(starts)}
        check(rows <= set().union(*(amb[u] for u in starts)), "inherited coverage")
        check(all(not (rows & amb[u]) for v in range(lo, hi) for u in arcs[v] if u < lo),
              "earlier citation")
        if hi-lo == 1:
            check(not arcs[lo] and rows <= amb[lo], "leaf obligation")
            result.update((x, lo) for x in rows)
            return
        mid = (lo+hi)//2
        ports_left = ports(lo, mid)
        if damage == "internal":
            ports_left = {u for v in range(mid, hi) for u in arcs[v] if lo <= u < mid}
        left = rows & set().union(*(amb[v] for v in ports_left))
        if damage == "overlap" and left:
            visit(mid, hi, rows)
        visit(lo, mid, left)
        visit(mid, hi, rows-left)

    visit(0, 8, set(amb[-1]))
    check(result == {0: 0, 1: 1, 2: 4}, "decoded exit")
    return tuple(result[x] for x in sorted(result))


def grid(n, damage=""):
    # Layered cylinders. Row j goes to j or j+1 in the previous ring.
    arcs = [() for _ in range(n)]
    for i in range(1, n):
        for j in range(n):
            prev = (i-1)*n
            arcs.append((prev+j, prev+(j+1) % n))
    layer = list(range((n-1)*n, n*n))
    while len(layer) > 1:
        new = []
        for u, v in zip(layer[::2], layer[1::2], strict=True):
            new.append(len(arcs))
            arcs.append((u, v))
        layer = new
    rank, paths = [], []
    for v, dep in enumerate(arcs):
        check(all(u < v for u in dep), "grid dependency")
        rank.append(0 if not dep else max(rank[u] for u in dep)
                    + int(rank[dep[0]] == rank[dep[1]]))
        paths.append(sum(paths[u] for u in dep) or 1)
    # Branch sets for all row/column crosses in the grid minor. Horizontal
    # edges are made by contracting consecutive vertical pairs of layers.
    h = n//2
    adj = {tuple(sorted((v, u))) for v in range(n*n) for u in arcs[v]}
    blocks = {(i, j): W(((2*i)*n+j, (2*i+1)*n+j)) for i in range(h) for j in range(n)}
    if damage == "gap":
        adj.discard((0, n))
    check(all(tuple(sorted(block)) in adj for block in blocks.values()), "grid contraction")
    check(len(set.union(set(), *blocks.values())) == n*n, "disjoint branches")
    for (i, j), block in blocks.items():
        for b in ((i+1, j), (i, j+1)):
            if b in blocks:
                check(any(tuple(sorted((u, v))) in adj for u in block for v in blocks[b]),
                      "minor edge")
    check(rank[-1] == n-1+n.bit_length()-1 and paths[-1] == n*2**(n-1),
          "unfolding count")
    return len(arcs), rank[-1], paths[-1]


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


def layers(h, damage=""):
    n = 6*h+8
    cube = Cube(n)
    blocks = [[(3+2*(3*j+i), 4+2*(3*j+i)) for i in range(3)] for j in range(h+1)]
    bans = [{W([-u, -v]) for u, v in layer} for layer in blocks]
    gates = [(old, (-u, -v)) for prev, nxt in zip(blocks, blocks[1:])
             for old, (u, v) in zip(prev, nxt, strict=True)]
    for src, targets in zip(blocks[-1], [[(1, 2), (-1, -2)], [(1, -2)], [(-1, 2)]],
                            strict=True):
        gates.extend((src, t) for t in targets)
    orig = {W((i, *w)) for src, w in gates for i in src}
    theory = set()
    answer = []
    supports_checked = 0
    for j in range(h+1):
        theory |= bans[j]
        allowed = cube.avoid(theory)
        alt = {-t: u for pair in theory for t in pair for u in pair if t != u}
        if damage == "mirror":
            alt = {-k: -v for k, v in alt.items()}
        # Independently recover every one-source support from all binary models.
        supports = {i: {i, alt[i]} if i in alt else {i} for i in cube.bits}
        model_support = {i: {u for u in cube.bits
                             if not allowed & cube.bits[u] & cube.bits[-i]} for i in cube.bits}
        check(supports == model_support, "exact directed support")
        rules = {W(a) for w in orig for a in product(*(supports[i] for i in w)) if allowed & cube.meet(a)}
        if damage == "skip":
            rules = orig
        expected = {W(a) for w in orig for a in product(*(model_support[i] for i in w))
                    if not any(b <= W(a) for b in theory)}
        check(rules == expected and all(len(w) == 3 and allowed & cube.meet(w)
                                       for w in rules), "substitution dictionary")
        # Exhaust feasible antecedents through length four, including all
        # supersets. Compute forced letters directly on disjoint OR blocks.
        or_blocks = [tuple(-i for i in w) for w in theory]
        for size in range(5):
            for antecedent in words(n, size):
                if any(w <= antecedent for w in theory):
                    continue
                forced = set(antecedent)
                for x, y in or_blocks:
                    if -x in antecedent:
                        forced.add(y)
                    if -y in antecedent:
                        forced.add(x)
                check(any(w <= forced for w in orig) == any(w <= antecedent for w in rules),
                      "arity four support")
                supports_checked += 1
        constraints = {w: cube.meet(w) for w in rules}

        def models(seed):
            domain = allowed & cube.meet(seed)
            if damage == "loose":
                return domain
            fast = domain
            for w, m in constraints.items():
                if len(w-seed) <= 2:
                    fast &= ~m
            return fast

        def verify(seed):
            ok = models(seed)
            short = [w for w in residual(expected | theory, seed) if len(w) <= 2]
            exact = cube.avoid(short, cube.meet(seed))
            check(ok == exact, "residual model mask")
            if ok:
                z = (ok & -ok).bit_length()-1
                vals = W(i if z & (1 << (i-1)) else -i for i in range(1, n+1))
                check(seed <= vals and all(not w <= vals for w in short), "residual witness")
            return ok

        failed = set()
        for seed in words(n, 1):
            while True:
                ok = verify(seed)
                if not ok:
                    failed.add(seed)
                    break
                more = W(i for i in cube.bits if not ok & cube.bits[-i])
                if more == seed:
                    break
                seed = more
        if j == h:
            check(len(failed) == 4, "terminal trials")
            answer.append(len(failed))
            break
        check(not failed, "early trial")
        gains = set()
        for pair in words(n, 2):
            if pair in theory:
                continue
            if not verify(pair):
                gains.add(pair)
                if damage == "async":
                    allowed &= ~cube.meet(pair)
                check(allowed == cube.avoid(theory), "synchronous theory")
        check(gains == bans[j+1], "pair batch")
        answer.append((len(rules), len(gains)))
    return tuple(answer), supports_checked


# Width three. The raw space has eleven base bits and 28 private split bits.
# Intersecting both input clauses eliminates the private bit exactly. No line
# except the inference of its flag mentions either input atom.
def parity(damage=""):
    cube = Cube(11)
    group = [(1, 2, 3), (4, 5, 6)]
    gates = [W(-i for i in g) for g in group]
    corners = tuple(signed([7, 8, 9]))
    side = {z: sum(t > 0 for t in z) % 2 for z in corners}
    guards = {z | {i} for z in corners for i in group[side[z]]}
    family = guards | set(gates)
    masks = {i: cube.bits[i] for i in range(1, 10)}
    # Split-input functions are represented by their two cofactors and bit id.
    halves, lines, deps, rules, paid = {}, [], [], set(), set()
    fresh = 10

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
    for g, h in zip(group, (10, 11), strict=True):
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
            for s in signed(range(1, 10)):
                if (count - int(damage == "weight")) * sum(i in s for i in d) >= sum(
                        i in s for i in g[:count]):
                    arithmetic |= cube.meet(s)
            check(arithmetic == combined, "joint inequality")
            last = put([atom(arithmetic)], (last, nxt))
        dominant.append(lines[last][0])
        known[z] = put(d, (start[(1-j) if damage == "gate" else j], last))
    for pivot in (9, 8, 7):
        new = {}
        for z in signed(range(7, pivot)):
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
        for w in words(9, d):
            x = cube.meet(w)
            tested += len(req)
            if any(not x & m for m in req):
                projections.add(w)
    check(projections == family, "saturated projection")
    # All single and double trials, including repeated satisfiable imports.
    live = Cube(9)
    check(not live.avoid(family), "formal closure")
    hist = Counter()
    for j in (1, 2):
        for seed in words(9, j):
            ok, trace = trial(live, family, seed)
            check(ok, "pair stalls")
            expected = seed | W(-t for w in gates for t in w if w-{t} <= seed)
            check(trace[-1][1] == expected, "mate import")
            hist[j, len(trace)] += 1
            for fixed, more, count in trace:
                models = [s for s in signed(range(1, 10)) if fixed <= s
                          and all(not w <= s for w in family if len(w-fixed) <= 2)]
                check(len(models) == count and W.intersection(*models) == more,
                      "explicit trial models")
    # A width-four resolution. For opposite groups resolve neighboring
    # corners directly. Then cut the two remaining payload bits.
    derived = set(gates)
    for u, v in product(*group):
        f = {w for w in guards if u in w or v in w}
        for pivot in (9, 8, 7):
            f = {x | (y-{-pivot}) for a in f if pivot in a for x in [a-{pivot}]
                 for y in f if -pivot in y and not any(-i in x for i in y-{-pivot})}
            check(all(len(w) <= 4 for w in f), "resolution width")
        check(f == {W([u, v])}, "cross exclusion")
        derived |= f
    if damage == "resolve":
        derived.remove(W([1, 4]))
    for pivot_group, sources in ((group[1], group[0]), (group[0], (None,))):
        for u in sources:
            current = W(-v for v in pivot_group)
            for v in pivot_group:
                other = W([u, v]) if u else W([v])
                check(current in derived and other in derived and -v in current,
                      "resolution premises")
                current = (current-{-v}) | (other-{v})
                check(len(current) <= 4, "resolvent length")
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


def matching(damage=""):
    # Exhaust every nonempty support of three independent equality tests.
    # Use the actual two prefix lengths and a demanded row, not an index
    # computed just from the selected column's identity.
    universe = tuple(product((0, 1), repeat=3))
    order = {(i, d): tuple(sorted(universe, key=lambda x: (d*x[i], x)))
             for i in range(3) for d in (1, -1)}
    menu = {(i, y): tuple(sum(d*x[i] <= d*y[i] for x in universe) for d in (1, -1))
            for i in range(3) for y in universe}

    def ambient(i, cuts):
        p, r = cuts
        return W(order[i, 1][:p]) & W(order[i, -1][:r])

    demands = {(i, y): W([y]) for i in range(3) for y in universe}
    if damage == "alien":
        demands[0, universe[0]] = W([universe[-1]])
    for (i, y), lengths in menu.items():
        check(ambient(i, lengths) == W(x for x in universe if x[i] == y[i]),
              "cut membership")
        check(demands[i, y] <= ambient(i, lengths), "routed demand")

    @cache
    def triples(s, used):
        return W((i, menu[i, y], x) for y in s for i in range(3) if i not in used
                 for x in demands[i, y])

    def fiber(s, symbol):
        i, cuts, x = symbol
        out = W(y for y in s if menu[i, y] == cuts and
                (damage == "loose" or x in demands[i, y]))
        check(all(x in demands[i, y] and menu[i, y] == cuts for y in out), "symbol fiber")
        return out

    def crosses(a, b):
        i, p, x = a
        j, r, z = b
        return i == j and x not in ambient(j, r) and z not in ambient(i, p)

    @cache
    def rank(s, used):
        check(s, "nonempty columns")
        depth = 0
        for a, b in combinations(sorted(triples(s, used)), 2):
            if crosses(a, b):
                depth = max(depth, 1+min(rank(fiber(s, c), used | {c[0]}) for c in (a, b)))
        return depth

    # Singleton routed rows reveal all three bits. Hence even the full cube
    # has depth just one. Retaining the entire ambient changes the tree.
    partitions = 0
    for s in subsets(universe):
        if not s:
            continue
        t = rank(s, W())
        check(t == int(len(s) > 1), "demand tree depth")
        parts = []

        def peel(rem, used):
            d = rank(rem, used)
            cheap = []
            for a in triples(rem, used):
                branch = fiber(rem, a)
                if rank(branch, used | {a[0]}) < d:
                    cheap.append((a, branch))
            left = set(rem)
            for a, branch in cheap:
                extra = left & branch
                if extra:
                    peel(W(extra), used | {a[0]})
                    left -= extra
            if left:
                check(not any(crosses(a, b) for a, b in combinations(triples(W(left), used), 2)),
                      "residual price")
                parts.append(W(left))

        peel(s, W())
        check(W().union(*parts) == s and sum(map(len, parts)) == len(s), "fiber partition")
        partitions += len(parts)
    old = rank(W(universe), W())
    # Demand a canonical representative of each coordinate value instead.
    for i, y in tuple(demands):
        demands[i, y] = W([min(ambient(i, menu[i, y]))])
    triples.cache_clear()
    rank.cache_clear()
    hist = Counter()
    for s in subsets(universe):
        if s:
            hist[rank(s, W())] += 1
    check(rank(W(universe), W()) == 3 and hist[3] == 1, "independent tree depth")
    diag = W(y for y in universe if y[0] == y[1] == y[2])
    check(rank(diag, W()) == 1, "synchronized diagonal")

    # Combine the matching condition with one cut which reports all three
    # address bits, and demand VC dimension > 1 even on the final fibers.
    @cache
    def rich(s):
        return any(len({(y[i], y[j]) for y in s}) == 4 for i, j in combinations(range(3), 2))

    @cache
    def coupled(s, used):
        if not rich(s):
            return -1
        return max([0] + [1+min(coupled(fiber(s, c), used | {c[0]}) for c in (a, b))
                          for a, b in combinations(sorted(triples(s, used)), 2)
                          if crosses(a, b)])

    def divide(s, used, d):
        check(coupled(s, used) < d, "rank decrease")
        if not rich(s):
            return [s]
        left, output = set(s), []
        for a in sorted(triples(s, used)):
            branch = fiber(s, a)
            if coupled(branch, used | {a[0]}) < d-1:
                child = branch & left
                if child:
                    output += divide(child, used | {a[0]}, d-1)
                    left -= child
        if left:
            check(not any(crosses(a, b) for a, b in combinations(triples(W(left), used), 2)),
                  "joint residual price")
            output.append(W(left))
        return output

    joint = Counter()
    for s in subsets(universe):
        if s:
            d = coupled(s, W())
            parts = divide(s, W(), d+1)
            check(W().union(*parts) == s and sum(map(len, parts)) == len(s),
                  "joint partition")
            joint[d] += 1
    check(coupled(W(universe), W()) == 1, "last trace")
    return old, partitions, sorted(hist.items()), sorted(joint.items())


def wedge(damage=""):
    # On a three-row, nine-column wedge, price by a direct matching search
    # and separately by minimum cover over the six orders.
    from itertools import permutations
    rows = tuple(range(3))
    columns = tuple(product(range(3), repeat=2))
    amb = {c: W(x for x in rows if x >= c[0] and 2-x >= c[1]) for c in columns}
    edges = tuple((x, c) for c in columns for x in amb[c])
    matchings = []
    for subset in subsets(edges, 3):
        if all(x not in amb[d] and y not in amb[c]
               for (x, c), (y, d) in combinations(subset, 2)):
            matchings.append(subset)
    lists = []
    for perm in permutations(rows):
        cover = set()
        for c in columns:
            for x in perm:
                if x not in amb[c]:
                    break
                cover.add((x, c))
        lists.append(W(cover))
    bundles = [(len(s), W().union(*(lists[t] for t in s))) for s in subsets(range(6), 3)]
    hist = Counter()
    for demand in subsets(edges):
        mu = max(len(s) for s in matchings if s <= demand)
        choices = [(cost, z) for cost, z in bundles if demand <= z]
        check(choices, "prefix existence")
        n, represented = min(choices, key=lambda x: x[0])
        check(n == mu, "price formula")
        if damage == "omit" and represented:
            represented = W()
        check(demand <= represented <= W(edges), "prefix preservation")
        hist[mu] += 1
    return sorted(hist.items())


def clean(damage=""):
    # q=4. Four cells in a block. Verify the full predicate, with all required
    # Boolean bits separate even when the ordinary one-hot promise is absent.
    q = 4
    core = W(("core", i) for i in range(2*(q-1)))
    required = core | W(("last", i) for i in range(q))
    absent = W(("q", i) for i in range(q))
    universe = required | absent
    slots = {(i, j) for i in range(q) for j in range(i+1, q+1)}
    if damage == "dictionary":
        slots.remove((0, 2))

    def start(lo, hi, selected, misses):
        check((lo, hi) in slots, "block dictionary")
        coefficient = q if damage != "penalty" else q-1
        return sum(lo <= j < hi for j in selected) - coefficient*misses >= 1

    for raw in subsets(universe):
        misses = len(required-raw)+len(absent & raw)
        if damage == "wrong bit":
            misses -= int(("q", 0) in raw)
        check((misses == 0) == (required <= raw and raw.isdisjoint(absent)),
              "block requirements")
    # Every violation count is realized. The coefficient is checked also on
    # assignments with many selected cells.
    count = 0
    for chosen in subsets(range(q)):
        for bad in range(len(universe)+1):
            for lo, hi in sorted(slots):
                active = start(lo, hi, chosen, bad)
                exact = bad == 0 and any(lo <= i < hi for i in chosen)
                check(active == exact, "block affine test")
                if active and hi-lo > 1:
                    mid = (lo+hi)//2
                    check(start(lo, mid, chosen, bad) or start(mid, hi, chosen, bad),
                          "block children")
                count += 1

    # Check every raw choice of the core requirements, cell selector, color
    # indicators, and internal prefix gates. d_1 is z_1.
    for bits in product((0, 1), repeat=len(core)+1+q+q-1):
        fixed = all(bits[:len(core)+1])
        z = [0, *bits[len(core)+1:len(core)+1+q]]
        d = [0, z[1], *bits[-(q-1):]]
        for i in range(1, q+1):
            at = fixed and d[i] and (i < q or not z[q])
            answer = i < q and fixed and z[i]
            if not at:
                continue
            if i == 1:
                check(answer, "first collision")
                continue
            stay = fixed and d[i] and not z[i]
            check(answer or stay, "split collision")
            if stay:
                bad_gate = not (d[i-1] or z[i] or not d[i])
                check(bad_gate or (damage != "gate" and fixed and d[i-1]),
                      "gate failure or previous")

    # Decode all clean blocks, with all free last-position choices. Core
    # position zero has color zero. Advice is an actual selector sum.
    q = 2
    groups = ((0, 1), (2, 3))
    dictionary = {indices: W(j for i in indices for j in groups[i])
                  for indices in subsets(range(2))}
    if damage == "name":
        dictionary.pop(W([0, 1]))
    rows = W(product(range(4), repeat=2))
    totals = Counter()
    for colors in product(range(q), repeat=4):
        counts = tuple(sum(colors[j] == q-1 for j in g) for g in groups)
        code = counts[0]+3*counts[1]
        decoded = (code % 3, code // 3)
        check(0 <= code < len(rows) and decoded == counts, "exact global cut")
        names = W(i for i, c in enumerate(decoded) if not c)
        check(names in dictionary, "selector name")
        chosen = dictionary[names]
        covered = W((u, v) for u, v in rows if u in chosen)
        if damage == "loss":
            covered = W()
        expected = W((u, v) for u, v in rows if all(colors[j] == 0 for j in groups[u//2]))
        check(covered == expected and len(covered) == len(names)*8, "decoded coverage")
        for u, _ in covered:
            check(colors[u] == 0, "actual collision")
        totals[len(covered)] += 1
    return count, sorted(totals.items())


def margins():
    rows = [(0, 0, 1), (1, 1, 1), (0, 1, 0), (1, 0, 0)]
    for j in (0, 1):
        check(Counter(r[j] for r in rows[:2]) == Counter(r[j] for r in rows[2:]),
              "marginal certificate")
    check(all(r[2] == int(r[0] == r[1]) for r in rows), "diagonal law")
    # Two separate exact LP projections at a=16.
    for b, norm, val in [(1, 1, Fraction(11, 2)), (2, 2, Fraction(5))]:
        point = (val, 1, 1)
        cons = ((2, b, 1, 13), (0, -1, 0, -1), (0, 0, -1, -1))
        dual = (Fraction(1, 2), Fraction(norm, 2), Fraction(1, 2))
        check(all(sum(x*a for x, a in zip(point, row[:3], strict=True)) <= row[3]
                  for row in cons), "LP feasibility")
        check(tuple(sum(d*row[j] for d, row in zip(dual, cons, strict=True)) for j in range(4))
              == (1, 0, 0, val), "LP dual")


def budgets():
    total = 0
    for a, b, beta, logq in product((16, 24), (8, 12), (0, 1), (64, 128, 256)):
        q = 1 << logq
        h, k = logq+1, q+1
        w, t = q**beta, q**(beta+1)
        A = a*k*h
        r = (1 << 42)*a*a*w*q**3*h**4
        R = r//(64*h)
        p = R//(2048*q)
        check(r < q**b and p >= h and (4*p+h)*256*q <= R, "sample density")
        check(65536*w*A*A < p//2 and 32*t*A < 65536*w*A*A, "description slack")
        check(Fraction(1, 8*h+1)-Fraction(1, 128*h) > Fraction(1, 64*h),
              "induction coverage")
        check((8*h+1)**h < 2*(8*h)**h, "depth slack")
        # A sample sparse correction at sigma=1/4, eta=2, lambda=1/8.
        j = k//4
        check(12*k <= 4*j*q and 2*j > k//8, "thinning slack")
        total += 1
    return total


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


def shatter(damage=""):
    # Families of entrance unions generated by three independent switches.
    # Exhaust every column subfamily and every trace on the three addresses.
    x = W(range(3))
    columns = tuple(subsets(x))
    hist = Counter()
    for f in subsets(columns):
        if not f:
            continue
        dim = max(len(s) for s in subsets(x) if {c & s for c in f} == set(subsets(s)))
        if damage == "drop":
            dim = 0
        check(len(f) <= sum(comb(3, j) for j in range(dim+1)), "Sauer bound")
        hist[dim] += 1
    return sorted(hist.items())


def main():
    print("pools", pools(), "sweeps", sweeps(), "entrances", entrances(), "grid", grid(8))
    print("backbones", negative(), "layers", layers(1), layers(2))
    print("width3", parity())
    print("SP", sp(), "orders", arrangements(), "VC", shatter())
    print("wedges", wedge(), "fibers", matching())
    margins()
    print("blocks", clean(), "budgets", budgets())
    reject("joint spread", pools, "core")
    reject("mark protection", sweeps, "marks")
    reject("inherited coverage", entrances, "one")
    reject("earlier citation", entrances, "overlap")
    reject("grid contraction", grid, 4, "gap")
    reject("signed backbone", negative, "positive")
    reject("exact directed support", layers, 1, "mirror")
    reject("substitution dictionary", layers, 1, "skip")
    reject("residual model mask", layers, 1, "loose")
    reject("synchronous theory", layers, 2, "async")
    reject("split equivalence", parity, "split")
    reject("joint inequality", parity, "weight")
    reject("cube inference", parity, "gate")
    reject("resource domination", parity, "dom")
    reject("resolution premises", parity, "resolve")
    reject("store satisfaction", sp, "initial")
    reject("store inheritance", sp, "invert")
    reject("stored prefix", sp, "forget")
    reject("slack certificate", sp, "slack")
    reject("routed demand", matching, "alien")
    reject("symbol fiber", matching, "loose")
    reject("prefix preservation", wedge, "omit")
    reject("block dictionary", clean, "dictionary")
    reject("block affine test", clean, "penalty")
    reject("block requirements", clean, "wrong bit")
    reject("gate failure or previous", clean, "gate")
    reject("selector name", clean, "name")
    reject("decoded coverage", clean, "loss")
    reject("strict cut", arrangements, "tie")
    reject("Sauer bound", shatter, "drop")
    print("distinct rejections", len(rejected))
    print("PASS seam 55N")


if __name__ == "__main__":
    main()
