#!/usr/bin/env python3
"""Seam 54S finite audits. All checks run with or without optimization."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter, defaultdict


def need(ok, tag):
    if not ok:
        raise RuntimeError(tag)


def bits(n):
    return product(range(2), repeat=n)


def dot(x, y):
    need(len(x) == len(y), "arity")
    return sum(a*b for a, b in zip(x, y))


def dual(rows, x, weights):
    need(len(rows) == len(weights) and min(weights) >= 0, "multipliers")
    need(all(dot(r[:-1], x) <= r[-1] for r in rows), "primal")
    need(tuple(dot(col, weights) for col in zip(*rows)) ==
         (1,)+(0,)*(len(x)-1)+(x[0],), "dual")


def budgets(mut=""):
    count = 0
    for m in range(1, 11):
        for c, u, gamma in ((1, 0, 1), (2, 1, 1), (2, 0, 0)):
            G = sum(c**i for i in range(m))
            Z = (G-1)//c
            rows = [(1+(2+u)*G, -1, 0, 2+gamma+(2+u)*G),
                    (0, 1, -1, 0), (G, 5, 6, 1+G), (Z-G, 4, 5, Z-G),
                    (Z-G, 1, 1, Z-G), (0, -1, 0, 0)]
            if gamma:
                den = 11+(23+11*u)*G
                s, a = 1+Q(23, den), Q(1+u*G, den)
                weights = [11, 6, 1, 0, 0, 0]
            else:
                den = 9+17*G+Z
                s, a = 1+Q(9, den), Q(G-Z, den)
                weights = [9, 5, 0, 1, 0, 0]
            weights[0] += int(mut == "dual")
            dual(rows, (s, a, a), [Q(x, den) for x in weights])
            k, z = G*(s-1), Z*(s-1)
            H = s+u*k-gamma
            r = [k-a-2*a*(4-i) for i in range(5)]
            C = [s+c*z-(k-a)-v for v in r]
            need(0 <= z <= r[0] and a+z <= r[-1] < k < 1, "scales")
            need(not gamma or z < r[0], "first maximum")
            bills = [s+c*z-k, H+2*k-1-a, H+r[-1]+k-1, H+k+z-1,
                     2*k+C[0]+a-1] + [C[i]+a+r[i-1] for i in range(1, 5)]
            if mut == "keep center":
                bills.append(C[1]+a+k)
            need(max(bills) == 1, "bills")
            old = 1+Q(1+gamma, 1+(2+u)*G)
            dual([(1+(2+u)*G, 2+gamma+(2+u)*G)], (old,),
                 (Q(1, 1+(2+u)*G),))
            need(s > old, "strict")
            count += 2
    for j in range(5):
        e = Q(j, 4)
        dual([(1, 1, -4), (0, -1, 1+e), (2, 0, -4)],
             (e-3, -1-e), (1, 1, 0))
        count += 1
    return count


def clauses(x, z, y, b):
    return (b or x or not y, b or not x or y,
            not b or z or not y, not b or y or not z)


def residue(a, b, d, q, mut=""):
    actual = []
    for j in range(q):
        x, z = a == j, a == (j-1) % q
        y = (b == j) ^ (mut == "cell" and j == 1)
        need(y == (z if d else x), "multiplexer")
        need(all(clauses(x, z, y, d)), "signed")
        actual.append(y)
    need(actual == [(a+d) % q == j for j in range(q)], "residue vector")


def forest(mut=""):
    for x, z, y, d in bits(4):
        need(all(clauses(x, z, y, d)) == (y == (z if d else x)), "four clauses")
    # Two squares. In the second, the base never reaches empty.
    # Child 4 is unedited. Its variation survives on every payment fiber.
    base = (2, 3, 4)
    def add(u, i):
        return tuple(sorted((*u, i)))
    steps = []
    for u in ((), base):
        steps.extend([(u, 0), (u, 1), (add(u, 0), 1), (add(u, 1), 0)])
    steps += [((0, 1), 0), ((0, 0, 1), 2), ((0, 0, 1, 2), 3)]
    edges = [(u, add(u, i), i) for u, i in steps]
    omit = {3, 7}
    if mut == "cycle":
        omit.remove(3)
    if mut == "bridge":
        omit.add(9)
    tree = [e for j, e in enumerate(edges) if j not in omit]
    nodes = sorted({u for u, _, _ in edges} | {v for _, v, _ in edges})
    comp = {u: {u} for u in nodes}
    for u, v, _ in tree:
        need(v not in comp[u], "forest cycle")
        union = comp[u] | comp[v]
        for t in union:
            comp[t] = union
    need(all(v in comp[u] for u, v, _ in edges), "forest span")
    reads = [(0,), (1, 2), (3,), (4,), (5, 6)]
    prices = [1, 2, 1, 1, 2]
    if mut == "price":
        prices[1] = 1
    need(prices == list(map(len, reads)), "child price")
    if mut == "support":
        reads[1] = (1,)
    def val(x):
        return x[0], x[1] & x[2], 1-x[3], x[4], x[5] ^ x[6]
    for i, qs in enumerate(reads):
        cells = {}
        for x in bits(7):
            ans = tuple(x[j] for j in qs)
            direct = (x[0], int(x[1]+x[2] == 2), int(not x[3]), x[4],
                      (x[5]+x[6]) % 2)
            need(val(x) == direct, "child truth")
            need(cells.setdefault(ans, direct[i]) == direct[i], "child support")
        need(len(cells) == 2**prices[i], "child fibers")
    def w(u):
        return sum(prices[i] for i in set(u))
    totals = Counter()
    for T in (2, 3, 4):
        bills = Counter()
        for t in range(T, 2*T):
            paid = set()
            for j, (u, v, i) in enumerate(tree):
                if w(v) <= t:
                    continue
                pay = {i}
                if w(u) <= t and mut != "cross":
                    pay.update(u)
                if w(u) > t and mut == "edit":
                    pay.clear()
                need(i in pay, "heavy edit")
                need(w(u) > t or set(u) <= pay, "crossing")
                bills[j] += sum(prices[k] for k in pay)
                paid.update(a for k in pay for a in reads[k])
            fibers = defaultdict(list)
            for x in bits(7):
                fibers[tuple(x[i] for i in sorted(paid))].append(x)
            need(len(fibers) == 2**len(paid), "paid fibers")
            for cell in fibers.values():
                need(len(cell) == 2**(7-len(paid)), "paid volume")
                totals["fibers"] += 1
                snap = val(cell[-1])
                for x in cell:
                    z = val(x)
                    for q in (2, 3, 6):
                        raw = {u: sum(z[k] for k in u) % q for u in nodes}
                        for mode in ("freeze", "relative"):
                            got = {u: sum((z if w(u) <= t else snap)[k]
                                          for k in u) % q for u in nodes}
                            for u in comp[base]:
                                if mode == "relative":
                                    got[u] = (raw[u]-raw[base]) % q
                                if mut == "erase discrepancy":
                                    got[u] = raw[u]
                            if mut == "omitted":
                                v = edges[7][1]
                                got[v] = (got[v]+1) % q
                            need(got[()] == 0, "empty test")
                            for j in (3, 7):
                                u, v, i = edges[j]
                                gap = (got[u]-raw[u]) % q
                                need((got[v]-raw[v]) % q == gap, "omitted gap")
                                if gap:
                                    need(j == 7 and (got[v]-got[u]) % q == z[i],
                                         "offset edit")
                                    totals[mode, q] += 1
                            for u, v, i in edges:
                                residue(got[u], got[v], z[i], q, mut)
                                totals["checks"] += q
        for j, (u, v, i) in enumerate(tree):
            need(bills[j] <= 3*prices[i]*min(T, w(v)), "edge average")
    offsets = [totals[mode, q] for mode in ("freeze", "relative") for q in (2, 3, 6)]
    need(min(offsets) > 0, "nonzero omitted")
    return totals["checks"], totals["fibers"], *offsets


def or_walk(mut=""):
    # Flat witnesses include a group, a literal and a full score.
    def ans(x):
        return x[:3]+((x[0]+2*x[3]+3*x[4]+x[5]) % 6,)
    def truth(x):
        a = ans(x)
        return int(not (a[0] or a[1])), a[2], int(a[3] in (1, 3))
    cube = list(bits(6))
    lists = [(0, 1), (2,), (3,)]
    count = 0
    for y in product((-1, 0, 1), repeat=6):
        cell = [x for x in cube if all(j < 0 or j == k for j, k in zip(y, x))]
        need(cell, "partial cell")
        live = [i for i in range(3) if any(truth(x)[i] for x in cell)]
        if mut == "omit" and live:
            live.pop()
        for x in cell:
            actual = (x[0]+x[1] == 0 or x[2] or
                      (x[0]+2*x[3]+3*x[4]+x[5]) % 6 in (1, 3))
            need(any(truth(x)[i] for i in live) == actual, "flat OR")
            if actual:
                i = next(i for i in live if truth(x)[i])
                qs = () if mut == "forget" else lists[i]
                cert = [z for z in cell if all(ans(z)[j] == ans(x)[j] for j in qs)]
                need(cert and all(truth(z)[i] for z in cert), "negative witness")
                need(len(qs) <= 2, "negative budget")
            else:
                qs = {j for i in live for j in lists[i]}
                cert = [z for z in cell if all(ans(z)[j] == ans(x)[j] for j in qs)]
                need(cert and all(not any(truth(z)) for z in cert), "positive false")
            count += 1
    for a, b, c in bits(3):
        stored = a or (b if mut == "restore" else 0)
        for q in (2, 3, 6):
            need((stored+c) % q == (a+c) % q, "snapshot")
    return count


def walks(mut=""):
    # Prefix positions along a tree tour. Reversed traversals, zero costs,
    # cuts inside a step, coincident positions, and all four nested splits.
    lengths = [0, 1, 3, 2, 3, 1, 0, 3, 2, 3, 1, 2, 1, 3]
    tour = [(i, 1) for i in range(len(lengths))]
    tour += [(i, -1) for i in reversed(range(len(lengths)))]
    pos = [0]
    for i, _ in tour:
        pos.append(pos[-1]+lengths[i])
    level = [(Q(0), Q(pos[-1]), list(range(len(tour)+1)))]
    count = 0
    for scale in (16, 8, 4, 2, 1):
        out = []
        for lo, hi, js in level:
            n = int((hi-lo)//scale)
            span = (hi-lo)/n
            need(scale <= span <= 2*scale, "bin scale")
            bins = [[] for _ in range(n)]
            for j in js:
                bins[min(n-1, int((pos[j]-lo)//span))].append(j)
            for a, members in enumerate(bins):
                if members:
                    out.append((lo+span*a, lo+span*(a+1), members))
        need(sorted(j for _, _, js in out for j in js) == list(range(len(tour)+1)),
             "tour partition")
        for lo, hi, js in out:
            need(all(lo <= pos[j] <= hi for j in js), "tour inclusion")
            sub = tour[min(js):max(js)]
            need(sum(lengths[i] for i, _ in sub) <= 2*scale, "union price")
            for x in bits(5):
                vals = [x[i % 5] if r else 1 for i, r in enumerate(lengths)]
                for q in (2, 3, 6):
                    endpoints = [sum(vals[:min(j, len(tour)-j)]) % q for j in js]
                    y = endpoints[0]
                    for (i, sign), expect in zip(sub, endpoints[1:]):
                        y = (y+(abs(sign) if mut == "reverse" else sign)*vals[i]) % q
                        need(y == expect, "walk sign")
                        count += 1
        level = out
    return count


def tickets(mut=""):
    # In the local truth table c is hidden. A request for a correction to
    # sum i returns -c + shift[i]. At most one of the shifts is nonzero.
    p, g = 2, 3
    promoted = fibers = comparisons = blocked = 0
    for q in (2, 3, 6):
        words = [(c, u, a) for c in range(q)
                 for u, a in [(-1, 0)]+list(product(range(16), range(1, q)))]
        def shift(w, i):
            return w[2] if w[1] == i else 0
        def corr(w, i):
            return (shift(w, i)-w[0]) % q
        def pred(w, t):
            i, j = t
            return (j-corr(w, i)) % q
        def test(w, t):
            return shift(w, t[0]) == t[1]
        def diff(w, a, b):
            return (corr(w, a[0])-corr(w, b[0])) % q
        by_center = defaultdict(list)
        for w in words:
            by_center[w[0]].append(w)
            for i in range(16):
                for j in range(q):
                    t = i, j
                    need(test(w, t) == (pred(w, t) == w[0]), "ticket truth")
                    for neg in (0, 1):
                        allowed = [v for v in range(q) if (v == j) ^ neg]
                        need((test(w, t) ^ neg) ==
                             any(pred(w, (i, v)) == w[0] for v in allowed),
                             "ticket sign")
                    comparisons += 1
        need(len(by_center) == q and all(len(v) == 1+16*(q-1)
                                          for v in by_center.values()), "center fibers")
        # Reserve line sets globally within one cluster, even across bins.
        groups, reserved, tickets_seen = [], set(), []
        def reserve(t):
            start = g*len(tickets_seen)
            if mut == "overlap" and start:
                start -= 1
            chunk = set(range(start, start+g))
            need(not (chunk & reserved), "line collision")
            reserved.update(chunk)
            tickets_seen.append(t)
        for i in range(16):
            reserve((i, 1))
            groups.append([(i, 1)])
        for level in range(1, q-1):
            quota = (8-level)*p
            next_groups = []
            for i in range(quota):
                fresh = (i, level+1)
                w0 = next(w for w in words if test(w, fresh))
                need(len(groups) > p, "child stock")
                need(sum(any(test(w0, t) for t in group) for group in groups) < p,
                     "false group exists")
                old = groups.pop(0)
                need(all(not test(w0, t) for t in old), "selected false")
                witness = old+[fresh]
                target = tuple(diff(w0, fresh, t) for t in old)
                cell = [w for w in words if tuple(diff(w, fresh, t)
                                                   for t in old) == target]
                if mut == "retain":
                    cell = [w for w in cell if w[0] == w0[0]]
                need(w0 in cell and len({w[0] for w in cell}) == q, "scratch released")
                for w in cell:
                    predictions = [pred(w, t) for t in witness]
                    if mut == "duplicate":
                        predictions[-1] = predictions[0]
                    need(len(set(predictions)) == level+1, "distinct predictions")
                reserve(fresh)
                next_groups.append(witness)
                promoted += 1
            groups = next_groups
        need(len(reserved) == len(tickets_seen)*g, "reservation ledger")
        cells = defaultdict(list)
        for w in words:
            hits = sum(test(w, t) for t in tickets_seen)
            if mut == "packing":
                hits += 1
            need(hits < p, "packing stopped")
            answers = tuple(corr(w, group[0][0]) for group in groups)
            cells[answers].append(w)
        need(sum(map(len, cells.values())) == len(words), "decoder coverage")
        for ans, cell in cells.items():
            votes = []
            for a, group in zip(ans, groups):
                missing = set(range(q))-{(j-a) % q for _, j in group}
                need(len(missing) == 1, "single missing")
                votes.append(missing.pop())
            value, n = Counter(votes).most_common(1)[0]
            need(n > len(votes)//2, "strict vote")
            if mut == "decode":
                value = (value+1) % q
            need(cell and all(w[0] == value for w in cell), "answer fiber")
            for w in cell:
                for i, j in tickets_seen:
                    need(((value+corr(w, i)) % q == j) == test(w, (i, j)),
                         "decoded name")
            fibers += 1
        # Successful batch. Each selected test has disjoint occurrences.
        for c, x, y in product(range(q), repeat=3):
            center = c
            chosen = ((c+x) % q, (c+y) % q)
            for a, b in product(range(q), repeat=2):
                hits = int((center+x) % q == a)+int((center+y) % q == b)
                need((hits == p) == ((a, b) == chosen), "joint success")
                blocked += int(hits == p)
    # Failed bin. Every maximal selection leaves <g free lines per name.
    failures = 0
    universe = set(range(6))
    for masks in product(range(1, 64), repeat=2):
        occ = [{j for j in universe if mask >> j & 1} for mask in masks]
        def branch(used):
            choices = [set(t) for line_set in occ
                       for t in combinations(sorted(line_set-used), 2)]
            if choices:
                return sum(branch(used | t) for t in choices)
            ledger = set() if mut == "ledger" else used
            for line_set in occ:
                need(len(line_set-ledger) < 2, "failed bin")
                for seg in combinations(sorted(line_set), 4):
                    need(len(set(seg) & ledger) >= 2, "failed charge")
            return 1
        failures += branch(set())
    # Constant predictions alone cannot decide a ternary center.
    need([c for c in range(3) if all(c != v for v in [0]*6)] == [1, 2],
         "ternary ambiguity")
    return comparisons, promoted, fibers, blocked, failures


def comparisons(mut=""):
    # Old predictions are a translate of an arbitrary proper set A.
    # Keep just the difference x between the fresh prediction and the
    # translation, then forget both the translation and the center.
    count = 0
    for q in (2, 3, 6):
        words = list(product(range(q), repeat=3))
        for mask in range(1, 2**q-1):
            A = {j for j in range(q) if mask >> j & 1}
            if len(A) > q-2:
                continue
            for x in range(q):
                def fate(w):
                    c, a, d = w
                    old = {(a+j) % q for j in A}
                    y = (a+d) % q
                    return (c in old, c == y, y not in old)
                cell = [w for w in words if w[-1] == x or (mut == "lost delta" and x not in A)]
                outcomes = [fate(w) for w in cell]
                if x in A:
                    need(not any(not old and new for old, new, _ in outcomes),
                         "no promotion")
                    continue
                need(any(not old and new for old, new, _ in outcomes),
                     "promotion witness")
                need(any(not new for _, new, _ in outcomes), "changed truth")
                need(all(distinct for _, _, distinct in outcomes), "retained comparison")
                need(len(cell) == q*q, "comparison volume")
                count += len(cell)
    return count


def segments(mut=""):
    # Every possible sequence of four losses. Each heavy color has two
    # names. The shared charge disappears only on losing its last name.
    charges = (1, 2, 2, 1, 1, 1, 1, 1)
    colors = (None,)*4+(0, 0, 1, 1)
    def mass(names):
        return sum(charges[j] for j in names)+6*len({colors[j] for j in names}-{None})
    checks = 0
    for path in product(range(9), repeat=4):
        names = set(range(8))
        for j in path:
            before = mass(names)
            old = set(names)
            if j == 8:
                names -= {0, 1}
            else:
                names.discard(j)
            if mut == "extra loss":
                names.clear()
            need(before-mass(names) <= 7, "segment loss")
            need(len((old-names)-{0, 1}) <= 1, "single loss")
            checks += 1
    return checks


def affine_volume(mut=""):
    # A toy open graph for the charging step, with a shared entry, many
    # exits, and all hitting histories. No claim about price or closure.
    b = 4
    targets = [frozenset(t) for t in combinations(range(8), b)]
    core = frozenset(range(8, 14))
    labels, parents, children = [], [], defaultdict(list)
    def add(line, pred=()):
        j = len(labels)
        need(len(pred) <= 2 and all(i < j for i in pred), "topology")
        for i in pred:
            children[i].append(j)
        parents.append(pred)
        labels.append(frozenset(line))
        return j
    def cut(a, i):
        # Positive i is eliminated with the open side not-i (encoded -i-1).
        side = add([-i-1])
        out = add(labels[a]-{i}, (a, side))
        need(i in labels[a] and -i-1 in labels[side], "cut sides")
        for ctx, x in bits(2):
            need(not ((ctx or x) and (not x)) or ctx, "cut truth")
        need(labels[out] == (labels[a]-{i}) | (labels[side]-{-i-1}), "carried")
        return out
    v = add(core)
    arms, ends = [], []
    for t in targets:
        path = [v, add(t | core, (v,))]
        for i in sorted(core):
            path.append(cut(path[-1], i))
        need(labels[path[-1]] == t, "exit")
        for i in sorted(t):
            path.append(cut(path[-1], i))
        arms.append(path)
        ends.append(path[-1])
    while len(ends) > 1:
        x, y = ends.pop(), ends.pop()
        ends.append(add(labels[x] | labels[y], (x, y)))
    sink = ends[0]
    anc = {sink}
    for i in reversed(range(len(labels))):
        if i in anc:
            anc.update(parents[i])
    need(len(anc) == len(labels) and not labels[sink], "ancestry")
    wide = {i for i, line in enumerate(labels) if len(line) > b//4}
    fwd = {v}
    for i in range(len(labels)):
        if i in fwd:
            fwd.update(j for j in children[i] if j in wide)
    drops = []
    for path, t in zip(arms, targets):
        j = next(a for a, vertex in enumerate(path) if vertex not in wide)
        need(all(x in fwd for x in path[:j]), "forward paths")
        need(len(labels[path[j-1]]) <= b//4+1, "last wide")
        gone = set()
        for a, c in zip(path[:j-1], path[1:j]):
            if c not in fwd or mut == "truncate":
                continue
            gone.update((labels[a]-labels[c]) & t)
        need(len(gone) >= b//2, "internal drops")
        drops.append(gone)
    weight = [Q(0) for _ in targets]
    leaves = 0
    def recurse(F, hist, prob, factor):
        nonlocal leaves
        if len(hist) == 4:
            leaves += 1
            for h, t in enumerate(targets):
                if not F & t:
                    weight[h] += prob*factor[h]
            for j, y in enumerate(hist):
                prior = sum(len(targets[i] & targets[y]) for i in hist[:j])
                need(prior <= b*j, "overlap")
            multi = Counter(x for i in hist for x in drops[i])
            need(sum(multi.values())**2 <= len(multi)*sum(r*r for r in multi.values()),
                 "Cauchy")
            need(len(multi) <= 2*len(fwd), "indegree charge")
            return prob
        y = next(i for i, t in enumerate(targets) if not F & t)
        t = targets[y]
        need(y not in hist and not t & F, "hit avoidance")
        # All positive clauses on this path are separately blockable, also
        # over the temporary blocker of the exit.
        G = {i: 1 for i in F}
        G.update({i: 0 for i in t})
        for ix in arms[y]:
            ext = {**G, **{j: 0 for j in labels[ix]}}
            need(len(ext) <= 13 and all(ext[j] == G[j] for j in G) and
                 all(ext[j] == 0 for j in labels[ix]), "available path")
        next_factor = [z*(1+Q(len(t & h), b)) for h, z in zip(targets, factor)]
        if mut == "survival":
            next_factor = [1000*z for z in next_factor]
        return sum(recurse(F | {i}, hist+[y], prob/b, next_factor) for i in sorted(t))
    need(recurse(set(), [], Q(1), [Q(1)]*len(targets)) == 1, "history probability")
    need(0 < max(weight) <= 1, "adaptive potential")
    return len(anc), len(fwd), leaves


def dependent(mut=""):
    # Literal tests of all nonempty dependent parities, including every fiber.
    r = 4
    keys = list(range(1, 1 << r))
    def score(w, i):
        return bin(w & i).count("1") % 2
    def rhs(w, i):
        return score(w, i) ^ (mut == "parity" and i == 3)
    words = list(range(1 << r))
    for x in words:
        false = [w for w in words if all(score(x, i) == rhs(w, i) for i in keys)]
        need(false == [x], "source partition")
    need(len(words) < 2**len(keys), "dependent width")
    steps = 0
    single = [1 << j for j in range(r)]
    for w in words:
        guard = {i: rhs(w, i) for i in single}
        known = dict(guard)
        for i in keys:
            if i in known:
                continue
            a = i & -i
            b = i ^ a
            need(a in known and b in known, "xor order")
            new = known[a] ^ known[b] ^ (mut == "xor" and i == 3)
            for u, v in bits(2):
                need(not (u == known[a] and v == known[b]) or (u ^ v) == new,
                     "xor mark")
            for x in words:
                mismatch = any(score(x, j) != val for j, val in guard.items())
                need(mismatch or score(x, i) == new, "guarded equation")
            known[i] = new
        left = set(keys)
        for i in sorted(left-set(guard)):
            for x in words:
                disj = any(score(x, j) != rhs(w, j) for j in left)
                eq = any(score(x, j) != val for j, val in guard.items()) or \
                    score(x, i) == known[i]
                out = any(score(x, j) != rhs(w, j) for j in left-{i})
                need(not (disj and eq) or out, "parity cut")
                steps += 1
            left.remove(i)
        need(left == set(guard), "prefix leaves")
    for j in reversed(range(r)):
        for a in bits(j):
            for x in bits(r):
                child = x[:j] != a
                need(child == all(x[:j+1] != a+(b,) for b in range(2)), "prefix cut")
    tested = 0
    for d in range(r+1):
        for subset in combinations(keys, d):
            cells = Counter(tuple(score(w, i) for i in subset) for w in words)
            need(sum(cells.values()) == len(words) and len(set(cells.values())) == 1,
                 "parity fibers")
            need(min(cells.values()) >= 2**(r-d), "blocker rank")
            tested += len(cells)
    return steps, tested


def cosets(mut=""):
    # Coupled binary and ternary projections. Enumerate every dependent
    # answer cell and all residue tables on one continuation at a time.
    raw = [(x, y, z) for x in range(2) for y in range(3) for z in range(6)]
    words = [((3*x+4*y+1) % 6, (z+2) % 6, (3*x+z) % 6,
              (2*z+4*y) % 6, (3*x+4*y+2*z) % 6, 5) for x, y, z in raw]
    if mut == "law":
        words.append(words[0])
    checked = 0
    for mask in range(1 << 6):
        keys = [i for i in range(6) if mask >> i & 1]
        cells = defaultdict(list)
        for w in words:
            cells[tuple(w[i] for i in keys)].append(w)
        need(sum(map(len, cells.values())) == len(words), "coset coverage")
        for cell in cells.values():
            for i in range(6):
                counts = Counter(w[i] for w in cell)
                need(len(set(counts.values())) == 1 and 6 % len(counts) == 0,
                     "coset uniform")
                for tab in range(64):
                    hit = sum(v for a, v in counts.items() if tab >> a & 1)
                    need(hit == 0 or 6*hit >= len(cell), "conditional hit")
                    checked += 1
    scans = 0
    for tables in product((0, 1, 2, 5, 18, 32, 63), repeat=4):
        reach = Counter()
        for w in words:
            cell = words
            used = []
            for i, table in enumerate(tables):
                if not any(table >> x[i] & 1 for x in cell):
                    continue
                used.append(i)
                cell = [x for x in cell if w[i] == x[i]]
                if table >> w[i] & 1:
                    break
                reach[len(used)] += 1
            else:
                if mut == "transfer":
                    cell = words
                need(all(not any(t >> x[i] & 1 for i, t in enumerate(tables))
                         for x in cell), "transferred blocker")
                scans += 1
        for d, visits in reach.items():
            need(visits*6**d <= len(words)*5**d, "adaptive tail")
    return checked, scans


def rejects():
    cases = [
        (budgets, "dual", "dual"), (budgets, "keep center", "bills"),
        (forest, "cycle", "forest cycle"), (forest, "bridge", "forest span"),
        (forest, "price", "child price"), (forest, "support", "child support"),
        (forest, "cross", "crossing"), (forest, "edit", "heavy edit"),
        (forest, "cell", "multiplexer"), (forest, "omitted", "omitted gap"),
        (forest, "erase discrepancy", "nonzero omitted"),
        (or_walk, "forget", "negative witness"), (or_walk, "omit", "positive false"),
        (or_walk, "restore", "snapshot"), (walks, "reverse", "walk sign"),
        (tickets, "overlap", "line collision"), (tickets, "retain", "scratch released"),
        (tickets, "duplicate", "distinct predictions"), (tickets, "packing", "packing stopped"),
        (tickets, "decode", "answer fiber"), (tickets, "ledger", "failed bin"),
        (comparisons, "lost delta", "retained comparison"),
        (segments, "extra loss", "segment loss"),
        (affine_volume, "truncate", "internal drops"),
        (affine_volume, "survival", "adaptive potential"),
        (dependent, "parity", "source partition"), (dependent, "xor", "xor mark"),
        (cosets, "law", "coset uniform"), (cosets, "transfer", "transferred blocker")]
    for col in (1, 2):
        need(len({case[col] for case in cases}) == len(cases), "unique mutants")
    for func, name, expected in cases:
        try:
            func(name)
        except RuntimeError as error:
            need(str(error) == expected, "wrong rejection "+name+" "+str(error))
        else:
            raise RuntimeError("accepted "+name)
    return len(cases)


def main():
    print("LP", budgets(), "forest", *forest())
    print("OR", or_walk(), "walk", walks(), "segments", segments())
    print("tickets", *tickets(), "comparisons", comparisons())
    print("volume", *affine_volume(), "dependent", *dependent(), "cosets", *cosets())
    print("PASS seam 54S mutants", rejects())


if __name__ == "__main__":
    main()
