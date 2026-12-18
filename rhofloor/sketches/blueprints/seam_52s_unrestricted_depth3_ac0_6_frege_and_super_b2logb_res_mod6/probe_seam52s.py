#!/usr/bin/env python3
"""Small exact witnesses for Seam 52S. No repository imports."""
from fractions import Fraction as Q
from itertools import combinations, product


def check(ok, tag):
    if not ok:
        raise RuntimeError(tag)


def reject(tag, fn, *args):
    global mutations
    try:
        fn(*args)
    except RuntimeError as failure:
        if str(failure) != tag:
            raise
        mutations += 1
        return
    raise RuntimeError("mutation survived " + tag)


def words(n):
    return product((0, 1), repeat=n)


def rank(matrix, p):
    rows = {}
    for x in matrix:
        v = [a % p for a in x]
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in rows:
                rows[j] = [b * pow(a, -1, p) % p for b in v]
                break
            v = [(b - a * c) % p for b, c in zip(v, rows[j])]
    return len(rows)


def dual(rows, x, lam):
    check(len(lam) == len(rows) and min(lam) >= 0, "dual sign")
    for row in rows:
        check(sum(a*b for a, b in zip(row[:-1], x)) <= row[-1], "primal")
    value = tuple(sum(a*b for a, b in zip(lam, column)) for column in zip(*rows))
    check(value == (1,) + (0,) * (len(x)-1) + (x[0],), "dual projection")


def budgets(bad=False):
    for m in range(1, 11):
        den = 2*m+1
        x = (Q(den+2, den),) + tuple(Q(2*j, den) for j in range(1, m+1))
        rows = []
        for i in range(1, m+1):
            row = [1] + [0]*m
            if i > 1:
                row[i-1] = 1
            row[i] = -1
            rows.append((*row, 1))
        rows.append((1,) + (0,)*(m-1) + (2, 3))
        dual(rows, x, [Q(2, den)]*m + [Q(1+int(bad), den)])
    dual([(1, 1, 3), (0, -1, -1)], (2, 1), (1, 1))


def four_bits(bad=False):
    counts = []
    for n in range(1, 5):
        outputs = set()
        for a in product(range(6), repeat=n):
            fibers = [0]*6
            for i, x in enumerate(words(n)):
                fibers[sum(b*c for b, c in zip(a, x)) % 6] |= 1 << i
            outputs.update(sum(b*c for b, c in zip(table, fibers)) for table in words(6))
        counts.append(len(outputs))
    check(counts == [4, 16, 256, 7880], "affine enumeration")
    # MOD_2 of two MOD_3 tests. Any shift can be absorbed into the table.
    target = 0
    for i, (a, b, c, d) in enumerate(words(4)):
        u = (a+b) % 3 == 2
        v = (c+d) % 3 == 2
        bit = (u + (0 if bad else v)) % 2
        target |= bit << i
    check(target not in outputs, "one score")
    check(Q(5, 32)**4 < Q(1, 1000), "domain")
    return len(outputs)


def boundary(edges, z, n):
    b = [0]*n
    for (s, t), a in zip(edges, z):
        b[s] += a
        b[t] -= a
    return tuple(a % 5 for a in b)


def movable(bad=False):
    # K4 x K3. Tree edges point to the root. Add a unit in reverse.
    tree = [(3*i, 0) for i in range(1, 4)]
    tree += [(3*i+j, 3*i) for i in range(4) for j in (1, 2)]
    edges = list(tree)
    for s, t in combinations(range(12), 2):
        if (s//3 == t//3 or s % 3 == t % 3) and (t, s) not in tree:
            edges.append((s, t))
    check(len(edges) == 30, "graph")
    parent = dict(tree)
    baseline = [0]*len(edges)
    # A nonzero cycle outside the tree.
    for e in [(1, 4), (4, 7), (7, 1)]:
        if e in edges:
            baseline[edges.index(e)] = 1
        else:
            baseline[edges.index(e[::-1])] = 4
    refs = tuple(int(x == 1) for x in baseline)
    check(sum(refs) == 2, "prefix signal")
    tests = 0
    for v in range(12):
        z = baseline.copy()
        j = v
        while j:
            z[tree.index((j, parent[j]))] = 4
            j = parent[j]
        check(boundary(edges, z, 12) == tuple((int(u == 0)-int(u == v)) % 5
                                              for u in range(12)), "defect")
        bits = [int(a == (4 if bad and i < 11 else 1)) for i, a in enumerate(z)]
        for i in range(len(bits)+1):
            for p in (2, 3, 6):
                check(sum(bits[:i]) % p == sum(refs[:i]) % p, "protected prefix")
                tests += 1
    return tests


def clauses(old, new, child, p):
    for j in range(p):
        x, y = old == j, new == j
        z = old == (j-1) % p
        check((child or x or not y) and (child or not x or y)
              and (not child or not y or z) and (not child or y or not z)
              and y == (z if child else x), "signed append")


def gates(mut=""):
    # Each child is a signed depth-one formula with its actual query support.
    # Scores are kept as values even when only a residue bit is requested.
    def queries(x):
        a, b, c, d, e, f, g, h, z, u = x
        return ((a+b) % 3, (c, d), (e+f+g) % 2, (a+c+d+e+g+h) % 6,
                (g, h), (1-h) % 2, (a+e+u) % 3, z % 2)

    def values(x):
        a, b, c, d, e, f, g, h, z, u = x
        return (int((a+b) % 3 == 2), int(not (c or d)), (e+f+g) % 2,
                int((a+c+d+e+g+h) % 6 != 3), int(g or h), (1-h) % 2,
                int((a+e+u) % 3 != 0), z % 2)
    toll = (1, 2, 1, 1, 2, 1, 1, 1)
    # Two orders rejoin at the same multiset, plus a disconnected heavy edit.
    paths = [(0, 1, 2, 3, 4, 5), (2, 0, 1, 3, 4, 5)]
    edges = set()
    for path in paths:
        for j in range(len(path)):
            edges.add((tuple(sorted(path[:j])), path[j]))
    edges.add(((7, 7, 7, 7, 7, 7, 7), 6))
    def weight(u):
        return sum(toll[i] for i in u)
    def cost(t):
        return sum((toll[a] + (weight(u) if weight(u) <= t else 0))
                   for u, a in edges if weight(u)+toll[a] > t)
    T = 3
    ts = list(range(T, 2*T))
    costs = [cost(t) for t in ts]
    check(sum(costs) <= 3*T*sum(toll[a] for u, a in edges
                                if weight(u)+toll[a] > T), "coarea")
    t = min(ts, key=cost)
    fixed = set()
    for u, a in edges:
        if weight(u)+toll[a] > t:
            if mut != "internal" or weight(u) <= t:
                fixed.add(a)
            if weight(u) <= t and mut != "cross":
                fixed.update(u)
    base = values((0,)*10)
    runs = mismatches = 0
    for x in words(10):
        vals = values(x)
        if any(queries(x)[j] != queries((0,)*10)[j] for j in fixed):
            continue
        for p in (2, 3, 6):
            def read(u):
                source = base if weight(u) > t else vals
                r = sum(source[j] for j in u) % p
                if p == 6:
                    for native in (2, 3):
                        foreign = 6//native
                        # Switch the native coordinate on the same frozen data.
                        s = ((3 if native == 2 else 4)*(r % native)
                             + (4 if native == 2 else 3)*(r % foreign)) % 6
                        if mut == "switch" and native == 3:
                            s = (s+3) % 6
                        check(s == r, "switch")
                return r
            for u, a in sorted(edges):
                v = tuple(sorted((*u, a)))
                old, new = read(u), read(v)
                clauses(old, new, vals[a], p)
                mismatches += int(new != sum(vals[j] for j in v) % p)
                runs += p
    check(mismatches > 0, "nonliteral offset")
    return t, runs, mismatches


def interleaved(bad=False):
    # Outer six-test with literals and children of depths one and two.
    # The initial three terms have depth one. Only the binary part freezes
    # at length two. The later deep child and the literal stay free.
    count = split = 0
    for x, y, z, t in words(4):
        literal = x
        low = [(y+z) % 2, int((y+t) % 3 == 2)]
        high = [int((low[0]+low[1]) % 3 == 1)]
        # Use an isolated heavy multiset of depth-one children as the
        # starting point. Its binary offset is frozen from the all-zero word.
        subtotal = [low[0], low[1], low[1]]
        def read(lit, shallow, deep, native):
            part = {}
            for p in (native, 6//native):
                threshold = 1 if p == 2 else 4
                a = sum(shallow) if len(shallow) <= threshold else 0
                if bad and p == 2 and deep:
                    a = sum(shallow)
                part[p] = (lit+a+sum(deep)) % p
            return (3*part[2]+4*part[3]) % 6
        old = read(0, subtotal, [], 2)
        mid = read(literal, subtotal, [], 3)
        new = read(literal, subtotal, high, 2)
        clauses(old, mid, literal, 6)
        clauses(mid, new, high[0], 6)
        check(new == read(literal, subtotal, high, 3), "shared end")
        split += int(new != (literal+sum(subtotal)+sum(high)) % 6)
        count += 2
    check(split, "split projections")
    return count, split


def live_ors(bad=False):
    # Positive pivot with flattened literals, negative ORs and affine tests.
    tests = [(1, lambda x, i=i: x[i]) for i in range(4)]
    tests += [(2, lambda x: not (x[4] or x[5])), (1, lambda x: sum(x) % 6 == 3)]
    cases = hits = dead = 0
    for partial in product((-1, 0, 1), repeat=6):
        ext = [x for x in words(6) if all(a == -1 or a == b for a, b in zip(partial, x))]
        live = [(c, f) for c, f in tests if any(f(x) for x in ext)]
        total = sum(c for c, _ in live)
        if total > 3:
            cost, f = min(live, key=lambda t: t[0])
            check(cost*3 < sum(c*c for c, _ in tests), "OR bill")
            # The chosen reading fixes the whole score or every bit of a group.
            ext = [x for x in ext if f(x)]
            hits += 1
        else:
            if bad and live:
                live.clear()
            for x in ext:
                check(any(f(x) for _, f in live) == any(f(x) for _, f in tests),
                      "pivot certificate")
            dead += len(tests)-len(live)
        cases += 1
    check(hits and dead, "OR coverage")
    return cases, hits, dead


def charge(bad=False):
    runs = 0
    for costs in product((1, 2, 3), repeat=6):
        rem = set(range(6))
        path = [set(rem)]
        for i in (2, 0, 5, 1, 4, 3):
            rem.remove(i)
            path.append(set(rem))
        if bad:
            path[1].clear()
        cap = max(costs)
        w = sum(costs)//2
        joint = set(path[0])
        for i, s in enumerate(path[:1+w//cap]):
            joint.intersection_update(s)
            check(sum(costs[j] for j in joint) >= sum(costs)-i*cap, "persistence")
        runs += 1
    return runs


def mass(bad=False):
    # Every pattern of leaves in a complete height-four tree. A separate
    # population per vertex, allowing the witnesses for two vertices to differ.
    d = 4
    ties = gaps = 0
    for mask in range(1, 1 << (1 << d)):
        def walk(m, h, count):
            if not h:
                return 1 << (d-count)
            half = 1 << (h-1)
            left = m & ((1 << half)-1)
            right = m >> half
            inc = int(bool(left and right) and not bad)
            return sum(walk(x, h-1, count+inc) for x in (left, right) if x)
        n = walk(mask, d, 0)
        check(n <= 1 << d, "pruned tree")
        ties += int(n == 1 << d)
        gaps += int(mask.bit_count() < 1 << d)
    return ties, gaps


def prism_keys(bad=False):
    # Horizontal ladder (C_m square K2) with a directed triangle above
    # each base vertex. Change only the triangles. x tests label 1.
    m = 16760
    n = 6*m
    base = [(2*i+j, 2*((i+1) % m)+j) for i in range(m) for j in (0, 1)]
    base += [(2*i, 2*i+1) for i in range(m)]
    edges = [(3*v+j, 3*v+(j+1) % 3) for v in range(2*m) for j in range(3)]
    edges += [(3*v+j, 3*w+j) for v, w in base for j in range(3)]
    check(len(edges)*2 == 5*n, "ladder degree")
    # Read all 12 window keys, 3 auxiliary ternary bits and 96*(24+325) private bits.
    k = 12+3+96*(24+325)
    for pattern in (0, 1, 2):
        bits = [int(i % 2 == 1) if pattern == 2 else pattern for i in range(k)]
        z = [0]*len(edges)
        for i, bit in enumerate(bits):
            z[3*i:3*i+3] = [bit]*3
        if bad:
            z[0] = (z[0]+1) % 5
        check(not any(boundary(edges, z, n)), "triangle circulation")
        check([int(z[3*i] == 1) for i in range(k)] == bits, "private keys")
    return n, k


def pyramid(h, bad=False):
    # Rows from sink downwards, node (i,j) has predecessors (i+1,j),(i+1,j+1).
    # For any open path, each turned-away ray goes straight to a source.
    # Propagate extremal ray locations over all prefixes without enumerating 2^h.
    states = {0: (-1, 1)}
    for i in range(h):
        nxt = {}
        for j, (left, right) in states.items():
            for bit in (0, 1):
                a, b = left, right+1
                if bit:
                    check(a < j, "left rays")
                    a = j
                else:
                    check(j+1 < b, "right rays")
                    b = j+1
                y = j+bit
                if bad and i == 2:
                    a = y
                check(a < y < b, "ray separation")
                u, v = nxt.get(y, (-1, i+2))
                nxt[y] = (max(a, u), min(b, v))
        states = nxt
    check(len(states) == h+1, "pyramid endpoints")
    # Concrete two-row schedule with immediate erasures.
    pebbles = {(h, j) for j in range(h+1)}
    peak = len(pebbles)
    for i in reversed(range(h)):
        for j in range(i+1):
            check({(i+1, j), (i+1, j+1)} <= pebbles, "pyramid placement")
            pebbles.add((i, j))
            peak = max(peak, len(pebbles))
            pebbles.remove((i+1, j))
        pebbles.remove((i+1, i+1))
    check(pebbles == {(0, 0)} and peak == h+2, "pyramid price")
    return (h+1)*(h+2)//2, peak


def window(width=3, mut=""):
    B, d = 96, 3
    q, r = B//4, 3*d+3
    check(4*d <= B//8, "list budget")

    def label(w):
        return tuple(enumerate(w[-width:], start=max(0, len(w)-width)))

    def hit(line, data):
        return any(i in data and data[i] != b for i, b in line)

    def blocked(line, data):
        return all(data.get(i) == b for i, b in line)

    # Actual nodes, with earlier premises first. A sign b tests x_i != b.
    nodes = [tuple(enumerate(s, start=max(0, j-width)))
             for j in reversed(range(r+1)) for s in words(min(j, width))]
    parents = {}
    for node in nodes:
        i = node[-1][0]+1 if node else 0
        if i < r:
            pair = tuple((node+((i, b),))[-width:] for b in (0, 1))
            parents[node] = pair
            for child in pair:
                check(child in nodes and nodes.index(child) < nodes.index(node), "order")
                check(set(child[:-1]) <= set(node), "context")
            for y, aux in product(range(6), repeat=2):
                a, b = y, (y+2*aux+int(mut == "pair")) % 6
                check((a % 2 != 0) != (b % 2 != 1), "paired marks")
    closures = {}
    for node in nodes:
        closures[node] = {node}
        for p in parents.get(node, ()):
            closures[node].update(closures[p])

    # For every partial binary prescription on the whole local step,
    # any unhit node has an unhit predecessor. Iterate to any horizon.
    tests = 0
    for node, pair in parents.items():
        indices = sorted({i for line in (node, *pair) for i, _ in line})
        for answer in product((-1, 0, 1), repeat=len(indices)):
            f = {j: x for j, x in zip(indices, answer) if x >= 0}
            if not hit(node, f):
                check(any(not hit(v, f) for v in pair), "window path")
                tests += 1

    ordered = []
    def grow(w, trace):
        if len(w) == 2*d:
            ordered.append((w, trace))
            return
        f = dict(enumerate(w))
        excluded = []
        for side in (0, 1):
            # Vary at most two additional scores. The private part of a
            # guarded copy can only increase the cost of blocking its guard.
            for v in nodes:
                if v not in closures[label(w)] or hit(v, f):
                    continue
                extra = dict(v)
                z = f | extra
                if len(z) > len(f)+2 or not all(hit(a, z) for a in excluded):
                    continue
                break
            else:
                raise RuntimeError("ordered stall")
            check(v == label(w+(0, side)), "earliest")
            check(not any(blocked(u, z) for u in closures[v]-{v}), "eligibility")
            grow(w+(0, side), trace+(v,))
            excluded.append(v)
    grow((), ())
    check(len(ordered) == 2**d, "ordered leaves")
    for (w, trace), (u, _) in combinations(ordered, 2):
        i = next(i for i in range(d) if w[2*i+1] != u[2*i+1])
        check(hit(trace[i], dict(enumerate(u))), "clip exclusion")
    w, trace = ordered[0]
    profile = [[int(hit(line, dict(enumerate(u)))) for line in trace]+[1]
               for u, _ in ordered]
    for p in (2, 3):
        check(rank(profile, p) == d+1, "trace rank")

    # One tail module per guard. Count once per node, never once per path.
    size, price = pyramid(q)
    copies = 1 << width
    # Each binary vertex has a fresh label, an open Horn side and
    # one extra wide intermediate. Include the output-tag cut as well.
    binary = size-(q+1)
    volume = len(nodes) + copies*(B*(size+2*binary+2*(q+1))+B-2)
    check(price > B//4 and volume < 12*B*B*B.bit_length(), "model volume")
    for guard, private, a, b, v in words(5):
        context = guard or private
        side = guard or not a or not b or v
        mid = context or not b or v
        check(not ((context or a) and side) or mid, "first Horn cut")
        check(not (mid and (context or b)) or context or v, "second Horn cut")
    # Distinct main and intermediate clauses, unit open sides at the exit.
    core_names = set()
    for i in range(q+1):
        for j in range(i+1):
            core_names.add(((i, j, 1),))
            if i < q:
                core_names.add(((i+1, j+1, 0), (i, j, 1)))
    check(len(core_names) == size+binary, "distinct guarded lines")
    # Exercise every private cut against its open guarded unit.
    for k in range(1, q+2):
        for x, guard, rest in words(3):
            if k == 1 and rest:
                continue
            big = guard or rest or x
            unit = guard or not x
            check(not (big and unit) or guard or rest, "private cut")
    # A blocked guarded side source has no predecessors at all.
    guard = label((0,)*r)
    f = dict(guard) | {r: 1}
    check(blocked(guard+((r, 1),), f) and len(f) <= B//8, "open wall")

    hits = 0
    for w, _ in ordered:
        endings = []
        for u in words(d):
            prefix = w
            answers = dict(enumerate(prefix))
            for side in u:
                a, b = parents[label(prefix)]
                check(blocked(label(prefix), answers), "fork entry")
                check(not hit(a, answers) and not hit(b, answers), "fork live")
                check(not blocked(a, answers) and not blocked(b, answers), "fork fresh")
                answers[len(prefix)] = side
                check(blocked((a, b)[side], answers)
                      and hit((b, a)[side], answers), "sibling")
                prefix += (side,)
            endings.append(prefix)
            hits += 1
        for end in endings:
            # All guards and all copies below the three reset levels are
            # shared. Vary marks on the false fiber of a fixed guarded core.
            for guard_bits in words(3):
                shared = label(end+guard_bits)
                for alt in endings:
                    check(shared == label(alt+guard_bits)
                          and shared in closures[label(alt)], "common core")
                    answers = dict(enumerate(alt))
                    check(all(not hit(label(alt+guard_bits[:i]), answers)
                              for i in range(4)), "joint deviation")
                    check(len(alt)+d+3+q+2 <= 3*B//4, "blocker room")
            matrix = []
            for alt in endings:
                core = label(end+(0, 0, 0))+tuple((r+i, 0) for i in range(q+1))
                z = dict(enumerate(alt+(0,)*(4+q)))
                check(blocked(core, z), "private falsification")
                matrix.append([(a-b) % 2 for a, b in zip(alt[-d:], end[-d:])])
            if mut == "rank":
                for row in matrix:
                    row[-1] = row[0]
            check(rank(matrix, 2) == d, "drop rank")
    return len(nodes), volume, price, tests, hits


def filter_game(mut=False):
    # Three binary keys, paired ternary aliases and all lists of their
    # coordinates. Non-hit and blockability with a fixed deadline differ.
    n = 3
    all_rows = list(words(n))
    line = ((0, 1), (1, 1))
    visited = blocked = erased = 0
    for answers in product((-1, 0, 1), repeat=n):
        f = {i: a for i, a in enumerate(answers) if a >= 0}
        if any(f.get(i) == a for i, a in line):
            continue
        visited += 1
        fits = [x for x in all_rows if all(x[i] == a for i, a in f.items())]
        need = len(set(f) | {0, 1})
        for deadline in range(len(f), n+1):
            usable = need <= deadline
            possible = False
            for x in fits:
                for mask in words(n):
                    if sum(mask) <= deadline and all(mask[i] for i in f):
                        possible |= all(mask[i] and x[i] != a for i, a in line)
            check((True if mut else usable) == possible, "blocker filter")
            if usable:
                blocked += 1
            else:
                erased += 1
                check(any(i not in f for i, _ in line), "live supply")
    return visited, blocked, erased


def main():
    budgets()
    print("local tables=%d prefixes=%d LP=11" % (four_bits(), movable()))
    print("recurrence threshold=%d clauses=%d offsets=%d" % gates())
    print("interleaved appends=%d changed=%d" % interleaved())
    print("OR cases=%d forced=%d dead=%d" % live_ors(), "paths=%d" % charge())
    print("filter visited=%d kept=%d supplied=%d" % filter_game(),
          "pruned=%d proper=%d" % mass())
    print("flows sites=%d independent=%d" % prism_keys())
    print("window nodes=%d volume=%d price=%d escapes=%d leaves=%d" % window())
    reject("dual projection", budgets, True)
    reject("one score", four_bits, True)
    reject("protected prefix", movable, True)
    reject("signed append", gates, "internal")
    reject("signed append", gates, "cross")
    reject("switch", gates, "switch")
    reject("signed append", interleaved, True)
    reject("pivot certificate", live_ors, True)
    reject("persistence", charge, True)
    reject("blocker filter", filter_game, True)
    reject("pruned tree", mass, True)
    reject("triangle circulation", prism_keys, True)
    reject("ray separation", pyramid, 24, True)
    reject("earliest", window, 2)
    reject("paired marks", window, 3, "pair")
    reject("drop rank", window, 3, "rank")
    print("PASS seam 52S mutants=%d" % mutations)


if __name__ == "__main__":
    mutations = 0
    main()
