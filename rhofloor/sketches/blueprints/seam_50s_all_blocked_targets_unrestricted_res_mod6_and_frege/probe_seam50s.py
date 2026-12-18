"""Exact finite controls for Seam 50S. No optimizer-dependent checks."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


class Rejected(Exception):
    pass


def check(condition, label):
    if not condition:
        raise Rejected(label)


mutants = []


def reject(label, run):
    try:
        run()
    except Rejected as err:
        check(str(err) == label, ("wrong failure", label, str(err)))
        mutants.append(label)
        return
    raise Rejected("undetected mutation " + label)


def rank(rows, p):
    basis = {}
    for source in rows:
        row = [x % p for x in source]
        for i in sorted(basis):
            c = row[i]
            row = [(x-c*y) % p for x, y in zip(row, basis[i], strict=True)]
        if any(row):
            i = next(i for i, x in enumerate(row) if x)
            basis[i] = [x*pow(row[i], -1, p) % p for x in row]
    return len(basis)


def reverse(g):
    back = [set() for _ in g]
    for i, ns in enumerate(g):
        for j in ns:
            back[j].add(i)
    return back


def walk(g, roots, allowed, limit=None):
    dist = {v: 0 for v in roots if v in allowed}
    queue = deque(dist)
    while queue:
        v = queue.popleft()
        if dist[v] == limit:
            continue
        for w in sorted(g[v] & allowed):
            if w not in dist:
                dist[w] = dist[v]+1
                queue.append(w)
    return dist


def depth(g, allowed):
    length = {}
    for v in sorted(allowed, reverse=True):
        length[v] = max((1+length[w] for w in g[v] & allowed), default=0)
    return length


def decompose(g, a, high, k0, k1, stats, omit=False):
    """Run both covers and both terminal isolations with tunable thresholds."""
    nodes = set(range(len(g)))
    d = [walk(g, {v}, nodes, 50*a) for v in sorted(nodes)]

    def ball(v, r):
        return {w for w, j in d[v].items() if j <= r}

    def layer(ds, r):
        return min(({w for w, j in ds.items() if j == i}
                    for i in range(r+1, r+a+1)), key=len)

    ch, cov = set(), set()
    for v in sorted(nodes):
        b = ball(v, 4*a)
        if len(b-cov) > high:
            cov.update(b)
            ch.update(layer(d[v], 4*a))
    check(all(len(ball(v, 4*a)-cov) <= high for v in nodes), "high residual")
    highpart = set(walk(g, cov, nodes-ch))
    u = nodes-ch-highpart
    lowcov, cl = set(), set()
    while True:
        lens = depth(g, u-lowcov)
        v = next((i for i in sorted(lens) if lens[i] >= a), None)
        if v is None:
            break
        ds = walk(g, {v}, u)
        lowcov.update(w for w, j in ds.items() if j <= a)
        if not omit:
            cl.update(layer(ds, a))
    lowpart = set(walk(g, lowcov, u-cl))
    check(max(depth(g, u-cl-lowpart).values(), default=-1) < a, "shallow")
    for part, radius in [(lowpart, 2*a), (highpart, 5*a)]:
        for v in part:
            future = set(walk(g, {v}, part))
            check(any(future <= ball(w, radius) for w in nodes if v in d[w]
                      and d[w][v] <= radius), "confinement")

    def assign(pool, radius, k):
        paid, held = set(), set()
        for v in sorted(nodes):
            assignable = (pool-held) & ball(v, radius)
            if len(assignable) > k:
                held.update(assignable)
                paid.update(layer(d[v], radius))
        return held, paid

    c = cl | ch
    ac, z = assign(c, 12*a, k0)
    az, y = assign(z, 20*a, k1)
    later = set(walk(g, az, nodes-y))
    earlier = nodes-y-later
    t1 = earlier & z
    jpart = set(walk(g, ac, earlier-t1))
    t0 = (earlier-t1-jpart) & c
    terminals = t0 | t1
    pieces = [(u & earlier)-terminals-jpart, (highpart & earlier)-terminals-jpart, jpart]
    check(set.union(*pieces) == earlier-terminals, "partition")
    for i, part in enumerate(pieces):
        for v in part:
            check(not (g[v] & set().union(*pieces[:i])), "phase reversal")
    for v in nodes:
        check(len(ball(v, 12*a) & t0) <= k0 and len(ball(v, 20*a) & t1) <= k1,
              "density")
    for part, radius in [(later, 21*a), (jpart, 13*a)]:
        for v in part:
            check(any(set(walk(g, {v}, part)) <= ball(w, radius) for w in nodes),
                  "dense confinement")
    comp = [set() for _ in g]
    for v in terminals:
        # Independent oracle by reverse dynamic programming on all permitted paths.
        first = {}
        for w in sorted(earlier, reverse=True):
            out = set().union(*(first[r] for r in g[w] & earlier))
            if w == v:
                comp[v] = out
            first[w] = {w} if w in terminals else out
        endpoints = set()

        def groups(seeds, i, center, radius):
            check(seeds <= ball(center, radius), "group started too far")
            if seeds & t0:
                check(radius <= 12*a, "late type zero")
            if seeds & t1:
                check(radius <= 20*a, "late type one")
            endpoints.update(seeds & terminals)
            for phase in range(i, 3):
                part = pieces[phase]
                search = walk(g, seeds, part)
                if not search:
                    continue
                near = {w for w, l in search.items() if l <= 2*a}
                after = earlier-part
                nxt = set().union(*(g[w] for w in near)) & after
                if nxt:
                    groups(nxt, phase+1, center, radius+2*a+1)
                if len(near) == len(search):
                    continue
                stats["far"] += 1
                thin = layer(search, a)
                check(len(thin)*a <= (high if phase == 0 else len(ball(center, 50*a))),
                      "thin")
                for h in thin:
                    future = set(walk(g, {h}, part))
                    cap = (2, 5, 13)[phase]*a
                    origin = next((w for w in sorted(nodes) if future <= ball(w, cap)), None)
                    check(origin is not None, "anchor")
                    nxt = set().union(*(g[w] for w in future)) & after
                    if nxt:
                        groups(nxt, phase+1, origin, cap+1)

        groups(g[v] & earlier, 0, v, 1)
        check(endpoints == comp[v], "first terminals")
    stats.update(dict(graphs=1, high=len(ch), low=len(cl), dense=len(ac),
                      again=len(az), paid=len(y), contacts=sum(map(len, comp))))
    return comp


def replay(g, units, stats, skip=False):
    """Budget split, then a real recursive pebbling, checked against raw edges."""
    parents = reverse(g)
    cells = []
    split = 0

    def divide(xs, budget):
        nonlocal split
        cross = 0
        inside = set(xs)
        edges = sum(len(g[v] & inside) for v in xs)
        for i, v in enumerate(xs, 1):
            cross += len(g[v] & inside)-len(parents[v] & inside)
            if cross > budget:
                l, r = xs[:i], xs[i:]
                ml, mr = (sum(len(g[x] & set(part)) for x in part) for part in (l, r))
                check(ml+mr+cross == edges, "split edges")
                split += 1
                for part, m in [(l, ml), (r, mr)]:
                    divide(part, budget*m/(ml+mr) if m else Fraction(0))
                return
        cells.append((xs, budget))

    divide(list(range(len(g))), Fraction(units))
    check(sum(cost for _, cost in cells) <= units, "budgets")
    home = {v: i for i, (xs, _) in enumerate(cells) for v in xs}
    peak = 0
    live = set()

    def request(target):
        nonlocal peak
        if target in live:
            return
        base = live.copy()
        xs, _ = cells[home[target]]
        for x in xs:
            if x not in live:
                pinned = live.copy()
                for y in sorted(parents[x]-pinned):
                    if not skip:
                        check(home[y] < home[x], "internal missing")
                        request(y)
                check(parents[x] <= live, "absent parent")
                live.add(x)
                peak = max(peak, len(live))
                stats["moves"] += 1
                live.intersection_update(pinned | {x})
            if x == target:
                break
            live.intersection_update(base | {v for v in live if any(
                w > x and home[w] == home[x] for w in g[v])})
        check(target in live, "return target")
        live.intersection_update(base | {target})

    for v in range(len(g)):
        live.clear()
        request(v)
    check(peak <= units+(max(map(len, parents), default=0)+2)*len(cells), "price")
    stats["splits"] += split


def graph_checks():
    stats = Counter()
    options = [tuple(s for k in range(min(v, 2)+1) for s in combinations(range(v), k))
               for v in range(5)]
    for rows in product(*options):
        g = reverse([set(row) for row in rows])
        replay(g, 1, stats)
        decompose(g, 1, 3, 1, 1, stats)
    rng = Random(5005)
    for n in [48, 84, 116]:
        for step in [0, 3, 9, 22]:
            g = [{i+1} if i+1 < n else set() for i in range(n)]
            if step:
                for v in range(step, n):
                    if rng.randrange(4):
                        g[v-rng.randint(2, step)].add(v)
            for a in [1, 2]:
                for h, k, j in [(200, 2, 1), (4, 12, 3), (19, 4, 1), (200, 200, 200)]:
                    comp = decompose(g, a, h, k, j, stats)
                    if n == 48:
                        replay(comp, 5, stats)
    chain = [{i+1} for i in range(17)]+[set()]
    reject("confinement", lambda: decompose(chain, 2, 30, 2, 2, Counter(), True))
    reject("absent parent", lambda: replay(chain, 0, Counter(), True))
    for key in ["high", "low", "dense", "again", "paid", "far", "contacts", "splits"]:
        check(stats[key] > 0, "no " + key)
    # Exact powers for f = s^4, b arbitrary. All factors are count upper envelopes.
    for s in range(1, 19):
        f = s**4
        cuts = s**6
        z = Fraction(cuts*f, s**9)
        check(z == s and z*f == s**5, "layers")
        check(cuts*s**2*f*s**9 == cuts*s**2*f*f*s**5 == s**21, "powers")
    print("graph", *[f"{k}={stats[k]}" for k in sorted(stats)])


def witness_checks():
    """A finite partial-injection game. Lines are indexed by hole sets."""
    m = 7
    holes = frozenset(range(m))
    labels, parents, roots = [], [], {}
    for i in range(m+1):
        for chosen in combinations(range(m), i):
            h = frozenset(chosen)

            def build(js):
                if len(js) > 1:
                    cut = len(js)//2
                    prev = [build(js[:cut]), build(js[cut:])]
                elif js:
                    prev = [roots[h-{js[0]}]]
                else:
                    prev = []
                a = {(r, j) for r in range(i) for j in holes-h}
                a.update((i, j) for j in holes-set(js))
                labels.append(a)
                parents.append(set(prev))
                return len(labels)-1

            roots[h] = build(chosen)
    root = roots[holes]
    nodes = set(range(len(parents)))
    counts = Counter()

    def hit(v, f):
        return any(f.get(p) == j for p, j in labels[v])

    def live(v, f):
        return sorted((p, j) for p, j in labels[v]
                      if f.get(p) == j or (p not in f and j not in f.values()))

    def read(f, atom):
        p, j = atom
        check(f.get(p) == j or (p not in f and j not in f.values()), "injection")
        return {**f, p: j}

    def extend(f):
        for k in range(3):
            for domain in combinations(sorted(set(range(m+1))-f.keys(), reverse=True), k):
                for image in permutations(sorted(holes-set(f.values())), k):
                    yield {**f, **dict(zip(domain, image, strict=True))}

    def choose(u, f, exclude=True):
        sub = sorted(walk(parents, {u}, nodes))
        pool = list(extend(f))
        maintained = f.copy()
        chosen = []
        for i in range(2):
            trials = [g for g in pool if not exclude or all(hit(w, g) for w, _ in chosen)]
            w, frozen = next((w, g) for w in sub for g in trials if not live(w, g))
            check(all(w != j for j, _ in chosen), "repeated sibling")
            check(not live(u, frozen) and f.items() <= frozen.items(), "inherited")
            check(all(live(x, frozen) for x in walk(parents, {w}, nodes) if x != w),
                  "earliest")
            check(all(hit(j, maintained) for j, _ in chosen), "maintained signs")
            temp = maintained.copy()
            for p in sorted(parents[w]):
                check(len(temp) <= len(f)+2 and live(p, temp), "cheap premise")
                temp = read(temp, live(p, temp)[0])
                counts["parent_reads"] += 1
            # In this toy the premise witnesses force an output or one new reading.
            if not hit(w, temp):
                check(len(parents[w]) <= 1, "two-premise implication")
                pigeon = next(p for p, j in live(w, temp) if p not in temp)
                for j in sorted(holes-set(temp.values())):
                    check(hit(w, read(temp, (pigeon, j))), "unary totality")
                temp = read(temp, (pigeon, min(holes-set(temp.values()))))
            witness = min(x for x in labels[w] if temp.get(x[0]) == x[1])
            maintained = read(maintained, witness)
            check(len(maintained) <= len(f)+i+1 and not live(u, maintained), "forget")
            chosen.append((w, frozen))
            counts["maintained"] += 1
        return chosen

    reject("repeated sibling", lambda: choose(root, {}, False))
    counts.clear()
    tasks = [(root, {}, [])]
    for _ in range(2):
        new = []
        for u, f, history in tasks:
            kids = choose(u, f)
            for i, (v, g) in enumerate(kids):
                new.append((v, g, history+[(i, kids[0][0])]))
        tasks = new
    for i, (_, f, _) in enumerate(tasks):
        compatible = [j for j, (_, _, path) in enumerate(tasks)
                      if all(hit(w, f) == bool(side) for side, w in path)]
        check(compatible == [i], "clip overlap")
    uses = {}
    for i, (u, f, path) in enumerate(tasks):
        reached = walk(parents, {u}, {w for w in nodes if not hit(w, f)})
        for v in reached:
            uses.setdefault(v, []).append(i)
    for v, leaf_ids in uses.items():
        for i in leaf_ids:
            tests, samples = [], []
            for j, (side, w) in enumerate(tasks[i][2]):
                opp = [l for l in leaf_ids if tasks[l][2][:j] == tasks[i][2][:j]
                       and tasks[l][2][j][0] == 1]
                if side == 0 and opp:
                    check(v != w and v in walk(parents, {w}, nodes), "strict")
                    tests.append(w)
                    samples.append(tasks[opp[0]][1])
            if tests:
                counts["triangles"] += 1
                counts["largest"] = max(counts["largest"], len(tests))
                samples.append(tasks[i][1])
                matrix = [[int(hit(w, f)) for f in samples] for w in tests]+[[1]*len(samples)]
                check(all(rank(matrix, p) == len(matrix) for p in (2, 3, 5)), "rank")
    check(counts["largest"] == 2, "two-level minor")

    # The actual search follows blocked edges, then stores the opposite hit.
    uses = {}
    paths = [(root, {}, [], [root])]
    for _ in range(4):
        new = []
        for u, f, forks, trail in paths:
            w = u
            while any(not live(x, f) for x in parents[w]):
                w = min(x for x in parents[w] if not live(x, f))
                trail = trail+[w]
            check(len(parents[w]) == 2, "fork")
            a, b = sorted(parents[w])
            x, y = live(a, f)[0], live(b, f)[0]
            check(x in labels[a]-labels[w] and y in labels[b]-labels[w], "dropped")
            for child, loss, other in [(a, x, y), (b, y, x)]:
                nxt = read(f, other)
                check(loss[0] in nxt and nxt[loss[0]] != loss[1], "opposite score")
                check(all(not live(v, nxt) for v in trail+[child]), "blocked trail")
                new.append((child, nxt, forks+[(child, loss)], trail+[child]))
                counts["fork_reads"] += 1
        paths = new
    for i, (u, f, _, _) in enumerate(paths):
        for v in walk(parents, {u}, {w for w in nodes if not hit(w, f)}):
            uses.setdefault(v, []).append(i)
    for v, ids in uses.items():
        for i in ids:
            path = paths[i][2]
            losses = []
            for h, (child, loss) in enumerate(path):
                opp = [j for j in ids if paths[j][2][:h] == path[:h]
                       and paths[j][2][h][0] != child]
                if opp:
                    check(loss not in labels[v] and hit(child, paths[opp[0]][1]),
                          "loss on path")
                    losses.append(loss[0])
            check(len(set(losses)) == len(losses), "same pigeon reread")
            counts["losses"] += len(losses)
    check(counts["losses"], "no shared forks")

    def together(first, second, pretend=False):
        joint = set(uses[first]) & set(uses[second])
        mass = Fraction(0)
        for i in sorted(joint):
            path = paths[i][2]
            branching = 0
            for h, (child, loss) in enumerate(path):
                swap = [j for j in joint if paths[j][2][:h] == path[:h]
                        and paths[j][2][h][0] != child]
                if swap or pretend:
                    check(bool(swap) and loss not in labels[first] | labels[second],
                          "phantom deviation")
                    check(all(hit(child, paths[j][1]) for j in swap), "opposite hit")
                    branching += 1
            mass += Fraction(1, 2**branching)
        check(mass == int(bool(joint)), "pruned mass")
        return len(joint)
    sample = sorted(uses)[:125]
    for v, w in combinations(sample, 2):
        counts["joint"] += together(v, w)
    check(counts["joint"] > 0, "joint coverage")
    fixed = next(v for v in uses if len(uses[v]) < len(paths))
    reject("phantom deviation", lambda: together(fixed, fixed, True))
    # True opposite witness Y=1 forces X+Y != 0, but permits values 1 AND 2.
    def paired(store_both):
        cube = [(x, y) for x, y in product(range(2), repeat=2) if y]
        old = [int(x+y) for x, y in cube]
        check(0 not in old, "blocked first")
        if store_both:
            cube = [(x, y) for x, y in cube if x+y == old[0]]
        check(len({x+y for x, y in cube}) == 1, "lost paired reading")
    paired(True)
    reject("lost paired reading", lambda: paired(False))
    # Private singleton at the deletion edge. The only live premise is hit.
    def decoy(drop_hit):
        scores = {0: 0, 1: 1}
        lines = [{0, 1}, {1}]
        allowed = {v for v, names in enumerate(lines) if drop_hit or
                   not any(scores[x] == 0 for x in names)}
        viewed = walk([set(), {0}], {1}, allowed)
        check(set(viewed) == {1} and all(scores[x] != 0 for x in lines[1]), "decoy")
    decoy(False)
    reject("decoy", lambda: decoy(True))
    print("cuts", f"lines={len(nodes)}", *[f"{k}={counts[k]}" for k in sorted(counts)])


def boundary(edges, z, n):
    b = [0]*n
    for (u, v), x in zip(edges, z, strict=True):
        b[u] += x
        b[v] -= x
    return tuple(x % 5 for x in b)


def balance(edges, z, n, target):
    """Solve for unspecified edges, leaving all prescribed labels unchanged."""
    z = list(z)
    forest = list(range(n))

    def find(i):
        while forest[i] != i:
            i = forest[i]
        return i
    pending = set()
    for i, (u, v) in enumerate(edges):
        if z[i] is None:
            z[i] = 0
            if find(u) != find(v):
                pending.add(i)
                forest[find(u)] = find(v)
    while pending:
        degree = Counter(x for i in pending for x in edges[i])
        u = min(x for x in degree if degree[x] == 1)
        i = next(i for i in pending if u in edges[i])
        z[i] = ((1 if edges[i][0] == u else -1)
                *(target[u]-boundary(edges, z, n)[u])) % 5
        pending.remove(i)
    check(boundary(edges, z, n) == target, "unbalanced")
    return tuple(z)


def add_path(edges, z, path, delta=1):
    index = {frozenset(e): i for i, e in enumerate(edges)}
    ans = list(z)
    for a, b in zip(path, path[1:]):
        i = index[frozenset((a, b))]
        ans[i] = (ans[i]+(delta if edges[i][0] == a else -delta)) % 5
    return tuple(ans)


def mask(z):
    return tuple(int(x == 1) for x in z)


def prefixes(z, mod):
    result = [0]
    for bit in mask(z):
        result.append((result[-1]+bit) % mod)
    return result


def mobile_checks():
    n = 12
    base = list(combinations(range(4), 2))
    raw = [(u+4*i, v+4*i) for i in range(3) for u, v in base]
    raw += [(j+4*i, j+4*l) for j in range(4) for i, l in combinations(range(3), 2)]
    zero = (0,)*n
    rng = Random(17)
    counts = Counter()

    def mobile(edges, mutate=False):
        where = {frozenset(e): i for i, e in enumerate(edges)}
        root = [None]*len(edges)

        def options(u, v):
            i = where[frozenset((u, v))]
            sign = 1 if edges[i] == (u, v) else -1
            return i, [x for x in range(5) if x != 1 and (x+sign) % 5 != 1]

        for u, v in base:
            i, ok = options(u, v)
            root[i] = rng.choice(ok) if u == 0 else rng.randrange(5)
        if mutate:
            root[where[frozenset((0, 1))]] = 0
        for u in range(4):
            i, first = options(u, u+4)
            j, second = options(u, u+8)
            for x, y in product(first, second):
                root[i], root[j] = x, y
                if boundary(edges, [b or 0 for b in root], n)[u] == 0:
                    break
            else:
                raise Rejected("three plus three")
        start = balance(edges, root, n, zero)
        for site in range(n):
            u = site % 4
            path = [0]+([u] if u else [])+([site] if site != u else [])
            z = add_path(edges, start, path)
            target = tuple(((i == 0)-(i == site)) % 5 for i in range(n))
            check(boundary(edges, z, n) == target, "wrong defect")
            for p in [2, 3, 6]:
                a, b = prefixes(start, p), prefixes(z, p)
                check(a == b, "prefix changed")
                check([(r-l) % p for l, r in zip(b, b[1:])] == list(mask(z)), "difference")
                for l, r, bit in zip(b, b[1:], mask(z)):
                    for j in range(p):
                        x, y, q = l == j, r == j, l == (j-1) % p
                        check((bit or x or not y) and (bit or not x or y)
                              and (not bit or not y or q) and (not bit or y or not q),
                              "signed recurrence")
                        counts["clauses"] += 4
            counts["sites"] += 1

    for _ in range(64):
        mobile([(v, u) if rng.randrange(2) else (u, v) for u, v in raw])
    good = counts.copy()
    reject("prefix changed", lambda: mobile(raw, True))
    counts = good

    def repair(skip=False):
        # Two vertex-disjoint rectangles in K4 square K3. The first changes a
        # path label. An independently enumerable circulation on the other
        # restores F even after the second move.
        patch = [0, 1, 5, 4, 0]
        reserve = [2, 3, 7, 6, 2]
        i, j = raw.index((0, 1)), raw.index((2, 3))
        empty = (0,)*len(raw)

        def frozen(z):
            score = int(z[i] == 3)-int(z[j] == 3)
            return (score % 6, (score+int(z[i] == 1)) % 6)
        changed = add_path(raw, empty, patch, 3)
        installed = next(y for y in (add_path(raw, changed, reserve, q) for q in range(5))
                         if frozen(y) == frozen(empty))
        check(boundary(raw, installed, n) == zero and installed[i] == 3, "installation")
        moved = add_path(raw, installed, [0, 1])
        check(mask(installed) == mask(moved) and frozen(moved) != frozen(installed), "drift")
        for p in (2, 3, 6):
            for length in range(len(raw)+1):
                possible = [add_path(raw, moved, reserve, q) for q in (range(1) if skip else range(5))]
                ok = [y for y in possible if frozen(y) == frozen(installed) and
                      prefixes(y, p)[length] == prefixes(installed, p)[length]]
                check(ok, "unrestored reading")
                check(boundary(raw, ok[0], n) == (1, 4)+(0,)*10, "repaired boundary")
                counts["repairs"] += 1
    repair()
    reject("unrestored reading", lambda: repair(True))

    def sparse(p, only_inputs=False):
        # Two normalized coordinates per edge, distinguishing labels 1 and 3.
        # A cancellation can become sparse only after quotienting.
        rows = [(1, 1, 1, 1, 0, 1, 0, 0), (0, 1, 0, 1, 0, 0, 0, 0),
                (0, 0, 0, 0, 0, 0, 0, 1)]
        span = [tuple(sum(a*x for a, x in zip(coeff, col, strict=True)) % p
                      for col in zip(*rows, strict=True))
                for coeff in product(range(p), repeat=3)]
        supports = []
        for quotient in [False, True]:
            def project(u):
                return tuple(0 if quotient and i % 2 == 0 else x for i, x in enumerate(u))

            def supp(u):
                return {i//2 for i, x in enumerate(u) if x}
            basis = []
            for v in rows if only_inputs else span:
                r = project(v)
                if len(supp(r)) <= 1 and rank(basis+[r], p) > len(basis):
                    basis.append(r)
            exc = set().union(*(supp(r) for r in basis))
            for v in span:
                u = project(v)
                if len(supp(u)) <= 1:
                    check(supp(u) <= exc, "sparse cancellation")
                    counts["sparse"] += 1
            supports.append(exc)
        check(supports == [{3}, {2, 3}], "quotient adds site")
    for p in (2, 3):
        sparse(p)
    good = counts.copy()
    reject("sparse cancellation", lambda: sparse(3, True))
    counts = good
    print("prefix", *[f"{k}={counts[k]}" for k in sorted(counts)])


def restriction_checks():
    # Four cycles linked by bridges. For this small test independence of
    # chosen residual supports is checked by enumerating the full flow space.
    edges = [(3*i+j, 3*i+(j+1) % 3) for i in range(4) for j in range(3)]
    edges += [(3*i, 3*i+3) for i in range(3)]
    flows = [tuple(x for x in xs for _ in range(3))+(0, 0, 0)
             for xs in product(range(5), repeat=4)]
    check(len(flows) == 5**(len(edges)-12+1) and
          all(not any(boundary(edges, z, 12)) for z in flows), "full flow bank")
    stats = Counter()

    def factor(indices):
        joint = Counter(tuple(z[i] for i in indices) for z in flows)
        marginal = [set(z[i] for z in flows) for i in indices]
        check(set(joint) == set(product(*marginal)) and len(set(joint.values())) == 1,
              "dependent supports")
    factor([0, 3, 6, 9])
    reject("dependent supports", lambda: factor([0, 1]))
    # Exact averaging over successful support deletions and uniform labels.
    # Each selected support has its own three pattern coins.
    for t in range(1, 5):
        fail = Fraction()
        for fixed in product((0, 1), repeat=t):
            r = sum(fixed)
            weight = Fraction(7**(t-r), 8**t)
            bad = sum(all(not fixed[i] or z[3*i] != 1 for i in range(t)) for z in flows)
            fail += weight*Fraction(bad, len(flows))
            stats["patterns"] += 1
        check(fail == Fraction(39, 40)**t, "failure product")

    # Predicates are written as (support, predicate of support labels).
    tests = [((0, j), lambda a, b: (int(a == 1)+int(b == 2)) % 6 == 2)
             for j in (3, 6, 9)]
    tests += [((0, 12), lambda a, b: a == 0 and b == 2)]  # impossible bridge
    tests += [((0, 1), lambda a, b: a == 4 and b == 1)]  # impossible cycle

    def evaluate(z):
        return any(fn(*(z[i] for i in js)) for js, fn in tests)

    def make(known):
        residual = []
        for js, fn in tests:
            left = tuple(j for j in js if j not in known)
            cells = {tuple(z[j] for j in left) for z in flows if
                     fn(*(known[j] if j in known else z[j] for j in js))}
            if not cells:
                stats["impossible"] += 1
                continue
            if not left:
                return ("true",)
            residual.append((left, cells))
        if not residual:
            return ("false",)
        packing, used = [], set()
        for js, values in residual:
            if not used.intersection(j//3 for j in js):
                packing.append((js, values))
                used.update(j//3 for j in js)
        if len(packing) >= 3:
            return ("provisional", packing)
        coords = sorted({j for js, _ in residual for j in js if j//3 in used})
        # Any hitting set works. Here a single common coordinate suffices.
        if all(0 in js for js, _ in residual):
            coords = [0]
        check(coords and not set(coords) & known.keys(), "new readings")
        return ("node", coords, {t: make({**known, **dict(zip(coords, t, strict=True))})
                                 for t in product(range(5), repeat=len(coords))})

    tree = make({})
    check(tree[0] == "node" and tree[2][(1,)][0] == "provisional", "test tree")

    def verify(blind=False):
        for fixed in [set(), {3}, {6, 9}, {3, 6, 9}]:
            for answers in product(range(5), repeat=len(fixed)):
                held = dict(zip(sorted(fixed), answers, strict=True))
                bank = [z for z in flows if all(z[i] == value for i, value in held.items())]
                for z in bank:
                    node = tree
                    while node[0] == "node":
                        node = node[2][tuple(z[j] for j in node[1])]
                    if node[0] == "provisional":
                        certified = any(set(js) <= fixed and tuple(z[i] for i in js) in cells
                                        for js, cells in node[1])
                        if not certified and not blind:
                            stats["excluded"] += 1
                            continue
                        stats["provisional"] += 1
                    check((node[0] != "false") == evaluate(z), "uncertified true")
                    stats["decisions"] += 1
    verify()
    good = stats.copy()
    reject("uncertified true", lambda: verify(True))
    stats = good

    # Dyadic path charge: actually remove a different set of names at each
    # step, choose a persistent witness and count its mass, including floors.
    def charge(carry=True):
        for z in [1, 2, 4, 8]:
            w, c0 = 1 << 16, 3
            m = w//(8*z*z)
            names = set(range(m))
            path = []
            for _ in range(1+m//(2*c0)):
                path.append(names.copy())
                names.difference_update(sorted(names)[:c0 if carry else m])
            common = set.intersection(*path)
            check(2*len(common) >= m, "lost mass")
            hit = min(common)
            paid = sum(len(line)*z**5 for line in path if hit in line)
            check(paid*256*c0 >= w*w*z, "dyadic charge")
            stats["buckets"] += 1
    charge()
    reject("lost mass", lambda: charge(False))
    print("restriction", *[f"{k}={stats[k]}" for k in sorted(stats)])


def marked_checks():
    # Fully inspect two-premise marked steps on a Boolean cube. A replay
    # retains one genuine score per live result, with fresh choices on reuse.
    cube = list(product(range(2), repeat=8))
    scores = {z: (sum((i+1)*x for i, x in enumerate(z)) % 6,
                  sum((2*i+3)*x for i, x in enumerate(z)) % 6,
                  sum((4*i+2)*x for i, x in enumerate(z)) % 6) for z in cube}
    check(len({s[0] for s in scores.values()}) == 6, "residue diversity")

    def run(bad_table=False):
        moves = 0
        for a in range(6):
            for b in range(6):
                # A and B are the pivot disjuncts, !A and !B are contexts.
                # Supply A v !A and B v !B by Boolean alternatives.
                out = (2*a+4*b+int(bad_table)) % 6
                # Instead of assuming the displayed coefficient formula,
                # verify it against all original bit assignments.
                for x, y, total in scores.values():
                    check(x != a or y != b or total == out, "marked table")
                for seed in [0, 1, 3, 17]:
                    bank = {}
                    held = {}

                    def read(index, start):
                        if index not in bank:
                            choices = [s[index] for s in scores.values()
                                       if all(s[i] == x for i, x in bank.items())]
                            check(choices, "infeasible answers")
                            bank[index] = choices[start % len(choices)]
                        return bank[index]

                    def retain():
                        for key in set(bank)-{v[0] for v in held.values()}:
                            del bank[key]
                        check(all(bank[i] == x for i, x in held.values()), "retention")
                    for replay_id in range(2):
                        for p in range(2):
                            value = read(p, seed+replay_id+2*p)
                            held[p] = (p, value)
                        x, y = bank[0], bank[1]
                        if x != a or y != b:
                            key = 0 if x != a else 1
                        else:
                            check(read(2, seed) == out, "joint output")
                            key = 2
                        held[2] = (key, bank[key])
                        del held[0], held[1]
                        retain()
                        check(len(bank) == 1, "one witness")
                        del held[2]
                        retain()
                        check(not bank, "forget all")
                        moves += 3
        return moves
    print("marked", f"cube={len(cube)} moves={run()}")
    reject("marked table", lambda: run(True))


def decoy_checks():
    # Jointly independent keys. Enumerate the union bound and extract actual
    # short blocking lists for different first failures, including a source.
    r = 5
    lines = [{i: {0} for i in range(r)}, {i: {1} for i in range(r)},
             {0: {0}, 1: {1}}, {2: {1}}, {}]
    pred = [(), (), (0, 1), (0, 2), (2, 3)]

    def hits(i, f):
        return [j for j, table in lines[i].items() if f.get(j) in table]

    def freeze(f, omit=False):
        w = next(i for i in range(len(lines)) if not hits(i, f))
        kept = {j: f[j] for j in lines[w]}
        for parent in pred[w]:
            if not omit:
                j = hits(parent, f)[0]
                kept[j] = f[j]
        check(all(hits(i, kept) for i in pred[w]), "unhit parent")
        check(len(kept) <= r+2 and not hits(w, kept) and lines[w].keys() <= kept.keys(),
              "blocking list")
        return w
    bad = Counter()
    targets = Counter()
    for values in product(range(6), repeat=r):
        f = dict(enumerate(values))
        for i in range(2):
            if not hits(i, f):
                bad[i] += 1
        targets[freeze(f)] += 1
    check(set(targets) == set(range(len(lines))) and
          bad == Counter({0: 5**r, 1: 5**r}), "independent keys")
    check(sum(targets[i] for i in (2, 3, 4)) >= 6**r-2*5**r > 0, "union bound")
    reject("unhit parent", lambda: freeze(dict(enumerate((2, 3, 0, 1, 4))), True))
    print("independent", f"assignments={sum(targets.values())} first={[targets[i] for i in range(len(lines))]}")


def main():
    graph_checks()
    witness_checks()
    marked_checks()
    decoy_checks()
    mobile_checks()
    restriction_checks()
    check(len(set(mutants)) == len(mutants) == 14, "mutation total")
    print(f"PASS seam 50S mutants={len(mutants)}")


if __name__ == "__main__":
    main()
