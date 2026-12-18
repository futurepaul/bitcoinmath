"""Small exact stress tests for Seam 49S. No asymptotic claim is inferred by sampling."""
from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product, permutations


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def rank(rows, p):
    basis = {}
    for row in rows:
        r = [x % p for x in row]
        for i in range(len(r)):
            x = r[i]
            if x:
                if i not in basis:
                    basis[i] = [y * pow(x, -1, p) % p for y in r]
                    break
                r = [(a - x*b) % p for a, b in zip(r, basis[i], strict=True)]
    return len(basis)


def price(parents):
    """All single targets, by configuration BFS without slides."""
    masks = [sum(1 << i for i in row) for row in parents]
    goal = (1 << len(masks)) - 1
    for cap in range(1, len(masks)+1):
        queue, seen, attained = deque([0]), {0}, 0
        while queue:
            x = queue.popleft()
            attained |= x
            if attained == goal:
                return cap
            for i, need in enumerate(masks):
                if x >> i & 1 or (x.bit_count() < cap and x & need == need):
                    y = x ^ (1 << i)
                    if y not in seen:
                        queue.append(y)
                        seen.add(y)
    raise AssertionError("unattainable")


def reach(graph, starts, allowed, stop=()):
    dist = dict.fromkeys(starts, 0)
    queue = deque(starts)
    while queue:
        v = queue.popleft()
        if v in stop and dist[v]:
            continue
        for u in graph[v]:
            if u in allowed and u not in dist:
                dist[u] = dist[v]+1
                queue.append(u)
    return dist


def verify_global(parents, future, area, bound, stats):
    if not area:
        return
    above = {x: set(reach(parents, [x], area)) for x in area}
    below = {x: set(reach(future, [x], area)) for x in area}
    check(max(map(len, below.values())) <= bound, "global confinement")
    w = (bound+3)//4
    key = {x: (len(above[x]).bit_length(), (len(below[x])-1)//w) for x in area}
    for x in sorted(area):
        cell = {y for y in above[x] if key[y] == key[x]}
        check(len(cell) <= 2*bound, "cell ancestry")
        for y in cell:
            check(len(below[y] & cell) <= w, "strip leak")
        layers = {y: ((len(above[y] & cell)-1)//w).bit_length() for y in cell}
        for y in cell:
            part = {z for z in above[y] & cell if layers[z] == layers[y]}
            check(len(part) <= 2*w, "second partition")
        stats["cell"] += 1
        stats["inner"] += max(layers.values()) > 0


def partition(parents, a, k, stats):
    all_v = set(range(len(parents)))
    future = [set() for _ in parents]
    for x, row in enumerate(parents):
        check(len(row) <= 2 and all(y < x for y in row), "graph")
        for y in row:
            future[y].add(x)
    dist = [reach(future, [x], all_v) for x in sorted(all_v)]
    bound = max(sum(d <= 5*a for d in row.values()) for row in dist)

    def ball(x, b):
        return {y for y, d in dist[x].items() if d <= b}

    def thin(x, start):
        count = Counter(dist[x].values())
        layer = min(range(start+1, start+a+1), key=lambda t: (count[t], t))
        check(a*count[layer] <= bound, "layer density")
        return {y for y, d in dist[x].items() if d == layer}

    # Longest paths for covering, shortest paths for layers.
    left, cuts, centers = all_v.copy(), set(), []
    while left:
        depth = {}
        for x in sorted(left, reverse=True):
            depth[x] = max((1+depth[y] for y in future[x] & left), default=0)
        if max(depth.values()) < a:
            break
        x = min(x for x in left if depth[x] >= a)
        centers.append(x)
        check(len(ball(x, a) & left) >= a+1, "packing")
        left -= ball(x, a)
        cuts |= thin(x, a)
    check(len(centers)*(a+1) <= len(all_v), "packing count")
    assigned, paid = set(), set()
    for x in sorted(all_v):
        new = (cuts-assigned) & ball(x, 2*a)
        if len(new) > k:
            assigned |= new
            paid |= thin(x, 2*a)
            stats["dense"] += 1
    dense = set(reach(future, assigned-paid, all_v-paid))
    verify_global(parents, future, dense, bound, stats)
    early = all_v-paid-dense
    remaining = cuts & early
    for x in all_v:
        check(len(ball(x, 2*a) & remaining) <= k, "unpaid density")
    regional = set(reach(future, early-cuts-left, early-cuts))
    verify_global(parents, future, regional, bound, stats)
    stats["cut"] += len(cuts)
    stats["paid"] += len(paid)
    stats["kept"] += len(remaining)
    incoming = {v: set() for v in remaining}
    for x in remaining:
        search = reach(future, [x], early, remaining)
        ends = (remaining & search.keys()) - {x}
        for y in ends:
            incoming[y].add(x)
        check(a*len(ends) <= k*(a+bound), "compressed fanout")
        far = {y for y in ends if search[y] > 2*a}
        stats["far"] += len(far)
        count = Counter(search.values())
        j = min(range(a+1, 2*a+1), key=lambda i: count[i])
        layer = {y for y, d in search.items() if d == j} - remaining
        found = set()
        for y in layer:
            out = set(reach(future, [y], early, remaining)) & remaining
            check(len(out) <= k, "far endpoint density")
            check(any(y in ball(u, 2*a) and out <= ball(u, 2*a) for u in centers),
                  "missing confining center")
            found |= out
        check(far <= found, "uncovered end")
        stats["compressed"] += len(ends)
    # Independent reverse search verifies the parent list for each actual replay.
    for y, row in incoming.items():
        need = (set(reach(parents, [y], early, remaining)) & remaining) - {y}
        check(need == row, "stopped replay")
        stats["merge"] += len(need) > 1
    stats["graphs"] += 1


def graph_checks():
    stats = Counter()
    choices = [[frozenset(c) for d in range(3) for c in combinations(range(i), d)]
               for i in range(5)]
    for g in product(*choices):
        p = price(g)
        for v in range(len(g)):
            smaller = [frozenset(i-(i > v) for i in row if i != v)
                       for j, row in enumerate(g) if j != v]
            check(p <= price(smaller)+2, "exceptional vertex")
            stats["delete"] += 1
        partition(g, 1, 2, stats)
    # Serial diamonds with an exact path count versus actual price.
    g = [set()]
    for _ in range(4):
        t = len(g)-1
        g.extend([{t}, {t}, {t+1, t+2}])
    paths = []
    for row in g:
        paths.append(sum(paths[j] for j in row) if row else 1)
    peak = price(g)
    check(peak == 3 and paths[-1] > len(g), "diamonds")
    # Deterministic shortcut chains, merging branches and grids.
    for salt in range(18):
        g = [set()]
        for i in range(1, 75):
            row = {i-1}
            if (i+salt) % 5 < 2:
                row.add((i*29+salt*41) % i)
            g.append(row)
        for a, k in ((2, 2), (3, 4), (4, 16)):
            partition(g, a, k, stats)
    for width in (4, 7, 9):
        g = [{j for j in (i-width if i >= width else -1, i-1 if i % width else -1)
              if j >= 0} for i in range(width*width)]
        for a in (1, 2, 3):
            partition(g, a, 4, stats)
    g = [set()] + [{i-1} for i in range(1, 130)]
    g.extend([{129} for _ in range(32)])
    layer = list(range(130, len(g)))
    while len(layer) > 1:
        start = len(g)
        g.extend([set(layer[i:i+2]) for i in range(0, len(layer), 2)])
        layer = list(range(start, len(g)))
    verify_global(g, [{j for j, row in enumerate(g) if i in row} for i in range(len(g))],
                  set(range(len(g))), len(g), stats)
    for label in ("paid", "far", "merge", "inner", "cut", "kept", "dense", "compressed"):
        check(stats[label] > 0, label)
    print("balls", " ".join(f"{k}={stats[k]}" for k in sorted(stats)),
          f"diamond_paths={paths[-1]} peak={peak}")



def cut_checks():
    """Finite partial-injection game, not an affine refutation."""
    m, height = 7, 2
    holes = frozenset(range(m))
    atoms, parents, roots = [], [], {}
    for k in range(m+1):
        for chosen in combinations(range(m), k):
            h = frozenset(chosen)

            def build(js):
                if len(js) > 1:
                    split = len(js)//2
                    pred = [build(js[:split]), build(js[split:])]
                elif js:
                    pred = [roots[h-{js[0]}]]
                else:
                    pred = []
                # Any earlier pigeon outside H, or the last outside J.
                names = {(i, j) for i in range(k) for j in holes-h}
                names.update((k, j) for j in holes-set(js))
                atoms.append(names)
                parents.append(pred)
                return len(atoms)-1

            roots[h] = build(chosen)
    root = roots[holes]
    check(not atoms[root] and root == len(atoms)-1, "false sink")
    # Check the unary step's collision argument and the binary union rule.
    for v, pred in enumerate(parents):
        if not pred:
            check(atoms[v] == {(0, h) for h in holes}, "totality")
        elif len(pred) == 1:
            for i, j in atoms[pred[0]] - atoms[v]:
                for h in holes-{j}:
                    check(any(a > i and b == h for a, b in atoms[v]), "collision")
        else:
            check(atoms[pred[0]] & atoms[pred[1]] == atoms[v], "binary intersection")
            x, y = [atoms[u]-atoms[v] for u in pred]
            check(all(i == l and j != r for i, j in x for l, r in y), "inconsistent pair")
    lists, counts = [], []
    for s in range(2*height+1):
        for domain in combinations(range(m+1), s):
            for image in permutations(range(m), s):
                lists.append(dict(zip(domain, image, strict=True)))
        counts.append(len(lists))
    total = (1 << len(lists))-1
    read, possible = {}, {}
    for i, j in sorted(set.union(*atoms)):
        have, live = (bytearray((len(lists)+7)//8) for _ in range(2))
        for l, f in enumerate(lists):
            if f.get(i) == j:
                have[l//8] |= 1 << (l % 8)
            elif i in f or j in f.values():
                continue
            live[l//8] |= 1 << (l % 8)
        read[i, j], possible[i, j] = int.from_bytes(have, "little"), int.from_bytes(live, "little")

    def mask(names, bank):
        answer = 0
        for atom in names:
            answer |= bank[atom]
        return answer

    hits = [mask(ns, read) for ns in atoms]
    dead = [total ^ mask(ns, possible) for ns in atoms]
    check(all(h & d == 0 for h, d in zip(hits, dead, strict=True)), "hit blocked")
    check(any((h | d) != total for h, d in zip(hits, dead, strict=True)), "weak clip")
    descendants = [set(reach(parents, [v], set(range(len(atoms))))) for v in range(len(atoms))]
    tasks = [(root, dead[root], total, [])]
    repeats = 0
    eligibility = []
    for level in range(1, height+1):
        new = []
        for u, witnesses, clip, history in tasks:
            bound = (1 << counts[2*level])-1
            for _ in range(2):
                w = next(x for x in sorted(descendants[u]) if dead[x] & witnesses & bound)
                check(w != u and all(not dead[x] & witnesses & bound for x in parents[w]),
                      "earliest pivot")
                support = witnesses & dead[w] & bound
                check(support and all(not support & dead[j] for j in descendants[w]-{w}),
                      "blocked earlier descendant")
                eligibility.append(support.bit_count())
                new.append((w, witnesses & dead[w], clip & ~hits[w], history+[w]))
                repeats += bool(witnesses & bound & dead[w])
                witnesses &= hits[w]
                clip &= hits[w]
        tasks = new
    use = {}
    for i, (w, witnesses, clip, hist) in enumerate(tasks):
        check(witnesses and witnesses & clip == witnesses, "task")
        check(all(not clip & other[2] for other in tasks[:i]), "clip overlap")
        f = (witnesses & -witnesses).bit_length()-1
        reachable = set(reach(parents, [w], {x for x, h in enumerate(hits) if not h >> f & 1}))
        for v in reachable:
            use.setdefault(v, []).append((i, f, hist))
    pairs, shared, losses, triangles = 0, 0, 0, 0
    for v, uses in use.items():
        if len(uses) < 2:
            continue
        shared += 1
        for (_, f, path), (_, g, later) in combinations(uses, 2):
            first = next(j for j in range(height) if path[j] != later[j])
            pivot = path[first]
            check(v != pivot and v in descendants[pivot], "strict ancestor")
            check(not hits[pivot] >> f & 1 and hits[pivot] >> g & 1, "profile")
            tri = [[int(not hits[u] >> q & 1) for q in (f, g)]
                   for u in (pivot, later[first])]
            check(all(rank(tri, p) == 2 for p in (2, 3, 5)), "pivot triangle")
            triangles += 1
            old = atoms[v].union(*(atoms[u] for u in path[:first]))
            check(any(read[a] >> g & 1 for a in atoms[pivot]-old), "lost name")
            losses += 1
            pairs += 1
    check(pairs and shared and repeats, "shared witnesses")
    print(f"cuts vertices={len(atoms)} lists={len(lists)} leaves={len(tasks)}",
          f"eligible={len(eligibility)} shared={shared} pairs={pairs} triangles={triangles}",
          f"losses={losses} repeats_without_exclusion={repeats}")



def padding_check():
    # A genuinely feasible CRT family on a Boolean cube, using disjoint unary
    # indicator blocks with coefficients 1,2,4 to realize each full residue.
    width = 5
    block = {sum(x*(1 << j) for j, x in enumerate(bits)) % 6
             for bits in product(range(2), repeat=3)}
    check(block == set(range(6)), "missing full reading")
    profiles = set()
    branches = 0
    eligible = set()
    for word in product(sorted(block), repeat=width):
        hits = [(v == 0, v != 0) for v in word]
        check(all(sum(pair) == 1 for pair in hits), "no surviving arm")
        profiles.add(tuple(hits))
        branches += 1
        # Search edges to a common earlier empty node. Its null mask
        # excludes both of the blocked arms from being earliest.
        truth = [False]
        graph = [set()]
        for pair in hits:
            prev = len(graph)-1
            graph.extend([{prev}, {prev}, {prev+1, prev+2}])
            truth.extend([*pair, False])
        for i, value in enumerate(truth):
            if not value and all(truth[v] for v in graph[i]):
                eligible.add(i)
    check(len(profiles) == 1 << width and eligible == {0}, "inflation")
    print(f"padding readings={branches} raw={len(profiles)} eligible_nodes={len(eligible)}")


def prism_checks():
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    tree = {0, 1, 3, 4, 6}
    chords = sorted(set(range(len(edges)))-tree)

    def boundary(word):
        b = [0]*6
        for (u, v), x in zip(edges, word, strict=True):
            b[u] += x
            b[v] -= x
        return tuple(x % 5 for x in b)

    def solve(target, vals):
        word = [0]*len(edges)
        for j, x in zip(chords, vals, strict=True):
            word[j] = x
        rest = tree.copy()
        while rest:
            deg = Counter(x for i in rest for x in edges[i])
            v = min(x for x in deg if deg[x] == 1)
            i = next(i for i in rest if v in edges[i])
            word[i] = ((1 if v == edges[i][0] else -1)*(target[v]-boundary(word)[v])) % 5
            rest.remove(i)
        check(boundary(word) == target, "tree balance")
        return tuple(word)

    def target(defect):
        return tuple(((i == 0)-(i == defect)) % 5 for i in range(6))

    zero = (0,)*6
    flows = {solve(zero, z) for z in product(range(5), repeat=len(chords))}
    check(len(chords) == 4, "prism rank")
    check(len(flows) == 5**(len(edges)-6+1) and all(boundary(z) == zero for z in flows),
          "circulation dimension")
    # Two unrelated dense one-hot scores, compared with independently split evaluations.
    tables = [[tuple(sha256(bytes([a, i, j])).digest()[0] % 6 for j in range(5))
               for i in range(len(edges))] for a in range(2)]
    for tab in tables:
        for p in (2, 3):
            check(sum(len({x % p for x in col}) > 1 for col in tab) >= 7, "density")
    shifts = [5, 2]
    signed = Counter()

    def scores(word, verify=False):
        bits = [int(x == j) for x in word for j in range(5)]
        values = []
        for a, tab in enumerate(tables):
            raw = shifts[a]+sum(col[x] for col, x in zip(tab, word, strict=True))
            coeffs = [c for col in tab for c in col]
            by_bits = shifts[a]+sum(x*y for x, y in zip(bits, coeffs, strict=True))
            check(raw == by_bits, "one-hot row")
            if verify:
                for p in (2, 3, 6):
                    total_sum = 0
                    # Walk from the empty multiset, constants included as true bits.
                    children = [1]*shifts[a]+[b for b, c in zip(bits, coeffs, strict=True)
                                              for _ in range(c)]
                    for bit in children:
                        new = (total_sum+bit) % p
                        for residue in range(p):
                            x = total_sum == residue
                            z = total_sum == (residue-1) % p
                            y = new == residue
                            checks = (bit or x or not y, bit or not x or y,
                                      not bit or not y or z, not bit or y or not z)
                            check(all(checks) and y == (z if bit else x), "recurrence clauses")
                            signed[p] += len(checks)
                        total_sum = new
                    check(total_sum == raw % p, "dense endpoint")
            parts = []
            for p in (2, 3):
                norm = shifts[a]+sum(col[0] for col in tab)
                for i, x in enumerate(word):
                    norm += (tab[i][x]-tab[i][0]) % p
                parts.append(norm % p)
            check((3*parts[0]+4*parts[1]) % 6 == raw % 6, "CRT shift")
            values.append(raw % 6)
        return tuple(values)

    changes, sizes, witnesses = [], [], 0
    for defect in (2, 4, 5):
        base = solve(target(defect), (1, 2, 3, 4))
        check(any(base) and any(boundary(base)) and any(scores(base)), "nonzero baseline")
        vals = set()
        words = set()
        for delta in flows:
            word = tuple((x+y) % 5 for x, y in zip(base, delta, strict=True))
            words.add(word)
            check(boundary(word) == target(defect), "defect drift")
            vals.add(scores(word, defect == 2))
        check(len(words) == len(flows) and len(vals) > 20, "translated space")
        sizes.append(len(vals))
        changes.append({((x-scores(base)[0]) % 6, (y-scores(base)[1]) % 6) for x, y in vals})
        witnesses += len(words)
    check(set(signed) == {2, 3, 6} and min(signed.values()) > len(flows), "all moduli")
    for first, second in permutations(changes, 2):
        both = {((x+u) % 6, (y+v) % 6) for x, y in first for u, v in second}
        check(both == set(product(range(6), repeat=2)), "paired prism coverage")
    # Attach a pendant site 6 with frozen edge oriented 6 -> 0.
    # The outside defect forces that edge to -1, every inside defect forces zero.
    off = solve(zero, (4, 2, 1, 3))
    bad = []
    for defect in range(7):
        for bridge in range(5):
            b = list(boundary(off))+[bridge]
            b[0] = (b[0]-bridge) % 5
            if all(b[i] == ((i == 0)-(i == defect)) % 5 for i in range(7)):
                bad.append((defect, bridge))
    check((6, 4) in bad and any(d < 6 for d, _ in bad), "bridge feasibility")
    locks = set()
    for flow in flows:
        inside = tuple((x+y) % 5 for x, y in zip(flow, off, strict=True))
        b = list(boundary(inside))+[4]
        b[0] = (b[0]-4) % 5
        locks.update(d for d in range(7)
                     if all(b[i] == ((i == 0)-(i == d)) % 5 for i in range(7)))
    check(locks == {6}, "off-component lock")
    print(f"prism flows={len(flows)} witnesses={witnesses} joint={','.join(map(str, sizes))}",
          f"signed={sum(signed.values())} fields={len(signed)} bridge_cases={len(bad)}")


def traps():
    false_six = (2, 3)
    check(not any(x % 6 == 0 for x in false_six)
          and all(any(x % p == 0 for x in false_six) for p in (2, 3)), "split shift")
    mismatch = 0
    for table in range(1 << 6):
        for x, y in product(range(6), repeat=2):
            both = any(table >> z & 1 for z in (x, y))
            split = all(any(table >> j & 1 and (z-j) % p == 0
                            for j in range(6) for z in (x, y)) for p in (2, 3))
            mismatch += both != split
            check(not both or split, "projection direction")
    # All forbidden tuples on a charged three-cycle. Every labeling violates a clause.
    clauses = [(i, x, y) for i in range(3) for x, y in product(range(5), repeat=2)
               if (y-x) % 5 != (i == 0)]
    tested, unique = 0, set()
    for z in product(range(5), repeat=3):
        failed = {(i, x, y) for i, x, y in clauses if ((z[i-1] != x)+(z[i] != y)) % 6 == 0}
        check(failed, "whole-line tautology")
        if len(failed) == 1:
            unique.update(failed)
        tested += 1
    check(mismatch > 0 and len(unique) == 3*5, "trap controls")
    print(f"traps split_errors={mismatch} triangle={tested} clauses={len(clauses)}",
          f"sole_violations={len(unique)}")



def common_remainder():
    # Column types with integer multiplicities. T is already removed.
    # Type 0 has a pure F exception, types 1 and 2 have one mixed relation each.
    weights = (1, 1, 1, 128, 128, 128)
    block = (0, 1, 2, 0, 1, 2)
    gens = [(1, 1, 1), (1, 2, 1), (1, 1, 2)]
    primes = (2, 3)
    rows, frozen = {}, {}
    distances, tested = [], 0
    for p in primes:
        rows[p] = [tuple(vec[b] % p for b in block) for vec in gens]
        check(rank(rows[p], p) == len(gens), "rank at both primes")
        frozen[p] = [tuple(int(i == 0) for i in range(len(block))),
                     tuple((x+(i == p-1)) % p for i, x in enumerate(rows[p][0]))]
        for coeff in product(range(p), repeat=len(gens)):
            if any(coeff):
                support = [i for i in range(len(block))
                           if sum(x*r[i] for x, r in zip(coeff, rows[p], strict=True)) % p]
                distances.append(sum(weights[i] for i in support))
    check(min(distances) > 2*2*(2+2)*(2*2+1)+4*2*2, "distance slack")
    groups = [{2: [a], 3: [b]} for a, b in product(range(len(gens)), repeat=2)]
    groups.extend([{2: [], 3: []}, {2: [0], 3: []}, {2: [], 3: [0]}])

    def dim(data, js, p):
        return rank([[row[j] for j in sorted(js)] for row in data], p)

    def defects(group, js):
        nonlocal tested
        data = {p: frozen[p]+[rows[p][r] for r in group[p]] for p in primes}
        for length in range(1, len(js)+1):
            for lost in combinations(sorted(js), length):
                tested += 1
                cost = sum(weights[j] for j in lost)
                rest = js-set(lost)
                drop = sum(dim(data[p], js, p)-dim(data[p], rest, p) for p in primes)
                if cost < 2*drop:
                    pure = sum(dim(frozen[p], js, p)-dim(frozen[p], rest, p) for p in primes)
                    yield (set(lost), 2*pure >= drop)

    outcomes = set()
    counts = Counter()
    for order in (groups, groups[::-1], groups[3:]+groups[:3]):
        free = set(range(len(block)))
        steps = Counter()
        while True:
            choice = min((x for g in order for x in defects(g, free)),
                         key=lambda item: sum(weights[i] for i in item[0]), default=None)
            if choice is None:
                break
            lost, pure = choice
            steps["pure" if pure else "recorded"] += 1
            free -= lost
        check(steps["pure"] and 0 < steps["recorded"] <= 2*len(frozen[2]), "both deletions")
        check(all(not list(defects(g, free)) for g in groups), "simultaneous spread")
        check(all(any(list(defects(g, free | {j})) for g in groups)
                  for j in set(range(len(block)))-free), "essential deletions")
        counts.update(steps)
        outcomes.add(tuple(sorted(free)))
    check(len(outcomes) == 1 and all(weights[j] > 1 for j in next(iter(outcomes))),
          "unexpected common remainder")
    # Compare elimination against independent enumeration of all linear images.
    for p in primes:
        family = frozen[p]+rows[p]
        for length in range(1, len(block)+1):
            for js in combinations(range(len(block)), length):
                images = {tuple(sum(c*row[i] for c, row in zip(combo, family, strict=True)) % p
                                for i in js) for combo in product(range(p), repeat=len(family))}
                check(p**dim(family, js, p) == len(images), "projected rank")
    print(f"closure groups={len(groups)} tests={tested} distance={min(distances)}",
          f"pure={counts['pure']} recorded={counts['recorded']}")


def powers():
    # Variables here are exponents of log B in the pebbling estimate.
    gain = Fraction(1, 12)
    k, j = Fraction(1, 4), Fraction(1, 2)
    tight = 0
    for i in range(25):
        f = Fraction(i, 288)
        cuts = 2*f
        exceptions = cuts+f-k
        edges = cuts+f+k
        costs = (exceptions, edges-j, edges+j-1)
        check(max(costs) <= 0 and len(set(costs)) == 1, "replay exponents")
        tight += sum(x == 0 for x in costs)
        check((max(costs) == 0) == (f == gain), "boundary")
    check(2*gain < 1 and 2-gain == Fraction(23, 12), "normalization")
    stats = Counter()
    for h in range(2, 9):
        for m, d in product(range(24), repeat=2):
            if m+3*d >= 24 or d > m:
                continue
            u, v = Fraction(m, 24), Fraction(d, 24)
            x = (1-u)/(3*h)
            y = ((1-u)/3-v)/(h-1)
            power = min(x, y)
            check(power > 0 and max(h*power, v+(h-1)*power) == (1-u)/3, "operator power")
            check(max(1-7*h, 2-7*(h-1)) < Fraction(-7, 2), "operator log")
            check(3*(h+1)+Fraction(21, 2) < 3*h+14 and u+v < 1, "higher cap")
            stats["first" if x < y else "second" if x > y else "ties"] += 1
    check(tight and all(stats[key] for key in ("first", "second", "ties")), "branch coverage")
    print(f"powers tight={tight} first={stats['first']} second={stats['second']} ties={stats['ties']}")


if __name__ == "__main__":
    graph_checks()
    cut_checks()
    padding_check()
    prism_checks()
    common_remainder()
    traps()
    powers()
    print("PASS seam 49S")
