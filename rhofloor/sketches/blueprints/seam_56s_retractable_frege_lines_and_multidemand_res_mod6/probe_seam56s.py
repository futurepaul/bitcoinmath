"""Seam 56S. Exact standalone audits. Replay fixtures adapted from 55S."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod


def check(ok, tag):
    if not ok:
        raise RuntimeError(tag)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def certificate(rows, point, prices, mutation):
    check(len(prices) == len(rows) and min(prices) >= 0, "prices")
    for row in rows:
        check(dot(row[:-1], point) <= row[-1], "feasible")
    target = (1,) + (0,) * (len(point) - 1) + (point[0],)
    weights = list(prices)
    weights[0] += (mutation == "dual")
    check(tuple(dot(weights, v) for v in zip(*rows, strict=True)) == target, "dual")


def sampling(mutation=""):
    # A hit can make a later candidate outside the selected OR impossible,
    # or kill one of its live members. Draw even the skipped coins.
    J = 5
    weights = (1, 2, 1, 4, 6, 1)
    chances = tuple(min(Q(w, J), 1) for w in weights)
    states = 0
    for mask in range(1, 64):
        dist = Counter()
        expected = 0
        for coins in product((0, 1), repeat=6):
            probability = prod(p if b else 1-p for b, p in zip(coins, chances))
            alive = set(range(6))
            hit = False
            seen = spent = 0
            for i, (b, p) in enumerate(zip(coins, chances)):
                if i not in alive:
                    continue
                if mask >> i & 1 and not hit:
                    seen += weights[i]
                    mult = Q(1, 1-p) if p != 1 else 1
                    used = mult * (2 if mutation == "hazard" else 1)
                    check((1-p)*used == int(p < 1), "sampling hazard")
                    check((1-p)*Q(J,J-1)**weights[i] <= 1, "OR potential")
                if b:
                    spent += weights[i]
                    hit |= bool(mask >> i & 1)
                    alive.discard((i*3+1) % 6)
            mass = 0 if hit else sum(weights[i] for i in alive if mask >> i & 1)
            check(mass <= seen, "adaptive mass")
            dist[mass] += probability
            expected += spent*probability
            states += 1
        check(sum(dist.values()) == 1 and expected <= Q(dot(weights, weights), J),
              "sampling cost")
        for r in range(1, sum(weights)+1):
            check(sum(v for k, v in dist.items() if k >= r) <= Q(J-1, J)**r,
                  "sampling tail")
        check(sum(k*k*v for k, v in dist.items()) <= 2*J*J, "moment")
    for k in range(1, 10):
        exact = sum(prod(Q(1 if b else J-1, J) for b in coins)
                    for coins in product((0, 1), repeat=k) if not any(coins))
        check(exact == Q(J-1, J)**k, "sharp OR")
    return states


def signed(q, old, new, bit, mutation):
    check((new-old) % q == bit, "append")
    for j in range(q):
        x, z, y = old == j, old == (j-1) % q, new == j
        if mutation == "clause":
            y = not y
        check(all((bit or x or not y, bit or not x or y, not bit or not y or z,
                   not bit or y or not z, y == ((not bit and x) or (bit and z)))),
              "signed cells")


def forest(mutation=""):
    # Two squares. Last edge closes a cycle. A repeated coordinate
    # tests exact wrap. The second anchor is chosen away from empty.
    # A lone crossing cannot borrow the old support from a parallel edge.
    # At threshold one the second coordinate is the only paid edit.
    saved = {1}
    if mutation != "cross":
        saved.add(0)
    for x,y in product((0,1), repeat=2):
        if any((x,y)[j] for j in saved):
            continue
        check((0-x) % 3 == y, "cross read")
    cases = zeros = offsets = falls = 0
    for q, separate in product((2, 3, 6), range(2)):
        start = (1, 2, 3) if separate else (0, 0, 0)
        nodes = [start]
        edges = []
        for i, j in [(0, 0), (0, 1), (1, 1)] + [(3+i, 0) for i in range(q)]:
            a = list(nodes[i])
            a[j] += 1
            edges.append((i, len(nodes), j))
            nodes.append(tuple(a))
        omitted = (2, 3, 0)
        origin = nodes[1] if separate else nodes[0]
        rows = [tuple((x-y) % q for x, y in zip(node, origin)) for node in nodes]
        price = (2, 3, 1)
        support = [{j for j, x in enumerate(v) if x} for v in rows]
        w = [sum(price[j] for j in u) for u in support]
        for J in (1, 2, 3, 4, 5, 6):
            for i, k, j in edges:
                hi, lo = max(w[i], w[k]), min(w[i], w[k])
                falls += w[k] < w[i]
                check(hi-lo <= price[j], "lip")
                paid = [int(hi > t)*(price[j]+lo*int(lo <= t))
                        for t in range(J, 2*J)]
                check(sum(paid) <= 3*price[j]*min(hi, J), "clip")
            for t in range(J, 2*J):
                fixed = set()
                for i, k, j in edges:
                    if max(w[i], w[k]) > t:
                        if mutation != "edit":
                            fixed.add(j)
                        if min(w[i], w[k]) <= t and mutation != "cross":
                            fixed.update(support[i if w[i] <= t else k])
                for i, k, j in edges:
                    if max(w[i], w[k]) > t:
                        check(j in fixed, "edit read")
                        if min(w[i], w[k]) <= t:
                            check(support[i if w[i] <= t else k] <= fixed, "cross read")
                for base, bits in product(product(range(2), repeat=3), repeat=2):
                    if any(bits[j] != base[j] for j in fixed):
                        continue
                    vals = [dot(a, base if wt > t else bits) % q for a, wt in zip(rows, w)]
                    root = 1 if separate else 0
                    if mutation == "root":
                        vals[root] += 1
                    check(vals[root] == 0, "zero root")
                    zeros += 1
                    for i, k, j in edges + [omitted]:
                        signed(q, vals[i], vals[k], bits[j], mutation)
                        cases += q
                    off = {(v-dot(a, bits)) % q for v, a in zip(vals, nodes)}
                    check(len(off) == 1, "omitted edge")
                    offsets += off != {0}
                    if separate:
                        rel = [(dot(a, bits)-dot(nodes[root], bits)) % q for a in nodes]
                        check(rel[root] == 0, "small root")
                        signed(q, rel[2], rel[3], bits[0], mutation)
    check(offsets > 0 and falls > 0, "coverage")
    return cases, zeros, offsets, falls


def walk(mutation=""):
    # Two full traversals of each edge (out and return). Segment boundaries
    # often bisect edges. All difference bills start and end at visits.
    T = 16
    lengths = (0, 13, 51, 1, 0, 3, 5, 9, 2, 0, 10, 15, 12, 21, 4, 9, 30)
    path = [(j, 1) for j in range(len(lengths))]
    path += [(j, -1) for j in reversed(range(len(lengths)))]
    # First visits on the return leg too, via a new branch at the root.
    m = len(lengths)
    lengths += (79, 0, 7, 3, 5, 32, 14, 1, 9)
    path += [(j, 1) for j in range(m, len(lengths))]
    path += [(j, -1) for j in reversed(range(m, len(lengths)))]
    # Add short side branches near expensive visits so some differences
    # between assigned first visits must go backwards at positive cost.
    m = len(lengths)
    lengths += (1, 1, 1, 1, 1)
    path[5:5] = [(j,sgn) for j in range(m,len(lengths)) for sgn in (1,-1)]
    turns = [(0, ())]
    for j, sign in path:
        t, stack = turns[-1]
        turns.append((t+lengths[j], stack+(j,) if sign > 0 else stack[:-1]))
    first = [0] + [i+1 for i, (_, sign) in enumerate(path) if sign == 1]
    w = [sum(lengths[j] for j in stack) for _, stack in turns]
    area = 2*sum(lengths[j]*max(w[i], w[i+1])
                 for i, (j, sign) in enumerate(path) if sign == 1)
    totals, visited = Counter(), set()
    bins = {}
    signed_checks = 0

    def split(a, b, inds, r, quota=None, address=()):
        nonlocal signed_checks
        n = (b-a)//r
        size = (b-a)/n
        check(r <= size <= 2*r, "bin size")
        for l in range(n):
            start, end = a+l*size, a+(l+1)*size
            keep = [i for i in inds if start <= turns[i][0] < end
                    or l == n-1 and turns[i][0] == end]
            if not keep:
                continue
            minimum = min(w[i] for i in keep)
            p = quota if quota is not None else (minimum+T-1)//T
            if quota is None:
                if mutation == "quota":
                    p += 1
                visited.update(keep)
                check(p*T >= minimum and p*T < minimum+T, "quota weight")
                for i, (j, _) in enumerate(path):
                    if min(end, turns[i+1][0]) > max(start, turns[i][0]):
                        check(max(w[i], w[i+1])*3 >= p*T, "walk integral")
            bins[address+(l,)] = (tuple(keep),p,start,end)
            totals[r] += p
            for i, k in combinations(keep, 2):
                check(sum(lengths[j] for j, _ in path[i:k]) <= 2*r, "no partial edge")
                for q in (2, 3, 6):
                    edit = [int(j % 3 != 1) for j in range(len(lengths))]
                    val = sum(sign*edit[j] for j, sign in path[i:k])
                    if mutation == "reverse":
                        val = sum(edit[j] for j, _ in path[i:k])
                    target = (sum(edit[j] for j in turns[k][1])
                              - sum(edit[j] for j in turns[i][1]))
                    check((val-target) % q == 0, "orientation")
                    signed_checks += 1
            if r > 1:
                split(start, end, keep, r//2, p, address+(l,))
    exp = {i for i in first if w[i] > 4*T}
    split(Q(0), Q(turns[-1][0]), exp, T)
    check(exp == visited and len(totals) == 5 and signed_checks, "assignment")
    # Independent routing of individual visits by integer floor and clamping.
    from_visits = {}
    endpoints = {}
    for i in sorted(exp):
        a, b, addr = Q(0), Q(turns[-1][0]), ()
        for r in (16,8,4,2,1):
            count = (b-a)//r
            cell = min(count-1, (turns[i][0]-a)*count//(b-a))
            addr += (cell,)
            a,b = a+(b-a)*cell/count,a+(b-a)*(cell+1)/count
            from_visits.setdefault(addr,[]).append(i)
            endpoints[addr] = a,b
    if mutation == "lost bin":
        bins.pop(next(iter(bins)))
    check(bins.keys() == from_visits.keys(), "all bins")
    independent = Counter()
    for addr, ids in from_visits.items():
        expected = 1+(min(w[i] for i in from_visits[addr[:1]])-1)//T
        check(bins[addr] == (tuple(ids),expected,*endpoints[addr]), "bin contents")
        independent[32 >> len(addr)] += expected
    if mutation == "total":
        totals[4] -= 1
    check(independent == totals, "quota totals")
    for r, total in totals.items():
        check(total*T*r <= 3*area, "weighted count")
    # Per-name and once-per-cluster charges, with zero costs, repeated
    # clusters, one lower expansion removed at a single cut.
    labels = (0, 0, 1, 2, 1, None, None, None)
    wc = (13, 8, 11)
    low = (1, 2, 1, 3, 2, 3, 2, 0)
    def cost(ids):
        return sum(low[i] for i in ids) + sum(
            wc[c] for c in range(3) if any(labels[i] == c for i in ids))
    checks = 0
    for state in product(range(3), repeat=8):
        ids = {i for i, s in enumerate(state) if s}
        left = {i for i, s in enumerate(state) if s == 2}
        seen = set()
        mass = 0
        for i in sorted(ids):
            mass += low[i]
            c = labels[i]
            if c is not None and (c not in seen or mutation == "repeat"):
                mass += wc[c]
                seen.add(c)
        check(mass == cost(ids), "cluster mass")
        check(0 <= mass-cost(left) <= cost(ids-left), "deletion")
        gone = ids-left
        loss = sum(low[i] for i in gone)
        loss += sum(wc[c] for c in (set(labels[i] for i in ids)-set(labels[i] for i in left))
                    if c is not None)
        if mutation == "segment" and gone:
            loss -= 1
        check(loss == cost(ids)-cost(left), "exact segment")
        expanded = ids & {5,6,7}
        expected = sum(low[i] for i in expanded)
        if mutation == "OR deletion" and expanded:
            expected += 1
        check(mass-cost(ids-expanded) == expected, "exact OR loss")
        checks += 1
    return area, signed_checks, checks


def reservations(mutation=""):
    count = 0
    for a, b in product(range(1, 64), repeat=2):
        lines = [{j for j in range(6) if mask >> j & 1} for mask in (a, b)]
        def search(res):
            nonlocal count
            more = False
            for names in lines:
                for pair in combinations(sorted(names-res), 2):
                    more = True
                    search(res | set(pair))
            if not more:
                for names in lines:
                    if mutation == "unreserve":
                        res = set()
                    check(len(names-res) < 2, "maximal")
                    for seg in combinations(sorted(names), 4):
                        check(len(set(seg) & res) >= 2, "segment")
                count += 1
        search(set())
    return count


def promotion(mutation=""):
    # Each block of q-1 distinct sums has a shift. At most p-1 shifts
    # can be nonzero. The center is a separate, independently varying value.
    p = 3
    calls = votes = fibers = comparisons = 0
    for q in (2, 3, 6):
        base = tuple((2*i+i//3) % q for i in range(8*p*(q-1)))
        def pred(i):
            return (i % (q-1))+1
        targets = tuple((base[i]+pred(i)) % q for i in range(len(base)))
        groups = [[i*(q-1)] for i in range(8*p)]
        # Every record is live. At promotion make the new one true,
        # compare with all remaining groups and retain the selected joint
        # differences only. The old group becomes consumed.
        retained = {}
        for level in range(1, q-1):
            built = []
            while len(built) < (8-level)*p:
                check(len(groups) > p, "reserve")
                old = groups.pop(0)
                new = old[0]+level
                if mutation == "index":
                    new = old[0]
                check(new not in old, "distinct sums")
                # Change the shift of exactly one block. Include unused
                # records when checking the global stopping condition.
                witness = [(x + pred(new)*(i//(q-1) == new//(q-1))) % q
                           for i, x in enumerate(base)]
                check(witness[new] == targets[new] and
                      all(witness[i] != targets[i] for i in old), "translated truth")
                check(sum(x == y for x, y in zip(witness, targets)) == 1 and
                      all((witness[i]-witness[j]) % q == d for (i,j),d in retained.items()),
                      "stop and retain")
                check(sum(any(witness[i] == targets[i] for i in g) for g in groups) < p,
                      "comparison truth")
                for i in old:
                    retained[new, i] = (witness[new]-witness[i]) % q
                if mutation == "joint":
                    retained.pop((new, old[-1]))
                check(all((new, i) in retained and retained[new, i] ==
                          (base[new]-base[i]) % q for i in old), "joint differences")
                built.append(old+[new])
                # A chosen residue for a negative sign need only avoid
                # the forbidden cell. Test all cells on every record.
                for cell in range(q):
                    for negative in (False, True):
                        allowed = (targets[new] == cell) ^ negative
                        if mutation == "sign" and negative:
                            allowed = not allowed
                        check(allowed == ((witness[new] == cell) != negative), "record sign")
                calls += 1
            groups = built
        check(len(groups) >= 4*p and len(set(sum(groups, []))) == len(groups)*(q-1),
              "group quota")
        # Independent final voting instances. All differences inside each
        # group are fixed, and at most two single records can become true.
        # For the collapsed groups of size >1 a nonzero shift of one
        # group changes all its sums and makes exactly one record true.
        for center in range(q):
            for count in range(p):
                for bad in combinations(range(len(groups)), count):
                    for changes in product(range(1, q), repeat=count):
                        moves = dict(zip(bad, changes))
                        missing, diffs = [], []
                        truths = 0
                        for j, group in enumerate(groups):
                            move = moves.get(j, 0)
                            vals = [(base[i]+move) % q for i in group]
                            truths += sum(x == targets[i] for i, x in zip(group, vals))
                            corrections = [(x-center) % q for x in vals]
                            if mutation == "zero":
                                corrections = [0]*len(group)
                            check(all((center+d) % q == x for d, x in zip(corrections, vals)),
                                  "actual differences")
                            preds = {(targets[i]-d) % q for i, d in zip(group, corrections)}
                            check(len(preds) == q-1, "distinct predictions")
                            missing.append((set(range(q))-preds).pop())
                            diffs.append(tuple(corrections))
                        check(truths == count, "record count")
                        outcome = Counter(missing).most_common(1)[0]
                        if mutation == "vote":
                            outcome = ((outcome[0]+1) % q, outcome[1])
                        check(outcome[0] == center and 2*outcome[1] > len(groups), "vote")
                        # Enumerate alternative centers on exactly this fiber.
                        valid = []
                        for c in range(q):
                            ntrue = sum((c+d) % q == targets[i] for group, ds in
                                        zip(groups, diffs) for i, d in zip(group, ds))
                            if ntrue < p:
                                valid.append(c)
                        if mutation == "fiber":
                            valid = []
                        check(valid == [center], "fiber")
                        votes += 1
                        fibers += len(valid)
        for n in range(1, q-1):
            for S in combinations(range(q), n):
                for center, shift, d in product(range(q), repeat=3):
                    # New record true at center. Old predictions avoid it.
                    if center in S:
                        continue
                    new_target = (center+d) % q
                    translated = {(v-shift) % q for v in S}
                    check((new_target-d-shift) % q not in translated, "preserved")
                    comparisons += 1
        good = [base[i*(q-1)] for i in range(p)]
        for i in range(p):
            good[i] = targets[i*(q-1)]
        check(sum(x == targets[i*(q-1)] for i, x in enumerate(good)) == p, "success")
    check({1, 2} == set(range(3))-{0}, "ternary")
    return calls, votes, fibers, comparisons


def differential(mutation=""):
    # One connected chain. Every signed cell, adaptive choice of row after
    # the first answer, and every preserving binary rectangle.
    blocks = rectangles = flexible = 0
    xs = list(product(range(2), repeat=4))
    def chain(x, y):
        ans = [0]
        for a, b in zip(x, y):
            bit = int((a+b) % 3 == 2)
            signed(2, ans[-1], ans[-1] ^ bit, bit, "")
            ans.append(ans[-1]^bit)
        return ans
    def parity(x, y, i, j):
        return dot(x[i:j], y[i:j]) % 2
    for x, y in product(xs, repeat=2):
        path = chain(x, y)
        for i, j in combinations(range(5), 2):
            check(path[i]^path[j] == parity(x, y, i, j), "interval")
            blocks += 1
        for seed in range(6):
            score = tuple((seed+i*i) % 6 for i in range(8))
            a = dot(score, x+y) % 6
            other = tuple((a*(i+1)+seed) % 6 for i in range(8))
            wanted = (a, dot(other, x+y) % 6)
            def preserves(u, v):
                return (dot(score, u+v) % 6, dot(other, u+v) % 6) == wanted
            for u in xs:
                if not preserves(u, y):
                    continue
                for v in xs:
                    if not preserves(x, v):
                        continue
                    check(preserves(u, v), "rectangle")
                    expected = dot([a^b for a, b in zip(x, u)],
                                   [a^b for a, b in zip(y, v)]) % 2
                    actual = sum(dot(s,t) for s,t in ((x,y),(x,v),(u,y),(u,v))) % 2
                    if mutation == "mixed":
                        actual ^= 1
                    check(expected == actual, "mixed")
                    flexible += expected
                    rectangles += 1
    # All length-six sequences up to order in C6 and the sharp length-five failure.
    for row in combinations_with_replacement(range(6), 6):
        chosen = next(a for k in range(1,7) for a in combinations(range(6),k)
                      if sum(row[i] for i in a)%6 == 0)
        if mutation == "empty":
            chosen = ()
        check(bool(chosen) and len(set(chosen)) == len(chosen)
              and sum(row[i] for i in chosen)%6 == 0, "Davenport")
    check(all(k % 6 for k in range(1, 6)) and flexible, "sharp six")
    return blocks, rectangles, flexible


def flows(mutation=""):
    # Cubic cube times a triangle, with actual input tuples. Fixed charge
    # at (0,0). Add unit flow along one edge to move its defect.
    edges = [((i,j),(i,(j+1)%3)) for i in range(8) for j in range(3)]
    edges += [((i,j),(i^mask,j)) for i in range(8)
              for mask in (1,2,4) if i < i^mask for j in range(3)]
    words = []
    samples = 0
    for bits in product((0,1), repeat=8):
        balance = Counter()
        word = []
        for h, (v,w) in enumerate(edges):
            value = bits[v[0]] if h < 24 else int((v,w) == ((0,0),(1,0)))
            if mutation == "imbalance" and h == 2:
                value = (value+1)%5
            one = tuple(int(value == j) for j in range(5))
            if mutation == "onehot" and h == 1:
                one = (0,)*5
            check(any(one) and all(x+y <= 1 for x,y in combinations(one,2)), "one hot")
            balance[v] += value
            balance[w] -= value
            if h < 24 and h%3 == 0:
                word.append(one[1])
        for v in product(range(8), range(3)):
            check(sum(v in edge for edge in edges) == 5, "degree")
            check(balance[v]%5 == (int(v == (0,0))-int(v == (1,0)))%5, "flow")
            samples += 1
        words.append(tuple(word))
    check(len(set(words)) == 256, "real freedoms")
    return words, samples


def components(mutation=""):
    words, samples = flows(mutation)
    # Open charge model. Actual affine parities with a simultaneous
    # killing list on four independent positions and four future hits.
    names = tuple(range(1,16)) + (16,32,64,128)
    values = {k: {w for w in words if sum(x for j,x in enumerate(w)
                                         if k >> j & 1)%2} for k in names}
    T = frozenset((1,2,4,8))
    extra = (16,32,64,128)
    G = {w for w in words if not any(w[:4])}
    check(len(G) == 16 and not any(values[k]&G for k in T), "blocked")
    dead = {k for k in names if values[k] and not values[k]&G}
    check(dead == set(range(1,16)), "conditional deaths")
    lines, segments, charged = [], [], []
    histories = [G]
    for j, key in enumerate(extra):
        private = [3,5,6,7,9,10,11,12,13,14,15]
        private = private[2*j:]+private[:2*j]
        full = frozenset(private[:7]+[key])
        path = [full]
        # Strip three dead marks, then cut the rest one at a time
        # while transferring to T. All cuts use open complements.
        removed = private[:7]+[key]
        for i, k in enumerate(removed):
            after = path[-1]-{k}
            if i == 3:
                after = after|T
            if mutation == "context" and i == 0:
                after = after-{private[1]}
            check(path[-1]-after == {k}, "context")
            for b in (False, True):
                for oldctx, newctx in ((0,0),(0,1),(1,1)):
                    check(not ((b or oldctx) and not b) or newctx, "marked cut")
            path.append(after)
        check(path[-1] == T and all(len(v)>4 for v in path[:-1]), "pre-exit")
        before = histories[-1]
        check(any(w in values[key] for w in before), "hit live")
        histories.append(before & values[key])
        for idx, y in enumerate(path[:3]):
            check([k for k in y if values[k]&before] == [key], "inner width")
            check(any(not any(w in values[k] for k in y) for w in before), "available")
            check(all(w in values[key] for w in histories[-1]), "disjoint hit")
            lines.append(y)
            segments.append(j)
            for k in y-T:
                if k not in dead:
                    continue
                tail = next(a for a in range(idx,len(path)-1)
                            if k in path[a]-path[a+1])
                if mutation == "late":
                    tail = len(path)-1
                check(idx <= tail < len(path)-1 and k in path[tail]-path[tail+1],
                      "first disappearance")
                charged.append(k)
    J = histories[-1]
    if mutation == "forget":
        J = set(words)
    check(J and all(sum(bool(values[k]&J) for k in y) <= 1 for y in lines), "common list")
    saved = J if mutation != "inner" else G
    check(saved and all(all(w in values[extra[j]] for w in saved) for j in segments),
          "retained inner hits")
    check(all(not values[k]&J for k in charged), "simultaneous")
    freq = max(sum(k in y for y in lines) for k in names)
    check(len(charged) == sum(len(y)-1 for y in lines) and
          len(set(charged))*freq >= len(charged), "frequency")
    check(len(set(segments)) == 4 and not T.intersection(charged), "segments")
    return samples, len(lines), len(charged), len(set(charged))


def mixed_fibers(mutation=""):
    # Unconstrained CRT projection versus a projected dependence.
    # A row is essential exactly when two cells disagree after varying it.
    checks = 0
    domain = set(product(range(2), range(3)))
    for mask in range(64):
        accepts = {(a,b) for a,b in domain if mask >> ((3*a+4*b)%6) & 1}
        if not accepts:
            continue
        needed = {i for i in (0,1) if any((x in accepts) != (y in accepts)
                  and x[1-i] == y[1-i] for x in domain for y in domain)}
        for aa, bb in product((None,0,1), (None,0,1,2)):
            locked = {i for i,t in enumerate((aa,bb)) if t is not None}
            allowed = {x for x in domain if all(x[i] == (aa,bb)[i] for i in locked)}
            if not accepts & allowed:
                claimed = set() if mutation == "essential" else needed & locked
                check(claimed, "essential")
            checks += 1
    return checks


def hazards(mutation=""):
    # Conditional avoidance, including adaptive overlap and p=1.
    # Retain exact rational multipliers (1+p). The sharp version uses 1/(1-p).
    total = 0
    for y in range(16):
        target = {j for j in range(4) if y >> j & 1}
        def branch(prefix, multiplier, prob, survived):
            nonlocal total
            if len(prefix) == 4:
                total += 1
                return prob*multiplier*survived
            menu = [j for j in range(4) if j != sum(prefix)%4]
            p = Q(len(set(menu)&target), len(menu))
            old = prob*multiplier*survived
            m = 1 + (2 if mutation == "double" else 1)*p
            conditional = sum(Q(int(j not in target), len(menu))*m for j in menu)
            check(conditional == 1-p*p and conditional <= 1, "martingale")
            if p < 1:
                check(sum(Q(int(j not in target), len(menu))/(1-p)
                          for j in menu) == 1, "exact transition")
            ans = sum(branch(prefix+(j,),multiplier*m,prob/len(menu),
                             survived and j not in target) for j in menu)
            check(ans <= old, "conditional expectation")
            return ans
        branch((), Q(1), Q(1), True)
    # Independent six scores, reject exactly one value. Both the
    # conditional and total (5/6)^l inequalities are attained.
    sharp = 0
    for l in range(1,6):
        count = 0
        for word in product(range(6), repeat=l):
            count += all(word[j] != sum(word[:j])%6 for j in range(l))
        if mutation == "tail":
            count -= 1
        check(Q(count,6**l) == Q(5,6)**l, "sharp transfer")
        sharp += count
    return total, sharp


def packing(mutation=""):
    # Overlap may cancel. Check the exact mean size of the symmetric
    # difference of an arbitrary subfamily of selected intervals.
    intervals = [(1<<j)-(1<<i) for i,j in combinations(range(5),2)]
    count = 0
    for family in combinations(intervals, 4):
        for intact in range(1,16):
            union = 0
            legal = True
            for mask in family:
                legal &= 3*(mask & intact & ~union).bit_count() >= mask.bit_count()
                union |= mask & intact
            if not legal:
                continue
            vals = [0]
            for mask in family:
                vals += [x ^ (mask & intact) for x in vals]
            if mutation == "cancel":
                vals[0] = 1
            check(2*sum(x.bit_count() for x in vals) == len(vals)*union.bit_count(),
                  "subset mean")
            check(6*max(x.bit_count() for x in vals) >= sum(x.bit_count() for x in family),
                  "union margin")
            count += 1
    check(count, "packing cases")
    return count


def projection(mutation=""):
    # Three disjoint length-seven repetition blocks make a small code.
    # Two approximate generators, with errors and common erasures,
    # allow at most two independent coefficient vectors near their span.
    hits = 0
    for prime in (2,3):
        triples = list(product(range(prime),repeat=3))
        pairs = [v for v in triples if sum(v)==2 and max(v)==1]
        def add(v,w,c):
            return tuple((x+c*y)%prime for x,y in zip(v,w))
        def enc(v):
            return tuple(x for x in v for _ in range(7))
        def noisy(v,index):
            w = list(enc(v))
            w[index] = (w[index]+1)%prime
            return tuple(w)
        for v,w in product(triples,repeat=2):
            space = {add(tuple((x*a)%prime for x in v),w,b) for a,b in product(range(prime),repeat=2)}
            on_free = set()
            for a,b in product(range(prime),repeat=2):
                word = add(tuple(x*a % prime for x in noisy(v,4)),noisy(w,8),b)
                on_free.add(word[2:])
            qualifying = []
            for u in pairs:
                if min(sum(x!=y for x,y in zip(enc(u)[2:],word)) for word in on_free) <= 2:
                    qualifying.append(u)
                    check(u in space, "distance")
            basis = []
            span = {(0,0,0)}
            for u in qualifying:
                if u not in span:
                    basis.append(u)
                    span = {add(x,u,k) for x in span for k in range(prime)}
            touched = {i for x in basis for i,y in enumerate(x) if y}
            check(set(qualifying) == set(pairs) & space, "exact proximity")
            if mutation == "support":
                touched.clear()
            check(len(basis)<=2 and len(touched)<=2*len(basis), "local rank")
            check(all(not x or i in touched for v in qualifying for i,x in enumerate(v)),
                  "pair support")
            hits += len(qualifying)
    # Exact metric on blocks. H0=1. Compare a brute-force nearest
    # point to a separately computed distance after common erasure.
    for p in (2,3):
        for d in (0,1,17,18,19,20):
            row = (1,)*3 + (0,)*20 + (1,)*d+(0,)*(20-d)
            space = [(x,)*20+(0,)*20 for x in range(p)]
            distance = min(sum(i != j for i,j in zip(row[3:],v,strict=True)) for v in space)
            check(distance == d, "metric")
            cutoff = 17 if mutation == "metric" else 18
            check((distance <= cutoff) == (d in (0,1,17,18)), "18 boundary")
    check(hits, "projection cases")
    return hits


def crossing(mutation=""):
    # Single-drop trace which can jump back above the cutoff. All
    # vertices on the selected interval are still wide in the old list.
    n = 0
    for rises in product((0,1,2,3), repeat=4):
        live = set(range(7))
        path = [live]
        fresh = 7
        for step,gain in enumerate(rises):
            live = live-{min(live)}
            if step == 3:
                gain += 4
            live |= set(range(fresh,fresh+gain))
            fresh += gain
            path.append(live)
        while live:
            live = live-{min(live)}
            path.append(live)
        j = 1+max(i for i,S in enumerate(path) if len(S)>4)
        if mutation == "first":
            j = next(i for i,S in enumerate(path) if len(S)<=4)
        check(all(len(S)<=4 for S in path[j:]), "last crossing")
        check(len(set.intersection(*path[j:j+3])) >= 2, "common live")
        n += 1
    return n


def purchase(mutation=""):
    # Two orders reaching the same endpoint. Buy a coordinate once.
    # Check the exact answer on every bit assignment, all thresholds
    # for the count cap, and each individual append including wraps.
    checks = 0
    for q in (2,3,6):
        orders = ((0,1,2,1,1,0,2,1), (1,2,2,0,0,1,1,1))
        for mask in range(8):
            paid = {i for i in range(3) if mask>>i & 1}
            for bits in product((0,1),repeat=3):
                results = {}
                for order in orders:
                    coord = [0,0,0]
                    old = 0
                    for j in order:
                        coord[j] += 1
                        key = tuple(0 if i in paid else n for i,n in enumerate(coord))
                        direct = dot(key,bits)%q
                        check(results.setdefault(key,direct) == direct, "same projection")
                        fixed = sum(coord[i]*bits[i] for i in paid)
                        if mutation == "purchase":
                            fixed = 0
                        new = (direct+fixed)%q
                        check((new-old)%q == bits[j], "purchased edit")
                        for cap in range(1,5):
                            d = sum(int(v%q != 0) for v in key)
                            check(min(cap,d) <= sum(int(v!=0) for v in coord), "clipped count")
                        old = new
                        checks += 1
    return checks


def quotas(mutation=""):
    k = 0
    for q,p in product((2,3,6),(3,5,7,11)):
        for i in range(1,q-1):
            for used in range((8-i)*p):
                avail = (9-i)*p-used
                if mutation == "consume":
                    avail -= 2
                check(avail > p, "promotion surplus")
        # Worst placement of all exceptional groups on the same wrong
        # residue. At 2p-2 voters a tie is possible.
        for c in range(q):
            for bad in range(p):
                n = (10-q)*p
                missing = [c]*(n-bad)+[(c+1)%q]*bad
                check(2*missing.count(c)>n and n>=4*p, "actual quorum")
                k += 1
            check(2*(p-1) == len([c]*(p-1)+[(c+1)%q]*(p-1)), "sharp tie")
    return k


def catalog(mutation=""):
    # All ternary words on six positions stand for the old-live,
    # new-live and absent classes at an individual line. Test the
    # loss identity before aggregating repeated uses.
    checks = 0
    for state in product(range(3),repeat=6):
        old = {i for i,s in enumerate(state) if s}
        new = {i for i,s in enumerate(state) if s == 2}
        if len(old) <= 4 or len(new) > 1:
            continue
        for t in combinations(range(6),4):
            exit_set = set(t)
            drop = old-new-exit_set
            if mutation == "outside" and drop:
                drop.remove(min(drop))
            check(len(drop)+len((old-new)&exit_set) == len(old)-len(new),
                  "exit accounting")
            checks += 1
    return checks


def programs(mutation=""):
    n = bills = 0
    for m in (*range(1,41),64,100):
        G, Z = 2**m-1, 2**(m-1)-1
        den = 5+9*G+Z
        s, a = 1+Q(5,den), Q(G-Z,den)
        rows = ((1+2*G,-1,2+2*G),(G,6,G+1),(Z-G,5,Z-G),(Z-G,2,Z-G),(0,-1,0))
        certificate(rows,(s,a-int(mutation=="primal")),
                    (Q(5,den),0,Q(1,den),0,-int(mutation=="price")),mutation)
        n += 1
        for pure in (False,True):
            if pure:
                s = 1+Q(1,1+G+Z)
                certificate(((1+G+Z,2+G+Z),),(s,),(s-1,),mutation)
                n += 1
            t = [(2**j-1)*(s-1) for j in range(m+1)]
            k,z = t[-1],t[-2]
            check(0 <= z < k < 1, "stage scale")
            costs = {}
            for j in range(1,m+1):
                x,y = t[j-1:j+1]
                costs["OR",j] = s+2*x-y
                costs["purchase",j] = (1-x if pure else s-(y-x))+x
                if not pure:
                    costs["forest",j] = s+2*x-y
                    costs["clipped",j] = s+x-(y-x)
                check(all(v==1 for name,v in costs.items() if name[-1]==j), "stage bills")
            for name in ("lower", "direct", "negative witness"):
                costs[name] = s+((k-(1-z)) if name=="negative witness" else z-(1-k))
                check(costs[name] == s+k+z-1, "segment identity")
            if pure:
                check(costs["lower"] == 1 and s+k+z == 2, "pure logs")
                costs["extra hit"] = s+z-(1-k)
            else:
                T,d = k-a,1-k
                radii = [T-(4-i)*a for i in range(5)]
                check(0 < a and z==radii[0] and a+z<=T and T<k, "radii")
                check(costs["negative witness"]==1-(k-a-z)<1, "log slack")
                costs["cheap"] = s+T-d
                costs["joint"] = s+k-a-d
                costs["direct top"] = s+T-d
                costs["per name"] = s+k-(1-z)
                for i,r in enumerate(radii):
                    weight = s+2*z-T-r
                    check(weight == 1+a-r, "integral")
                    w = T+a*Q(i,4)
                    costs["success",i] = s+w-(w-T)-d
                    check(costs["success",i]==costs["cheap"]==costs["joint"]==1,
                          "success bills")
                    check(w-T+z <= T and max(k, w-T+z)<1, "scratch")
                    if i:
                        costs["walk",i] = weight+radii[i-1]
                        check(costs["walk",i]==1, "walk bill")
                        if mutation=="center":
                            costs["walk",i] = weight+k
                        costs["diff",i] = weight+z+int(i==3 and mutation=="bill")
                        check(costs["diff",i]==1+a-r+z, "correction")
                    else:
                        costs["failure"] = k+weight-d-int(mutation=="undercount")
                        check(costs["failure"] == k+6*a, "failure price")
            if mutation=="decrease":
                costs["direct"] -= Q(1,997)
            for label, amount in costs.items():
                check(amount<=1, "budget")
                expected = Q(1)
                if not pure:
                    if label in ("lower","direct","negative witness","per name"):
                        expected = 1-(k-a-z)
                    elif label=="failure":
                        expected = k+6*a
                    elif isinstance(label,tuple) and label[0]=="diff":
                        expected = 1-(label[1]-1)*a
                check(amount==expected, "individual bills")
                bills += 1
    for j in range(17):
        e,d = Q(j,16),Q(3,4)
        short = ((1,-1,-4),(0,1,2-e),(2,0,-4))
        certificate(short,(-2-e,2-e),(1,1,0),mutation)
        n += 1
        for bill,want in ((2+e+2-e,4),(2+e+1,3+e),(2*(2+e),4+2*e)):
            check(bill==want,"small block")
            bills += 1
        val = min(Q(9,4),2+e)
        prices = (0,0,1,0,0) if j<=4 else (Q(1,2),Q(1,2),0,0,0)
        rows = ((1,-1,Q(3,2)),(1,1,3),(1,0,2+e),(0,-1,0),(0,1,1))
        certificate(rows,(val,d),prices,mutation)
        n += 1
        for bill in (val-d-Q(1,2),val+1+d-3,val+2-e-3):
            check(bill<=1,"affine budget")
            bills += 1
        check(Q(3,2)+d==3-d and Q(1,2)+int(mutation=="balance")==1-Q(1,2),
              "threshold balance")
    return n,bills


def downward(mutation=""):
    # One edge only, going heavy to light. Neither endpoint can
    # borrow a query from a second payment.
    total = 0
    for q in (2,3,6):
        start,end = (q-1,1,1),(0,1,1)
        price = (3,1,2)
        support = [{j for j,a in enumerate(v) if a%q} for v in (start,end)]
        weights = [sum(price[i] for i in S) for S in support]
        check(weights==[6,3], "wrap weights")
        for t in (3,4,5):
            paid = ({0} if mutation!="drop edit" else set())
            if mutation!="drop light":
                paid |= support[1]
            check(0 in paid,"down edit")
            check(paid=={0,1,2},"down light")
            for x in product(range(2),repeat=3):
                for y in product(range(2),repeat=3):
                    if all(x[j]==y[j] for j in paid):
                        signed(q,dot(x,start)%q,dot(y,end)%q,y[0],"")
                        total += 1
            # Omission really permits an invalid transition for each bit.
            for j in paid:
                bits = tuple(int(i==j) for i in range(3))
                check(dot(end,bits)%q != bits[0], "necessary payment")
    return total


def cover(mutation=""):
    vs = set(range(8))
    edges = [(a,b) for a,b in combinations(vs,2) if (a^b) in (1,2,4)]
    def boundary(S):
        return sum((a in S)!=(b in S) for a,b in edges)
    count = costs = 0
    for partner in (1,3,7):
        for seed in range(256):
            S = {i for i in vs if seed>>i & 1}
            S |= {i^partner for i in S}
            while True:
                isolated = [i for i in vs-S if all(i^m in S for m in (1,2,4))]
                if not isolated or mutation=="neighbor":
                    break
                old = boundary(S)
                i = isolated[0]
                S |= {i,i^partner}
                check(boundary(S)<=old,"expansion charge")
            check(all(any(i^m not in S for m in (1,2,4)) for i in vs-S),"isolates")
            check(all((i in S)==(i^partner in S) for i in vs),"pair closure")
            count += 1
    # Positive ORs with nested children, repeated keys and shared queries.
    families = ((0,1,2),(1,2,3),(0,3),(0,1,2,3))
    support = ({0},{0,1},{2},{0,1})
    weights = tuple(len(x) for x in support)
    for mask in range(1,16):
        flat = set().union(*(set(f) for i,f in enumerate(families) if mask>>i & 1))
        for state in product(range(3),repeat=4):
            live = {i for i in flat if state[i]}
            witness = {i for i in live if state[i]==2}
            ids = sorted(live) if not witness else []
            reads = [j for i in ids for j in sorted(support[i])]
            if mutation=="or support" and reads:
                reads.pop()
            expected = Counter(j for j in range(3) for i in flat
                               if not witness and state[i] and j in support[i])
            check(Counter(reads)==expected and len(reads)==sum(weights[i] for i in ids),
                  "OR support")
            check(bool(witness) or set(ids)==live,"OR omissions")
            costs += 1
    return count,costs


def toggles(mutation=""):
    # Greedily strip nonempty zero sums and record the correction count.
    checks = corrections = 0
    for row in combinations_with_replacement(range(6),8):
        for mask in (255,127,63,219,204):
            rem = [j for j in range(8) if mask>>j & 1]
            kept = []
            while rem:
                part = next((part for k in range(1,len(rem)+1)
                             for part in combinations(rem,k) if sum(row[j] for j in part)%6==0),())
                if not part:
                    break
                kept.extend(part)
                rem = [i for i in rem if i not in part]
            check(len(rem)+int(mutation=="too many")<=5,"toggle cost")
            check(set(kept).isdisjoint(rem) and sum(1<<j for j in kept+rem)==mask
                  and sum(row[j] for j in kept)%6==0,"zero extraction")
            checks += 1
            corrections += len(rem)
    from math import comb
    for d in range(1,1001):
        check(sum(comb(d,j) for j in range(d//100+1))**8 <= 2**d, "ball volume")
    return checks,corrections


def predictions(mutation=""):
    states = bills = 0
    for edits in product(range(2),repeat=6):
        for trace in product(range(2),repeat=8):
            # Two intervals of length three. Last reported suffix must
            # be zero, or a retraction is charged at the terminal.
            for j in (0,1):
                prefix = trace[j*4:j*4+4]
                increments = edits[j*3:j*3+3]
                err = prefix[0] ^ (sum(increments)%2)
                charge = sum((x^y)!=b for x,y,b in zip(prefix,prefix[1:],increments))
                charge += prefix[-1]
                if mutation=="revision" and err:
                    charge = 0
                check(charge>=err and charge%2==err,"transition charge")
                states += 1
                bills += err
    for d in range(1,5):
        signs = [[(-1)**((i&j).bit_count()%2) for j in range(1<<d)] for i in range(1<<d)]
        check(all(dot(a,b)==(1<<d)*int(i==j) for i,a in enumerate(signs)
                  for j,b in enumerate(signs)), "Walsh orthogonality")
    return states,bills


def rank(rows,p):
    basis = {}
    for v in rows:
        w = list(v)
        for i in range(len(w)):
            a = w[i]
            if a%p:
                if i in basis:
                    w = [(x-a*y)%p for x,y in zip(w,basis[i],strict=True)]
                else:
                    basis[i] = [(x*pow(a,-1,p))%p for x in w]
                    break
    return len(basis)


def features(mutation=""):
    # Signed second differences on a single 5-label coordinate span
    # the dual to normalized unary functions. Tensor two such tests.
    rows = []
    for x,i,j in product(range(5),repeat=3):
        labels = ((x+i+j)%5,(x+i)%5,(x+j)%5,x)
        rows.append(tuple(sum(s for s,t in zip((1,-1,-1,1),labels) if t==y)
                          for y in range(1,5)))
    for p in (2,3):
        # Use one baseline only.
        R = rows[:25]
        check(rank(R,p)==4,"unary rank")
        pairs = [(u,v) for u in R for v in R if mutation!="diagonal" or u==v]
        check(rank(([a*b for a in u for b in v] for u,v in pairs),p)==16,"tensor rank")
    tests = 0
    for a,b,c,d in product(range(5),repeat=4):
        edits = (int(a==1 and b==1),int(c==d),int(a==1 or b==2),int(a!=0))
        for q in (2,3,6):
            total = 0
            for i,x in enumerate(edits):
                new = (total+x)%q
                signed(q,total,new,x,"")
                total = new
                direct = sum(edits[int(mutation=="omit"):i+1])%q
                check(direct==total,"native subtotal")
                tests += 1
    return len(rows),tests


def switch(mutation=""):
    # Every semantic step on one binary parameter, with separate
    # carried contexts. A true marked premise and blocked head force
    # a blocked other side. The converse need not hold.
    tests = 0
    for a,b,c in product(range(4),repeat=3):
        if a&b&~c:
            continue
        for x in (1,2):
            for left,right,weak in product((False,True),repeat=3):
                if (left or right or weak or c&x) or not (a&x):
                    continue
                other = bool(right or b&x or mutation=="side")
                check(not other,"companion blocked")
                tests += 1
    # Several cuts delete the same pair keys in different orders.
    # Use a shared open complementary pair to derive all sides.
    parents = [(),()]
    targets = []
    for j in range(6):
        parents.append((0,1))
        targets.append(len(parents)-1)
    for order in ((0,1,2,3,4,5),(3,2,5,1,4,0)):
        parents.append(())
        for j in order:
            parents.append((len(parents)-1,targets[j]))
    ancestry = []
    for i,row in enumerate(parents):
        ancestry.append({i}.union(*(ancestry[t] for t in row)))
    cones = [ancestry[t] for t in targets]
    incidence = Counter(x for cone in cones for x in cone)
    joint = sum(count*(count-1)//2 for count in incidence.values())
    check(joint == sum(len(a&b) for a,b in combinations(cones,2))==30,"overlap")
    total = sum(len(s) for s in cones) if mutation=="union" else len(set.union(*cones))
    check(total==8 and max(incidence.values())==6,"common ancestry")
    # A single block, one CRT word per generator. All pair complements
    # are separately blockable and all drops jointly die at zero.
    seen = set()
    for w in product(range(6),repeat=4):
        drops = {(i,j) for i,j in combinations(range(4),2) if (w[i]+w[j])%6}
        seen |= drops
        if not any(w):
            check(not drops,"joint zero")
    check(len(seen)==6,"available sides")
    # Condition on a true deleting mark, then complete the generator
    # word and compare every single-bad and double-bad substitution.
    substitutions = 0
    for i,j in combinations(range(4),2):
        for w in product(range(6),repeat=4):
            if (w[i]+w[j])%6==0:
                continue
            for a,b in combinations(range(4),2):
                event = (w[a]+w[b])%6
                fixed = sum(w[t] for t in (a,b) if t in (i,j))
                varying = [t for t in (a,b) if t not in (i,j)]
                shifted = (fixed+sum(w[t] for t in varying))%6
                if mutation=="bad shift" and len(varying)==1:
                    shifted = (shifted+1)%6
                check(shifted==event,"substitution")
                if not varying:
                    check(event!=0,"side blocker")
                substitutions += 1
    return tests,total,joint,substitutions


def sampler(mutation=""):
    # Exact miss, success, and second moments on several graphs.
    # Vertex -1 is absent. A present vertex is CRT-uniform.
    p = Q(1,2)
    alph = (-1,0,1,2,3,4,5)
    fixtures = (((0,1),(1,2),(0,2)),((0,1),(2,3)),
                ((0,1),(1,2),(2,3),(3,0)),((0,1),(0,2),(0,3)))
    checks = 0
    moments = []
    for graph in fixtures:
        weights = Counter()
        for w in product(alph,repeat=4):
            prob = prod((1-p if x<0 else p/6) for x in w)
            count = sum(min(w[i],w[j])>=0 and (w[i]+w[j])%6==(i+j)%6 for i,j in graph)
            weights[count] += prob
            checks += 1
        mu = len(graph)*p**2/6
        second = sum(i*i*w for i,w in weights.items())
        expected = mu
        for a,b in combinations(graph,2):
            expected += 2*p**len(set(a+b))/36
        check(sum(weights.values())==1 and sum(i*w for i,w in weights.items())==mu,
              "sampling marginal")
        check(second==expected+int(mutation=="wedge"),"wedge moment")
        var = second-mu**2
        check(weights[0]<=var/mu**2,"second moment")
        moments.append((weights,mu,var))
    for (a,x,v),(b,y,w) in combinations(moments,2):
        actual = sum(m*n*(1-i/x)**2*(1-j/y)**2 for i,m in a.items() for j,n in b.items())
        check(actual+int(mutation=="centered")==v*w/(x*y)**2,"product moment")
        envelope = sum(m*n*(1+i/x)**2*(1+j/y)**2 for i,m in a.items() for j,n in b.items())
        check(envelope==(4+v/x**2)*(4+w/y**2),"moment envelope")
    # Blocking a center of a star after reading a full cover of neighbors
    # is impossible. Test all center values and cyclic shifts.
    stars = 0
    for targets in product(range(6),repeat=3):
        for shift in range(6):
            ts = targets+tuple((j+shift)%6 for j in targets)
            leaves = [(t-j)%6 for j,t in enumerate(ts)]
            if mutation=="star":
                leaves.pop()
            check(all(any((x+y)%6==t for y,t in zip(leaves,ts)) for x in range(6)),
                  "star coverage")
            stars += 1
    # Remove supports of a basis for all short dependencies.
    cases = 0
    for p in (2,3):
        space = list(product(range(p),repeat=4))
        for u in space:
            v = u[1:]+u[:1]
            span = {tuple((a*x+b*y)%p for x,y in zip(u,v))
                    for a,b in product(range(p),repeat=2)}
            short = [z for z in sorted(span) if 1<=sum(bool(i) for i in z)<=2]
            basis = []
            for z in short:
                if rank(basis+[z],p)>len(basis):
                    basis.append(z)
            bad = {i for row in basis for i,x in enumerate(row) if x}
            if mutation=="span":
                bad.clear()
            check(len(bad)<=2*len(basis)<=4 and
                  all(i in bad for z in short for i,x in enumerate(z) if x),"bad basis")
            # Ideal conditional fiber. All projections on <=2 survivors are uniform.
            words = [z for z in space if not dot(z,u)%p and not dot(z,v)%p]
            for k in (1,2):
                for js in combinations(sorted(set(range(4))-bad),k):
                    law = Counter(tuple(z[j] for j in js) for z in words)
                    check(len(law)==p**k and len(set(law.values()))==1,"conditional projection")
                    cases += 1
    return checks,stars,cases


def joint_audit(mutation=""):
    # All ten intervals over four products on the cube-by-triangle assignments.
    # Every possible request after forgetting a prefix is compared to the
    # complete fiber over the held prefixes and one affine reading.
    words,_ = flows()
    keys = []
    for w in words:
        q = [0]
        for j in range(4):
            q.append(q[-1] ^ (w[2*j]&w[2*j+1]))
        keys.append(tuple(q)+(sum(w)%6,))
    count = 0
    for i,j in combinations(range(5),2):
        full = {}
        for w,k in zip(words,keys,strict=True):
            full.setdefault((k[i],k[j],k[5]),set()).add(w)
        for (x,y,aff),fiber in full.items():
            check(fiber and all((x^y)==sum(w[2*t]*w[2*t+1] for t in range(i,j))%2
                                for w in fiber),"joint difference")
            reduced = {w for (a,b,c),v in full.items() if (a,c)==(x,aff) for w in v}
            if mutation=="split":
                reduced.clear()
            check(reduced=={w for w,k in zip(words,keys,strict=True)
                            if (k[i],k[5])==(x,aff)},"fiber pullback")
            count += 1
    # Corrected toggle masks, projected onto an interval. Verify all
    # heavy and truncated marginals by direct preimage counts.
    total = 0
    for coeff in ((1,2,3,4,5,0,1,2),(5,5,5,5,5,5,5,5)):
        for j in range(1,7):
            window = ((1<<j)-1)<<1
            counts = Counter()
            truncated = 0
            for mask in range(256):
                kept = next(a for a in sorted((w for w in range(256) if w&mask==w),
                            key=lambda w:-w.bit_count())
                            if sum(coeff[i] for i in range(8) if a>>i&1)%6==0)
                check((mask^kept).bit_count()<=5,"discard bound")
                if (mask^kept)&window:
                    truncated += 1
                else:
                    counts[kept&window] += 1
            if mutation=="compensation":
                counts[0] += 1
            check(sum(counts.values())+truncated==256 and max(counts.values())<=2**(8-j),
                  "toggle preimage")
            total += truncated
    # Reintroductions on later lines do not undo a charged disappearance.
    paths = 0
    for masks in product(range(8),repeat=4):
        path = [{i for i in range(3) if m>>i & 1} for m in masks]
        common = path[0].copy()
        charges = []
        for old,new in zip(path,path[1:]):
            take = (old-new)&common
            charges.extend(sorted(take))
            common -= take
            if mutation=="resurrect":
                common |= new&path[0]
        first = {i:min(t for t,S in enumerate(path) if i not in S)
                 for i in path[0] if any(i not in S for S in path)}
        check(common==set.intersection(*path) and Counter(charges)==Counter(first.keys())
              and set(charges).isdisjoint(common),"path identities")
        paths += 1
    return count,total,paths


def moment_audit(mutation=""):
    # The joint law may change with the selected pattern. Weight every
    # CRT word by 1 plus a pattern-dependent signed tilt of size 1/16.
    # Test both the absolute monomial envelope and the relative error.
    ideal = real = absolute = Q(0)
    total = 0
    for mask in range(16):
        law = Counter()
        for w in product(range(6),repeat=4):
            sign = (-1)**(sum(w)+mask.bit_count())
            numer = 16+sign
            law[w[0],w[3]] += numer
            u = int(mask&3==3 and (w[0]+w[1])%6==2)
            v = int(mask&12==12 and (w[2]+w[3])%6==3)
            # Each count has ideal mean 1/24. A two-group product may
            # use four different generators.
            f = (1-24*u)**2*(1-24*v)**2
            ideal += f
            real += numer*f
            absolute += (1+24*u)**2*(1+24*v)**2
            total += 1
        if mutation=="pattern":
            law[0,0] += 1
        check(len(law)==36 and set(law.values())=={576},"fixed pattern")
    if mutation=="sign error":
        real += 2*absolute
    check(ideal==total*23**2 and absolute==total*27**2,"product envelope")
    check(abs(real-16*ideal)<=absolute,"tilted product")
    # Cancellation estimate used to compare a translated row space.
    tests = 0
    for shift in range(32):
        for row in range(32):
            W = {0,row}
            key = min(sorted(W),key=lambda x:(shift^x).bit_count())
            for w in W:
                check(4*(shift^w).bit_count()>=2*(shift^key).bit_count()+(w^key).bit_count(),
                      "nearest translate")
                tests += 1
    return total,tests



def mutants():
    jobs = (
        (joint_audit,"split","fiber pullback"), (joint_audit,"resurrect","path identities"),
        (joint_audit,"compensation","toggle preimage"),
        (moment_audit,"pattern","fixed pattern"), (moment_audit,"sign error","tilted product"),
        (programs,"decrease","individual bills"),
        (walk,"total","quota totals"), (walk,"lost bin","all bins"),
        (walk,"segment","exact segment"), (walk,"OR deletion","exact OR loss"),
        (differential,"empty","Davenport"), (components,"inner","retained inner hits"),
        (projection,"metric","18 boundary"),
        (downward,"drop edit","down edit"), (downward,"drop light","down light"),
        (cover,"neighbor","isolates"), (cover,"or support","OR support"),
        (toggles,"too many","toggle cost"), (predictions,"revision","transition charge"),
        (features,"diagonal","tensor rank"), (features,"omit","native subtotal"),
        (switch,"bad shift","substitution"),
        (switch,"side","companion blocked"), (switch,"union","common ancestry"),
        (sampler,"wedge","wedge moment"), (sampler,"star","star coverage"),
        (sampler,"centered","product moment"), (sampler,"span","bad basis"),
        (programs,"price","prices"), (programs,"balance","threshold balance"),
        (purchase, "purchase", "purchased edit"), (quotas, "consume", "promotion surplus"),
        (catalog, "outside", "exit accounting"),
        (programs, "primal", "feasible"), (programs, "undercount", "failure price"),
        (walk, "quota", "quota weight"), (promotion, "sign", "record sign"),
        (promotion, "fiber", "fiber"), (packing, "cancel", "subset mean"),
        (projection, "support", "pair support"), (crossing, "first", "last crossing"),
        (programs, "dual", "dual"), (programs, "bill", "correction"),
        (programs, "center", "budget"), (sampling, "hazard", "sampling hazard"),
        (forest, "root", "zero root"), (forest, "edit", "edit read"),
        (forest, "cross", "cross read"), (forest, "clause", "signed cells"),
        (walk, "reverse", "orientation"), (walk, "repeat", "cluster mass"),
        (reservations, "unreserve", "maximal"), (promotion, "index", "distinct sums"),
        (promotion, "joint", "joint differences"), (promotion, "zero", "actual differences"),
        (promotion, "vote", "vote"), (differential, "mixed", "mixed"),
        (components, "imbalance", "flow"), (components, "onehot", "one hot"),
        (components, "context", "context"), (components, "late", "first disappearance"),
        (components, "forget", "common list"), (mixed_fibers, "essential", "essential"),
        (hazards, "double", "martingale"), (hazards, "tail", "sharp transfer"))
    for fn, corruption, expected in jobs:
        try:
            fn(corruption)
        except RuntimeError as err:
            check(str(err) == expected, "wrong rejection "+corruption+" "+str(err))
        else:
            raise RuntimeError("survived "+corruption)
    return len(jobs)


def main():
    print("LP", *programs(), "OR", sampling(), "forest", *forest())
    print("walk", *walk(), "reserve", reservations(), "promote", *promotion())
    print("intervals", *differential(), "flows", *components(), "CRT", mixed_fibers())
    print("packing", packing(), "near", projection(), "crossings", crossing())
    print("buy", purchase(), "quorums", quotas(), "catalog", catalog())
    print("hazards", *hazards(), "wrap", downward(), "cover", *cover())
    print("toggles", *toggles(), "state", *predictions(), "features", *features())
    print("joint", *joint_audit(), "conditional", *moment_audit())
    print("switch", *switch(), "sampler", *sampler(), "PASS seam 56S mutants", mutants())


if __name__ == "__main__":
    main()
