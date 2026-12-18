"""Seam 55S. Finite audits, no solver or repository imports."""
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


def programs(mutation=""):
    count = bills = 0
    for depth in (*range(1, 11), 20, 40):
        for c, u, gamma in ((1, 0, 1), (2, 1, 1), (2, 0, 0)):
            g = [0]
            for _ in range(depth):
                g.append(1 + c * g[-1])
            G, Z = g[-1], g[-2]
            for new in (False, True):
                r, l = (6, 5) if new else (11, 9)
                if gamma:
                    D = r + (2*r + 1 + r*u)*G
                    x, a = Q(2*r + 1, D), Q(1 + u*G, D)
                    prices = (Q(r, D), Q(1, D), 0, 0, 0)
                else:
                    D = l + (2*l-1)*G + Z
                    x, a = Q(l, D), Q(G-Z, D)
                    prices = (Q(l, D), 0, Q(1, D), 0, 0)
                s = 1+x
                rows = ((1+(2+u)*G, -1, 2+gamma+(2+u)*G),
                        (G, r, 1+G), (Z-G, l, Z-G),
                        (Z-G, 2, Z-G), (0, -1, 0))
                certificate(rows, (s, a-int(mutation == "primal")), prices, mutation)
                count += 1
                t = [i*x for i in g]
                k, z = t[-1], t[-2]
                T, p = k-a, a
                H, d = s+u*k-gamma, 1-k
                R = [T-(4-i)*(1 if new else 2)*a for i in range(5)]
                check(0 < a and z <= R[0] < T < k < 1 and p+z <= T, "scales")
                costs = {}
                for j in range(1, depth+1):
                    prev, cur = t[j-1:j+1]
                    costs["OR", j] = s + c*prev-cur
                    costs["freeze", j] = s + c*prev-cur
                    if not gamma and new:
                        costs["cap", j] = s + prev-(cur-prev)
                costs["hit"] = H + T-d
                costs["initial success"] = H + k - p - d
                costs["individual"] = H + k+z-1
                if not gamma and new:
                    check(costs["individual"] < 1, "log slack")
                # Exponents of the counts times the quota, actual integral
                # versus old length cutoff followed by a global quota.
                weighted = [s+c*z-T-radius+(0 if new else p) for radius in R]
                for i in range(1, 5):
                    costs["walk", i] = weighted[i] + R[i-1]
                    costs["correction", i] = weighted[i]+z
                    if new and mutation == "center":
                        costs["walk", i] = weighted[i]+k
                    if new and mutation == "bill" and i == 3:
                        costs["correction", i] += Q(1, 999)
                costs["failure"] = k + weighted[0]-d
                if new:
                    costs["lower hit"] = H+z-(1-k)
                    costs["per name"] = H+k-(1-z)
                    check(costs["lower hit"] < 1 and costs["per name"] < 1, "log slack")
                    for j in range(1,depth+1):
                        if not gamma:
                            costs["purchase",j] = s-(t[j]-t[j-1])+t[j-1]
                    for i in range(5):
                        check(weighted[i] == 1+a-R[i], "integral bill")
                    # At every intermediate representative power the
                    # success bill cancels its actual local quota.
                    for j in range(5):
                        w = T+a*Q(j,4)
                        costs["success",j] = H+w-(w-T)-d
                        check(w-T+z <= T and costs["success",j] == H+T-d, "local price")
                if mutation == "undercount":
                    costs["failure"] -= Q(1,99)
                check(costs["failure"] == k+r*a, "failure price")
                check(costs["hit"] == costs["initial success"] == 1, "hit identity")
                check(costs["individual"] == 1-(k-a-z), "mass identity")
                for i in range(1,5):
                    check(costs["walk",i] == 1 or mutation == "center", "walk price")
                for j in range(1,depth+1):
                    check(costs["OR",j] == costs["freeze",j] == 1, "stage")
                    if not gamma and new:
                        check(costs["cap",j] == costs["purchase",j] == 1, "cap price")
                for label, cost in costs.items():
                    if isinstance(label, tuple) and label[0] == "correction":
                        i = label[1]
                        check(cost == 1+a-R[i]+z+(0 if new else p), "correction")
                    check(cost <= 1, "budget")
                    bills += 1
                if new:
                    check(s > old, "improvement")
                    if depth == 1:
                        check(s == {(1, 0): Q(32, 19), (2, 1): Q(38, 25),
                                    (2, 0): Q(19, 14)}[c, u], "power")
                else:
                    old = s
    for j in range(9):
        e = Q(j, 8)
        certificate(((1, -1, -4), (0, 1, 2-e), (2, 0, -4)),
                    (-2-e, 2-e), (1, 1, 0), mutation)
        count += 1
    return count, bills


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
    signed_checks = 0

    def split(a, b, inds, r, quota=None):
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
                split(start, end, keep, r//2, p)
    exp = {i for i in first if w[i] > 4*T}
    split(Q(0), Q(turns[-1][0]), exp, T)
    check(exp == visited and len(totals) == 5 and signed_checks, "assignment")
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
        check(mass-cost(ids-{5, 6, 7}) <= 5, "OR loss")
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
        check(any(sum(a) % 6 == 0 for k in range(1, 7)
                  for a in combinations(row, k)), "Davenport")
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
            if mutation == "support":
                touched.clear()
            check(len(basis)<=2 and len(touched)<=2*len(basis), "local rank")
            check(all(not x or i in touched for v in qualifying for i,x in enumerate(v)),
                  "pair support")
            hits += len(qualifying)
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


def mutants():
    jobs = (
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
    print("hazards", *hazards(), "PASS seam 55S mutants", mutants())


if __name__ == "__main__":
    main()
