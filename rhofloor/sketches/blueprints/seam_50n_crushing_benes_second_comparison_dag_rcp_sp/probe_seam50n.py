"""Finite controls for Seam 50N. Every check survives optimized mode."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


class Failed(Exception):
    pass


def check(truth, label):
    if not truth:
        raise Failed(label)


rejected = []


def mutant(label, test, *args):
    try:
        test(*args)
    except Failed as exc:
        check(exc.args == (label,), ("wrong rejection", label, exc.args))
        rejected.append(label)
        return
    raise Failed(("survived", label))


def row_orders(points, edges, wrong=False):
    # Each edge is (row number, column thresholds). Group only demanded edges.
    def before(e, g):
        x, b = e
        z, d = g
        return points[x][0] <= d[0] and points[z][1] <= b[1]

    levels = {}
    for e in sorted(edges, key=lambda t: points[t[0]][0]):
        levels[e] = 1 + max((l for g, l in levels.items() if before(g, e)),
                            default=0)
    orders = []
    for i in range(1, max(levels.values(), default=0) + 1):
        pred = [set() for _ in points]
        for (x, b), level in levels.items():
            if level == i:
                for j, (a, c) in enumerate(points):
                    if a <= b[0] or c <= b[1]:
                        pred[j].add(x)
        seq = []
        while len(seq) < len(points):
            opts = [j for j, s in enumerate(pred) if j not in seq and not s]
            check(opts, "precedence cycle")
            seq.append(opts[0])
            for s in pred:
                s.discard(seq[-1])
        orders.append(seq)
    if wrong:
        orders.pop()
    for x, b in edges:
        check(any(all(min(points[j][t] - b[t] for t in range(2)) > 0
                      for j in seq[:seq.index(x)+1]) for seq in orders),
              "lost demand")
    return len(orders)


def wedges():
    hist = Counter()
    partial = 0
    for n in (3, 4):
        for perm in permutations(range(1, n+1)):
            pts = list(zip(range(1, n+1), perm))
            cuts = list(product(range(n+1), repeat=2))
            adj = {b: {i for i, (u, v) in enumerate(pts)
                       if b[0] < u and b[1] < v} for b in cuts}
            edges = [(i, b) for b in cuts for i in sorted(adj[b])]
            todo = [edges] if n == 4 else (
                [e for j, e in enumerate(edges) if mask >> j & 1]
                for mask in range(1 << len(edges)))
            for demand in todo:
                # Independent matching oracle: a row set needs one private
                # column per member, using the original cross tests.
                def works(rows):
                    return all(any(j == x and adj[b].intersection(rows) == {x}
                                   for j, b in demand) for x in rows)

                opt = max(t for t in range(n+1)
                          if any(works(s) for s in combinations(range(n), t)))
                check(row_orders(pts, demand) == opt, "induced matching")
                hist[opt] += 1
                partial += len(demand) < len(edges)
    mutant("lost demand", row_orders, [(2, 1), (1, 2)],
           [(0, (1, 0)), (1, (0, 1))], True)
    # Six-cycle in three coordinates: all entries except the diagonal.
    pts = [tuple(int(j != i) for j in range(3)) for i in range(3)]
    cuts = [tuple(0 if i == j else -1 for j in range(3)) for i in range(3)]
    for i, j in product(range(3), repeat=2):
        check(all(u > v for u, v in zip(pts[i], cuts[j])) == (i != j),
              "six cycle")
    check(not any(all(s.index(i) < s.index((i+1) % 3) for i in range(3))
                  for s in permutations(range(3))), "cyclic demand")
    print("wedges", tuple(sorted(hist.items())), partial)


def sign(x, word):
    return bool(word[abs(x)-1]) == (x > 0)


def contradiction(n, exclusions):
    arcs = {i: set() for i in range(-n, n+1) if i}
    for a, b in exclusions:
        arcs[a].add(-b)
        arcs[b].add(-a)

    def path(a):
        queue = deque([[a]])
        seen = {a}
        while queue:
            p = queue.popleft()
            if p[-1] == -a:
                return p
            for j in sorted(arcs[p[-1]] - seen):
                queue.append(p + [j])
                seen.add(j)
        return None

    for a in range(1, n+1):
        p, s = path(a), path(-a)
        if p and s:
            return p, s
    return None


def replay(n, exclusions, paths):
    for p in paths:
        check(p[0] == -p[-1] and len(p) <= 2*n, "path endpoints")
        for a, b in zip(p, p[1:]):
            check((a, -b) in exclusions or (-b, a) in exclusions,
                  "missing exclusion")
    for w in product(range(2), repeat=n):
        p = paths[0 if sign(paths[0][0], w) else 1]
        check(sign(p[0], w), "wrong guard")
        for a, b in zip(p, p[1:]):
            if not sign(b, w):
                check(sign(a, w) and sign(-b, w), "wrong exit")
                break
        else:
            raise Failed("uncovered path")


def implications():
    counts = Counter()
    for n, limit in ((2, 8), (3, 5)):
        lits = list(range(-n, 0)) + list(range(1, n+1))
        pairs = [(a, a) for a in lits] + [(a, b) for a, b in
                                         combinations(lits, 2) if a != -b]
        for length in range(limit+1):
            for ex in combinations(pairs, length):
                sat = any(not any(sign(a, w) and sign(b, w) for a, b in ex)
                          for w in product(range(2), repeat=n))
                paths = contradiction(n, ex)
                check(bool(paths) != sat, "SCC oracle")
                if paths:
                    replay(n, ex, paths)
                counts[n, int(sat)] += 1
    ex = ((1, 2), (1, -2), (-1, 2), (-1, -2))
    paths = contradiction(2, ex)
    mutant("missing exclusion", replay, 2, ex[1:], paths)
    mutant("wrong guard", replay, 2, ex, (paths[0], paths[0]))
    # A real cube implication can escape all unary and binary exclusions.
    actual = {(x, y, x*y) for x, y in product(range(2), repeat=2)}
    fake = (1, 1, 0)
    check(fake not in actual and all(any(all(v[j] == fake[j] for j in s)
                                         for v in actual)
                                      for s in combinations(range(3), 2)),
          "ternary merge")
    print("implications", tuple(sorted(counts.items())))


def gate(bits, damage=None):
    # Test gate outputs against the position of the hot bit, including units.
    states = [bits[0]]
    for j, val in enumerate(bits[1:], 1):
        w = int(bool(states[-1] or val))
        if damage == j:
            w ^= 1
        states.append(w)
    return states


def one_hot(n, damage=None):
    for hot in range(n):
        inputs = [int(i == hot) for i in range(n)]
        states = gate(inputs, damage)
        for j, flag in enumerate(states):
            check(flag == int(j >= hot), "OR flag")
            if j:
                a, b = states[j-1], inputs[j]
                check((not a or flag) and (not b or flag) and
                      (not flag or a or b), "OR clauses")
        check(states[-1] == 1, "unit")


def check_exclusion(broken=False):
    # Input slacks x, y and a store slack -x-y-1. The combined sum is -1.
    # Probe the binary negative-sum tree on signed integer slacks too.
    for x, y in product(range(-3, 4), repeat=2):
        store = -x-y-1
        if store >= 0:
            check(x+y < 0, "negative root")
            flag_a = (x < 0)
            flag_b = (y < 0 and not broken)
            check(flag_a == (x <= -1) and flag_b == (y <= -1),
                  "negative summand")
            check(flag_a or flag_b, "infeasible leaf")


def guard_cores(damage=False):
    # Excluding every complete 3-bit word requires genuine ternary clauses.
    # Restricting the first variable leaves two independent path problems.
    words = list(product(range(2), repeat=3))
    for g in range(2):
        ex = []
        for a, b, c in words:
            if a == g:
                ex.append((1 if b else -1, 2 if c else -2))
        if damage:
            ex.pop()
        paths = contradiction(2, ex)
        check(paths is not None, "guarded paths")
        replay(2, ex, paths)


def coupled_cell(q, broken=False):
    for a, b in product(range(q), repeat=2):
        left = [int(a == i) for i in range(q)]
        right = [int(b == i) for i in range(q)]
        outputs = [0]*q
        for i, j in product(range(q), repeat=2):
            if left[i] and right[j]:
                outputs[(i+j+int(broken)) % q] = 1
        for t, flag in enumerate(outputs):
            check(flag == int((t-a) % q == b), "Latin flag")
        for i, j in product(range(q), repeat=2):
            check(not left[i] or not right[j] or outputs[(i+j) % q],
                  "Latin clause")


def clone_words(s, omit=False):
    h = s.bit_length()-1
    words = []
    for w in product(range(s), repeat=4):
        ok = True
        for j in range(h-int(omit)):
            bits = tuple(t >> j & 1 for t in w)
            for forbidden in product(range(2), repeat=4):
                if sum(forbidden) % 2 and bits == forbidden:
                    ok = False
        check(ok == (w[0] ^ w[1] ^ w[2] == w[3]), "parity gate")
        if ok:
            words.append(w)
    return words


def clone_flags(s, corrupt=False):
    # Enumerate even inconsistent clone inputs. Compare the entire
    # implication/decoder acceptance flag with the direct one-hot language.
    for hot, address, active in product(range(1 << s), range(s), range(2)):
        bits = [(hot >> j) & 1 for j in range(s)]
        pref = gate(bits)
        for j, b in enumerate(pref):
            check(b == int(hot % (2 << j) != 0), "clone OR flag")
        links = []
        for j, bit in enumerate(bits):
            for pos in range(s.bit_length()-1):
                flag = not bit or (j >> pos & 1) == (address >> pos & 1)
                if corrupt and pos == 0:
                    flag = not flag
                check(flag == (not (hot & (1 << j)) or
                               not ((j ^ address) & (1 << pos))),
                      "clone digit flag")
                links.append(flag)
        accept = (not active or pref[-1]) and (active or not any(bits))
        accept = accept and all(links)
        check(accept == (hot == active << address), "clone acceptance")


def midpoint(words):
    distances = Counter()
    for a, b in combinations(words, 2):
        for t in words:
            literal_sum_twice = sum((x != z) + (y != z)
                                    for x, y, z in zip(a, b, t))
            check(literal_sum_twice >= 2, "midpoint")
        distances[sum(x != y for x, y in zip(a, b))] += 1
    return tuple(sorted(distances.items()))


def crossing():
    check_exclusion()
    mutant("negative summand", check_exclusion, True)
    guard_cores()
    mutant("guarded paths", guard_cores, True)
    for n in (2, 3, 4, 8):
        one_hot(n)
        for j in range(1, n):
            mutant("OR flag", one_hot, n, j)
        coupled_cell(n)
    mutant("Latin flag", coupled_cell, 4, True)
    clone_flags(4)
    mutant("clone digit flag", clone_flags, 4, True)
    mutant("parity gate", clone_words, 4, True)
    words = clone_words(4)
    check(len(words) == 4**3, "number of codewords")
    mutant("midpoint", midpoint, [(0, 0, 0, 0), (0, 0, 0, 1)])
    # Original formula, q=3, m=3. Address zero for noncolliders.
    answers = []
    for i, j in combinations(range(4), 2):
        for u, v, c in product((1, 2), repeat=3):
            answers.append(((i, u), (j, v), c))
    active = []
    for a, b, c in answers:
        other = iter(d for d in range(3) if d != c)
        pointers = {a, b}
        colors = {(i, j): 0 for i, j in product(range(4), range(3))}
        colors[a] = colors[b] = c
        for i in range(4):
            if i not in (a[0], b[0]):
                pointers.add((i, 0))
                colors[i, 0] = next(other)
        bad = [(s, t, colors[s]) for s, t in combinations(sorted(pointers), 2)
               if colors[s] == colors[t]]
        check(bad == [(a, b, c)], "unique fault")
        active.append([sum((s not in pointers, t not in pointers,
                            colors[s] != d, colors[t] != d))
                       for s, t, d in answers])
    check(all(l >= 2 if i != j else l == 0 for i, row in enumerate(active)
              for j, l in enumerate(row)), "old midpoint distance")
    # Coupled crossing: all physical tables and pointers, q=m=2.
    hist = Counter()
    for x in product(range(2), repeat=3):
        chosen = [2*j+x[j] for j in range(3)]
        for u in product(range(2), repeat=6):
            table = Counter()
            for v in product(range(2), repeat=6):
                # z is permuted by a swap within each position.
                vals = tuple(u[j] ^ v[j ^ 1] for j in chosen)
                table[vals] += 1
                hist[sum(vals[i] == vals[j] for i, j in
                         combinations(range(3), 2))] += 1
            check(len(table) == 8 and set(table.values()) == {8}, "full law")
    check(hist[0] == 0, "coupled coverage")
    print("crossing", len(answers), len(words), midpoint(words),
          tuple(sorted(hist.items())))


def routing(perm):
    n = len(perm)
    if n == 2:
        return [[i, perm[i]] for i in range(2)]
    inv = [0]*n
    for i, j in enumerate(perm):
        inv[j] = i
    color = {}
    for start in range(n):
        if start not in color:
            color[start] = 0
            stack = [start]
            while stack:
                i = stack.pop()
                for j in (i ^ 1, inv[perm[i] ^ 1]):
                    if j not in color:
                        color[j] = 1-color[i]
                        stack.append(j)
                    check(color[j] != color[i], "bad switch")
    paths = [None]*n
    for c in range(2):
        ids = sorted(i for i in range(n) if color[i] == c)
        sub = routing([perm[j]//2 for j in ids])
        for j, path in zip(ids, sub):
            paths[j] = [j] + [2*x+c for x in path] + [perm[j]]
    return paths


def verify_paths(p, paths):
    for j, layer in enumerate(zip(*paths)):
        check(sorted(layer) == list(range(8)), "wire collision")
        if j:
            bit = (0, 1, 2, 1, 0)[j-1]
            check(all(v ^ path[j-1] in (0, 1 << bit)
                      for v, path in zip(layer, paths)), "wrong stage")
    check(all(len(path) == 6 and (path[0], path[-1]) == (i, p[i])
              for i, path in enumerate(paths)), "endpoints")


def bands(parity=True, masks=(1, 2)):
    total = private = 0
    for bits in product(range(2), repeat=8):
        for row, col in product(range(4), repeat=2):
            s = sum(bits)
            u = sum(bits[1::2])
            lhs = abs(2*(row-col) + int(parity)*(1-s))
            flags = [lhs <= 16*(s-sum(bits[2*c:2*c+2]))+2*u for c in range(4)]
            for c, flag in enumerate(flags):
                outside = any(bit for j, bit in enumerate(bits) if j//2 != c)
                if s <= 1 or outside:
                    want = outside or (s == 1 and
                                       abs(row-col) <= bits[2*c+1])
                    check(flag == want, "band flag")
                else:
                    # Multiple selectors, both within the same band.
                    check(flag == (row-col in (0, 1)), "double selection")
            a, b = (flags[i] for i in masks)
            check(not flags[0] or a or b, "mask cover")
            total += 1
            private += int(flags[0] and (a != b))
    return total, private


def bypass(different=True):
    # Positive ray on the crossing, 4 bands and 3 codes.
    full = set(product(range(4), range(3)))
    exits = [(1, 0), (2 if different else 1, 1)]
    sets = [{(b, t) for b, t in full if b != c or t == j} for c, j in exits]
    check(sets[0] | sets[1] == full, "bad bypass")
    for codes in product(range(3), repeat=4):
        trimmed = [{r for r in full if r[0] != i} for i in range(4)]
        for i, s in enumerate(trimmed):
            orig = s | {(i, codes[i])}
            check(s <= orig, "inner")
            check(orig <= trimmed[(i+1) % 4] | trimmed[(i+2) % 4],
                  "simultaneous deletion")
            check((i, codes[i]) not in s, "demand lost after injection")


def first_pivot(slices, earlier, clip, cheap, w):
    active = clip & slices[w]
    check(not any(active <= slices[j] & clip and
                  any(slices[j] & clip <= u for u in cheap) for j in earlier),
          "dominated pivot")


def networks():
    count = 0
    for p in permutations(range(8)):
        verify_paths(p, routing(p))
        count += 1
    check(count == factorial(8), "permutation count")
    p = list(range(8))
    paths = routing(p)
    paths[0][2] = paths[1][2]
    mutant("wire collision", verify_paths, p, paths)
    mutant("band flag", bands, False)
    mutant("mask cover", bands, True, (1, 1))
    bypass()
    mutant("bad bypass", bypass, False)
    slices = [{0}, {1}, {0, 1}, {0, 2}, {0, 1, 2}]
    first_pivot(slices, (0, 1), {0, 1, 2}, slices[:2], 2)
    mutant("dominated pivot", first_pivot, slices, (4,), {0, 1},
           [{0, 1}], 2)
    print("network", count, *bands())


def dense(matrix, modulus):
    n = len(matrix)
    def mv(u):
        return tuple(sum(a*b for a, b in zip(row, u)) for row in matrix)
    vectors = list(product(range(modulus), repeat=n))
    images = [mv(u) for u in vectors]
    check(len({tuple(x % modulus for x in im) for im in images})
          == len(vectors), "conditional bijection")
    # Every conditioning on either array. Test simultaneous, not marginal.
    hits = Counter()
    for v in images:
        joint = set()
        for u in images:
            code = tuple(x+y for x, y in zip(u, v))
            joint.add(tuple(x % modulus for x in code))
            hits[sum(t < 2 for t in code)] += 1
        check(len(joint) == len(vectors), "two-table law")
    return tuple(sorted(hits.items()))


def strength(mat):
    words = product(range(3), repeat=len(mat))
    distance = min(sum(sum(a*c for a, c in zip(w, col)) % 3 != 0
                       for col in zip(*mat))
                   for w in words if 1 <= sum(a != 0 for a in w) <= 2)
    check(distance*4 > len(mat), "short combinations")
    return distance


def injections(use_stripe=True, shift=0, flip=False):
    # Four low-bit addresses independent of two code digits and the band.
    forced = Counter()
    for address, band, kind, code, b in product(range(4), range(4),
                                                range(2), range(8), range(8)):
        selectors = [int(address == j) for j in range(4)]
        flags = [sum(x for j, x in enumerate(selectors) if i != j) == 0
                 for i in range(4)]
        for i, flag in enumerate(flags):
            check(flag == (i == address), "address flag")
        nxt = next(i for i, bit in enumerate(flags) if bit)
        delta = 2*(code-b)
        rhs = 32*int(band != nxt) + 2*kind
        lo, hi = delta >= -rhs+shift, (delta <= rhs) ^ flip
        check(lo == (address != band or code+kind >= b), "lower flag")
        check(hi == (address != band or b+kind >= code), "upper flag")
        arrive = lo and hi
        check(arrive == (address != band or abs(code-b) <= kind),
              "diagnostic flags")
        if arrive and band == nxt:
            keep = band != nxt or (use_stripe and abs(delta) <= rhs)
            check(keep, "forced stripe")
            forced[kind] += 1
    return tuple(sorted(forced.items()))


def codes():
    mat = ((3, 2, 4), (4, 5, 6), (2, 4, 7))
    mutant("conditional bijection", dense, ((2, 2), (2, 2)), 4)
    mutant("forced stripe", injections, False)
    mutant("lower flag", injections, True, 1)
    mutant("upper flag", injections, True, 0, True)
    mutant("short combinations", strength, ((3, 6), (2, 3)))
    print("dense", dense(mat, 4), strength(mat), injections())


def pebble(reverse=False):
    # Proof edges point toward layer 0. Single-target configurations.
    pred = [0]*16
    for i, t in enumerate((0, 1, 0)):
        for j in range(4):
            pred[4*i+j] = (1 << (4*i+4+j)) | (1 << (4*i+4+(j ^ (1 << t))))
    def reachable(cap):
        seen = {0}
        queue = deque([0])
        while queue:
            s = queue.popleft()
            if s & 1:
                return True
            for v, need in enumerate(pred):
                if (s >> v & 1) or (s.bit_count() < cap and s & need == need):
                    nxt = s ^ (1 << v)
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
        return False

    reached = {0 if reverse else 12}
    sizes = []
    for _ in range(3):
        mask = sum(1 << i for i in reached)
        reached.update(i for i, p in enumerate(pred) if p & mask)
        sizes.append(len(reached))
    price = next(i for i in range(1, 6) if reachable(i))
    check(sizes == [3, 7, 11] and price == 5, "forward balls")
    # Exact tail used by the union bound on a miniature network.
    exact = sum(Fraction(comb(16, j)*7**(16-j), 8**16) for j in range(8, 17))
    check(exact <= Fraction(2**16, 8**8), "hit tail")
    print("pebble", price, tuple(sizes), str(exact))


def budget(charge, volume, bits, p, digits, capacity, tail, need):
    check(4*charge <= volume, "sweep charge")
    check(64*bits <= p, "advice bits")
    check(digits <= capacity, "digit space")
    check(tail > need, "tail exponent")


def parameters():
    # Powers are compared in binary exponents. Do not materialize m**k.
    cases, levels = 0, 0
    for l, a in product((512, 1024, 2048), (16, 20, 32)):
        q, m = 1 << l, 1 << (l*a)
        k, hlog = q+1, 1+l
        # Unguarded, guarded, and larger spread tests.
        for exp in (3, 4, a-2):
            r = q**exp
            p = (r//64)//(256*q*hlog)
            # The bound allows the full charge floor m^k/(4r^k).
            # Compare logs of that exact power of two, and use inclusive
            # bounds for number of named lists, order representations, advice.
            logx = a*l*k
            loglists = (a-exp)*l*k-2
            check(loglists + 2 + exp*l*k == logx, "tight list limit")
            check(64*(loglists+2*logx+4) <= p, "representation count")
            guards = k*l+q if exp >= 4 else 1
            check(64*guards*(logx+1) <= p, "guard advice")
            cases += 1
        b, f = 1 << (l//16), 32*a
        r = m//b
        t, depth = 1 << (l//2), 0
        while t*f <= q//2:
            depth += 1
            last = t
            t *= f
        check(t <= q//2 < t*f, "last scale")
        d = depth//2
        levels += depth
        logR = (l//16)*d
        p = (r//64)//((1 << 18)*q*q*hlog)
        g = p//((1 << 14)*depth)
        z = q//(256*f*f)
        j = (1 << (l//2))//128
        rank = (a-2)*k
        h = (m//(64*a*a*l)).bit_length()-1
        n = 1 << h
        vertices = 2*h*n
        digits = rank-a-3
        check(n*64*a*a*l <= m < 2*n*64*a*a*l, "wire scale")
        check(14*vertices < q**(a+3), "no overflow")
        check(4*(q+1)*(m//q**2) < vertices, "distance versus deletion")
        check(d+16*(a+1)+32*z < k and b >= 8, "pointer allocation")
        check(3+logR+l*(z+a+1)+(a*l-l//16) < a*l*last, "coarse pool")
        check(l*(2*k-a-1)-3-logR > 4*l, "fine pool")
        # 3J + 2(K+1) at their respective rates; ceil log2 factors 2,2,
        # then another bit for their sum.
        loss = min((z-j-a-3)*l-2, (digits-(a-5)*k)*l-2)-1
        budget(1, 4, p//64, p, vertices*digits, k*m,
               loss*(n//16), logR+vertices+2*g)
    exact = [3, 12, 7, 448, 17, 17, 19, 18]
    budget(*exact)
    for pos, label in enumerate(("sweep charge", "advice bits",
                                 "digit space", "tail exponent")):
        args = exact.copy()
        args[2*pos+1] += 1 if pos == 3 else -1
        mutant(label, budget, *args)
    print("budgets", cases, levels)


def main():
    wedges()
    implications()
    crossing()
    networks()
    codes()
    pebble()
    mutant("forward balls", pebble, True)
    parameters()
    print("mutants", len(rejected), len(set(rejected)))
    print("PASS seam 50N")


if __name__ == "__main__":
    main()
