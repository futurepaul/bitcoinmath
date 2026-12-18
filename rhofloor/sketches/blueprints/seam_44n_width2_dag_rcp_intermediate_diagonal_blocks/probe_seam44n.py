"""Exact finite checks for Seam 44N. No sampling by floating point."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def subsets(items):
    seq = tuple(items)
    return [frozenset(s) for i in range(len(seq) + 1) for s in combinations(seq, i)]


def triangle(pairs, ys):
    slices = [{x for x, z in pairs if z == y} for y in ys]
    return all(a <= b or b <= a for a, b in combinations(slices, 2))


def geometry(row, col, rho, kappa, weights=None):
    nx, ny = len(row), len(col)
    if weights is None:
        weights = [1]*ny
    levels = (2 * nx).bit_length()
    g = levels**2
    groups = defaultdict(lambda: defaultdict(list))
    f = set()
    for x, (a, b) in enumerate(row):
        for y, (c, d) in enumerate(col):
            if a > c or b > d:
                continue
            left, right = (2*a - 1, 2*b - 1), (2*c, 2*d)
            depth = tuple((i ^ j).bit_length() for i, j in zip(left, right))
            idx = tuple(i >> t for i, t in zip(left, depth))
            for i, j, t in zip(left, right, depth):
                check(i >> t == j >> t and i >> (t-1) & 1 == 0
                      and j >> (t-1) & 1 == 1, "first difference")
            groups[depth][idx].append((x, y))
            f.add((x, y))
    lost, pieces, peak = set(), [], 0
    flags = Counter()
    for layer in groups.values():
        cells, seen_x, seen_y = {}, set(), set()
        for key, pairs in layer.items():
            xx, yy = map(set, zip(*pairs))
            check(set(pairs) == set(product(xx, yy)), "not rectangular")
            check(not (xx & seen_x or yy & seen_y), "layer disjointness")
            seen_x.update(xx)
            seen_y.update(yy)
            if len(xx) < rho * nx:
                flags["thin row"] += 1
            elif sum(weights[y] for y in yy) < kappa * sum(weights):
                lost.update(yy)
                flags["thin column"] += 1
            else:
                cells[key] = xx, yy
        length, chains = {}, defaultdict(list)
        for key in sorted(cells):
            j = 1 + max((v for k, v in length.items() if k[1] > key[1]), default=0)
            length[key] = j
            chains[j].append(key)
        best = 0
        for anti in subsets(cells):
            if all((a-c)*(b-d) < 0 for (a, b), (c, d) in combinations(anti, 2)):
                best = max(best, len(anti))
                for i, j in permutations(anti, 2):
                    check(not f.intersection(product(cells[i][0], cells[j][1])),
                          "cross in induced diagonal")
        check(best == len(chains), "chain duality")
        peak = max(peak, best)
        for chain in chains.values():
            piece = set()
            flags["stitch"] += len(chain) > 1
            for i, k in enumerate(chain):
                for z in chain[i:]:
                    piece.update(product(cells[k][0], cells[z][1]))
            check(piece <= f and triangle(piece, range(ny)), "invalid stitched piece")
            pieces.append(piece)
    check(sum(weights[y] for y in lost) <= g*kappa*sum(weights)/rho and len(pieces) <= g*peak, "geometry costs")
    missed = f.difference(*pieces)
    for dim, n in enumerate((nx, ny)):
        for j in range(n):
            check(sum(any(p[dim] == j for p in pc) for pc in pieces) <= g,
                  "incidence overflow")
    for y in set(range(ny)) - lost:
        check(sum(v == y for _, v in missed) <= g*rho*nx, "residue")
    return flags, peak, len(missed), len(lost)


def geometry_checks():
    flags = Counter()
    cases = 0
    for order in permutations(range(1, 4)):
        row = list(zip(range(1, 4), order))
        for col in combinations(tuple(product(range(4), repeat=2)), 3):
            got, peak, _, _ = geometry(row, col, F(1, 100), F(1, 10000))
            flags.update(got)
            flags["anti"] += peak >= 2
            cases += 1
    # Strict subunit budgets with integer column multiplicities.
    n = 1024
    row = [(i, i) for i in range(1, n+1)]
    col = [(1, 1), (512, 512)]
    rho, kap = F(1, 256), F(1, 2**16)
    g = (2*n).bit_length()**2
    check(1 < g*rho*n < n and 0 < g*kap/rho < 1, "strict costs")
    got, _, missed, lost = geometry(row, col, rho, kap, [2**17-1, 1])
    flags.update(got)
    check(lost == 1 and missed > 0 and all(flags[i] > 0 for i in
          ("thin row", "thin column", "anti", "stitch")), flags)
    print("geometry", cases, "matrices tested with chains and induced crosses", dict(flags))


def spread(sets, base):
    count = Counter(z for s in sets for z in subsets(s))
    return all(c * base**len(z) <= len(sets) for z, c in count.items())


def core_check():
    # A real extracted core and strict inequality (5), with nonempty residue.
    m, k, r, t = 16, 3, 2, 2
    bad = [frozenset(enumerate((0, a, b))) for a, b in product(range(m), repeat=2)]
    counts = Counter(z for s in bad for z in subsets(s))
    core = max(counts, key=lambda z: counts[z] * r**len(z))
    cls = [s - core for s in bad if core <= s]
    check(F(len(bad), m**k) > F(r, m)**t and 0 < len(core) < t, "maximizer")
    check(spread(cls, r) and len(cls) > m**(k-t), "core residual")
    check(0 < F(r*m**(k-t), 8) < len(cls)/F(4), "nonzero loss")
    # Uniform palette injection after conditioning, grouped by dyadic length.
    for b in range(1, 48):
        falling = 1
        for j in range(1, b+1):
            falling *= b-j+1
            check(falling*3**j >= b**j, "palette factorial")
    example = [{i} for i in range(16)] + [{20+2*i, 21+2*i} for i in range(16)]
    buckets = defaultdict(list)
    for w in example:
        buckets[len(w).bit_length()-1].append(w)
    selected = max(buckets.values(), key=len)
    check(spread(example, 4) and len(selected)*2 >= len(example)
          and spread(selected, 2), "bucket conditioning")
    # A row with q+1 selected positions always supplies a collision.
    q = 3
    for colors in product(range(q), repeat=q+1):
        pairs = [(i, j) for i, j in combinations(range(q+1), 2) if colors[i] == colors[j]]
        check(pairs, "pointer pigeonhole")
    for u, v, d in product(range(2), repeat=3):
        check(bool((not u or d) and (not v or d) and (u or v or not d)) ==
              (d == (u | v)), "prefix encoding")


def completion():
    # C already has two distinct colors. A 3-cell witness shares just one.
    q = 3
    fixed = (0, 1)
    grid = list(product(range(q), repeat=2))
    ok = {z: int(len(set((fixed[0],) + z)) == 3) for z in grid}
    prob = F(sum(ok.values()), len(grid))
    check(prob == F(2, 9) and len(fixed)+2 > q, "intersection-only extension")
    terms = {}
    for z in grid:
        for a in subsets((0, 1)):
            total = F(0)
            for b in subsets(a):
                group = [w for w in grid if all(w[j] == z[j] for j in b)]
                mean = F(sum(ok[w] for w in group), len(group))/prob
                check(mean <= q**len(b), "conditional atom")
                total += (-1)**(len(a)-len(b)) * mean
            check(abs(total) <= (q+1)**len(a), "sup norm")
            terms[z, a] = total
        check(sum(terms[z, a] for a in subsets((0, 1))) == ok[z]/prob, "expansion")
    for z, a in terms:
        for i in a:
            check(sum(terms[w, a] for w in grid if w[1-i] == z[1-i]) == 0,
                  "singleton cancellation")
    # Exact binomial second and fourth moments over disjoint residual pairs.
    n = 64
    sets = [frozenset((2*i, 2*i+1)) for i in range(n)]
    check(spread(sets, 8), "pair spread")
    law = [comb(n, j)*prob**j*(1-prob)**(n-j) for j in range(n+1)]
    check(sum(law) == 1, "probability law")
    moments = [sum(v*(F(j, n)/prob - 1)**p for j, v in enumerate(law)) for p in (2, 4)]
    check(0 < law[0] < moments[1] < moments[0] < 1, "moment bound")
    # Enumerate the repeat condition on four nonempty subsets of three cells.
    survivors = 0
    for seq in product(subsets(range(3))[1:], repeat=4):
        c = Counter(i for z in seq for i in z)
        if min(c.values()) > 1:
            s = sum(map(len, seq))
            check(2*(s-len(c)) >= s, "too few repeats")
            survivors += 1
    print("completion", prob, "central moments", *moments, "repeat tuples", survivors)


def child_prefixes():
    # 12 distinct fresh cells after the fixed core, each witness adds one.
    # Independent 3-color bits compressed to success/failure with exact weights.
    n, R, r = 12, 2, 12
    rows = list(range(n))
    orders = [rows, rows[::-1]]
    size = (R*n + r-1)//r
    check(2*R < r and spread([{i} for i in rows], r), "ambient spread")
    for order in orders:
        check(spread([{i} for i in order[:size]], R), "prefix spread")
    loss = [0, 0]
    exceptional = covered = 0
    for mask in range(1 << n):
        weight = 2**mask.bit_count()
        union = set()
        for j, order in enumerate(orders):
            first = next((pos for pos, x in enumerate(order) if mask >> x & 1), n)
            union.update(order[:first])
            if first >= size:
                loss[j] += weight
        # One error, and the largest covered prefix in a third order.
        union.add(0)
        parent = next((x for x in rows if x not in union), n)
        if parent == n:
            covered += weight
        if all(any(mask >> x & 1 for x in order[:size]) for order in orders):
            check(len(union) < n * F(3, 4) and parent < n, "fixed last row")
        else:
            exceptional += weight
    check(loss == [3**(n-size)]*2, "partition weights")
    check(0 < covered <= exceptional < sum(loss) < 3**n, "prefix union")
    print("prefix", F(covered, 3**n), "<=", F(exceptional, 3**n), "<=", F(sum(loss), 3**n))


def adaptive():
    cases = fails = 0
    arcs = [(), (0,), (0,), (1, 2)]
    for masks in product(range(8), repeat=4):
        scales = []
        skipped = []
        for v, pred in enumerate(arcs):
            source = max(pred, key=lambda k: scales[k], default=None)
            start = 0 if source is None else scales[source]
            j = next((i for i in range(start, 3) if masks[v] & (1 << i)), 3)
            scales.append(j)
            skipped.append(([] if source is None else skipped[source]) + [v]*(j-start))
            if j == 3:
                path = skipped[-1]
                check(len(path) == 3 and all(not (masks[w] >> i & 1)
                      for i, w in enumerate(path)), "bad chain")
                check(all(x == y or x in arcs[y] or (x, y) == (0, 3)
                          for x, y in zip(path, path[1:])), "reachability")
                fails += 1
                break
        legal = any(all(m >> s & 1 for m, s in zip(masks, trial)) and
                    all(trial[i] <= trial[v] for v in range(4) for i in arcs[v])
                    for trial in product(range(3), repeat=4))
        check(legal == (max(scales) < 3), "greedy vs exact")
        cases += 1
    check(0 < fails < cases, "adaptive examples")
    print("adaptive diamond", cases, "assignments of pass sets,", fails, "path obstructions")


def tagged(h, threshold):
    j = 0
    trace = []
    for i in reversed(range(h.bit_length())):
        e = 1 << i
        check(j % (2*e) == 0, "tag alignment")
        trial = max(1, h+1-j-e)
        tag = (j, trial)
        flag = (j, trial >= threshold and j+e <= h)
        if flag[1]:
            j += e
        trace.append((tag, flag, j))
    check(j-h-1 == -threshold, "first successful lookup")
    return trace


def search_predicates():
    for h in range(1, 34):
        traces = [tagged(h, i) for i in range(1, h+2)]
        for i, j in combinations(range(len(traces)), 2):
            for step1, step2 in zip(traces[i], traces[j]):
                check(all(a >= b for a, b in zip(step1, step2)), "tag monotonicity")
    # Required column test with largest possible rejecting predicate:
    # a column's first operand accepts exactly when z > beta1.
    cand = (-3, -1, 0, 2, 4)
    tested = 0
    for u, v, a, b, z in product((1, 2, 3), (1, 2), range(-3, 4), range(-3, 4),
                                  range(-12, 13)):
        for side in (0, 1):
            needed = z >= u*a+v*b if not side else z <= u*a+v*b+u+v-1
            if not side and a not in cand:
                continue
            left = [x for x in cand if x >= a+side]
            direct = any((z-u*x)//v >= b+side for x in left)
            lookup = bool(left and (z-u*left[0])//v >= b+side)
            check(direct == lookup and (not needed or lookup == (not side)), "combination")
            tested += 1
    for a, b, d, z in product(range(-4, 5), range(-4, 5), (2, 3), range(-7, 8)):
        check((d*a <= z) == (a <= z//d) and (z <= d*b+d-1) == (z//d <= b),
              "scaling")
        check((z <= b//d) == (d*z <= b), "rounding")
        check(a + (-a) == 0 and b + (-1-b) == -1, "cut endpoints")
    # Incomparable endpoints, a strict comparison superset, and exact guards.
    alpha = [(2, 0), (0, 2), (1, 1)]
    beta = [(2, 2), (2, 0), (0, 2), (1, 1)]
    le = lambda a, b: all(i <= j for i, j in zip(a, b))
    falsity = {(i, j) for i, a in enumerate(alpha) for j, b in enumerate(beta) if le(a, b)}
    comparisons = set()
    for j, b in enumerate(beta):
        order = sorted(range(3), key=lambda i: (i, j) not in falsity)
        pieces = {(i, j) for i in order if (i, j) in falsity}
        maxima = [tuple(map(max, zip(*(alpha[i] for i in order[:l])))) for l in range(1, 4)]
        first = lambda pred: next((k for k, z in enumerate(maxima, 1) if pred(z)), 4)
        # All-one row / all-zero column predicates satisfy (7) and maximize spurious pairs.
        for worst in (False, True):
            rs = [first(lambda z: worst or le(a, z)) for a in alpha]
            cs = [first(lambda z: not worst and not le(z, c)) for c in beta]
            current = {(i, k) for i in range(3) for k in range(4) if rs[i] < cs[k]}
            check(pieces <= current and triangle(current, range(4)), "guard containment")
            if worst:
                check(len(current) == 12 and len(pieces) < 12, "strict enlargement")
        comparisons |= pieces
    check(comparisons == falsity, "exact use")
    params = list(product(range(-1, 4), repeat=2))
    for i, j, a, b in product(range(3), range(4), params, params):
        if le(a, b) and le(alpha[i], a) and le(b, beta[j]):
            check((i, j) in comparisons, "ordered use missing")
    print("tree predicates", tested, "combinations and", 12*len(params)**2, "ordered-use trials")


def random_search():
    # Two-sided compression including a bad representative, a depth discard
    # and a nonempty retained triangle. Use row multiplicities literally.
    aa = [{2}] + [{0} for _ in range(4)] + [{1} for _ in range(4)] + [set()]*7
    bb = [{0}, {0, 1}] + [set()]*14
    heights = [5, 9] + [0]*14
    pairs = {(x, y) for y, h in enumerate(heights) for x in range(h)}
    errors = {(x, y) for x, y in pairs if not aa[x] & bb[y]}
    check(errors == {(0, 0), (0, 1)} and triangle(pairs, range(16)), "initial residue")
    check(all(sum(j <= z for z in side) <= 1 for side in (aa, bb)
              for j in map(set, combinations(range(3), 2))), "distinct-label expansion")
    costs = []
    good = 0
    for coin in product(range(2), repeat=2):
        reserved, tree = set(), {}
        key = frozenset()
        while len(key) < 2:
            choices = [x for x, row in enumerate(aa) if row.isdisjoint(key)]
            pref = choices[:2]
            reserved.update(pref)
            rep = pref[coin[len(key)]]
            ans = next(iter(aa[rep]))
            check(ans not in key, "distinct branch")
            tree[key] = pref, ans
            key = key | {ans}
        live = set(range(len(aa))) - reserved
        columns, fail, deep = {}, set(), set()
        for y, col in enumerate(bb):
            key = frozenset()
            while len(key) < 2:
                pref, ans = tree[key]
                if (pref[-1], y) not in pairs:
                    columns[y] = key
                    break
                if ans not in col:
                    fail.add(y)
                    break
                key = key | {ans}
            else:
                deep.add(y)
        costs.append(len(fail))
        for x, y in pairs:
            if x in live and y in columns:
                check(bool(aa[x] & columns[y]), "column greedy")
        if not fail and deep:
            good += 1
            check(len(reserved) <= 4 and len(deep) == 1, "reservation and expansion")
            for x in live:
                seen = set()
                while len(seen) < 2:
                    cand = [y for y in columns if seen.isdisjoint(bb[y])]
                    if not cand:
                        break
                    y = max(cand, key=lambda j: heights[j])
                    if (x, y) not in pairs:
                        break
                    seen.add(next(iter(aa[x] & columns[y])))
                check(len(seen) < 2 and all((x, y) not in pairs or seen & bb[y]
                                            for y in columns), "transpose")
            check(any((x, y) in pairs for x in live for y in columns), "live nonempty")
    check(0 < F(sum(costs), 64) < F(1, 2) and 0 < good < 4, "sampling")
    print("two-sided greedy", good, "good trees, mean lost column mass", F(sum(costs), 64))


def regime_checks():
    # Represent huge powers by integer exponents. Comparing rational powers
    # this way avoids underflow and allocations proportional to q^2.
    h = 128
    q = 1 << h
    a, k, u = 16, q+1, q//4
    H = h+1
    m, r, R = q**a, q**6, q**3*H**6
    p = R//(2**18*q*q*H)
    D = a*h*k + 2
    g = D**2
    check(0 < 2*p*H < R and (32*q)**2*(2*p*H)*64 <= R, "moment series")
    check(8*g < r < m, "nontrivial top thickness and error")
    check(2*(2*g+4)*R < r and 8*R < 3*m, "prefix and root slack")
    bits = 3*a*k*h
    loss_bits = 2*bits + k*(k*m+1).bit_length()
    check(4*(loss_bits+2) < 3*p and p >= 4, "column loss")
    check((8*g).bit_length() < u*h and u*h + g.bit_length() + a*h*k < bits,
          "row budget")
    for t in (u, k//2, k-2, k):
        order = ((a-6)*t-2*u)*h
        block = a*(t-3)*h
        check(0 < order < order+g.bit_length() < block, "large thick obstruction")
        check(block + 2*h < (a*t-6)*h and 3+2*h < u*h, "column thickness and loss")
        check((a-6)*t*h < (a*t-6)*h+3, "positive error gap")
        check(t*a*h >= a*h and h*(6*t-3*a) > 0, "grid charge")
    check(((a-6)*k-2*u)*h > (a*u-6)*h+3+g.bit_length(), "incompatible extremes")
    check(a*(q//8)*h < ((a-6)*k-2*u)*h, "prior obstruction now passes")
    check(m//(2*a) > m//q**8, "independent grids")
    # Check the order target |X|^(1-epsilon) with epsilon = 1/16.
    check(16*((192-6)*k-2*u) > 15*192*k, "near maximal order")

    n, ell = 2**80, 80
    K, Mbits = 512*ell, 2+ell+512*ell
    check(0 < K*K < n and 8**40 < 7**35*2**24, "side patterns")
    check(5*(Mbits+1) < 2*K + 5*(7*K//8), "nonmixed loss < 1")
    check(2*n < 4*n and Mbits-1 == 1+ell+K, "first moment using exp(1)>2")
    for t in (ell, (n+(2**50*ell)-1)//(2**50*ell), n//(2**48*ell)):
        d, s = ell*t, 32*ell*t
        check(0 < t < n and 0 < s < n and K*t//8 == 2*s, "expansion range")
        check(3*s*2**41 < n and Mbits*t < 41*s, "expansion probability")
        gb = (n+2)**2
        check(2*gb+4 <= n**3 and gb.bit_length() < d, "row incidence")
        check(0 < n-24*d < n-14*d < n and 2+ell < 2*d, "prefix sampling")
        check(7*d+4+ell < 10*d and 5*d+gb.bit_length() < 7*d,
              "simultaneous losses")
        check(4*t < 2**(64*ell), "root contradiction")
        check(Mbits*t - 41*s <= -797*d and gb.bit_length() < 4*d,
              "adaptive scale budgets")
    # Actual tiny hypergeometric and joint occurrence computations.
    small_n, w, pieces, target = 64, 4, 3, 6
    upper = comb(small_n, target)*F(target, small_n)**(w*pieces)
    exact_union = comb(small_n, target)*F(comb(target, w), comb(small_n, w))**pieces
    check(0 < exact_union < upper < 1, "expansion union")
    for K in (8, 16):
        pats = [comb(K, j)*F(comb(64, j)*comb(64, K-j), comb(128, K)*comb(K, j))
                for j in range(K+1)]
        check(sum(pats) == 1 and 0 < sum(pats[:K//8+1]) < 1, "hypergeometric")
    print("symbolic budgets: p", p, "log2(V cap)", bits, "expansion < 1")


def grid_and_cases():
    # Four literal values, one pointer digit and two base-two color digits.
    # The four-alternative indicators may be non-one-hot off the crossing.
    coef = (0, 1, 2, 3, -1, -2)
    P = sum(map(abs, coef)) + 1
    values = set()
    cases = 0
    for bits in product(range(2), repeat=10):
        d = bits[:4]
        x = sum(a*z for a, z in zip(coef, bits[4:]))
        z = P*(d[0]+2*d[1]+4*d[2]-8*d[3])+x
        values.add(z)
        check(-P < x < P, "box slack")
        check((z == 0) == (sum(d) == 0 and x == 0), "gated diagonal")
        if sum(d):
            pos = sum(d)-1 + 9*(-d[3]) + d[1] + 3*d[2]
            neg = 8*(d[3]-1) + sum(w*(1-b) for w, b in zip((1, 2, 4), d))
            check(P*pos+x+P-1 == z-1 and P*neg-x+P-1 == -z-1, "linear derivation")
            check((d[3] or z >= 1) and (not d[3] or -z >= 1), "discharged inequalities")
            check(z >= 1 or -z >= 1, "two-case cut")
        cases += 1
    side = 6
    weights = {}
    crosses = []
    for i, j in product(range(side), repeat=2):
        predecessors = [weights[v] for v in ((i-1, j), (i, j-1)) if v in weights]
        c = 1 if not predecessors else 2*predecessors[0] if len(predecessors) == 1 else sum(predecessors)
        weights[i, j] = c
        check(c <= 2**(i+j), "coefficient growth")
        for z in values:
            check((c*z >= c or -z >= 1) == (z != 0), "contextual grid")
        crosses.append({(i, y) for y in range(side)} | {(x, j) for x in range(side)})
    check(all(a & b for a, b in combinations(crosses, 2)), "cross intersection")
    for s in range(1, 5):
        nodes = set(product(range(s), repeat=2))
        for bag in combinations(nodes, s-1):
            free = nodes-set(bag)
            check(any(all((i, y) in free and (y, j) in free for y in range(s))
                      for i, j in nodes), "small bag misses cross")
    H = max(abs(z) for z in values)*c + c + 3
    for z in values:
        check(H+c-c*z >= 0 and H+1+z >= 0, "slack links")
    # Resolution case discharge and a genuine SP leaf with real-infeasible path.
    for x in (0, 1):
        for y, z in product((0, 1), repeat=2):
            if (x or y) and (not x or z):
                check(y or z, "contextual cut")
        check(2*x-1 + 2*(-x) == -1 and 1-2*x + 2*(x-1) == -1, "SP certificates")
    check(2*F(1, 2) == 1, "LP root feasible")
    print("syntax", cases, "Boolean cases,", len(weights), "grid vertices")


def diagonals():
    d = 6
    n = 2**d
    strings = range(n)
    seen = Counter()
    for x, y in product(strings, repeat=2):
        cert = None
        for j in range(d):
            m = 1 << (d-1-j)
            left, right = x//m, y//m
            parent = x//(2*m) == y//(2*m)
            first, second = left == right, left == (right ^ 1)
            check(parent == (first or second) and not (first and second), "binary equality cover")
            if parent and second:
                cert = j
        check((cert != 0) == (x//(n//2) == y//(n//2)), "terminal answer")
        seen[cert] += 1
        check((1-2*(x-y)**2 > 0) == (x == y), "sign representation")
        check(1-2*(x-y)**2 == (1-2*x*x) + 4*x*y - 2*y*y, "rank three")
    check(len(seen) == d+1 and 0 < seen[None] < n*n, "all terminal stages")
    for j in range(1, d+1):
        cells = 2**j
        block = n//cells
        relation = {(x, y) for x, y in product(strings, repeat=2) if x//block == y//block}
        for x, y in combinations(range(cells), 2):
            match = {(x*block, x*block), (y*block, y*block)}
            check(match <= relation and not triangle(match, [x*block, y*block]),
                  "incompatible matches")
        if j < d:
            check(0 < F(block, 2*n) < F(3*block, 4*n) < F(block, n) < 1,
                  "full loss under truncation")
    for labels in product(range(3), repeat=7):
        collisions = sum(comb(s, 2) for s in Counter(labels).values())
        check(collisions >= (F(7**2, 3)-7)/2 > 0, "hashing")
    print("equality ladder", 2*d+1, "vertices,", n*n, "pairs,", 3**7, "hashes")


def arrangement():
    # Nonconstant affine comparisons with ties, on a finite two-dimensional grid.
    cols = list(product(range(16), repeat=2))
    lengths = {p: (2*p[0]+p[1], p[0]+2*p[1], 32+p[0]-p[1]) for p in cols}
    n, j = 48, 3
    marks = list(range(n//(4*j), n+1, n//(4*j)))
    patterns = defaultdict(list)
    for p, vec in lengths.items():
        key = tuple(v >= m for v in vec for m in marks)
        check(key == tuple(2*v+1 > 2*m for v in vec for m in marks), "perturbation")
        patterns[key].append(p)
    h = j*len(marks)
    check(1 < len(patterns) <= sum(comb(h, i) for i in range(3))
          <= (1+h)**2 and h <= 8*j*j, "arrangement bound")
    cell = max(patterns.values(), key=len)
    rows = [i for i in range(1, n+1)
            if all(len({lengths[p][a] >= i for p in cell}) == 1 for a in range(j))]
    check(1 < len(cell) < len(cols) and 3*n <= 4*len(rows) < 4*n, "common product")
    for a in range(j):
        f = {(i, p) for i, p in product(rows, cell)
             if lengths[p][a] >= i and (17*i) % n <= p[0]+p[1]}
        check(triangle(f, cell), "row mask")
    # Inclusion-preserving fine perturbation. Every row has an incomparable pair.
    m, h = 4, 2
    rows = list(product(range(m), repeat=4))
    mask = m**4
    B = mask*4
    labels = []
    for row in rows:
        partial = m*row[0]+row[1]
        fine = sum(x*m**i for i, x in enumerate(row))
        val = 2*B*partial + fine
        labels.append((val, -val))
        for y in range(m**h):
            check((abs(val-2*B*y) < B) == (partial == y), "perturbation changes relation")
    check(len(set(labels)) == len(rows) and all((a-c)*(b-d) < 0
          for (a, b), (c, d) in combinations(labels, 2)), "full antichain")
    print("arrangement", len(patterns), "cells, retained", len(rows), "fine row labels")


def separators():
    # All nonempty induced subgraphs of a path. A decomposition uses consecutive pairs.
    n = 8
    for nodes in subsets(range(n)):
        if not nodes:
            continue
        bags = [{i, i+1} & nodes for i in range(n-1)]
        owner = {v: next(i for i, b in enumerate(bags) if v in b) for v in nodes}
        j = sorted(owner.values())[len(nodes)//2]
        rem = set(nodes)-bags[j]
        while rem:
            todo = [rem.pop()]
            size = 0
            while todo:
                x = todo.pop()
                size += 1
                for y in (x-1, x+1):
                    if y in rem:
                        rem.remove(y)
                        todo.append(y)
            check(2*size <= len(nodes), "separator balance")
    # Case discharge under each choice, including multiple true choices.
    for choices in product((False, True), repeat=2):
        for target in (False, True):
            discharged = [target or not c for c in choices]
            if any(choices) and all(discharged):
                check(target, "case split")
    # A separator choice tree has geometrically many prefixes.
    for d in range(1, 32):
        check((2**(d+1)-1) <= 2**(2*d), "prefix count")


def main():
    geometry_checks()
    core_check()
    completion()
    child_prefixes()
    adaptive()
    search_predicates()
    arrangement()
    separators()
    random_search()
    regime_checks()
    grid_and_cases()
    diagonals()
    print("PASS seam 44N")


if __name__ == "__main__":
    main()
