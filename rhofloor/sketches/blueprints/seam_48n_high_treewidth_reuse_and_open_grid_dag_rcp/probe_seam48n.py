"""Finite checks for Seam 48N. All counts, probabilities and scale tests are exact."""

from fractions import Fraction
from itertools import combinations, product


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def interval(first, length):
    return ((1 << length) - 1) << first


def grid_edges(n):
    return [(n * i + j, n * i + j + delta)
            for i in range(n) for j in range(n)
            for delta, possible in ((n, i + 1 < n), (1, j + 1 < n))
            if possible]


def cross_checks(n):
    crosses = [interval(i * n, n) | sum(1 << (a * n + j) for a in range(n))
               for i in range(n) for j in range(n)]
    edges = grid_edges(n)
    for cross in crosses:
        seen = cross & -cross
        while True:
            old = seen
            for a, b in edges:
                pair = (1 << a) | (1 << b)
                if seen & pair:
                    seen |= pair & cross
            if old == seen:
                break
        check(seen == cross, "disconnected cross")
    check(all(a & b for a, b in combinations(crosses, 2)), "crosses miss")
    # Every pattern of at most n-1 occupied rows and columns misses a cross.
    full = (1 << n) - 1
    cases = 0
    for rows, cols in product(range(full), repeat=2):
        i = next(bits(full ^ rows))
        j = next(bits(full ^ cols))
        occupied = sum((cols if (rows >> a) & 1 else 0) << (a * n)
                       for a in range(n))
        check(not occupied & crosses[i * n + j], "claimed unhit cross is hit")
        cases += 1
    check(all(interval(0, n) & cross for cross in crosses), "sharp transversal")
    return cases


def cut_dag():
    # A finite row-cover analogue. Costs are exact numbers of distinct singleton
    # answers. Each height budget is at least three times the preceding one.
    # Solve the shared subproblems first in the topological order.
    sets, sons = [], []

    def add(rows, children=()):
        check(rows and len(children) <= 2, "empty vertex or excess children")
        covered = 0
        for w in children:
            covered |= sets[w]
        check(not rows & ~covered if children else rows.bit_count() == 1,
              "open obligation in closed test")
        sets.append(rows)
        sons.append(children)
        return len(sets) - 1

    single = [add(1 << i) for i in range(1024)]

    def ordinary(rows):
        if rows.bit_count() == 1:
            return single[next(bits(rows))]
        left = sum(1 << x for x in list(bits(rows))[:rows.bit_count() // 2])
        return add(rows, (ordinary(left), ordinary(rows ^ left)))

    starts = (0, 64, 256, 320)
    n = 6
    bands = [sum(interval(start + 2 * j, 2) for start in starts) for j in range(3)]
    grid = {}
    for i, j in reversed(list(product(range(n), repeat=2))):
        rows = interval(600, 1 + i * n + j)
        for b in range(3):
            if b != (i - j) % 3:
                rows |= bands[b]
        if i == j == n - 1:
            children = (ordinary(rows),)
        elif i == n - 1 or j == n - 1:
            w = grid[min(n-1, i+1), min(n-1, j+1)]
            children = (w, ordinary(rows & ~sets[w]))
        else:
            children = (grid[i + 1, j], grid[i, j + 1])
        grid[i, j] = add(rows, children)
    shared = grid[0, 0]
    check(len({sets[v] for v in grid.values()}) == n * n, "duplicate grid")
    check(max(sets[v].bit_count() for v in grid.values()) < 63, "toy scale")

    def build(first, size):
        rows = interval(first, size)
        if size == 64:
            if first in starts:
                return add(rows, (shared, ordinary(rows & ~sets[shared])))
            return ordinary(rows)
        return add(rows, (build(first, size // 2), build(first + size // 2, size // 2)))

    root = build(0, 1024)
    ancestors = [set() for _ in sets]
    for v in reversed(range(len(sets))):
        for w in sons[v]:
            ancestors[w].update(ancestors[v] | {v})

    def descendants(v, clip, stop):
        pending, seen = [v], set()
        while pending:
            u = pending.pop()
            if u not in seen and (sets[u] & clip).bit_count() > stop:
                seen.add(u)
                pending.extend(sons[u])
        return seen

    costs = [63, 255, 1023]
    tasks = [(root, sets[root], ())]
    failed_mutants = 0
    for level in (2, 1):
        nxt = []
        for v, clip, path in tasks:
            check(clip.bit_count() > costs[level] >= 3 * costs[level - 1], "cost gap")
            desc = sorted(descendants(v, sets[root], 0))
            rem = clip
            pivots = []
            for _ in range(2):
                u = next(t for t in desc if (sets[t] & rem).bit_count() > costs[level - 1])
                piece = sets[u] & rem
                check(len(sons[u]) == 2, "costly pivot is open")
                check(all((sets[t] & rem).bit_count() <= costs[level - 1] for t in sons[u]),
                      "not first expensive")
                check(piece.bit_count() <= 2 * costs[level - 1], "glue bound")
                check(not any(piece & sets[t] for t in pivots), "failed signed exclusion")
                pivots.append(u)
                nxt.append((u, piece, path + (u,)))
                rem &= ~sets[u]
            mutant = next(t for t in desc if (sets[t] & clip).bit_count() > costs[level - 1])
            check(mutant == pivots[0] != pivots[1], "deleting complement undetected")
            failed_mutants += 1
        tasks = nxt
    check([clip for _, clip, _ in tasks] == [interval(s, 64) for s in starts],
          "ordered cuts changed")
    usage = {}
    live_edges = 0
    for a, (u, clip, _) in enumerate(tasks):
        hard = descendants(u, clip, 1)
        check(set(grid.values()) <= hard, "missing shared hard grid")
        for v in hard:
            usage.setdefault(v, []).append(a)
        for i, j in product(range(n - 1), repeat=2):
            v = grid[i, j]
            left, right = sons[v]
            for w, other in ((left, right), (right, left)):
                private = clip & sets[v] & sets[w] & ~sets[other]
                check(private.bit_count() == 2, "private route count")
                check((private & ~(private & -private)).bit_count() == 1,
                      "one singleton cannot cancel entire private route")
                live_edges += 1
    charges = 0
    for v, uses in usage.items():
        charges += len(uses)
        classes = [sets[v]]
        for t in ancestors[v]:
            classes = [part for cell in classes
                       for part in (cell & sets[t], cell & ~sets[t]) if part]
        check(len(classes) >= len(uses), "profile shortage")
        for cell in classes:
            check(sum(bool(cell & tasks[i][1]) for i in uses) <= 1, "double charge")
        for i, j in combinations(uses, 2):
            pivot = next(s for s, t in zip(tasks[i][2], tasks[j][2]) if s != t)
            check(pivot in ancestors[v], "separator was not strict")
            check(not tasks[i][1] & ~sets[pivot] and not tasks[j][1] & sets[pivot],
                  "first-divergence direction")
    check(all(len(usage[v]) == 4 for v in grid.values()), "weak reuse example")
    check(charges > len(usage) and live_edges == 200 and failed_mutants == 3, "cut coverage")
    print("cuts vertices=%d tasks=%d shared_grid=%d charges=%d distinct=%d private=%d "
          "cross_tests=%d mutants=%d" % (len(sets), len(tasks), n*n, charges, len(usage),
                                         live_edges, cross_checks(n), failed_mutants))


def affine_grid():
    m, q = 16, 2
    # One residue, one within-band digit and one later pointer.
    max_t = sum((i // q)*(m//4)*m + (i % (m//4))*m + i for i in range(m))
    max_t += m*m*m
    u = max(max_t, m*m) + 1
    v = 4*(m+1)*u + 1
    ordinary = [0] * 3
    rank_sets = [set(), set()]
    checks = unshifted = 0
    for x, y, z in product(range(m), repeat=3):
        code = x % q
        band = y // (m//4)
        t = (x // q)*(m//4)*m + (y % (m//4))*m + z
        t += m*m*(band != 3)
        if band == 3:
            rank_sets[code].add(t)
        elif code == 0:
            ordinary[band] += 1
        for col in range(q):
            val = v*(code - col) + t - u*(band in (1, 2))
            inside = -m*u <= val <= 0
            unshifted += (-m*u <= val-m*m*(band != 3) <= 0) != inside
            check(inside == (code == col and (band in (1, 2) or (band == 3 and t == 0))),
                  "entrance mismatch")
            check(sum((val < -m*u, inside, val > 0)) == 1, "entrance gap")
            checks += 1
    check(unshifted == 2, "unshifted band leaked into star prefix")
    check(ordinary == [512]*3 and all(ranks == set(range(512)) for ranks in rank_sets),
          "band and star counts")
    # All selector multiplicities in three bands, extremal ranks and code gaps.
    # Compare the affine interval directly with the simplified formula.
    tests = private = wrong_child = 0
    for i, j in product(range(m-1), repeat=2):
        b = i*m + j
        c = (i-j) % 3
        for counts in product(range(m//4+1), repeat=3):
            selected = [sum(counts) - counts[l] for l in range(3)]
            for t in (0, b, b+1, b+m, b+m+1, max_t):
                hit = [-m*u <= t-u*selected[l] <= end
                       for l, end in ((c, b), ((c+1) % 3, b+m), ((c-1) % 3, b+1))]
                check(hit[0] == (bool(selected[c]) or t <= b), "off-cube equivalence")
                check(not hit[0] or any(hit[1:]), "lost parent")
                if hit[0] and hit[1] != hit[2]:
                    private += 1
                if hit[0] and not hit[1]:
                    wrong_child += 1
                check(t-u*selected[c]-v < -m*u and t-u*selected[c]+v > b, "code alias")
                tests += 1
    check(0 < wrong_child < private < tests, "child mutation has no witness")
    print("affine entrance=%d interior=%d private=%d duplicated_child_failures=%d unshifted=%d" %
          (checks, tests, private, wrong_child, unshifted))


def closed_control():
    # All internal prefix bits are arbitrary here. A gate fails precisely on the
    # falsity of one of its three input clauses.
    m = 4
    prefix_cases = prefix_failures = 0
    for sel in product((0, 1), repeat=m):
        for aux in product((0, 1), repeat=m-1):
            prev = (sel[0],) + aux
            for j in range(1, m):
                a, b, d = prev[j-1], sel[j], prev[j]
                clauses = (a and not d, b and not d, not a and not b and d)
                check(any(clauses) == (d != (a or b)), "prefix CNF")
                if d and not any(sel[:j+1]):
                    check(clauses[2] or (a and not any(sel[:j])), "prefix step")
                    prefix_failures += bool(clauses[2])
                prefix_cases += 1
            if not any(sel):
                check(not prev[-1] or any(prev[j] and not prev[j-1] and not sel[j]
                                           for j in range(1, m)), "unclosed zero sum")
    # Enumerate all cube assignments of both selector vectors and the two
    # color-1 vectors. Gate cases for empty sums were verified above.
    total = pairs = missing = collisions = units = 0
    masks = list(range(1 << m))
    for a, b, fa, fb in product(masks, repeat=4):
        total += 1
        for mask in (a, b):
            for offset, size in ((0, 4), (0, 2), (2, 2)):
                left = interval(offset, size//2)
                right = interval(offset+size//2, size//2)
                check(bool(mask & interval(offset, size)) ==
                      bool((mask & left) or (mask & right)), "uncovered positive sum")
        for i, j in product(bits(a), bits(b)):
            u, v = (fa >> i) & 1, (fb >> j) & 1
            pair = bool(u and v)
            first_three = ((a >> i) & 1) + ((b >> j) & 1) + u == 3
            check(not u or first_three, "first unit branch")
            check(not first_three or not v or pair, "second unit branch")
            check(pair == (1+1+u+v == 4), "answer clause")
            if u and not v:
                missing += 1  # removing the second unit branch
            collisions += pair
            units += not pair
            pairs += 1
    check(prefix_failures and collisions and units and missing and collisions+units == pairs,
          "vacuous closed control")
    check(missing == 65536 and pairs == 262144 and prefix_cases == 384, "control count")
    print("closed cube=%d prefixes=%d pair_routes=%d collisions=%d units=%d "
          "missing_second_unit=%d" % (total, prefix_cases, pairs, collisions, units, missing))


def prediction():
    # On a 3 by 3 grid, width zero means no two errors are adjacent.
    # Try every binary predictor and all 512 columns. Either one of two
    # specified trims may witness success, separately for every column.
    n = 3
    edges = grid_edges(n)
    trims = (edges[1:], edges[:-1])
    alphabet = range(1 << (n*n))
    good_diffs = []
    extra = 0
    for z in alphabet:
        wins = [all(not ((z >> i) & (z >> j) & 1) for i, j in trim) for trim in trims]
        if any(wins):
            good_diffs.append(z)
        extra += wins[0] != wins[1]
    check(0 < extra < len(good_diffs), "existential trim untested")
    wins = [sum(1 << (z ^ pred) for z in good_diffs) for pred in alphabet]
    uncovered = (1 << len(alphabet)) - 1
    gains = []
    rounds = 4
    for _ in range(rounds):
        gain, choice = max(((uncovered & w).bit_count(), -i) for i, w in enumerate(wins))
        gains.append(gain)
        uncovered &= ~wins[-choice]
    counts = [(uncovered & w).bit_count() for w in wins]
    best = max(counts)
    check(gains == sorted(gains, reverse=True) and 0 < best <= gains[-1], "greedy gains")
    check(sum(gains) + uncovered.bit_count() == len(alphabet), "removed mass")
    check(Fraction(best, len(alphabet)) <= Fraction(1, rounds), "prediction bound")
    # A postselection revealing a successful predictor's remaining columns
    # inflates its probability to 1. The small mass must be charged.
    fiber = uncovered & wins[counts.index(best)]
    inflation = Fraction(len(alphabet), fiber.bit_count())
    check(1 < inflation and Fraction(best, len(alphabet))*inflation == 1, "inflation")
    print("prediction pairs=%d trim_sensitive=%d gains=%s residual_max=%s inflation=%s" %
          (len(alphabet)**2, extra, ",".join(map(str, gains)),
           Fraction(best, len(alphabet)), inflation))


def slots():
    # Five bags. The middle two are siblings. A shared child lives at the top
    # and has a premise below it. Ignore unused alternatives only *after*
    # computing marks. Duplicate times compare ancestor before descendant.
    parents = (-1, 0, 0, 1, 2)
    chains = []
    for i, parent in enumerate(parents):
        chains.append((chains[parent] if parent >= 0 else ()) + (i,))
    edges = [(1, 0), (2, 0), (0, 3), (2, 4)]
    test_rows = tuple(product(range(3), repeat=2))

    def make_seeds(a):
        # Toy proposal with cores of size at most one and a free coordinate
        # having at least two choices. Check directly row by row.
        return sum(1 << i for i in bits(a)
                   if all(not any(i != j and test_rows[i][c] == test_rows[j][c]
                                  for j in bits(a)) for c in range(2)))

    seed_table = list(map(make_seeds, range(512)))
    check(0 < max(x.bit_count() for x in seed_table) <= 3, "rook matching seeds")
    first = (3, 4, 5, 1, 2)
    records = changed = deeper = 0
    for z in range(1, 513):
        words = [[(first[i], (z*(17+2*i)+9*i) % 511 + 1),
                  ((i+z) % 5 + 1, (z*(7+i)+i) % 511 + 1)]
                 for i in range(5)]
        times = sorted((t, len(chains[i]), j, i, s) for i, word in enumerate(words)
                       for j, (t, s) in enumerate(word))

        def run(allowed, padding):
            marks = [0]*5
            records_by_bag = {}
            for _, _, j, i, rows in times:
                if i not in allowed or (j and not padding):
                    continue
                old = 0
                for ancestor in chains[i]:
                    old |= marks[ancestor]
                available = rows & ~old
                seeds = seed_table[available]
                marks[i] |= seeds
                if j == 0:
                    records_by_bag[i] = (available, seeds, rows & ~(old | seeds),
                                         tuple(marks[a] for a in chains[i]))
            return records_by_bag

        full = run(range(5), True)
        bare = run(range(5), False)
        for i, path in enumerate(chains):
            check(run(path, True)[i] == full[i], "omitted branch affected local records")
            changed += full[i] != bare[i]
            records += 1
        for v, w in edges:
            check(first[w] < first[v], "wrong time direction")
            miss = full[v][0] & words[w][0][1] & ~full[w][2]
            avoidable = 0
            for a, mark in zip(chains[w], full[w][3]):
                if a not in chains[v]:
                    check(len(chains[a]) > len(chains[v]), "loss is not deeper")
                    avoidable |= mark
            check(not miss & ~avoidable, "child hole survived without a deeper mark")
            deeper += bool(miss)
    check(0 < changed < records and 0 < deeper < records, "padding and deeper cases")
    print("slots decoded=%d padding_changes=%d deeper_losses=%d" % (records, changed, deeper))


def rainbow():
    # Fix one core color, with four disjoint pairs of residual cells.
    # All labels have size 3. Loss of independence is visible by duplicating
    # one pair. Compare exact joint masses, plus a centered moment.
    q = 3
    inj = Fraction(2, 9)
    fails = repeated = moment = 0
    total = q**8
    for colors in product(range(q), repeat=8):
        hits = [len({0, colors[i], colors[i+1]}) == q for i in range(0, 8, 2)]
        fails += not any(hits)
        repeated += not hits[0]
        moment += (9*sum(hits)-8)**4
    fourth = Fraction(moment, total*8**4)
    check(Fraction(fails, total) == (1-inj)**4, "separate labels")
    check(Fraction(repeated, total) == 1-inj, "duplicated label")
    check(0 < fails < repeated < total and fourth >= Fraction(fails, total), "moment test")
    print("rainbow columns=%d disjoint=%s repeated=%s fourth=%s" %
          (total, Fraction(fails, total), Fraction(repeated, total), fourth))


def ordered_rank():
    # All 3 by 4 Boolean matrices. The maximum new-row chain equals
    # triangular size and cannot exceed linear rank, here tested over F_2.
    matrices = strict = triangular = 0
    for rows in product(range(16), repeat=3):
        spans = {0}
        unions = {0}
        for row in rows:
            spans |= {x ^ row for x in spans}
            unions |= {x | row for x in unions}
        check(len(spans) in (1, 2, 4, 8), "invalid binary span")
        rank = len(spans).bit_length()-1
        height = {0: 0}
        for m in sorted(unions - {0}):
            height[m] = 1+max(height[s] for s in height if s & m == s)
        chain = max(height.values())
        check(chain <= rank, "triangular lower bound")
        strict += chain < rank
        # Direct search for a triangular witness, eliminating the last row
        # by a column where all the other chosen rows vanish.
        def tri(indices):
            if not indices:
                return True
            for j in indices:
                other = indices - {j}
                left = rows[j]
                for i in other:
                    left &= ~rows[i]
                if left and tri(other):
                    return True
            return False

        order = max(k for k in range(4) for indices in combinations(range(3), k)
                    if tri(set(indices)))
        check(order == chain, "union chain differs from triangular order")
        triangular += order == 3
        matrices += 1
    check(0 < strict < matrices and triangular, "missing rank cases")

    # Every leaf subset of a complete binary tree with depth four.
    # For arity two the exact maximum with forbidden depth t is
    # sum_{i<t} binomial(depth,i), tighter than the report's upper bound.
    def depth(mask, level):
        if not mask:
            return -1
        if level == 0:
            return 0
        half = 1 << (level-1)
        a = depth(mask & ((1 << half)-1), level-1)
        b = depth(mask >> half, level-1)
        return max(a, b, 1+min(a, b))

    maximum = [-1]*6
    for mask in range(1 << 16):
        d = depth(mask, 4)
        for t in range(d+1, 6):
            maximum[t] = max(maximum[t], mask.bit_count())
    check(maximum == [0, 1, 5, 11, 15, 16], "forbidden subdivision extremum")
    print("rank matrices=%d strict=%d full_triangular=%d leaf_sets=%d maxima=%s" %
          (matrices, strict, triangular, 1 << 16, ",".join(map(str, maximum))))


def scales():
    # Powers of two and dyadic eta make q^(eta/8), m and r integers.
    # Work with exponent bounds instead of materializing the row universe.
    cases = transitions = 0
    min_depth = None
    for b, a, den in product((2048, 3072, 4096), (15, 16, 32), (2, 4, 8)):
        q = 1 << b
        m = q**a
        r = m >> (b//(8*den))
        branch = 1 << (b//(8*den))
        f = 16*a*den
        t = [1 << (b//2)]
        while t[-1]*f <= q//2:
            t.append(t[-1]*f)
        D = len(t)-1
        d = D//2
        h = D-d
        check(D >= 6 and t[-1] <= q//2 < t[-1]*f, "depth range")
        min_depth = D if min_depth is None else min(D, min_depth)
        logR = d*(b//(8*den))
        logL = logR//4
        L = 1 << logL
        logJ = b*(t[0]//(64*den))
        # logM below is an upper bound.
        logM = (L+2*branch+2).bit_length() + logJ+1
        p = (r//64)//((1 << 18)*q*q*(b+1))
        g = p//((1 << 14)*D)
        logX = (q+1)*a*b
        for W in (2, m >> ((3*den+1)*b//den)):
            logA = logL + W*(logX+1)+2
            signed = (branch+1)*D
            logC = (signed+1)*(logA+2)
            ell = 6+(L+(2*branch+1)*D+2).bit_length()+logC+logA
            cap = g//(4*ell)
            q16 = 1 << (b//(16*den))
            w = cap//(4*q16)
            check(cap > 2*branch+2 and w > (m >> (3*b+b//den))//W, "capacity slack")
            check(4*ell < g and 2*(logL+logC) < g, "menu space")
            check(logL <= (h-1)*(1+b//(16*den)) and 2*q16*(w+1) <= cap,
                  "separator slack")
            check(2*(D.bit_length()+2*g*D+logM+3)+3*(p//1024)+logX < p//32,
                  "bundle count")
            check(logR*3//4 > 0 and L**4 <= branch**d, "size range")
            cases += 1
        for i in range(D):
            check(6+D.bit_length()+logM + a*b*t[i] <=
                  (b//(8*den))*t[i+1]+(r.bit_length()-1), "deep mark budget")
            transitions += 1
        check(2+D.bit_length()+logM < b//(8*den)*t[0], "initial seed budget")
        check(2*p*(32*q)**2*64*(b+1) <= r//64, "moment ratio")
    check(cases == 54 and transitions > 200, "scale coverage")
    print("scales cases=%d transitions=%d min_depth=%d" % (cases, transitions, min_depth))


def main():
    cut_dag()
    affine_grid()
    closed_control()
    prediction()
    slots()
    rainbow()
    ordered_rank()
    scales()
    print("PASS seam 48N")


if __name__ == "__main__":
    main()
