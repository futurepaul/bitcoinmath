"""Small exhaustive controls and integer budget checks for Seam 49N."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def result(name, actual, expected):
    check(actual == expected, (name, actual, expected))
    print(name, *actual)


def powerset(xs):
    for n in range(len(xs) + 1):
        for sub in combinations(xs, n):
            yield frozenset(sub)


def sweeps():
    # Work in a 3 x 3 array with spread 2. Test the row lemma alone.
    x = tuple(product(range(3), repeat=2))
    cores = ((), (0,), (1,))
    pools = {i: [] for i in range(len(x))}
    for u in powerset(range(9)):
        if len(u) < 2:
            continue
        for core in cores:
            if len({tuple(x[i][j] for j in core) for i in u}) != 1:
                continue
            for pos in powerset([j for j in (0, 1) if j not in core]):
                counts = Counter(tuple(x[i][j] for j in pos) for i in u)
                if max(counts.values()) * 2 ** len(pos) > len(u):
                    break
            else:
                for i, row in enumerate(x):
                    if all(row[j] == x[min(u)][j] for j in core):
                        pools[i].append((core, u))

    def sweep(order, blocked, pinned=()):
        available = set()
        seeds = set()
        proposed = {}
        for i in order:
            if i in blocked:
                continue
            available.add(i)
            for core, pool in pools[i]:
                if set(pinned) <= set(core) and pool <= available:
                    proposed[i] = pool
                    break
            else:
                seeds.add(i)
        check(len(seeds) <= 2 ** (2 - len(pinned)), ("seeds", seeds))
        for j in range(len(order) + 1):
            prefix = set(order[:j]) - blocked
            check(prefix - seeds <= proposed.keys(), "prefix coverage")
            for i in prefix - seeds:
                check(proposed[i] <= prefix, "late witness")
        return seeds

    orders = [tuple(range(9)), tuple(reversed(range(9))),
              tuple(sorted(range(9), key=lambda i: x[i][1]))]
    hist = Counter()
    for blocked in powerset(range(9)):
        for order in orders:
            hist[len(sweep(order, blocked))] += 1
            for j in range(3):
                sweep([i for i in order if x[i][0] == j], blocked, (0,))

    # Strict times grow from child to parent. The two branches share a child.
    paths = ((), (0,), (1,), (), (0,), (1,), ())
    edges = ((6, 4), (6, 5), (4, 3), (5, 3), (3, 1), (3, 2), (1, 0), (2, 0))

    def above(a, b):
        return paths[b][:len(paths[a])] == paths[a]

    def legal(e):
        return all(a > b and (above(a, b) or above(b, a)) for a, b in e)

    check(legal(edges) and not legal(edges + ((5, 4),))
          and not legal(edges + ((3, 6),)), "edge guards")
    decoded = hidden = deeper = 0
    for bits in product(range(2), repeat=len(paths)):
        # Each slot sweeps two lists. The short list can be unused padding.
        def process(chain, pad):
            marks = {}
            before = {}
            for i in chain:
                ban = set().union(*(s for j, s in marks.items() if above(j, i)))
                before[i] = ban.copy()
                first = orders[(i + bits[i]) % 3][:2 + bits[i]]
                second = orders[(i + 1) % 3][:4 + i % 4]
                marks[i] = sweep(first, ban) if pad else set()
                marks[i] |= sweep(second, ban | marks[i])
            return before, marks

        ban, marks = process(range(7), True)
        hidden += (ban != process(range(7), False)[0])
        for i in range(7):
            local, seeds = process([j for j in range(i + 1) if above(j, i)], True)
            check((ban[i], marks[i]) == (local[i], seeds[i]), "invisible branch")
            decoded += 1
        for u, v in edges:
            extra = (ban[v] | marks[v]) - ban[u]
            deeper += bool(extra)
            check(extra <= set().union(*(marks[j] for j in range(v + 1)
                                         if above(j, v) and len(paths[j]) > len(paths[u]))),
                  "wrong level")
    result("sweep", (tuple(sorted(hist.items())), decoded, hidden, deeper),
           (((0, 3), (1, 861), (2, 630), (3, 42)), 896, 128, 512))


def rounding():
    hist = Counter()
    total = missed = naive = exact = 0
    for perm in permutations(range(6)):
        # Two cuts, each rounded down to a multiple of 2.
        max_cell = max(Counter((i // 2, perm[i] // 2) for i in range(6)).values())
        hist[max_cell] += 1
        for a, b in product(range(7), repeat=2):
            aa, bb = a - a % 2, b - b % 2
            full = {i for i in range(a) if perm[i] < b}
            lower = {i for i in range(aa) if perm[i] < bb}
            inner = {i for i in range(aa) if perm[i] < b}
            inner |= {i for i in range(a) if perm[i] < bb}
            corner = {i for i in range(aa, a) if bb <= perm[i] < b}
            check(lower <= inner <= full and full - inner == corner
                  and len(corner) <= max_cell, "corner")
            total += 1
            missed += len(corner)
            naive += len(full - lower)
            exact += not corner
    # Base-4 lexicographic scores in opposite digit orders.
    pts = tuple(product(range(4), repeat=4))
    def code(t):
        return sum(z * 4 ** i for i, z in enumerate(t))
    boxes = Counter((code(x) // 16, code(x[::-1]) // 16) for x in pts)
    aligned = Counter((code(x) // 16, (255 - code(x)) // 16) for x in pts)
    check(len(boxes) == 256 and set(boxes.values()) == {1}, "transverse")
    check(len(aligned) == 16 and set(aligned.values()) == {16}, "parallel")
    result("corner", (total, naive, missed, exact, tuple(sorted(hist.items()))),
           (35280, 14040, 1080, 34200, ((1, 384), (2, 336))))


def directions():
    # Affine critical values as functions of a shared scalar and a local digit.
    rows = tuple(product(range(3), repeat=2))
    lam = F(3, 2)
    first = [2 * a - b for a, b in rows]
    second = [a + 2 * b - 2 for a, b in rows]
    traces = {}
    checked = ties = 0
    for d, local in product(range(-12, 13), (0, 1, 2)):
        atom = [F(b - d - local, lam) for b in second]
        signs = tuple((a > z) - (a < z) for a in first for z in atom)
        cut = [min(a, z) for a, z in zip(first, atom)]
        order = tuple(sorted(range(9), key=cut.__getitem__))
        check(traces.setdefault((signs, local), order) == order, "order cell")
        for t in range(-15, 16):
            active = {i for i in range(9) if t < first[i]
                      and lam*t + d + local < second[i]}
            check(active == set(order[len(order)-len(active):]), "moving threshold")
            ties += t in cut
            checked += 1
    # A tiny real coefficient norm can produce all different sums.
    vals = {sum(F(bit, 2 ** (i+9)) for i, bit in enumerate(bits))
            for bits in product((0, 1), repeat=10)}
    check(len(vals) == 1024 and max(vals) < F(1, 128), "scale invariance")
    # All sign matrices of prefixes of one order have a 2D sign representation.
    n = 32
    mat = tuple(tuple(int(2*i + 1 - 2*j > 0) for j in range(n)) for i in range(n))
    check(all(mat[i][i] and not any(mat[i][i+1:]) for i in range(n))
          and len(set(zip(*mat))) == n, "triangular")
    # Opposite columns make a rank-one family of singleton predicates.
    check(all([i for i in range(n) if i <= y and -i <= -y] == [y]
              for y in range(n)), "opposite signs")
    # Farkas leaf with two stored inequalities and two input inequalities.
    # Inputs x+y>=1, z>=1. Store x+z<=1, y<=0.
    expanded = 0
    for x, y, z in product(range(2), repeat=3):
        a, b, c, d = x+y-1, z-1, 1-x-z, -y
        check(a+b+c+d == -1 and (min(c, d) < 0 or a+b < 0)
              and (a+b >= 0 or min(a, b) < 0), "leaf bridge")
        expanded += (a+b < 0 and min(c, d) < 0)
    result("directions", (checked, ties, len(traces), len(vals), n, expanded),
           (2325, 317, 54, 1024, 32, 1))


def network():
    # A 4-wire Beneš network. Track paths, not just reachable endpoints.
    bits = (0, 1, 0)
    n = 4
    edges = {(s, i, j) for s, b in enumerate(bits) for i in range(n)
             for j in (i, i ^ (1 << b))}
    seen = Counter()
    for switches in product(range(4), repeat=3):
        wires = list(range(n))
        for s, b in enumerate(bits):
            old = wires.copy()
            for i, wire in enumerate(old):
                pair = (wire >> (1-b)) & 1
                wires[i] ^= ((switches[s] >> pair) & 1) << b
                check((s, wire, wires[i]) in edges, "forbidden edge")
            check(len(set(wires)) == n, "routes collide")
        seen[tuple(wires)] += 1
    check(len(seen) == factorial(n), "missing permutation")
    masks = {(s, i): 2*(s % 2) + ((i >> (bits[s-1] if s else 0)) & 1)
             for s in range(4) for i in range(n)}
    for s, i, j in edges:
        kids = {masks[s+1, w] for u, v, w in edges if (u, v) == (s, i)}
        check(len(kids) == 2 and masks[s, i] not in kids, "mask edge")
    # Every Boolean band assignment, including no and multiple selections.
    def test(x, c, diff, odd=True):
        return abs(2*diff + (1-sum(x) if odd else 0)) <= 32*(sum(x)-x[c])

    cubes = private = mutant = dup = 0
    for x, codes in product(product(range(2), repeat=4), product(range(-3, 4), repeat=3)):
        p, left, right = (test(x, c, codes[c]) for c in range(3))
        check((not p or left or right) and (not sum(x) or left or right), "coverage")
        check(not p or sum(x), "zero leak")
        if sum(x) == 1:
            check(p == (not x[0] or codes[0] == 0), "code")
            private += (p and left != right)
        cubes += 1
        mutant += (test(x, 0, codes[0], False) and
                   not any(test(x, c, codes[c], False) for c in (1, 2)))
        dup += (p and not left)
    result("network", (len(edges), tuple(sorted(Counter(seen.values()).items())),
                       cubes, private, mutant, dup),
           (24, ((2, 16), (4, 8)), 5488, 588, 36, 294))


def two_scales():
    # Last position has one fine and one coarse selector in each band.
    # Use four high digits and three possibilities for the low part.
    total = leaks = private = 0
    for selectors in product(range(2), repeat=8):
        count = sum(selectors)
        coarse = sum(selectors[1::2])
        winning = []
        for c in range(3):
            outside = count - sum(selectors[2*c:2*c+2])
            flags = [abs(2*d + 1-count) <= 64*outside + 4*coarse
                     for d in range(-11, 12)]
            winning.append(sum(flags))
            check((count != 0 or not any(flags)) and (not outside or all(flags)),
                  "two-scale gate")
        # Count all independent choices of the three code differences.
        p, left, right = winning
        total += 23**3
        leaks += p*(23-left)*(23-right)
        if count == 1:
            private += p*(left*(23-right)+right*(23-left))
    check(leaks == 0, "two-scale cover")
    fine = broad = incidental = 0
    for x, b in product(range(12), repeat=2):
        hit = abs(2*(x-b)) <= 4
        check((x//3 != b//3 or hit) and (not hit or abs(x//3-b//3) <= 1),
              "coarse bounds")
        broad += hit
        fine += abs(2*(x-b)) <= 0
        incidental += hit and x//3 != b//3
    # Use two pointers in [16]. High halves give four symbols per pointer,
    # with two low bits free. The last pointer's low bits select the band.
    counts = Counter((i % 2, j % 4, i//4, j//4)
                     for i, j in product(range(16), repeat=2))
    check(len(counts) == 128 and set(counts.values()) == {2}, "conditional balance")
    result("two_scales", (total, leaks, private, fine, broad, incidental, len(counts)),
           (3114752, 0, 42320, 12, 54, 18, 128))


def obstruction():
    # Test maximal inner union of two arbitrary orders against four disjoint codes.
    cols = [set(range(4)) | {4+i} for i in range(4)]
    orders = list(permutations(range(4, 8)))
    hist = Counter()
    for pair in product(orders, repeat=2):
        hits = 0
        for col in cols:
            inner = set(range(4))
            for order in pair:
                for x in order:
                    if x not in col:
                        break
                    inner.add(x)
            hits += inner == col
        check(hits <= 2, "two orders hit three codes")
        hist[hits] += 1
    # Exact upper tail, with the maximizing fixed predictor on four vertices.
    codes = tuple(product(range(4), repeat=4))
    choices = tuple(combinations(range(4), 2))
    wins = []
    for p in product(choices, repeat=4):
        wins.append({z for z, a in enumerate(codes) if sum(x in b for x, b in zip(a, p)) >= 3})
    tail = sum(comb(4, j) for j in (3, 4)) * 2**4
    check(set(map(len, wins)) == {tail}, "tail mismatch")
    rest = set(range(len(codes)))
    gains = []
    while rest:
        best = max(wins, key=lambda w: len(w & rest))
        gain = len(best & rest)
        check(gain > 0 and all(len(w & rest) <= gain for w in wins), "greedy")
        rest -= best
        gains.append(gain)
    check(sum(gains) == len(codes) and gains == sorted(gains, reverse=True), "gains")
    # Residue cuts using both polarities of each test.
    tasks = tuple(product(range(4), repeat=3))
    tests = [(p, j) for p in range(3) for j in range(4)]
    profiles = {t: tuple(t[p] == j for p, j in tests) for t in tasks}
    check(len(set(profiles.values())) == len(tasks), "profiles")
    pairs = 0
    for s, t in combinations(tasks, 2):
        diff = next(i for i in range(3) if s[i] != t[i])
        j = tests.index((diff, s[diff]))
        check(profiles[s][j] and not profiles[t][j], "missing strict pivot")
        pairs += 1
    result("predict", (tuple(sorted(hist.items())), len(wins), tail, tuple(gains), pairs),
           (((1, 144), (2, 432)), 1296, 80, (80, 80, 48, 48), 2016))


def rainbow():
    # Core color 0 and two independent pairs. Each pair must use colors 1 and 2.
    moments = [F(0) for _ in range(5)]
    none = 0
    for a, b, c, d in product(range(3), repeat=4):
        hits = int({0, a, b} == {0, 1, 2}) + int({0, c, d} == {0, 1, 2})
        f = F(9 * hits, 4) - 1
        for j in range(5):
            moments[j] += f**j / 81
        none += hits == 0
    check(F(none, 81) == F(7, 9)**2, "fresh cells")
    result("rainbow", (none, tuple(map(str, moments))),
           (49, ("1", "0", "7/4", "35/16", "567/64")))


def prescribed():
    # An exactly 3-spread distribution of allowed two-element requirements.
    law = {frozenset((i, j)): 1 for i in range(3) for j in range(3, 6)}
    allsets = list(powerset(range(6)))
    weights = {w: 2**(6-len(w)) for w in allsets}  # Bernoulli 1/3, denominator 3^6.
    nonempty = [t for t in allsets if t and len(t) <= 2]

    def step(old, sampled, bound):
        new = Counter()
        discarded = 0
        for a, mass in old.items():
            b = next(w for w in old if w <= sampled | a)
            t = b - sampled
            z = sampled | t
            check(t <= a and next(w for w in old if w <= z) == b, "decoder")
            check(weights[sampled] <= weights[z]*3**len(t), "biased measure")
            if 2*len(t) > bound:
                discarded += mass
            else:
                new[t] += mass
        check(sum(new.values()) + discarded == sum(old.values()), "mass balance")
        for t in nonempty:
            check(3**len(t)*sum(mass for a, mass in new.items() if t <= a) <= 9,
                  "subprobability spread")
        return new

    survivors = accepted = mass = 0
    for a in allsets:
        first = step(law, a, 2)
        for b in allsets:
            last = step(first, b, 1)
            success = any(t <= a | b for t in law)
            check(not last or (success and set(last) == {frozenset()}), "false hit")
            weight = weights[a] * weights[b]
            accepted += success * weight
            survivors += bool(last) * weight
            mass += sum(last.values()) * weight
    # Independent pairs to one-hot colors. Witnesses are all injections.
    req = [frozenset(3*i+j for i, j in enumerate(perm))
           for perm in permutations(range(3))]
    probs = []
    for fixed in range(4):
        hit = 0
        for colors in product(range(3), repeat=fixed):
            assigned = {3*i+j for i, j in enumerate(colors)}
            for bits in powerset(range(3*fixed, 9)):
                if any(t <= assigned | bits for t in req):
                    hit += 2**(9-3*fixed-len(bits))
        probs.append(F(hit, 3**(9-2*fixed)))
    check(all(x <= y for x, y in zip(probs, probs[1:])) and probs[-1] == F(2, 9),
          "one-hot domination")
    result("prescribed", (accepted, survivors, mass, tuple(map(str, probs))),
           (442225, 419121, 2533293, ("3619/19683", "17/81", "2/9", "2/9")))


def thinning():
    # Exact inclusion comparison for all 3-subsets of cells, four out of six retained.
    kept = [set(left + right) for left in combinations(range(6), 4)
            for right in combinations(range(6, 12), 4)]
    checks = 0
    maximum = F(0)
    for pattern in combinations(range(12), 3):
        t = set(pattern)
        chance = F(sum(t <= s for s in kept), len(kept))
        check(0 < chance < F(4, 6)**3, "without replacement")
        maximum = max(maximum, chance)
        checks += 1
    result("thinning", (len(kept), checks, str(maximum)), (225, 220, "4/15"))


def budgets():
    cases = tails = depth = 0
    for logq, a in product((4096, 6144, 8192), (16, 20, 32)):
        q = 1 << logq
        k = q+1
        # All powers of q below are represented by exponents.
        j = (a-5)*k
        check(k//2 + j + 2 < (a-4)*k, "two lists")
        check(k//2 + a*k - 2*j < -k and a*k-j > 4, "square gain only")
        check(2*(a*k*logq + 1) < q*q // (2**26 * (1+logq)), "record room")
        z = q//(256*(32*a)**2)
        h = a*logq - (64*a*a*logq-1).bit_length()
        n = 1 << h
        m = q**a
        g = ((m//(1 << (logq//16)))//64//(2**18*q*q*(1+logq)))
        # g here overestimates the actual g from 48N.
        check(n*(2*h+4)*(a-2)*k < k*m and n//16 > m//q**3 + 1, "graph fit")
        check((n//16)*(z-(1 << (logq//2))//128)*logq >
              n*(2*h+1) + 3*g, "independent codes")
        check((n//16)*((a-2)*k-j)*logq > n*(2*h+1) + 3*g, "fine codes")
        check(32*z <= q//2 and 2*k > 4 + 1 + logq, "two-scale room")
        t = 1 << (logq//2)
        d = 0
        while t*32*a <= q//2:
            d += 1
            t *= 32*a
        check(d >= 2 and z > (1 << (logq//2))//128, "levels")
        check(a*(t//(32*a)) > (d//2)*(1+logq) + z + a + 5, "stripe vs final pool")
        depth += d
        cases += 1
        for denom in (1, 2, 4, 8):
            # delta=1/denom. Use q^(3+delta/2) for the thinned alphabet.
            dirty = (k+16*denom-1)//(16*denom)
            ell = k//(128*denom**2)
            check(ell + dirty + 1 < F(k, 4*denom), "thinned cost")
            check(96*denom < 1 << (logq//(6*denom)), "binomial constant")
            check(ell < F(dirty, 3*denom), "tail vs length")
            for base in (2, 3):
                # Exact powers for both versions of the sparse theorem.
                r_small = 1 << (base*logq + logq//(4*denom))
                dim = 1 << ((base-2)*logq + logq//(8*denom))
                pool_bits = (r_small//64)//(256*q*(1+logq))
                log_cells = dim*(3 + (ell + dirty + 2*a*k)*logq)
                check(64*log_cells < pool_bits, "advice exceeds (6)")
            tails += 1
    result("budgets", (cases, tails, depth),
           (9, 36, 2930))


if __name__ == "__main__":
    sweeps()
    rounding()
    directions()
    network()
    two_scales()
    obstruction()
    rainbow()
    prescribed()
    thinning()
    budgets()
    print("PASS seam 49N")
