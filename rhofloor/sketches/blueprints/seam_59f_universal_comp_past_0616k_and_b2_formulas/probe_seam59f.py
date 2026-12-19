#!/usr/bin/env python3
"""Exact finite checks for 59F. Requires only the Python standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt, prod


def equal(actual, expected, label):
    if actual != expected:
        raise ArithmeticError((label, actual, expected))


def require(value, label):
    if not value:
        raise ArithmeticError(label)


def subsets(seq):
    seq = tuple(seq)
    for i in range(len(seq) + 1):
        yield from combinations(seq, i)


def signed():
    words = range(4)
    names = range(4)
    mats = list(product(words, repeat=3))
    cells = {(x, h): (x[0] * x[2] + x[1] + (h ^ x[2]) + (x[1] == h)) % 5
             for x in mats for h in words}
    cases = matched = integrated = moments = 0
    for plus in combinations(words, 2):
        g = tuple(1 if w in plus else -1 for w in words)
        labels = {}
        for j in names:
            counts = Counter(tuple(g[w] for w in x + (h,)) for (x, h), y in cells.items()
                             if y == j)
            count, z = max((cnt, label) for label, cnt in counts.items())
            labels[j] = z[:3]
            support = list(product(*(plus if b == 1 else sorted(set(words) - set(plus))
                                     for b in z[:3])))
            direct = sum(cells[x, h] == j for x in support for h in words)
            restricted = sum(cells[x, h] == j and g[h] == z[3] for x in support for h in words)
            equal(restricted, count, "heavy fiber")
            got = sum(sum(cells[x, h] == j for h in words) for x in mats
                      if tuple(g[w] for w in x) == labels[j])
            equal(got, direct, "light-fiber integration")
            integrated += got
            matched += count
        total = 0
        for slots in subsets(range(3)):
            sign = [prod(labels[j][i] for i in slots) for j in names] + [0]
            coeff = 0
            for (x, h), y in cells.items():
                coeff += sign[y] * prod(g[x[i]] for i in slots)
            total += coeff
            moments += abs(coeff)
            cases += 1
        equal(total, 8 * sum(cells[x, h] == j for j in names for h in words for x in mats
                             if all(labels[j][i] == g[x[i]] for i in range(3))), "Taylor sum")
    # Reference by permutations of the complement. No shared exclusion predicate.
    traces = 0
    for n in (1, 2, 3):
        colors = list(product(range(n), repeat=4))
        for omit in subsets(words):
            reference = set(permutations(sorted(set(words).difference(omit)), n))
            for row in product(words, repeat=n):
                hits = sum(all(col[v] == i and v not in omit for i, v in enumerate(row))
                           for col in colors)
                equal(hits * n**n, len(colors) * int(row in reference), "color support")
                traces += hits
    return cases, matched, integrated, moments, traces


def top2(values):
    a, b = sorted(values)[-2:]
    return Q(a + b, 2)


def nested():
    # A common nonnegative branch. Compare all 9 low/medium/high assignments.
    # Integer entries are singleton RMS values. Enumerate adaptive menus separately.
    cases = live = different = 0
    pairs = list(combinations(range(3), 2))
    for bits in range(512):
        mat = [[(1 + (i + j) % 2) * ((bits >> (3*i+j)) & 1)
                for j in range(3)] for i in range(3)]
        values = []
        for arr in (mat, list(zip(*mat))):
            t = top2([top2(row) for row in arr])
            ref = max(sum(arr[i][j] for i, cols in zip(rows, inner) for j in cols)
                      for rows in pairs for inner in product(pairs, repeat=2))
            equal(4*t, ref, "distinct adaptive words")
            values.append(t)
            for kinds in product(range(3), repeat=2):
                h, m = kinds.count(2), kinds.count(1)
                first = second = 0
                for i, j in product(range(3), repeat=2):
                    first += any(arr[a][b] != 0 for a, b in product(range(3), repeat=2)
                                 if (kinds[0] != 2 or a == i) and (kinds[1] != 2 or b == j))
                    second += max(arr[a][b]**2 for a, b in product(range(3), repeat=2)
                                  if (kinds[0] == 0 or a == i) and (kinds[1] == 0 or b == j))
                # Independent reference on fibers using dictionary keys.
                records = {}
                for level, target in ((1, first), (0, second)):
                    records.clear()
                    for r, row in enumerate(arr):
                        for c, z in enumerate(row):
                            key = tuple(v for v, kind in zip((r, c), kinds) if kind > level)
                            records[key] = max(records.get(key, 0), int(bool(z)) if level else z*z)
                    equal(sum(records.values()) * 9, len(records)*target, "support and energy")
                require(t*t * 81 <= Q(3, 2)**(2*h+m) * first * second, "two-square bound")
                live += first * second
                cases += 1
        different += values[0] != values[1]
    return cases, live, different


def row_energy():
    # Three actual difference slots, including the two exceptional roles.
    # Count nonzero mixed differences also over one exceptional argument left free.
    signals = sup_hits = 0
    for table in range(256):
        values = [table >> z & 1 for z in range(8)]
        spec = [sum(v * (-1)**((z & s).bit_count()) for z, v in enumerate(values))
                for s in range(8)]
        for mask in range(8):
            corners = [s for s in range(8) if s & mask == s]
            def delta(x, y):
                return sum((-1)**s.bit_count() * values[(x & ~s) | (y & s)]
                           for s in corners)
            square = sum(delta(x, y)**2 for x in range(8) for y in corners)
            mass = sum(c*c for s, c in enumerate(spec) if s & mask == mask)
            equal(square * 8, mass * len(corners)**2, "all difference positions")
            signals += square
            if not mask & 4:
                for x in range(4):
                    for y in corners:
                        hit = bool(delta(x, y) or delta(x+4, y))
                        rec = Counter()
                        for s in corners:
                            u = (x & ~s) | (y & s)
                            rec[values[u], values[u+4]] += (-1)**s.bit_count()
                        require(sum(c*c for c in rec.values()) >= hit, "record witness")
                        sup_hits += hit
    return signals, sup_hits


def price(v, g, x, y, d, toll, first_lower):
    # Four times the log in base N. One price for each type of difference.
    u = 3*v + x - 2 + 2*first_lower
    r = 6*v + x + y - 4
    # toll normally equals 1-g. Keep it independent of both thresholds.
    ex = 4*(v+g-1-d)
    if x < d:
        ex += 2*toll - v + 2*d + x
    if y < d:
        ex += 2*toll - v + 2*d + y
    return u, r, ex


def factors(v, g, x, y, d, toll, first_lower):
    # Directly assemble one Cauchy factor at a time for each kind of row.
    rows = []
    for prefactor, a, b in (
        (-2, 2*v+2*first_lower, v+x),
        (4*(v-1), v+y, v+x),
        (4*(g-1), v+y+2*toll if d > y else 2*(v-d),
         v+x+2*toll if d > x else 2*(v-d)),
    ):
        rows.append(prefactor+a+b)
    return tuple(rows)


def grid():
    total = 0
    split = Counter()
    for u, w, i, j, l, h in product((35, 41), (12, 16), (0, 5, 9),
                                     (9, 12, 16), range(17), (0, 37, 49, 64)):
        if j > w or l > w:
            continue
        args = tuple(Q(z, 64) for z in (u, w, i, j, l, h)) + (int(j < w),)
        got = price(*args)
        equal(got, factors(*args), "independent price grid")
        split[(l > i) + (l > j)] += 1
        total += 64*sum(got)
    equal(set(split), {0, 1, 2}, "all split types")
    return tuple(split[i] for i in range(3)), int(total)


def root_box(v, q, a):
    c = 4-5*v
    lo, hi = Q(a, 10**6), Q(a+1, 10**6)
    def side(t):
        return (1-q)**3*c*(c+3*t)**2
    require(side(lo) < (2*v)**3 < side(hi), "radical bracket")
    return lo, hi


def radial(v, r):
    c = 4-5*v
    t = c*(r**3-1)/3
    mass = 2-2*v/(c*r*r)
    moment = 4*v/3*(r+1/(2*r*r)-Q(3, 2))
    return t, mass, moment


def ordered(t, t_hi, b, b_hi, g):
    return 0 < t < t_hi < b < b_hi < g


def feasible(trials, cap, risk):
    return trials+cap < risk and trials > Q(1, 64)


def thresholds():
    v, q = Q(1553, 2500), Q(13, 250)
    g, c = 2*v-1, 4-5*v
    t, t_hi = root_box(v, 0, 190204)
    b, b_hi = root_box(v, q, 230919)
    require(ordered(t, t_hi, b, b_hi, g), "two continuous ranges")
    for values in product(range(6), repeat=5):
        equal(ordered(*values), values == (1, 2, 3, 4, 5), "every threshold tie")
    rmargin = 4 - (6*v + 2*b_hi-3*v-2*g+2 - q*(c+2*b_hi)+(1-q)*g)
    umargin = 2*(g-t_hi-q)
    equal((umargin, rmargin), (Q(39, 100000), Q(107, 1562500)), "both margins")
    # A strict upper obstruction even using the most generous feasible q.
    w, z = Q(62121, 100000), Q(52173, 10**6)
    left, _ = root_box(w, 0, 190247)
    right, upper = root_box(w, z, 231108)
    equal(2*w-1-left, z, "upper q bound")
    require(upper < 2*w-1, "dual support before cap")
    excess = 6*w + 2*right-3*w-2*(2*w-1)+2-z*(4-5*w+2*right)+(1-z)*(2*w-1)-4
    equal(excess, Q(11486311, 500000000000), "dual excess")
    # Integrate the density directly on rational radial shells. Include the
    # atom just once. The high-slot integral uses its own primitive.
    atom = 4*(1-v-g)/c
    equal(radial(v, Q(1)), (0, atom, 0), "atom")
    running, m = atom, Q(0)
    crossed = 0
    for i in range(1, 251):
        a, h = 1+Q(i-1, 1000), 1+Q(i, 1000)
        running += 2*v/c * (1/a**2-1/h**2)
        m += 4*v/3 * (h-a+(1/h**2-1/a**2)/2)
        d, weight, first = radial(v, h)
        equal((running, m), (weight, first), "integrated mass and moment")
        base = 4*(v+g-1-d)
        primitive = lambda l: (4*v/c)*((c/3)*l - (c/3+d)/l**2)
        jump = (c+2*d)*atom + primitive(h)-primitive(Q(1))
        equal(base+(c+2*d)*running+m, 0, "exception indifference")
        equal(base+jump, 0, "direct jump primitive")
        crossed += (1 < weight <= 1+q)
    # Check strict jumps including zero and above the continuous ranges.
    # Finite atoms are synthetic and are integrated on both axes separately.
    law = [(Q(0), Q(1, 3)), (Q(1, 10), Q(2, 3))]
    top = [(Q(1, 5), q), (g, 1-q)]
    mixed = 0
    for d in (Q(0), Q(1, 10), Q(1, 5), g):
        actual = sum(p*r*price(v, g, x, y, d, 1-g, int(y < g))[2]
                     for x, p in law for y, r in top)
        support = {Q(0): (), Q(1, 10): (0,), Q(1, 5): (0, 1), g: (0, 1, 2)}[d]
        reference = 4*(v+g-1-d)
        for j in support:
            val, p = (law+top)[j]
            reference += p*(c+val+2*d)
        equal(actual, reference, "strict shared thresholds")
        mixed += actual
    return str(umargin), str(rmargin), str(excess), crossed, str(mixed)


def transfer_fits(a, n, budget):
    return 2*a*a <= n and n//(2*a) > budget


def budgets():
    for a, n, budget in product(range(1, 6), range(1, 65), range(7)):
        equal(transfer_fits(a, n, budget), n >= 2*a*max(a, budget+1), "replica boundaries")
    # All block shapes, keeping the same thresholds within a branch.
    margins = []
    for p in (31, 32):
        k = (p+1)**2-1
        vbits = 1553*k//2500
        minimum, count, half = None, 0, 0
        for a in range(1, p+1):
            for b in range(a+1):
                for l in range((a-b)//2+1):
                    u = a-b-2*l
                    for r in range(l+1):
                        for mid in range(l-r+1):
                            for hi in range(l-r-mid+1):
                                low = l-r-mid-hi
                                # Weight each possible number of large blocks.
                                mult = b//3 if b else 1
                                if not mult:
                                    continue
                                count += mult
                                slope = 4*b + 3*u + 6*r + 4*low + 3*mid + 2*hi
                                require(slope >= a, "minimal slope")
                                loss2 = a*u + (2*(vbits+2) if a == p else 0)
                                gap = 16*p*slope-loss2
                                half += mult*(gap % 2)
                                if a == p:
                                    minimum = gap if minimum is None else min(minimum, gap)
                                require(gap > 0, "doubled slack")
                                cost = 2*(l+r+hi)+mid+u
                                equal(2*a-cost, 2*b+2*low+mid+u, "likelihood toll")
        independent = sum(comb(l+3, 3)*(1 if not b else b//3)
                          for l in range(p//2+1) for b in range(p-2*l+1)
                          for u in range(p-2*l-b+1))-1
        equal(count, independent, "all block profiles")
        margins.append((minimum, count, half))
    for k in (8192, 9001):
        p, n = isqrt(k), 1 << k
        s = 1 << (1553*k//2500-32*p)
        h = 1 << (303*k//1250)
        a = (2**p-p-1)*(s//h)
        equal(a, ((1 << p)-1-p) << (1553*k//2500-32*p-303*k//1250), "replica cost")
        equal((2*a*a).bit_length(), 2*a.bit_length()+1, "replica square")
        require(transfer_fits(a, n, s*k**12), "heavy transfer")
        equal(303*k//1250, (2*1553*k-2500*k)//2500, "floor H")
    return margins


def address():
    # False XOR inputs block one edge from each operand in the two parallel
    # paths. True inputs open exactly one path with both operands.
    routes = 0
    for a, b, complement in product((0, 1), repeat=3):
        paths = [(a, b ^ complement ^ 1), (a ^ 1, b ^ complement)]
        if a ^ b ^ complement:
            equal(sum(all(path) for path in paths), 1, "true path")
        else:
            equal(sorted(path.index(0) for path in paths), [0, 1], "false cuts")
            require(all(sum(path) == 1 for path in paths), "single blocked edge")
        routes += 1
    # Two hole settings and a deliberately duplicated positive case.
    signs = Counter()
    masks = [tuple((p >> j & 1) ^ neg for p in range(16))
             for j in range(4) for neg in range(2)]
    lookup = {col: divmod(i, 2) for i, col in enumerate(masks)}
    for x, hole in product(range(4), range(2)):
        out = tuple(((p >> x) & 1) ^ (hole & (x != 0)) for p in range(16))
        hits = [(j, neg) for j, neg in product(range(4), range(2))
                if all(out[p] == (int(p in {v for v in range(16) if v & 2**j}) ^ neg)
                       for p in range(16))]
        equal(hits, [lookup[out]], "both polarities")
        signs[lookup[out]] += 1
    equal(set(signs), set(product(range(4), range(2)))-{(0, 1)}, "literal cells")
    # Split failure, without any assumption on internal signs.
    pairs = set()
    for requested in range(2):
        for p, q in product(range(8), repeat=2):
            answer = ((p.bit_count()+q.bit_count()) % 2) ^ requested
            if p == q:
                equal(answer, requested, "coherent")
            pairs.add((requested, answer))
    equal(len(pairs), 4, "split fails")
    # A skew chain over a square-sized De Morgan child and small siblings.
    h = 256
    equal((isqrt(h*h)+h)**2, 4*h*h, "parity path cost")
    return routes, len(signs), sum(n for (_, neg), n in signs.items() if neg), h


def detectors():
    # Full set of 3-bit clippings and all approximants with <=2 relevant bits.
    predictions = []
    for g in product(range(2), repeat=8):
        # Reference support via nonconstant fibers of the deletion map.
        essential = set()
        for i in range(3):
            groups = defaultdict(set)
            for x, value in enumerate(g):
                groups[tuple(b for j, b in enumerate(format(x, "03b")[::-1]) if j != i)].add(value)
            if any(len(row) == 2 for row in groups.values()):
                essential.add(i)
        if len(essential) <= 2:
            predictions.append((g, essential))
    checks = sharp = nearby = 0
    for f in product(range(2), repeat=8):
        influence = [sum(f[x] != f[x ^ (1 << i)] for x in range(8)) for i in range(3)]
        for g, support in predictions:
            err = sum(x != y for x, y in zip(f, g))
            require(sum(influence) <= 8*len(support)+6*err, "total influence")
            for j in support:
                require(influence[j]+2*err >= 4, "detected direction")
                sharp += influence[j]+2*err == 4
                if err <= 1:
                    require(influence[j] >= 2, "threshold included")
                    nearby += 1
            checks += 1
    # A selector whose recoded payload variables are prefix parities.
    total = active = 0
    for y in range(64):
        p = sum(((y & ((2 << i)-1)).bit_count() % 2) << i for i in range(6))
        equal(p ^ ((p << 1) & 63), y, "inverse recoding")
        for j in range(6):
            if p >> j & 1:
                total += 1
            active += ((p ^ ((p << 1) & 63)) >> j) & 1
    # No short certificates at points in a Hamming code. Every single flip
    # of any codeword takes the clipping off the code.
    code = [x for x in range(128) if all((x & m).bit_count() % 2 == 0
                                        for m in (85, 102, 120))]
    f = [int(x in code) for x in range(128)]
    for x in code:
        for i in range(7):
            equal(f[x ^ (1 << i)], 0, "isolated defect")
    equal(sum(f), 16, "constant-approximation error")
    return len(predictions), checks, sharp, nearby, total, active


def disclosure():
    # Every subfamily of the binary 3-cube, including unequal prefix fibers.
    # The first draw has weight 1/|F|, the second 1/|fiber|. Check the entire
    # joint table, not just the difference event or the two marginals.
    pairs = opposed = discrepancy = 0
    integrated = Q(0)
    perm = (0, 3, 6, 5, 4, 7, 2, 1)
    equal(set(perm), set(range(8)), "relabeling")
    for family in subsets(range(8)):
        if not family:
            continue
        for mask in range(8):
            groups = defaultdict(list)
            for y in family:
                groups[y & mask].append(y)
            law = Counter()
            for y in family:
                options = [z for z in family if ((y ^ z) & mask) == 0]
                for z in options:
                    law[y, z] += Q(1, len(family)*len(options))
            reference = {}
            for group in groups.values():
                for pair in product(group, repeat=2):
                    reference[pair] = Q(1, len(family)*len(group))
            equal(dict(law), reference, "conditional product distribution")
            mass = Q(0)
            for (y, z), w in law.items():
                pairs += 1
                opposite = (perm[y] ^ perm[z]) & 1
                if opposite:
                    opposed += 1
                    mass += w
            wanted = 0
            for group in groups.values():
                ones = sum(perm[y] & 1 for y in group)
                wanted += Q(2*ones*(len(group)-ones), len(group)*len(family))
            equal(mass, wanted, "integrated posterior disagreements")
            integrated += mass * 2**mask.bit_count()/27
            discrepancy += mass > 0
    # An approximate decoder on a visible repair. Check its error bound
    # independently over all codewords, masks and conditional second draws.
    errors = traces = 0
    for mask in range(16):
        seen = {j for j in range(4) if (mask >> j) & 1}
        for repair in ((0, 1), (2, 3)):
            covers = all(mask & (1 << j) for j in repair)
            equal(covers, set(repair).issubset(seen), "repair inclusion")
            if covers:
                for x in range(16):
                    for y in range(16):
                        if x & mask != y & mask:
                            continue
                        pred = sum((x >> i) & 1 for i in repair) % 2
                        left = (x & 3).bit_count() % 2
                        right = (y & 3).bit_count() % 2
                        require((left != right) <= (pred != left)+(pred != right),
                                "fixed decoder risk")
                        traces += 1
                        errors += left != right
    return pairs, opposed, discrepancy, str(integrated), traces, errors


def packing():
    # Exact miss probability at visibility 2/3, including overlaps and empty
    # post-disclosure supports as controls.
    seen = []
    for sets in ((3, 12, 48), (3, 6, 48), (0, 3, 12)):
        miss = sum(2**mask.bit_count() for mask in range(64)
                   if all(s & ~mask for s in sets))
        seen.append(Q(miss, 729))
    equal(seen[0], (1-Q(2, 3)**2)**3, "disjoint repair product")
    require(seen[1] > seen[0] > seen[2], "overlap and empty repair")
    # Greedy selection with nonuniform matrix weights and a common heavy set.
    # Independently compute the exact mass rejected by the forbidden union.
    samples = [1 | (2 << i) for i in range(9)] + [3, 5, 9]
    hit = [sum(1 for x in samples if x >> i & 1) for i in range(10)]
    heavy = sum(1 << i for i, cnt in enumerate(hit) if cnt >= 3)
    equal(heavy, 1, "disclosure")
    profile = Counter()
    for seq in permutations(range(len(samples)), 3):
        union = 0
        for pos in seq:
            candidate = samples[pos] & ~heavy
            if union & candidate:
                break
            union |= candidate
            rejected = sum(bool(x & union) for x in samples)
            keys = {i for i in range(10) if union & 2**i}
            direct = {j for j, x in enumerate(samples) for i in keys if x//2**i % 2}
            equal(rejected, len(direct), "forbidden support")
            require(rejected <= 2*len(keys), "light union")
            profile[len(keys)] += rejected
    cap, width, trials, risk = Q(1, 8), Q(1, 8), Q(1, 32), Q(3, 16)
    exponent = cap+width+risk+Q(1, 16)+Q(31, 64)
    equal(exponent, Q(63, 64), "heavy-set budget")
    require(feasible(trials, cap, risk), "greedy and missed repairs")
    for i in range(17):
        equal(feasible(Q(i, 64), cap, risk), i in (2, 3), "strict trial interval")
    equal(Q(1, 2)-cap-width, Q(1, 4), "uniform errors")
    equal(Q(1, 2)-cap-risk, risk, "exceptional labels")
    require(risk > cap, "entropy absorption")
    return tuple(map(str, seen)), tuple(sorted(profile.items())), str(exponent)


def barrier():
    # All affine masks in two address bits, all bijections of the 3-bit payload.
    code = [tuple(((p & (1 | (x << 1))).bit_count() & 1) for x in range(4))
            for p in range(8)]
    distance = [[sum(x != y for x, y in zip(a, b)) for b in code] for a in code]
    equal(Counter(d for row in distance for d in row), Counter({0: 8, 2: 48, 4: 8}),
          "distance spectrum")
    hist = Counter()
    for perm in permutations(range(8)):
        weight = sum(distance[perm[y]][perm[y ^ t]] for y in range(8) for t in (1, 2, 4))
        require(weight >= 2*8*3, "permuted influence")
        hist[weight] += 1
    # Guarded version, now every tail column varies on the forbidden half.
    guarded = 0
    for x in range(4):
        for p in range(8):
            for guard in range(4):
                ans = code[p][x] if guard in (1, 2) else 0
                if guard in (0, 3):
                    equal(ans, 0, "constant on the fiber")
                guarded += ans
    return tuple(sorted(hist.items())), guarded


def carrier():
    # A full 4-word balanced table, two rows, varying surrogate supports.
    # Build oriented actual test events from preimages, never from the
    # sensitivity decisions used by the detector.
    totals = []
    for plus in combinations(range(4), 2):
        minus = sorted(set(range(4))-set(plus))
        fibers = [list(product(a, b)) for a in (minus, plus) for b in (minus, plus)]
        table = {}
        for x, z in product(range(4), repeat=2):
            table[x, z] = tuple(((y >> x) ^ ((y >> z) & (x < z)) ^ (y == x+z)) & 1 for y in range(16))
        maxima, weighted = [], 0
        for i in range(4):
            profile = {}
            for pos, values in table.items():
                edges = sum(values[y] ^ values[y ^ (1 << i)] for y in range(16))
                pre0 = {y for y, bit in enumerate(values) if bit == 0}
                pre1 = set(range(16))-pre0
                cross = [(y, z) for y in pre0 for z in pre1 if y ^ z == 2**i]
                equal(edges, 2*len(cross), "oriented tests")
                profile[pos] = edges
            vec = [sum(profile[pos] for pos in fiber) for fiber in fibers]
            compare = Counter()
            for (x, z), value in profile.items():
                compare[2*(x in plus)+(z in plus)] += value
            equal(vec, [compare[j] for j in range(4)], "individual conditional counts")
            maxima.append(max(vec))
            weighted += sum((4*i+j+1)**2 * n for j, n in enumerate(vec))
        totals.append((tuple(maxima), weighted))
    return tuple(totals)


def main():
    checks = (
        (signed, (48, 144, 203, 1672, 368)),
        (nested, (9216, 1478622, 204)),
        (row_energy, (14336, 3184)),
        (grid, ((680, 832, 336), 61408)),
        (thresholds, ("39/100000", "107/1562500", "11486311/500000000000",
                      32, "-686939/625000")),
        (budgets, [(15063, 286458, 77155), (15030, 347619, 77155)]),
        (address, (8, 7, 3, 256)),
        (carrier, (((32, 44, 32, 44), 39484), ((32, 32, 44, 44), 40096),
                   ((32, 32, 44, 44), 40708), ((32, 32, 44, 44), 40708),
                   ((32, 32, 44, 44), 41320), ((32, 44, 32, 44), 41932))),
        (detectors, (38, 9728, 432, 594, 192, 192)),
        (disclosure, (17920, 4608, 814, "950459/39690", 288, 64)),
        (packing, (("125/729", "55/243", "0"), ((1, 1980), (2, 3720), (3, 4968)), "63/64")),
        (barrier, (((48, 6144), (52, 9216), (56, 18432), (60, 3072), (64, 3456)), 32)),
    )
    for panel, expected in checks:
        actual = panel()
        equal(actual, expected, panel.__name__)
        print(panel.__name__, actual)


if __name__ == "__main__":
    main()
