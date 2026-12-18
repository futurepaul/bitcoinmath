"""Exact finite checks for Seam 47Q. Run directly, with or without -O."""
from fractions import Fraction
from functools import reduce
from itertools import combinations, product, permutations
from operator import xor


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def add(pivots, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in pivots:
            pivots[i] = vector
            return True
        vector ^= pivots[i]
    return False


def remainder(pivots, vector):
    kept = 0
    while vector:
        i = vector.bit_length() - 1
        if i in pivots:
            vector ^= pivots[i]
        else:
            mask = 1 << i
            kept |= mask
            vector ^= mask
    return kept


def span(vectors):
    pivots = {}
    for vector in vectors:
        add(pivots, vector)
    return pivots


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


def dual_rows(images):
    rows = {}
    for i, vector in enumerate(images):
        for j in bits(vector):
            rows[j] = rows.get(j, 0) | 1 << i
    return list(rows.values())


def plus(*columns):
    return tuple(reduce(xor, col) for col in zip(*columns, strict=True))


def matching_check():
    # Row parity, functionality and collisions on a core of eight into five.
    # Two extra holes make eight into seven and allow repeated row choices.
    m, n = 8, 5
    rows, holes = range(m), range(n)
    cells = list(product(rows, holes))
    levels = [[tuple(zip(pigeons, images, strict=True))
               for pigeons in combinations(rows, j)
               for images in permutations(holes, j)] for j in range(4)]
    words = sum(levels, [])
    pos = {w: i for i, w in enumerate(words)}

    def value(*entries):
        w = tuple(sorted(set(entries)))
        if len(set(i for i, _ in w)) < len(w) or len(set(h for _, h in w)) < len(w):
            return 0
        return 1 << pos[w]

    relations = {}
    cuts = []
    for level in levels[:3]:
        for w in level:
            for i in rows:
                relation = value(*w) ^ reduce(xor, (value(*w, (i, h)) for h in holes))
                add(relations, relation)
        cuts.append(len(relations))
    for j in (1, 2):
        size = sum(map(len, levels[:j+1]))
        check(sum(i < size for i in relations) == cuts[j-1], "descent at filtration")
    normal = [remainder(relations, 1 << i) for i in range(len(words))]
    check(normal[0] == 1 and all(normal), "every partial matching survives")

    def norm(*entries):
        v = value(*entries)
        return normal[v.bit_length() - 1] if v else 0

    # Check descent directly on every discarded basis word through degree two.
    for j in range(sum(map(len, levels[:3]))):
        if j in relations:
            for c in cells:
                check(norm(*words[j], c) == reduce(
                    xor, (norm(*words[b], c) for b in bits(normal[j])), 0),
                    "multiplication does not descend")
    basis = [w for w in levels[0] + levels[1] if pos[w] not in relations]
    identity = tuple(norm(*w) for w in basis)
    h1 = len(basis)
    singles = {c: tuple(norm(*w, c) for w in basis) for c in cells}
    pairs = {(c, b): tuple(norm(*w, c, b) for w in basis)
             for c in cells for b in cells}
    h2 = len(span(v for col in singles.values() for v in col))
    for i in rows:
        check(plus(*(singles[i, h] for h in holes)) == identity, "row sum on W1")
    empty = {h: plus(identity, *(singles[i, h] for i in rows)) for h in holes}
    ee = {(a, b): plus(empty[a], empty[b], identity,
                       *(pairs[(i, a), (j, b)] for i, j in product(rows, repeat=2)))
          for a, b in combinations(holes, 2)}
    check(plus(*empty.values()) == identity and plus(*ee.values()) == (0,) * h1,
          "excess three gives coefficients one and zero")
    check(all(0 < len(span(c)) < h1 for c in ee.values()), "empty pair is proper")
    check(all(plus(*(col for key, col in ee.items() if key != drop)) != (0,) * h1
              for drop in ee), "indispensable coefficient terms")

    zero = (0,) * h1
    # Each summand has a different placement of two additional columns.
    # Expand products using at most one selected core cell per row.
    tags_seen = set()
    totals = []
    for extras in ((None, None), (0, None), (0, 0), (0, 1)):
        all_holes = range(n + 2)
        x = dict(singles)
        e = dict(empty)
        for b, who in enumerate(extras, n):
            e[b] = identity if who is None else zero
            for i in rows:
                x[i, b] = identity if i == who else zero

        def pattern(vacant, repeated):
            # Independent computation by expanding every vacancy and
            # multiplying cells modulo the hard matching constraints.
            fixed = []
            for i, js in repeated:
                for h in js:
                    if h < n:
                        fixed.append((i, h))
                    elif extras[h - n] != i:
                        return zero
            if len({i for i, _ in fixed}) != len(fixed):
                return zero
            if any(h >= n and extras[h - n] is not None for h in vacant):
                return zero
            factors = [[None] + [(i, h) for i in rows] for h in vacant if h < n]
            return plus(*(tuple(norm(*w, *fixed, *(c for c in extension if c is not None))
                                for w in basis) for extension in product(*factors)))

        # Enumerate all nonzero row pairs and triples. A repeated row
        # contains at least one of the two additional columns.
        dup = {i: [js for js in combinations(all_holes, 2) if any(pattern((), ((i, js),)))]
               for i in rows}
        patterns = []
        for i, j in combinations(rows, 2):
            for a, b in product(dup[i], dup[j]):
                patterns.append(((), ((i, a), (j, b)), "two rows"))
        for i in rows:
            for a in combinations(all_holes, 3):
                if sum(h < n for h in a) <= 1:
                    patterns.append(((), ((i, a),), "triple"))
            for a, b in product(dup[i], all_holes):
                patterns.append(((b,), ((i, a),), "mixed"))
        patterns.extend((a, (), "vacant") for a in combinations(all_holes, 2))

        def coefficient(vacant, selected):
            # F_t is the sum of all row subsets of sizes through t.
            options = [[js for r in range(t + 1) for js in combinations(all_holes, r)]
                       for _, t in selected]
            return plus(*(pattern(vacant, tuple((i, js) for (i, _), js
                                                in zip(selected, choice, strict=True)))
                          for choice in product(*options)))

        terms = [coefficient(a, ()) for a in combinations(all_holes, 2)]
        terms.extend(coefficient((h,), ((i, 1),)) for h, i in product(all_holes, rows))
        terms.extend(coefficient((), ((i, 2),)) for i in rows)
        terms.extend(coefficient((), ((i, 1), (j, 1))) for i, j in combinations(rows, 2))
        check(plus(*terms) == identity, "full second coefficient")
        tag_basis = {}
        chosen = []
        spaces = {c: span(dual_rows(matrix)) for c, matrix in x.items()}
        empty_spaces = {h: span(dual_rows(e[h])) for h in all_holes}
        for vacant, repeated, kind in patterns:
            image = pattern(vacant, repeated)
            for v in dual_rows(image):
                if add(tag_basis, v):
                    checked = [spaces[i, h] for i, js in repeated for h in js]
                    checked.extend(empty_spaces[h] for h in vacant)
                    check(all(remainder(space, v) == 0 for space in checked),
                          "tag escapes a dual image")
                    chosen.append((v, vacant, repeated))
                    tags_seen.add(kind)
        check(len(chosen) == h1, "pattern stack misses a dual direction")
        for i in rows:
            extra = sum(len(js) - 1 for _, _, rep in chosen for u, js in rep if u == i)
            check(sum(len(spaces[i, h]) for h in all_holes) >= h1 + extra,
                  "row charge")
        total = 0
        for h in all_holes:
            count = len(empty_spaces[h]) + sum(len(spaces[i, h]) for i in rows)
            joint = span(v for col in [e[h]] + [x[i, h] for i in rows] for v in col)
            check(count == len(joint) <= h2, "column direct sum")
            total += count
        check((m+2)*h1 <= total <= (n+2)*h2, "one-step bound")
        totals.append(total)
    check(tags_seen == {"two rows", "triple", "mixed", "vacant"}, "all four charges")
    print("PHP 8/7, W1,W2", h1, h2, "column totals", totals, "rank floor", (m+2)*h1)

    # Interpolation lift on all assignments of weight <=2 of the core.
    # A_x is the coefficient in the evaluation-basis expansion of the
    # map f -> f(T)|W1. These matrix weights may have rank greater than one.
    low = [()] + [(c,) for c in cells] + list(combinations(cells, 2))
    weights = {a: pairs[a] for a in low if len(a) == 2}
    for c in cells:
        weights[c,] = plus(singles[c], *(weights[a] for a in low if len(a) == 2 and c in a))
    weights[()] = plus(identity, *weights.values())
    for a in low:
        expected = identity if not a else singles[a[0]] if len(a) == 1 else pairs[a]
        check(plus(*(weights[b] for b in low if set(a) <= set(b))) == expected,
              "truncated moments")
    rank_sum = sum(len(span(v)) for v in weights.values())
    check(rank_sum >= 2*h1 and len(span(weights[()])) > 1, "projection cost")
    # A random list of rows alone never catches a row-complete collision.
    # Include one actual such assignment in a cancelling higher cube:
    # an affine 3-flat sums to zero on all degree-two polynomials.
    collision = frozenset((i, i % n) for i in rows)
    flat = [collision ^ frozenset(a) for r in range(4)
            for a in combinations(((0, 2), (1, 3), (2, 4)), r)]
    check(min(map(len, flat)) > 2, "separated flat")
    for a in low:
        check(sum(set(a) <= b for b in flat) % 2 == 0, "quadratic cancellation")
    def fail(assignment):
        missing = any(sum(i == u for u, _ in assignment) % 2 == 0 for i in rows)
        clash = len({h for _, h in assignment}) < len(assignment)
        return missing, clash
    histogram = {}
    for a, matrix in list(weights.items()) + [(b, identity) for b in flat]:
        key = fail(a)
        histogram[key] = histogram.get(key, 0) + len(span(matrix))
    check(histogram.get((False, False), 0) == 0 and histogram[False, True] > 0
          and histogram[True, False] > 0, "both detection mechanisms")
    print("projection rank cost", rank_sum, "after flat", sum(histogram.values()))


def group_test():
    # Three cosets from a subgroup of S3 x C6 x C6.  The first
    # coordinate shares a sign with the others but has a private part.
    perms = list(permutations(range(3)))

    def parity(p):
        return sum(p[i] > p[j] for i,j in combinations(range(3), 2)) % 2

    tuples = {(p,b,b) for p in perms for b in range(6) if parity(p) == b % 2}

    def multiply(x,y):
        p,a,b = x
        q,c,d = y
        return tuple(p[q[i]] for i in range(3)), (a+c) % 6, (b+d) % 6

    check(all(multiply(x,y) in tuples for x,y in product(tuples, repeat=2))
          and any(multiply(x,y) != multiply(y,x) for x,y in product(tuples, repeat=2)),
          "nonabelian label subgroup")
    events = [lambda p: parity(p) == 0, lambda b: b == 1, lambda b: b in (3,5)]
    check({sum(e(u) for e,u in zip(events, x)) for x in tuples} == {1}, "one hit")
    sizes = []
    mass = []
    for j, event in enumerate(events):
        labels = {x[j] for x in tuples}
        sizes.append(len(labels))
        mass.append(Fraction(sum(map(event, labels)), len(labels)))
    check(sizes == [6,6,6] and mass == [Fraction(1,2), Fraction(1,6), Fraction(1,3)],
          "nonuniform hit probabilities")
    for p in perms:
        first = {x for x in tuples if x[0] == p}
        check(len({x[2] for x in first}) == 3, "proper sign fiber")
        if events[0](p):
            check(all(not events[j](x[j]) for x in first for j in (1,2)), "hit propagation")
        else:
            for b in {x[1] for x in first if not events[1](x[1])}:
                last = {x[2] for x in first if x[1] == b}
                check(len(last) == 1 and events[2](next(iter(last))), "second descent")
    # Pair projections without a compatible triple can force conflicting
    # deterministic links: every pair consists of opposite binary labels.
    check(not any(all(x[i] != x[j] for i,j in combinations(range(3), 2))
                  for x in product(range(2), repeat=3)), "pair-only obstruction")
    print("group fibers", sizes[2], 3, 1, "packing mass", sum(mass))


def test_affine():
    # Four directions on a ternary plane. Two mixed derivative tests
    # give transverse decompositions of the same binary function.
    points = list(product(range(3), repeat=2))
    lines = [(1, 0), (0, 1), (1, 1), (1, 2)]

    def table(fn):
        return sum(1 << i for i, p in enumerate(points) if fn(*p))

    def diff(mask, h):
        shift = [(a+h[0]) % 3 * 3 + (b+h[1]) % 3 for a, b in points]
        return mask ^ sum(((mask >> j) & 1) << i for i, j in enumerate(shift))

    for h in points:
        for i in range(9):
            check(diff(diff(1 << i, h), h) == diff(1 << i, tuple(2*x for x in h)),
                  "binary derivative splitting")
    kernels = []
    for h, k in combinations(lines, 2):
        masks = {mask for mask in range(512) if not diff(diff(mask, h), k)}
        check(len(masks) == 32, "two directions must leave nonconstant functions")
        kernels.append(((h, k), masks))
    transversal, overlap = 0, 0
    for ((h, k), x), ((u, v), y) in combinations(kernels, 2):
        shared = set((h, k)) & set((u, v))
        if not shared:
            check(x & y == {0, 511} and len(x-y) == len(y-x) == 30, "transverse lists")
            transversal += 1
        else:
            direction = next(iter(shared))
            expected = {mask for mask in range(512) if diff(mask, direction) == 0}
            check(x & y == expected and len(expected) == 8, "one common direction")
            overlap += 1

    # Exact parity in a triangle of pairwise shared directions.
    f = table(lambda a, b: (a == 0) ^ (b == 0))
    check(diff(f, (1, 0)) and diff(f, (0, 1)) and
          not diff(diff(f, (1, 0)), (0, 1)), "both derivative factors needed")
    samples = [tuple(int((x == 0) ^ (y == 0)) for x, y in ((a,b), (b,c), (c,a)))
               for a,b,c in product(range(3), repeat=3)]
    check({sum(x) for x in samples} == {0, 2}, "nonconstant triangle parity")
    check(all(any((sum(x) - x[j]) & 1 for x in samples) for j in range(3)),
          "each parity term is essential")

    # Check the approximate parity inequality by exact integer counts
    # for every histogram of eleven points on the eight binary triples.
    triples = list(product(range(2), repeat=3))
    viable = 0
    sharp = 0
    for bars in combinations(range(18), 7):
        delimiters = (-1,) + bars + (18,)
        counts = [b-a-1 for a, b in zip(delimiters, delimiters[1:])]
        means = [sum(w*x[j] for w, x in zip(counts, triples)) for j in range(3)]
        if min(means) < 6:
            continue
        bound = 11 * counts[-1]
        for i, j in combinations(range(3), 2):
            joint = sum(w*x[i]*x[j] for w, x in zip(counts, triples))
            bound = max(bound, abs(11*joint - means[i]*means[j]))
        odd = sum(w for w, x in zip(counts, triples) if sum(x) & 1)
        check(11*odd <= 10*bound and 11*(2*max(means)-11) <= 18*bound,
              "approximate parity estimate")
        viable += 1
        sharp += int(0 < 10*bound < 121 and odd > 0)
    check(sharp > 0, "parity upper bound must sometimes be nontrivial")

    # Correlated sampling with a shared line and private frequencies.
    # Exact squared Fourier magnitudes on F3^2 are rational: the squared
    # modulus of A+B*w+C*w^2 is A^2+B^2+C^2-AB-BC-CA.
    def weights(mask):
        values = {}
        for u, v in points[1:]:
            counts = [0, 0, 0]
            for j in bits(mask):
                a, b = points[j]
                counts[(u*a+v*b) % 3] += 1
            a,b,c = counts
            values[u,v] = Fraction(a*a+b*b+c*c-a*b-b*c-a*c, 81)
        return values

    x = table(lambda a,b: a == 0 or b == 0)
    y = table(lambda a,b: a != 0 and b != 1)
    p = {(u,v,0): t for (u,v), t in weights(x).items() if t}
    q = {(u,0,v): t for (u,v), t in weights(y).items() if t}
    events = [((x >> (3*a+b)) & 1, (y >> (3*a+c)) & 1)
              for a,b,c in product(range(3), repeat=3)]
    cov = Fraction(sum(a*b for a,b in events), 27) - Fraction(x.bit_count()*y.bit_count(), 81)
    clocks = sum(1 / sum(max(p.get(b,0)/p[c], q.get(b,0)/q[c]) for b in p.keys() | q.keys())
                 for c in p.keys() & q.keys())
    check(isinstance(clocks, Fraction) and 0 < cov*cov/4 <= clocks < 1, "clock coupling")
    print("ternary intersections", transversal, overlap, "histograms", viable,
          "nontrivial", sharp, "clock overlap", clocks)


def mixed_shift_check():
    # F4 = F2[w]/(w^2+w+1). A vector is two bit planes.
    points = list(product(range(3), repeat=4))
    size = len(points)
    index = {p: i for i, p in enumerate(points)}
    unit = (1 << size) - 1
    forms = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1),
             (1,1,0,0), (0,0,1,1)]
    offsets = [0,0,0,0,0,1]
    labels = [tuple((sum(a*b for a,b in zip(p,f)) + off) % 3
                    for f, off in zip(forms, offsets)) for p in points]

    def times(v, power):
        a, b = v & unit, v >> size
        for _ in range(power % 3):
            a, b = b, a ^ b
        return a | b << size

    def rank4(vectors):
        pivots = {}
        for v in vectors:
            while v:
                i = ((v & unit) | (v >> size)).bit_length() - 1
                coefficient = ((v >> i) & 1) + 2*((v >> (size+i)) & 1)
                v = times(v, 1-coefficient)
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
        return len(pivots)

    perms = [[index[tuple((a+b) % 3 for a,b in zip(p,f))] for p in points] for f in forms]

    def shift(v, i):
        return times(sum((1 << (perms[i][j % size] + (j // size)*size)) for j in bits(v)),
                     offsets[i])

    def project(v, i, label):
        w = shift(v, i)
        return v ^ times(w, -label) ^ times(shift(w, i), -2*label)

    def simultaneous(v, ids, values):
        for i, label in zip(ids, values, strict=True):
            v = project(v, i, label)
        return v

    # Each nonzero eigenvector has full coordinate support.
    eigen = [simultaneous(1, range(4), row[:4]) for row in labels]
    check(rank4(eigen) == size, "Fourier frame")
    for v, row in zip(eigen, labels):
        for i, label in enumerate(row):
            check(shift(v, i) == times(v, label), "wrong phase convention")
    for ids in ((0,1,4), (2,3,5), (0,2,4)):
        admissible = {tuple(row[i] for i in ids) for row in labels}
        images = []
        for values in product(range(3), repeat=3):
            v = simultaneous(1, ids, values)
            check(bool(v) == (values in admissible), "stabilizer coset")
            if v:
                images.append(v)
        check(rank4(images) == len(admissible), "distinct surviving labels")
        check(len(admissible) == (27 if ids == (0,2,4) else 9), "orbit sizes")

    # Each pair (ids, forbidden) forbids exactly the listed tuple of
    # decoded bits. Each bit means 'label is zero'.
    clauses = [((0,1,4), (0,0,0)), ((2,3,5), (1,0,1)),
               ((0,2,4), (0,1,0)), ((1,3,5), (1,0,0)),
               ((0,1,2), (1,1,1)), ((3,4,5), (0,1,0))]

    def violation(v, j):
        ids, forbidden = clauses[j]
        for i, bit in zip(ids, forbidden, strict=True):
            part = project(v, i, 0)
            v = part if bit else v ^ part
        return v

    def failures(row):
        return {j for j,(ids, bad) in enumerate(clauses)
                if tuple(int(row[i] == 0) for i in ids) == bad}

    defects = [failures(row) for row in labels]
    js = range(len(clauses))
    for j in js:
        check({j} in defects and all(violation(1 << i, j) for i in range(size)),
              "necessary clause, every basis start violates it")
    good = [v for v, bad in zip(eigen, defects) if not bad]
    starts = [a ^ times(b, 1) for a,b in zip(good[::2], good[1::2])]
    check(len(starts) >= 4 and rank4(starts) == len(starts), "mixed dimension")
    check(all(not violation(v, j) for j in js for v in starts), "mixed cancellation")
    reached = starts + [shift(v,i) for v in starts for i in range(6)]
    growth = Fraction(rank4(reached), len(starts))
    support = reduce(int.__or__, ((v & unit) | (v >> size) for v in reached), 0)
    check(growth == 2 and support == unit and rank4(reached) < size, "growth vs support")

    label_map = dict(zip(eigen, labels, strict=True))
    # The orbit estimate for two independent clause queries. Compute
    # actual maps on the mixed space as well as ambient label counts.
    total_rank = total_pass = 0
    split = 0
    for j,k in product(js, repeat=2):
        ids = sorted(set(clauses[j][0]) | set(clauses[k][0]))
        passing = [i for i, bad in enumerate(defects) if j not in bad and k not in bad]
        fibers = {tuple(labels[i][l] for l in ids) for i in passing}
        all_fibers = {tuple(row[l] for l in ids) for row in labels}
        orbit_size = len(all_fibers)
        check(len(passing)*orbit_size == size*len(fibers), "orbit accounting")
        ranks = 0
        # Independently apply all passing projectors to the starts for
        # a dependent and an independent query. Use eigenvectors elsewhere.
        for values in fibers:
            matrix = []
            for a, b in zip(good[::2], good[1::2]):
                v = (a if tuple(label_map[a][l] for l in ids) == values else 0)
                if tuple(label_map[b][l] for l in ids) == values:
                    v ^= times(b, 1)
                matrix.append(v)
            if (j,k) in ((0,0), (2,2)):
                check(matrix == [simultaneous(v, ids, values) for v in starts],
                      "computed mixed projector")
            ranks += rank4(matrix)
        check(len(starts) <= ranks <= len(passing), "mixed rank bound")
        split += int(ranks > len(starts))
        total_rank += ranks
        total_pass += len(passing)
    expected = sum((len(clauses)-len(bad))**2 for bad in defects)
    check(split > 0 and total_pass == expected and total_rank < total_pass, "two queries")
    print("F4 mixed", len(starts), "growth", growth, "support", support.bit_count(),
          "two-query ranks/pass", total_rank, total_pass)


def free_definitions():
    # Evaluate the nine clauses on free inputs AND free proposed outputs.
    # For each fixing of the two other outputs every single clause must
    # have a witness violating just it, with no assumption on its output.
    inputs = list(product(range(2), repeat=6))
    proposed = list(product(range(2), repeat=3))
    fibers = {y: set() for y in proposed}
    witnesses = [set() for _ in range(9)]
    for x,y in product(inputs, proposed):
        tests = [(x[0], x[1]), (x[2] ^ y[0], x[3]), (x[4] ^ y[1], x[5] ^ y[0])]
        bad = []
        for j, (a,b) in enumerate(tests):
            clauses = (1-y[j] or a or b, y[j] or 1-a, y[j] or 1-b)
            bad.extend(3*j+i for i, bit in enumerate(clauses) if not bit)
        if not bad:
            fibers[y].add(x)
        if len(bad) == 1:
            j = bad[0] // 3
            witnesses[bad[0]].add(y[:j]+y[j+1:])
    check(all(len(w) == 4 for w in witnesses), "missing free-definition witness")
    for y, support in fibers.items():
        check(len(support) == 3**sum(y), "fiber cardinality")
        for x in support:
            a = x[0] | x[1]
            b = (x[2] ^ a) | x[3]
            c = (x[4] ^ b) | (x[5] ^ a)
            check(y == (a,b,c), "chained evaluation")
    check(set.union(*fibers.values()) == set(inputs), "totality")
    for j in (0,1):
        # Witness an actual dependency after holding all remaining input
        # bits fixed, so a disconnected set of free ORs would fail.
        pairs = [(x,z) for y,support in fibers.items() for x in support
                 for u,target in fibers.items() for z in target
                 if y[j] != u[j] and y[j+1] != u[j+1] and
                 [i for i in range(6) if x[i] != z[i]] == [2*j]]
        check(pairs, "inactive definition link")
    # Only the downward clauses are used in the kernel argument for
    # the tree. With all leaves false each such implication is necessary.
    defects = []
    for a,b,c in product(range(2), repeat=3):
        constraints = (c, (1-c) or a or b, 1-a, 1-b)
        defects.append({j for j, bit in enumerate(constraints) if not bit})
    check(set() not in defects and all({i} in defects for i in range(4)),
          "tree propagation without row expansion")
    print("free fibers", [len(fibers[y]) for y in proposed], "private contexts",
          sum(map(len, witnesses)))


if __name__ == "__main__":
    matching_check()
    group_test()
    test_affine()
    mixed_shift_check()
    free_definitions()
