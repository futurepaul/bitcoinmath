"""Exact finite checks for Seam 45N. No files, floating point, or random sampling."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def subsets(items):
    seq = tuple(items)
    for size in range(len(seq) + 1):
        yield from map(frozenset, combinations(seq, size))


def cells(x):
    return frozenset(enumerate(x))


def spread(sets, rate):
    counts = Counter(part for sample in sets for part in subsets(sample) if part)
    return all(count * rate ** len(part) <= len(sets) for part, count in counts.items())


def pool_checks():
    m, k, rate = 3, 2, 2
    rows = tuple(product(range(m), repeat=k))
    all_sets = list(subsets(rows))
    key = {x: cells(x) for x in rows}
    total = 0
    for t in (1, 2):
        bound = rate ** t * m ** (k - t)
        minimum = rate * m ** (k - t)
        pools = []
        for group in all_sets:
            if len(group) < minimum:
                continue
            shared = frozenset.intersection(*(key[x] for x in group))
            for core in subsets(shared):
                if len(core) < t and spread([key[x] - core for x in group], rate):
                    pools.append((group, core))
        check(pools, "no qualifying pools")
        offers = {}
        for available in all_sets:
            cores = {c for group, c in pools if group <= available}
            good = frozenset(x for x in available if any(c <= key[x] for c in cores))
            offers[available] = good
            check(len(available - good) <= bound, "rectangle seed loss")
        prefix_nontrivial = 0
        for available in all_sets:
            check(offers[offers[available]] == offers[available], "idempotence")
            for x in available:
                check(offers[available - {x}] <= offers[available], "monotonicity")
            for order in (rows, rows[::-1], rows[::2] + rows[1::2]):
                prefix = frozenset()
                loss = 0
                for x in order:
                    if x in available:
                        prefix = prefix | {x}
                        loss += int(x not in offers[prefix])
                check(loss <= bound, "prefix seed loss")
                prefix_nontrivial += int(0 < loss < len(available))
                total += 1
        check(prefix_nontrivial and max(len(a - offers[a]) for a in all_sets) == {1: 5, 2: 3}[t],
              "expected nonempty offers and small seed example")

    # A shared descendant is charged once. A later sibling can recover its rows.
    universe = frozenset(rows)
    leaf = frozenset({(0, 0)})
    masks = []
    for other in (frozenset({(1, 0), (2, 0)}), frozenset({(0, 1), (0, 2)})):
        parent = leaf | other
        inherited = parent - (offers[leaf] | offers[other])
        masks.append(parent - offers[parent - inherited])
    check(masks == [leaf, leaf] and len(masks[0] | masks[1]) == 1, "diamond union")
    restored = universe - (offers[universe - leaf] | offers[frozenset({(0, 0), (1, 0)})])
    check(not restored and not offers[leaf], "sibling did not restore seed")
    print("pool orders", total, "seed extrema and diamond recovery")


def moment_checks():
    # Condition on two distinct colors of the core. Completing the WHOLE
    # core may be impossible even when completing the proposed witness works.
    q = 3
    words = list(product(range(q), repeat=2))
    success = {w: int(len(set((0,) + w)) == 3) for w in words}
    check(sum(success.values()) == 2 and all(len(set((0, 1) + w)) < 4 for w in words),
          "wrong rainbow conditioning")
    normalized = {w: Fraction(flag * len(words), sum(success.values()))
                  for w, flag in success.items()}
    parts = list(subsets(range(2)))
    components = {}
    for w in words:
        cond = {}
        for a in parts:
            matches = [v for v in words if all(v[j] == w[j] for j in a)]
            cond[a] = sum(normalized[v] for v in matches) / len(matches)
        for z in parts:
            components[w, z] = sum((-1) ** (len(z) - len(a)) * cond[a] for a in subsets(z))
        check(sum(components[w, z] for z in parts) == normalized[w], "moment expansion")
    for z in parts:
        for j in z:
            for w in words:
                check(sum(components[v, z] for v in words if v[1-j] == w[1-j]) == 0,
                      "uncentered term")
    # A pool of 16, two different child offering orders, 1/8 prefix threshold.
    # Each witness contains one fresh cell and the same fixed color-zero cell.
    orders = (tuple(range(16)), tuple(range(15, -1, -1)))
    check(spread([frozenset({i}) for i in range(16)], 16), "pool spread")
    for order in orders:
        check(spread([frozenset({i}) for i in order[:2]], 2), "prefix spread")
    clean = contaminated = 0
    for bits in product(range(2), repeat=16):
        lengths = [next((j for j, i in enumerate(order) if bits[i]), 16)
                   for order in orders]
        if all(any(bits[i] for i in order[:2]) for order in orders):
            clean += 1
            covered = set().union(*(set(order[:n]) for order, n in zip(orders, lengths)))
            check(len(covered) + 4 < 16 and max(lengths) < 2, "prefix exclusion")
        elif sum(lengths) >= 12:
            contaminated += 1
    check(Fraction(clean, 2**16) == Fraction(9, 16) and contaminated > 0,
          "prefix failure event missing")
    # Repeated samples of independent residual cells give a nonzero fourth moment.
    trial = [Fraction(3 * sum(v == 2 for v in w), 4) - 1
             for w in product(range(3), repeat=4)]
    check(Fraction(trial.count(-1), len(trial)) == Fraction(16, 81), "all fail")
    check(sum(x**4 for x in trial) / len(trial) == Fraction(21, 32), "fourth moment")
    print("prefix tables", 2**16, "clean", clean, "fourth moment", Fraction(21, 32))


def induced(matrix, blocks):
    if any(not a or not b or any((x, y) not in matrix for x in a for y in b)
           for a, b in blocks):
        return False
    for (a, b), (c, d) in combinations(blocks, 2):
        if any((x, y) in matrix for x in a for y in d):
            return False
        if any((x, y) in matrix for x in c for y in b):
            return False
    return True


def interval_key(i, j):
    check(i < j, "false comparison classified as true")
    bits = (i ^ j).bit_length()
    return bits, i >> bits


def triangle_checks():
    # Enumerate pairs of prefix orders up to a simultaneous row permutation.
    rows = tuple(range(3))
    columns = tuple(range(3))
    caps = list(product(range(4), repeat=3))
    stats = Counter()
    for order in permutations(rows):
        pos = [order.index(x) for x in rows]
        for left, right in product(caps, repeat=2):
            matrix = {(x, y) for x in rows for y in columns
                      if x < left[y] and pos[x] < right[y]}
            # Restrict first, as with columns surviving the answer-cover test.
            hard = {y for y in columns if any((x, y) in matrix for x in rows)}
            layers = defaultdict(lambda: defaultdict(set))
            for x, y in matrix:
                d, i = interval_key(2*x+1, 2*left[y])
                e, j = interval_key(2*pos[x]+1, 2*right[y])
                layers[d, e][i, j].add((x, y))
            covered = set()
            local = set()
            for groups in layers.values():
                blocks = {}
                for index, entries in groups.items():
                    a = {x for x, _ in entries}
                    b = {y for _, y in entries}
                    check(entries == set(product(a, b)), "not a dyadic rectangle")
                    blocks[index] = (a, b)
                removed = set()
                for i, j in combinations(sorted(blocks), 2):
                    a, b = blocks[i]
                    c, d = blocks[j]
                    check(not (a & c or b & d), "layer incidence")
                    if i[1] > j[1]:
                        check(induced(matrix, [blocks[i], blocks[j]]), "forbidden cross edge")
                        removed.update([i, j])
                        local.update(b | d)
                        stats["inversions"] += 1
                keep = sorted(set(blocks) - removed)
                for i in keep:
                    for j in keep:
                        if i <= j:
                            check(i[1] <= j[1], "chain after removal")
                            extra = set(product(blocks[i][0], blocks[j][1]))
                            check(extra <= matrix, "chain leaked")
                            covered.update(extra)
                            stats["strict enlargements"] += int(i != j)
            check(all((x, y) in covered for x, y in matrix if y in hard - local),
                  "global residual dichotomy")
            stats["cases"] += 1
    check(stats["strict enlargements"] > 0 and stats["inversions"] > 0, "vacuous geometry")

    # Corrupt just one of the two cross directions at a time.
    diag = [({0, 1}, {0, 1}), ({2, 3}, {2, 3})]
    base = set().union(*(set(product(a, b)) for a, b in diag))
    check(induced(base, diag), "diagonal lost")
    for bad in ((0, 3), (3, 0)):
        check(not induced(base | {bad}, diag), "missed one cross direction")
    # Actual row/column threshold losses in a weighted equality layer.
    groups = [({0}, {0, 1, 2}), ({1, 2}, {3}), ({3, 4, 5}, {4, 5, 6}),
              ({6, 7}, {7, 8})]
    full = set().union(*(set(product(a, b)) for a, b in groups))
    heavy = [(a, b) for a, b in groups if len(a) >= 2 and len(b) >= 2]
    discard = set().union(*(b for a, b in groups if len(a) >= 2 and len(b) < 2))
    kept = set().union(*(set(product(a, b)) for a, b in heavy))
    missing = Counter(y for x, y in full - kept if y not in discard)
    check(discard == {3} and missing == {0: 1, 1: 1, 2: 1} and induced(full, heavy),
          "simultaneous light losses")
    print("two-order cases", stats["cases"], "inversions", stats["inversions"],
          "strict enlargements", stats["strict enlargements"])


def arithmetic_checks():
    # Combination with both signs of the endpoints, absent first success,
    # and tagged binary searches. Check column and row implications separately.
    trials = absent = 0
    for h in range(1, 19):
        for threshold in range(1, h+2):
            j = 0
            for bit in reversed(range(h.bit_length())):
                step = 1 << bit
                check(j % (2 * step) == 0, "illegal search tag")
                index = h + 1 - j - step
                if index >= threshold:
                    j += step
                pairs = [(tag, flag) for tag in range(0, h+1, 2*step) for flag in (0, 1)]
                decoded = [tag + step if flag and tag + step <= h else tag
                           for tag, flag in pairs]
                check(decoded == sorted(decoded), "nonmonotone decoder")
            check(j-h-1 == -threshold, "tagged lookup")
            absent += int(threshold > h)
    candidates = (-3, -1, 0, 2, 5)
    for s, v in product(range(1, 4), repeat=2):
        for a, c, par in product(range(-3, 4), range(-3, 4), range(-12, 13)):
            rows = [z for z in candidates if a <= z]
            cols = [z for z in candidates if z > a]
            row = any(c <= (par-s*z)//v for z in rows)
            col = any(c < (par-s*z)//v for z in cols)
            check(row == bool(rows and c <= (par-s*rows[0])//v), "first row trial")
            check(col == bool(cols and c < (par-s*cols[0])//v), "first column trial")
            if a in candidates and s*a + v*c <= par:
                check(row, "row parameter implication")
            if par <= s*a + v*c + s + v - 1:
                check(not col, "column parameter implication")
            trials += 1

    # A weighted clause violation guard, off the one-hot crossing too.
    cube = list(product((0, 1), repeat=7))
    guard_matrix = set()
    for bits in cube:
        guard = sum((1 << i)*bits[i] for i in range(3)) - 8*bits[3]
        for rhs in range(8):
            code = 4*bits[4]+2*bits[5]+bits[6]
            z = 16*guard + code-rhs
            fails = not (z >= 1 or -z >= 1)
            check(fails == (not any(bits[:4]) and code == rhs), "guard digit cancellation")
            if fails:
                guard_matrix.add((bits, rhs))
    blocks = [({bits for bits, c in guard_matrix if c == j}, {j}) for j in range(8)]
    check(induced(guard_matrix, blocks), "weighted guard diagonal")
    grid = [[1]*6 for _ in range(6)]
    for i, j in product(range(6), repeat=2):
        if i and j:
            grid[i][j] = grid[i-1][j] + grid[i][j-1]
        elif i or j:
            grid[i][j] = 2*grid[max(i-1, 0)][max(j-1, 0)]
        factor = grid[i][j]
        for z in range(-9, 10):
            check((factor*z >= factor or -z >= 1) == bool(z), "grid context")

    cut_cases = 0
    for val, low, pivot, upper in product(range(-5, 11), repeat=4):
        if not low < pivot < upper:
            continue
        left = -val >= 1-low or val >= pivot
        right = -val >= 1-pivot or val >= upper
        parent = -val >= 1-low or val >= upper
        check((left and right) == parent and (left or right), "interval cut cover/disjointness")
        cut_cases += 1
    check(cut_cases > 100 and absent == 18, "unexercised arithmetic cases")
    print("parameter trials", trials, "integer interval cuts", cut_cases, "guard blocks", len(blocks))


def ladder_checks():
    words = tuple(product((0, 1), repeat=5))
    parent = set(product(words, repeat=2))
    for j in range(5):
        children = []
        for flip in (0, 1):
            def key(y):
                return y[:j] + (y[j] ^ flip,)
            child = {(x, y) for x, y in product(words, repeat=2) if x[:j+1] == key(y)}
            blocks = [({x for x in words if x[:j+1] == prefix},
                       {y for y in words if key(y) == prefix})
                      for prefix in product((0, 1), repeat=j+1)]
            check(induced(child, blocks), "ladder off-diagonal")
            if flip:
                check(all((x[0] == y[0]) == (j > 0) for x, y in child), "wrong terminal")
            children.append(child)
        check(parent == children[0] | children[1] and not children[0] & children[1],
              "inexact ladder split")
        for y in words:
            cols = [{x for x in words if (x, y) in child} for child in children]
            check(not cols[0] & cols[1] and len(cols[0]) == len(cols[1]) == 2**(4-j),
                  "active block not split in half")
        parent = children[0]
    print("ladder levels", 5, "final blocks", len(parent))


def merge_checks():
    # A small band has 16 possible column codes, 20 last-digit choices,
    # and three suffix digits of support 3. The seed is bigger than all
    # the allowed losses on one root path combined.
    rate, choices, radix, mid = 8, 16, 20, 10
    suffixes = list(product(range(3), repeat=3))
    nums = range(choices * radix)
    rows = {(z, tail) for z in nums for tail in suffixes}
    equality = set()
    diag = []
    for code in range(choices):
        pivot = radix*code + mid
        portions = [{row for row in rows if cmp(row[0], pivot)} for cmp in (
            int.__lt__, int.__eq__, int.__gt__)]
        left, seed, right = portions
        check((left | seed | right) == rows and not left & right and not seed & (left | right),
              "three interval split")
        for body in (left, right, left | right):
            fibers = Counter((z // radix, tail) for z, tail in body)
            check(min(fibers.values()) >= rate, "strict comparison residual fiber")
        tuples = [(z // radix, z % radix) + tail for z, tail in seed]
        for core in subsets(range(5)):
            if len(core) < 5:
                j = next(i for i in range(5) if i not in core)
                check(len({x[j] for x in tuples}) < rate, "seed admitted spread core")
        equality.update((row, code) for row in seed)
        diag.append((seed, {code}))
        check((left | seed) - left == seed and rows - (left | right) == seed,
              "wrong input record")
    check(induced(equality, diag), "merge cross pair")
    # Try a genuine set of lossy records against every four-band input.
    bands, per_step, steps = 4, rate//4, 4
    size = len(suffixes)
    remaining = set(range(size))
    for j in range(steps):
        returned = set(sorted(remaining)[:per_step])
        remaining -= returned
        check(returned and len(remaining) >= size - (j+1)*per_step, "miss propagation")
    check(2*len(remaining) > size, "lossy recovery emptied a block")
    limit = 4*size + 4
    menu = []
    for offset in (0, 3, 7):
        proposal = {(band, (band+offset) % choices, j)
                    for band in range(bands) for j in remaining}
        proposal.update((0, (offset+1) % choices, j) for j in range(size))
        check(len(proposal) <= limit, "oversized proposal")
        menu.append(Counter((band, code) for band, code, _ in proposal))
    accepted = 0
    for pattern in product(range(choices), repeat=bands):
        if any(all(c[band, code] >= len(remaining) for band, code in enumerate(pattern))
               for c in menu):
            accepted += 1
    bound = len(menu) * Fraction(2*limit, size*choices)**bands
    check(0 < Fraction(accepted, choices**bands) <= bound < 1, "lossy list volume")
    # Cube values may select several digits simultaneously. Guarded cuts
    # must stay inside the axiom without relying on the one-hot promise.
    for bbits, vbits, ybits, guard in product(product((0, 1), repeat=3),
                                             product((0, 1), repeat=3),
                                             product((0, 1), repeat=3), range(3)):
        digit = lambda bits: sum(i*x for i, x in enumerate(bits))
        val = 4*digit(bbits) + digit(vbits) + 32*guard
        low, high, pivot = 4, 8, 4 + digit(ybits)
        segments = [(low, pivot), (pivot, pivot+1), (pivot+1, high)]
        failed = [not (-val >= 1-l or val >= h) for l, h in segments]
        check(sum(failed) == int(low <= val < high), "off-cube interval cover")
        check(not any(failed) or guard == 0, "guard leaked")
    print("merge codes", choices, "lossy menus hit", accepted, "of", choices**bands,
          "volume bound", bound)


def endpoint_checks():
    # Two fixed-color positions, four choices of last pointer. Enumerate
    # tables including failed searches and enumerate all terminal answers.
    q, c, last = 2, 3, 4
    colors = list(product(range(q), repeat=2*c))
    lookup = {}
    for y in colors:
        first = tuple(next((j for j in range(c) if y[c*i+j] == i), None) for i in range(q))
        if None not in first:
            lookup[y] = first
    check(0 < len(lookup) < len(colors), "no failure sentinel")
    rows = list(product(range(c), range(c), range(last)))
    for j in range(last):
        active = {(x, y) for x in rows for y in lookup if x[:2] == lookup[y] and x[2] >= j}
        diag = [({x for x in rows if x[:2] == code and x[2] >= j},
                 {y for y in lookup if lookup[y] == code})
                for code in product(range(c), repeat=2)]
        check(induced(active, diag), "answer filter diagonal")
        for y in lookup:
            sliced = [x for x in rows if (x, y) in active]
            for tail in product(range(q), repeat=last):
                answers = defaultdict(set)
                for x in sliced:
                    chosen = [y[i*c+x[i]] for i in range(q)] + [tail[x[2]]]
                    for a, b in combinations(range(q+1), 2):
                        if chosen[a] == chosen[b]:
                            answers[a, x[a], b, x[b], chosen[a]].add(x)
                check(len(answers) == last-j and set.union(*answers.values()) == set(sliced)
                      and all(len(part) == 1 for part in answers.values()), "answer cover number")
    print("endpoint successful tables", len(lookup), "induced blocks", c**q)


def spectral_checks():
    xs = tuple(product((0, 1), repeat=2))
    ys = tuple(product((0, 1), repeat=3))

    def gadget(x, y):
        return tuple(sum(x[i]*y[i+j] for i in range(2)) % 2 for j in range(2))

    tests = 0
    for mask in xs[1:]:
        sign = {(x, y): (-1)**sum(a*b for a, b in zip(mask, gadget(x, y)))
                for x in xs for y in ys}
        for x, z in product(xs, repeat=2):
            dot = sum(sign[x, y]*sign[z, y] for y in ys)
            check(dot == (len(ys) if x == z else 0), "nonorthogonal character rows")
        # Count restricted contributions as well as the full equality matrix.
        for labels in product(range(2), repeat=len(xs)+len(ys)):
            hits = {(x, y) for i, x in enumerate(xs) for j, y in enumerate(ys)
                    if labels[i] == labels[len(xs)+j]}
            for a, b in ((xs, ys), (xs[:3], ys[1:7]), (xs[1:3], ys[1::2])):
                score = sum(sign[x, y] for x in a for y in b if (x, y) in hits)
                check(score**2 <= len(ys)*len(a)*len(b), "restricted equality discrepancy")
                tests += 1
    xx = tuple(product(xs, repeat=2))
    yy = tuple(product(ys, repeat=2))
    matched = {(x, y) for x in xx for y in yy
               if all(row[::-1] == col[:2] for row, col in zip(x, y))}
    blocks = [({x}, {y for y in yy if (x, y) in matched}) for x in xx]
    check(induced(matched, blocks), "swapped IP cross pair")
    check(all(gadget(a, b)[0] == 0 for x, y in matched for a, b in zip(x, y)),
          "parity not forced")
    check(Fraction(len(matched), len(xx)*len(yy)) == Fraction(1, 16), "IP density")
    check(any(gadget(a, b)[0] for a in xs for b in ys), "constant gadget")
    print("spectral subtests", tests, "swapped IP blocks", len(blocks))



def cone_checks():
    # Each test can be easy, global, or local on this column. Two nodes
    # share a predicate but have different children in the diamond.
    dag = ((1, 2), (3, 4), (4, 5), (6,), (6,), (6,), ())
    label = (0, 1, 2, 3, 4, 3, 5)
    cases = 0
    merged = 0
    states = tuple(range(len(set(label))))
    for status in product(range(3), repeat=len(states)):
        # 0 stops, 1 is a global offer, 2 propagates a local record.
        reached = {0}
        for v, children in enumerate(dag):
            if v in reached and status[label[v]] != 0:
                reached.update(children)
        for start in sorted(reached):
            if status[label[start]] != 2:
                continue
            cone = {start}
            for v, children in enumerate(dag):
                if v in cone:
                    cone.update(w for w in children if status[label[w]] == 2)
            encoded = {label[v] for v in cone}
            decoded = {start}
            for v, children in enumerate(dag):
                if v in decoded:
                    decoded.update(w for w in children if label[w] in encoded)
            check(decoded == cone, "local cone recovery")
            merged += int(len(cone) > len(encoded) and 4 in cone)
            cases += 1
    check(merged > 0, "no duplicate classes merged")

    # Test the two simultaneous ranges in D with a weighted dyadic layer.
    # Row ranks and reversed column ranks realize an antichain. The last
    # group is comparable to all groups and hence stays globally covered.
    weights = (2, 3, 6, 7, 1, 4, 5)
    second = (5, 4, 3, 2, 1, 0, 6)
    cols = (3, 2, 4, 3, 4, 1, 4)
    groups = []
    for i, (nr, nc) in enumerate(zip(weights, cols)):
        groups.append(({(i, a) for a in range(nr)}, {(i, b) for b in range(nc)}))
    matrix = {(x, y) for i, (a, _) in enumerate(groups) for j, (_, d) in enumerate(groups)
              for x in a for y in d if i <= j and second[i] <= second[j]}
    observed = set()
    for low, high in ((2, 5), (5, 8)):
        heavy = [i for i in range(len(groups)) if low <= weights[i] < high and cols[i] >= 2]
        for i in heavy:
            if any((i-j)*(second[i]-second[j]) < 0 for j in heavy):
                witness = next(j for j in heavy if (i-j)*(second[i]-second[j]) < 0)
                check(induced(matrix, [groups[i], groups[witness]]), "wrong-range cross pair")
                observed.add(i)
    check(observed == {0, 1, 2, 3}, "two-range filter")
    check(all((x, y) in matrix for x in groups[0][0] for y in groups[6][1]),
          "missing forward edge in retained chain")
    print("cone reconstructions", cases, "with repeated classes", merged)


def residual_checks():
    # Prices are in rows. A nonlocal child can omit one row. Separate
    # full-mark, ignore, and inherited cases at a local vertex.
    rows = frozenset(range(6))
    states = [(False, s) for s in subsets(rows) if len(s) <= 1]
    states += [(True, s) for s in subsets(rows) if len(s) <= 4]
    stats = Counter()
    worst = 0
    for (local_a, da), (local_b, db) in product(states, repeat=2):
        a, b = rows - da, rows - db
        # Each child is responsible for a different half including misses.
        left, right = frozenset(range(3)), frozenset(range(3, 6))
        a, b = a & left, b & right
        inherited = ((left & da) if local_a else set()) | ((right & db) if local_b else set())
        if len(rows - inherited) <= 2:
            mark, branch = rows, "full"
        elif len(inherited) <= 1:
            mark, branch = frozenset(), "ignore"
        else:
            mark, branch = inherited, "inherit"
        misses = (rows - mark) - (a | b)
        check(len(misses) <= 2 and len(mark - inherited) <= 2, "local inference budget")
        stats[branch] += 1
        worst = max(worst, len(misses))
    check(len(stats) == 3 and worst == 2, "slack inference never tight")
    print("local residual cases", sum(stats.values()), "tight misses", worst)



def field_checks():
    # GF(4) in the basis 1,T modulo T^2+T+1.
    def mul(a, b):
        raw = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return raw ^ 7 if raw & 4 else raw

    q = 4
    check(all({mul(a, b) for b in range(1, q)} == set(range(1, q))
              for a in range(1, q)), "field multiplication")
    space = range(16)
    lines = [{v | (mul(v, slope) << 2) for v in range(q)} for slope in range(q)]
    lines.append({v << 2 for v in range(q)})
    duals = [{y for y in space if all((x & y).bit_count() % 2 == 0 for x in line)}
             for line in lines]
    for family in (lines, duals):
        check(all(len(line) == q and 0 in line for line in family), "dimension")
        check(all(a & b == {0} for a, b in combinations(family, 2)), "partition overlap")
        check(set.union(*family) == set(space), "missing vector")
    # Two free positions, including the disjoint sentinels. Compare the
    # arithmetic one-hot tuple code with the geometric incidence predicate.
    row_label = {v: i for i, line in enumerate(lines) for v in line - {0}}
    col_label = {v: i for i, line in enumerate(duals) for v in line - {0}}
    row_label[0], col_label[0] = q+1, q+2
    words = list(product(space, repeat=2))
    one_hot = {v: tuple(int(v == i) for i in space) for v in space}

    def code(x, labels):
        return sum((q+3)**j * sum(bit*labels[i] for i, bit in enumerate(one_hot[v]))
                   for j, v in enumerate(x))

    row_code = {x: code(x, row_label) for x in words}
    col_code = {y: code(y, col_label) for y in words}
    matched = {(x, y) for x in words for y in words if row_code[x] == col_code[y]}
    blocks = [(set(product(lines[i]-{0}, lines[j]-{0})),
               set(product(duals[i]-{0}, duals[j]-{0})))
              for i, j in product(range(q+1), repeat=2)]
    check(induced(matched, blocks), "spread diagonal off-block pair")
    check(matched == set().union(*(set(product(a, b)) for a, b in blocks)),
          "sentinel leaked through tuple code")
    signed = sum((-1)**sum((a & b).bit_count() for a, b in zip(x, y)) for x, y in matched)
    check(signed == len(matched), "matched sign")
    ratio = Fraction(signed*q**2, len(words)**2)
    check(ratio == Fraction((q+1)*(q-1)**2, q**3)**2 and 0 < ratio < 1,
          "spectral saturation ratio")
    print("field matching", len(blocks), "blocks, spectral ratio", ratio)


def resource_checks():
    # The large universe is represented by exact binary exponents. No
    # construction of a string of length q or a table of size m**k.
    log_q = 96
    q = 1 << log_q
    a, k, h = 16, q+1, log_q+1
    m = q**a
    log_x = a*log_q*k
    g = (log_x+2)**2
    results = []
    for r, b in ((m//2, 2), (q**6, 2*g+4), (m//q, 2*g+4)):
        rate = r//(4*b)
        p = rate//(2**18*q**2*h)
        check(rate >= q**3*h**6 and 32*log_x < p, "moment budget")
        check((32*q)**2*2*p*h*64 <= rate, "moment ratio")
        check(4*b*rate <= r and k*log_q*32 < p, "incidence or state count")
        results.append(p.bit_length())
    # Scale window in C, with the next-to-last comparison reversed at k.
    def reset_fits(s):
        return (q//4 - (a-6)*k)*log_q <= (6 - a*s)*log_q-3
    check(reset_fits(k//2) and not reset_fits(k), "reset interface never tight")
    # D with both local endpoints, and the exact ceiling of log(D0+1).
    s = q//(8*a)
    log_size = s*log_q//4
    log_order = s*log_q//2
    log_g = (g-1).bit_length()
    log_answers = (k*k*m*m*q).bit_length()
    h0 = p//(64*log_answers)
    dstar = p//(64*(log_size + 2*(log_x+1)+1))
    check(1 < dstar < m//2 and 1 < h0 < m//2, "unusable cone thresholds")
    check(log_size + log_order + log_g + 4 < s*log_q, "global marks")
    check(log_size + k.bit_length() + 4 < log_order, "column exceptions")
    for t in (q//4, k//2, k):
        check(log_size - t*log_q < (a-1-a*s)*log_q-4, "local seed carry")
        check((a-1-a*t)*log_q-3 < (a-1-a*s)*log_q-6-log_size, "two active ranges")
        check((a-1-a*s)*log_q-5-log_size < -log_order, "equality window")
        log_min_rows = (a-1+a*(k-t))*log_q - 3 - log_g
        check(log_min_rows > 0 and log_order + log_min_rows < log_x, "diagonal feasibility")
    check((a-1)*log_q-3 < a*log_q-1 and 7*q < a*q, "endpoint block thickness")
    old_p = (q**6//8)//(2**18*q**2*h)
    check(q**4*(a*(k-8) - (6*k+4))*log_q > old_p//32, "lossy obstruction exponent")
    check((2+4*log_q)*q**6//4 < q**8//2, "seed restored too soon")
    check(q**4*a*(k-8) < k*m-2, "too few private column digits")
    print("large-instance p bit lengths", *results, "cone bits", dstar.bit_length())


def main():
    pool_checks()
    moment_checks()
    triangle_checks()
    arithmetic_checks()
    ladder_checks()
    merge_checks()
    endpoint_checks()
    spectral_checks()
    field_checks()
    cone_checks()
    residual_checks()
    resource_checks()
    print("PASS seam 45N")


if __name__ == "__main__":
    main()
