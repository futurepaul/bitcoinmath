"""Finite checks for 50F. Each named fault must trigger a checked disagreement."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


class Mismatch(Exception):
    pass


def equal(got, expected, where):
    if got != expected:
        raise Mismatch((where, got, expected))


def require(condition, where):
    if not condition:
        raise Mismatch(where)


def verify(test, *faults):
    result = test(None)
    for fault in faults:
        try:
            test(fault)
        except Mismatch:
            continue
        raise RuntimeError(("mutation escaped", test.__name__, fault))
    print(test.__name__, result, "mutants rejected", len(faults))


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() % 2


def gate(t, a, b):
    return bit(t, 2*a + b)


def tree(fault):
    # Build every nonempty transcript rectangle of the strong example.
    r = 3
    words = list(product(range(1 << r), repeat=2))
    yes = [x for x in words if all(map(parity, x))]
    no = [x for x in words if x not in yes]
    covered = set()

    def split(side, key, a, b, cont):
        groups = defaultdict(list)
        for x in (a if side else b):
            groups[key(x)].append(x)
        parts = [cont(k, v, b) if side else cont(k, a, v) for k, v in groups.items()]
        node = parts[0]
        for child in parts[1:]:
            node = (14 if side ^ (fault == "owner") else 8, node, child)
        return node

    def leaf(i, j, u, a, b):
        sign = bit(u, j) ^ (fault == "sign")
        for x, y in product(a, b):
            equal((bit(x[i], j), bit(y[i], j)), (sign, 1-sign), "orientation")
            require(parity(x[i]) != parity(y[i]), "strong output")
            require((x, y) not in covered, "overlapping transcripts")
            covered.add((x, y))
        return (i, j, sign)

    def solve(i, a, b, mixed=False):
        def sent(u, left, right):
            def index(j, aa, bb):
                if not mixed:
                    return leaf(i, j, u, aa, bb)
                return split(False, lambda y: y[1] & 1, aa, bb,
                             lambda flag, v, w: solve(1, v, w) if flag
                             else leaf(0, j, u, v, w))
            return split(False, lambda y: ((u ^ y[i]) & -(u ^ y[i])).bit_length()-1,
                         left, right, index)
        return split(True, lambda x: x[i], a, b, sent)

    root = split(False, lambda y: tuple(i for i in (0, 1) if not parity(y[i])),
                 yes, no, lambda rows, a, b: solve(rows[0], a, b, len(rows) == 2))
    equal(len(covered), len(yes)*len(no), "pair partition")

    def ev(t, w):
        op, a, b = t
        if op < 2:
            return int(bit(w[op], a) == b)
        return gate(op, ev(a, w), ev(b, w))

    def cut(t):
        op, a, b = t
        if op < 2:
            return {op}, [t] if op == 0 else []
        i, left = cut(a)
        j, right = cut(b)
        return i | j, [t] if i | j == {0} else left + right

    equal([ev(root, x) for x in words], [int(x in yes) for x in words], "separator")
    row = cut(root)[1]
    if fault == "dedup":
        row = list(set(row))
    equal(Counter(t[1] for t in row if t[0] == 0), {i: 4 for i in range(r)}, "copies")
    codes = [tuple(ev(t, (u, 0)) for t in row) for u in range(8)]
    distances = [sum(p != q for p, q in zip(codes[x], codes[y]))
                 for x, y in combinations(range(8), 2) if parity(x ^ y)]
    equal((max if fault == "distance" else min)(distances), 5, "minimum distance")
    equal(sum(all(any(gate(t, x, y) != gate(t, x ^ (i == 0), y ^ (i == 1))
                      for x, y in product(range(2), repeat=2)) for i in (0, 1))
              for t in range(16)), 10, "essential gates")

    # Compress context-only chains in trees with data names 0,1 and controls 2,3.
    def prune(t, c):
        if isinstance(t, int):
            return (t, 2) if t < 2 else bit(c, t-2)
        op, u, v = t
        a, b = prune(u, c), prune(v, c)
        if isinstance(a, int) and isinstance(b, int):
            return gate(op, a, b)
        if not isinstance(a, int) and not isinstance(b, int):
            return (op, a, b, 2)
        child = b if isinstance(a, int) else a
        def image(x):
            y = bit(child[-1], x)
            return gate(op, a, y) if isinstance(a, int) else gate(op, y, b)
        code = image(0) + 2*image(1)
        return child[:-1] + (2 if fault == "unary" else code,)

    def run(t, w, compressed):
        if not compressed:
            return bit(w, t) if isinstance(t, int) else gate(
                t[0], run(t[1], w, False), run(t[2], w, False))
        v = bit(w, t[0]) if len(t) == 2 else gate(
            t[0], run(t[1], w, True), run(t[2], w, True))
        return bit(t[-1], v)

    checks = 0
    for p, q in product(range(16), repeat=2):
        t = (p, (q, 2, 3), (6, (p, (q, 0, 2), 3), (q, 2, 1)))
        for c, x in product(range(4), repeat=2):
            equal(run(prune(t, c), x, True), run(t, x+4*c, False), "common tree")
            checks += 1
    return len(covered), len(row), checks


def dim(f, fault=None):
    periods = [a for a in range(len(f)) if all(
        f[x] == f[(x+a) % len(f) if fault == "cyclic" else x ^ a] for x in range(len(f)))]
    return len(f).bit_length() - len(periods).bit_length()


def classes(f, cols):
    return Counter(tuple(f[x ^ c] for c in cols) for x in range(len(f)))


def entropy(fault):
    tests = 0
    for n in (4, 8):
        for mask in range(1, (1 << n)-1):
            f = [bit(mask, i) for i in range(n)]
            d = dim(f, fault)
            equal(len(classes(f, range(n))), 1 << d, "period index")
            for cols in combinations(range(n), n//2+1):
                count = classes(f, cols)
                require(max(count.values()) <= n//2, "largest atom")
                require(min(count.values()) >= n >> d, "smallest atom")
                # H = (1/n) log2(n^n / product m_i^m_i).
                denom = prod(m**m for m in count.values())
                rhs = d*(n if fault == "full" else len(cols))
                require(n**n >= denom << rhs, "partial entropy")
                tests += 1
    # Ambiguous anchor entries must all agree. Compare with brute-force inversion.
    a = (0, 3, 1, 1)
    b = (2, 0, 1, 1)
    buckets = defaultdict(list)
    for i, j in product(range(4), repeat=2):
        buckets[a[i] ^ b[j]].append(4*i+j)
    equal(sorted(buckets), list(range(4)), "anchor coverage")
    images = {tuple(bit(m, x ^ y) for x in a for y in b): m for m in range(16)}
    invalid = 0
    for table, original in images.items():
        for loc in range(-1, 16):
            t = tuple(v ^ (i == loc) for i, v in enumerate(table))
            out = 0
            for key, cells in buckets.items():
                vals = {t[i] for i in (cells[:1] if fault == "ambiguity" else cells)}
                if len(vals) != 1:
                    out = None
                    break
                out |= vals.pop() << key
            equal(out, images.get(t), "anchor inversion")
            if loc == -1:
                equal(out, original, "round trip")
            invalid += out is None
    require(invalid > 0, "no inconsistent anchor")
    equal(len({x ^ y for x in (0, 1) for y in (0, 1)}), 2, "half is insufficient")
    return tests, invalid


def components(n, edges, fault=None):
    labels = list(range(n))
    for edge in edges:
        ids = {labels[v] for v in edge}
        if fault == "omit":
            ids = {labels[edge[0]]}
        labels = [min(ids) if j in ids else j for j in labels]
    return len(set(labels))


def counting(fault):
    graphs = 0
    for x in combinations(range(8), 3):
        for s in ((0, 1, 2, 4, 6), (0, 1, 2, 3, 4, 7)):
            edges = [tuple(z ^ c for z in x) for c in s]
            cover = set().union(*edges)
            parts = components(8, edges, fault)
            legal = sum(all(len({bit(m, j) for j in e}) == 1 for e in edges)
                        for m in range(256))
            equal(1 << parts, legal, "hypergraph colorings")
            require(3*parts <= len(cover)+3*(8-len(cover)), "component budget")
            graphs += 1
    # Actual row tuple multiplicities, including rare and frequent signatures.
    f = [int(x == 0) for x in range(8)]
    s = (0, 1, 2, 3, 4)
    freq = classes(f, s)
    dist = Counter(tuple(tuple(int(u == c) for c in s) for u in us)
                   for us in product(range(8), repeat=4))
    poor = 0
    for rows, ways in dist.items():
        expected = prod(freq[row] for row in rows)
        equal(ways, expected if fault != "sum" else sum(freq[row] for row in rows),
              "conditional probability")
        poor += ways * (ways * 2**6 > 8**4)
    equal(poor, 81, "fewer than six bits of surprise on four draws")
    # One fixed anchor square, two output bits, and both mixers invertible.
    # Group all 64 completions by observed data. Reconstruct their counts
    # from the proposed square alone, without access to fresh G values.
    labels = (0, 1, 3, 4, 6, 4)
    a = (0, 2, 4, 6, 1, 3, 5, 7)
    b = (0, 3, 2, 1, 4, 7, 6, 5)
    for fvec in ((0, 1, 2, 3, 0, 1, 2, 3), (3, 0, 0, 0, 0, 0, 0, 0)):
        def observe(tail):
            return tuple(tuple(fvec[a[x] ^ b[y]] for y in labels)
                         for x in labels+tail)
        observed = Counter(observe(tail) for tail in product(range(8), repeat=2))
        for record, mult in observed.items():
            cells = defaultdict(set)
            for i, x in enumerate(labels):
                for j, y in enumerate(labels):
                    cells[a[x] ^ b[y]].add(record[i][j])
            equal([cells[j] for j in range(8)], [{v} for v in fvec], "mixed anchors")
            pred = [next(iter(cells[j])) for j in range(8)]
            rates = classes(pred, [b[y] for y in labels])
            d = dim(pred)
            prediction = prod((1 << (3-d)) if fault == "uniform" else rates[r]
                              for r in record[6:])
            equal(prediction, mult, "vector prediction")
            require(mult >= 1 << (2*(3-d)), "coset mass lower bound")
            if d == 2:
                equal(mult, 1 << (2*(3-d)), "quotient atoms")
    for k in (256, 512, 1024):
        n = 1 << k
        # Conservative base-two exponents, using exp(-a) <= 2^(-a).
        require(Fraction(2*n, 3*k**8) > k**3+k+8, "coverage union")
        require(Fraction(n, 32) > k**3+2*k*k+2*n//k+2*k+8, "entropy union")
        require(n//32 > 2*k*k+3*k+8, "encoding union")
        for q in (1, k):
            u = (4*k+15).bit_length()
            budget = n*k//(64*(u if fault == "cost" else u+2*q))
            require(budget > 0 and 2*budget*(u+2*q)+1 < n*k//16,
                    "context record length")
    return graphs, len(dist), poor


def xor_all(values):
    y = 0
    for v in values:
        y ^= v
    return y


def iteration(fault):
    # Compare the overlap graph to all Boolean colorings induced by G.
    connected = disconnected = 0
    for g in product(range(4), repeat=4):
        if len(set(g)) < 3:
            continue
        for u in (1, 2, 3):
            pairs = [(x, x ^ u) for x in range(4) if x < (x ^ u)]
            sides = [{g[i] for i in pair} for pair in pairs]
            link = bool(sides[0] & sides[1])
            if fault == "overlap":
                link = sides[0] == sides[1]
            constant = True
            for m in range(1, 15):
                vals = tuple(bit(m, a) for a in g)
                if min(vals) != max(vals) and all(vals[i] == vals[j] for i, j in pairs):
                    constant = False
                    break
            equal(link, constant, "coset connectivity")
            connected += link
            disconnected += not link
    require(connected and disconnected, "both connectivity regimes")
    g = (0, 1, 3, 1)
    maps = ((0, 2, 3, 1), (0, 1, 3, 2), (0, 3, 1, 2), (0, 2, 1, 3))
    examples = 0
    for t in (2, 3, 4):
        def combine(w):
            return 2 ^ xor_all(maps[i][g[x]] for i, x in enumerate(w))
        words = list(product(range(4), repeat=t))
        equal(set(map(combine, words)), set(range(4)), "onto")
        for i, j in combinations(range(t), 2):
            prototype = list(range(t))
            fixed = 2 ^ xor_all(maps[l][g[l]] for l in range(t) if l not in (i, j))
            for x, y in product(range(4), repeat=2):
                prototype[i], prototype[j] = x, y
                v = fixed ^ maps[i][g[x]] ^ maps[j][g[y]]
                equal(v ^ (2 if fault == "offset" else 0), combine(prototype), "freeze")
            examples += 1
        weights = [3, 1, 7, 2][:t]
        charge = sum(weights[i]+weights[j] for i, j in combinations(range(t), 2))
        equal(charge, (t if fault == "pair" else t-1)*sum(weights), "pair incidence")
        for label in range(1, 15):
            for i in range(t):
                slices = []
                for others in product(range(4), repeat=t-1):
                    slices.append([bit(label, combine(others[:i]+(x,)+others[i:]))
                                   for x in range(4)])
                require(any(len(set(row)) == 2 for row in slices), "essential copy")
    # Literal selectors, then four rank-one duplicate projections.
    scores = []
    for fs in (tuple(range(4)), (0, 0, 0, 0)):
        vals = []
        for q in range(1, 5):
            for indices in combinations(fs, q):
                f = [tuple(bit(x, j) for j in indices) for x in range(16)]
                d = dim(f)
                equal(d, len(set(indices)), "joint period dimension")
                vals.append(Fraction(d, 5+2*q))
        scores.append((min if fault == "choice" else max)(vals))
    equal(scores, [Fraction(4, 13), Fraction(1, 7)], "context optimization")
    # Nonvacuous union estimates for the large coset argument.
    for k in (64, 128, 256):
        s = 1 << (32*k*k-1).bit_length()
        n = 1 << k
        require(s < (1 << (k//2)) and s//8 > k*k+k+4, "coset cost")
        require(n//2 > n//s + k*k+4, "complement union")
    # Every path to a bottom gate can transmit a nonconstant predicate.
    def height3(w):
        while len(w) > 1:
            w = [2 ^ maps[0][g[x]] ^ maps[1][g[y]] for x, y in zip(w[::2], w[1::2])]
        return w[0]
    touched = set()
    for w in product(range(4), repeat=8):
        if height3(w) == 1:
            for i in range(8):
                if height3(w[:i]+(0,)+w[i+1:]) != 1:
                    touched.add(i)
        if len(touched) == 8:
            break
    equal(touched, set(range(8)), "three-level witnesses")
    return connected, disconnected, examples, len(touched)


def tags(fault):
    # A nonuniform onto table. Compute physical outputs directly, then
    # compare with the independent lane equations on all four-copy words.
    h = (1, 0, 1, 1)
    words = list(product(range(4), range(len(h))))
    physical = {(j, x): sum(h[x] << l for l in range(4)
                            if (l != j) ^ (fault == "mixer")) for j, x in words}
    accepted = 0
    for w in product(words, repeat=4):
        raw = xor_all(physical[u] for u in w)
        lanes = raw ^ (15 if parity(raw) else 0)
        ref = sum((sum(h[x] for j, x in w if j == l) % 2) << l for l in range(4))
        equal(lanes, ref, "lane inverse")
        hit = len({j for j, _ in w}) == 4 and all(h[x] == 1 for _, x in w)
        equal(raw == 15, hit, "sparse target")
        accepted += hit
    equal(accepted, 24*3**4, "four-tag assignments")
    for j in range(4):
        others = [l for l in range(4) if l != j]
        for z, x, y in product(range(8), range(4), range(4)):
            fixed = [(l, h.index(bit(z, i))) for i, l in enumerate(others)]
            raw = xor_all(physical[u] for u in fixed+[(j, x), (j, y)])
            ref = sum(bit(z, i) << l for i, l in enumerate(others))
            if h[x] ^ (0 if fault == "fifth" else h[y]):
                ref |= 1 << j
            equal(raw ^ (15 if parity(raw) else 0), ref, "repeated tag")
    # Count exact ordered preimage events, independently by enumeration.
    counts = Counter(tuple(int(g[x] == 1) for x in range(6))
                     for g in product(range(4), repeat=6))
    for target, num in counts.items():
        w = sum(target)
        p = Fraction(3 if fault == "bias" else 1, 4)
        equal(Fraction(num, 4**6), p**w * (1-p)**(6-w),
              "fixed prediction")
    return accepted, len(counts)


def profile(f, masks, fault=None):
    # Quotient all translated strings by the two orientations.
    keys = set()
    for c in range(len(f)):
        row = tuple(f[c ^ i] for i in masks)
        if len(set(row)) > 1:
            keys.add(row if fault == "signs" else tuple(v ^ row[0] for v in row))
    return 1+4*len(keys)


def barriers(fault):
    counts = spectra = 0
    fs = [tuple(bit(m, i) for i in range(8)) for m in range(256)]
    for masks in ((1, 6), (0, 1, 2), (0, 1, 4, 5), (2, 3, 4, 6, 7)):
        span = sum(1 << i for i in range(3) if len({bit(x, i) for x in masks}) > 1)
        for j in range(3):
            equal(profile(tuple(bit(x, j) for x in range(8)), masks, fault),
                  5 if bit(span, j) else 1, "active literal")
        for f in fs:
            rows = {tuple(f[z ^ m] for m in masks) for z in range(8)}
            rows -= {(0,)*len(masks), (1,)*len(masks)}
            expected = len(rows) - sum(tuple(1-x for x in row) in rows for row in rows)//2
            equal(profile(f, masks, fault), 1+4*expected, "signed orbit count")
        small = [tuple(bit(m, x & 3) for x in range(8)) for m in range(16)]
        cache = {f: profile(f, masks) for f in small}
        for f, g, t in product(small, small, range(16)):
            h = tuple(gate(t, a, b) for a, b in zip(f, g))
            bound = cache[f] * cache[g] if fault != "add" else cache[f]+cache[g]
            require(cache[h] <= bound, "gate bound")
            counts += 1
    for k in (1, 2, 3):
        for cols in combinations(range(1, 8), k):
            points = [xor_all(c for i, c in enumerate(cols) if bit(z, i))
                      for z in range(1 << k)]
            if len(set(points)) != len(points):
                continue
            degrees = []
            for u in range(8):
                table = [parity(u & x) for x in points]
                deg = {sum(a != table[z ^ (1 << i)] for i in range(k))
                       for z, a in enumerate(table)}
                weight = sum(parity(u & c) for c in cols)
                equal(deg, {weight}, "regular sensitivity graph")
                degrees.append(weight)
            equal(sum(d**(1 if fault == "square" else 2) for d in degrees),
                  2*k*(k+1), "affine parity second moment")
            spectra += 1
    # A table and two independent address banks. Varying one bank realizes
    # every 2-bit subfunction when that bank is selected.
    for bank in range(2):
        data = []
        for table in range(16):
            def lookup(x, y):
                return bit(table, (x, y)[bank])
            data.append(tuple(lookup(z, 1) if bank == 0 else lookup(2, z)
                              for z in range(4)))
        equal(set(data), set(product(range(2), repeat=4)), "address restrictions")
    return counts, spectra


def examples(fault):
    # Equality partitions, compared with a recurrence for set partitions.
    sizes = []
    for n in (2, 3, 4, 5):
        masks = set()
        for g in product(range(n), repeat=n):
            mask = sum(1 << (i*n+j) for i in range(n) for j in range(n)
                       if (g[i] ^ g[j] ^ (g[0] if fault == "cancel" else 0)) == 0)
            masks.add(mask)
        bell = [1]
        for j in range(n):
            bell.append(sum(comb(j, i)*bell[i] for i in range(j+1)))
        equal(len(masks), bell[n], "partitions")
        sizes.append(len(masks))
    # Enumerate all fixed-prefix/code group decodes, with a separate tag
    # and a two-bit suffix. Compare to a nonlinear table on the original word.
    grouped = 0
    for a in (1, 2):
        length = 1 << a
        width = 1 << length
        # Keep all patterns for two tag rows, then use selected offsets for four.
        offsets = range(1 << width) if a == 1 else (0, 15, 293, 54822, 65535)
        for off, suffix in product(offsets, range(4)):
            rows = []
            for z in range(length):
                cols = off ^ sum(bit(i, z) << i for i in range(width))
                rows.append(cols)
            def target(z, cols):
                w = ((cols << a) + z)*4+suffix
                return parity((w*w+5*w+9) & 0xB2D9)
            idx = sum(target(z, cols) << z for z, cols in enumerate(rows))
            for z, cols in enumerate(rows):
                val = bit(cols, idx) ^ (0 if fault == "negative" else bit(off, idx))
                equal(val, target(z, cols), "coded literal")
                grouped += 1
    # Independent choices of live leaves under a bottom parity layer.
    weights = ((1, 3, 5), (4, 7, 2), (2, 1, 8))
    used = []
    for live in product(range(3), repeat=3):
        used.append(sum(weights[i][v] for i, v in enumerate(live)))
        for word in range(8):
            pieces = [((5 & ~(1 << v)) | (bit(word, i) << v)) for i, v in enumerate(live)]
            # Compare all projected bits, including their signs.
            lhs = xor_all((p.bit_count() % 2) << i for i, p in enumerate(pieces))
            signs = sum((1 << i) for i, v in enumerate(live) if v != 1)
            equal(lhs, word ^ signs, "signed projection")
    equal(Fraction(sum(used), len(used)), Fraction(sum(map(sum, weights)),
          9 if fault == "lift" else 3), "surviving leaves")
    for k in (64, 128, 256):
        m = 1 << k
        b = m//(4*k**3)
        n = 4*k*b
        equal(k*m, n*k**3, "advice scale")
        require(b*k*m > n*n*(k.bit_length()-1), "full basis scale")
        if k >= 128:
            require(b*b*k*m > n**3*(k.bit_length()-1), "De Morgan scale")
    return sizes, grouped, len(used)


if __name__ == "__main__":
    verify(tree, "owner", "sign", "dedup", "distance", "unary")
    verify(entropy, "cyclic", "full", "ambiguity")
    verify(counting, "omit", "sum", "cost", "uniform")
    verify(iteration, "overlap", "offset", "pair", "choice")
    verify(tags, "mixer", "fifth", "bias")
    verify(barriers, "signs", "add", "square")
    verify(examples, "cancel", "negative", "lift")
