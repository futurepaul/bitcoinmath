"""Seam 48Q. Binary elimination, operator models and word-split tests."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, perm


def check(condition, where):
    if not condition:
        raise AssertionError(where)


def bits(x):
    while x:
        p = x & -x
        yield p.bit_length() - 1
        x ^= p


def xor_all(values):
    out = 0
    for v in values:
        out ^= v
    return out


def reduce_row(v, pivots):
    while v:
        key = v.bit_length() - 1
        if key not in pivots:
            break
        v ^= pivots[key]
    return v


def insert(v, pivots):
    v = reduce_row(v, pivots)
    if v:
        pivots[v.bit_length() - 1] = v
    return bool(v)


def rank(vectors):
    pivots = {}
    for v in vectors:
        insert(v, pivots)
    return len(pivots)


def boundary(n, s, k):
    # All k-rook faces on a fixed s-row board. Include the augmentation.
    if k == 0:
        return 0
    targets = {}
    cols = []
    for rows in combinations(range(s), k):
        for values in permutations(range(n), k):
            face = tuple(zip(rows, values))
            col = 0
            for i in range(k):
                target = face[:i] + face[i + 1:]
                col |= 1 << targets.setdefault(target, len(targets))
            cols.append(col)
    check(len(targets) == comb(s, k - 1) * perm(n, k - 1), "boundary coverage")
    return rank(cols)


def matching_dims(n, d):
    dims = [1]
    for s in range(1, d + 1):
        r = boundary(n, s, s)
        check(r + boundary(n, s, s - 1) == s * perm(n, s - 1), "filling")
        dims.append(dims[-1] + comb(n + 1, s) * (perm(n, s) - r))
    return dims


def multiply_rect(poly, cells):
    """Product by 1 + sum(cells), in squarefree matching coordinates."""
    out = poly.copy()
    for face in poly:
        for i, h in cells:
            if any((j == i) != (k == h) for j, k in face):
                continue
            v = face | {(i, h)}
            if v in out:
                out.remove(v)
            else:
                out.add(v)
    return out


def rectangle(n):
    t = (n + 1) // 2
    l = n - t + 1
    all_rows = range(n + 1)
    holes = range(t)
    left = right = {frozenset()}
    for i in range(l):
        left = multiply_rect(left, [(i, h) for h in holes])
    for h in holes:
        right = multiply_rect(right, [(i, h) for i in range(l)])
    check(left == right and len(left) > 1, "two rectangle expansions")
    complement = {frozenset()}
    for i in range(l):
        complement = multiply_rect(complement, [(i, h) for h in range(t, n)])
    # The all-positive product has no constant term in any factor.
    check(len(complement) > 1 and perm(n - t, l) == 0, "strict shortage")
    choices = [set()]
    for i in range(l):
        choices = [a | {h} for a in choices for h in range(t, n) if h not in a]
        check(bool(choices) == (i != l - 1), "first impossible positive product")
    for h in holes:
        cols = [(i, h) for i in all_rows]
        via_extra = multiply_rect(right, cols)
        via_replacement = {frozenset()}
        for k in holes:
            rows = all_rows if k <= h else range(l)
            via_replacement = multiply_rect(via_replacement, [(i, k) for i in rows])
        check(via_replacement == via_extra and via_extra != right, "strict upgrade")
        right = via_extra
    # Coefficients of an individual k-rook face before grouping by row sets.
    for k in range(t + 1):
        face = frozenset((i, i) for i in range(k))
        check(face in right, "full rectangle support")
        check(sum(set(range(k)) <= set(S) for S in combinations(range(n), t))
              == comb(n - k, t - k), "multiplicity")
    total = sum((-1)**k * comb(n + 1, k) * comb(n - k, t - k)
                for k in range(t + 1))
    check(total == (-1)**t, "integer coefficient certificate")
    return len(right)


def php():
    for n in range(3, 9):
        t = (n + 1) // 2
        dims = matching_dims(n, t)
        rect = rectangle(n)
        # At D=3 and t=4, start at filtered degree 1 and collapse top.
        bounds = []
        for d in (3, 4, 5):
            if d > t:
                bounds.append("-")
                continue
            lo = Fraction(1)
            for j in range(d - 1):
                lo *= Fraction(n + 1 + d - j, n)
            hi = Fraction(dims[t - 1], dims[t - d])
            check(1 < lo < hi, "interval")
            bounds.append(f"[{lo},{hi}]")
        print("PHP", n, "H", *dims, "rectangle", rect, "D3/4/5", *bounds)


def subsets(m, d):
    return [sum(1 << i for i in s) for j in range(d + 1)
            for s in combinations(range(m), j)]


def bit_case(n, d):
    # Two name bits. For n=3 explicitly forbid name 11.
    m = 2 * (n + 1)
    labels = subsets(m, d)
    ids = {x: i for i, x in enumerate(labels)}
    init = []
    for i in range(n + 1):
        if n == 3:
            init.append(1 << ids[3 << (2 * i)])
        for j in range(i):
            for h in range(n):
                positive = (h << (2 * i)) | (h << (2 * j))
                negative = (3 << (2 * i) | 3 << (2 * j)) ^ positive
                init.append(sum(1 << ids[positive | a] for a in subsets(m, 4)
                                if not a & ~negative))

    def times(v, i):
        return xor_all(1 << ids[labels[p] | (1 << i)] for p in bits(v))

    pivots = {}
    todo = init.copy()
    cutoff = sum(comb(m, a) for a in range(d))
    while todo:
        v = reduce_row(todo.pop(), pivots)
        if not v:
            continue
        pivots[v.bit_length() - 1] = v
        if v.bit_length() <= cutoff:
            todo.extend(times(v, i) for i in range(m))
    check(all(not reduce_row(v, pivots) for v in init), "input span")
    check(all(not reduce_row(times(v, i), pivots) for v in pivots.values()
              if v.bit_length() <= cutoff for i in range(m)), "PC closure")
    free = [x for j, x in enumerate(labels) if j not in pivots]
    dims = [sum(x.bit_count() <= j for x in free) for j in range(d + 1)]
    check(len(init) == (n + 1 if n == 3 else 0) + n * comb(n + 1, 2)
          and rank(init) == len(init) and len(init) < len(pivots), "input rank")
    for x in range(1 << m):
        vals = [(x >> (2*i)) & 3 for i in range(n+1)]
        expected = sum(h >= n for h in vals) + sum(
            i == j and i < n for i, j in combinations(vals, 2))
        actual = sum(sum(labels[j] & ~x == 0 for j in bits(v)) % 2 for v in init)
        check(actual == expected and actual > 0, "bit encoding on the full cube")
    print("bit", n, d, "PC ranks", len(pivots), "H", *dims)
    return dims


def ordinary(n, d):
    # Substitute the true root. Keep every row choice, including repeats.
    stride = 2*n - 2
    m = stride * (n+1)
    labels = subsets(m, d)
    ids = {x: j for j, x in enumerate(labels)}
    cut = sum(comb(m, k) for k in range(d))
    clauses = []
    for i in range(n+1):
        base = i * stride
        leaves = [1 << (base + h) for h in range(n)]
        for j in range(i):
            for h, x in enumerate(leaves):
                clauses.append([x | (1 << (j * stride + h))])
        queue = leaves[:]
        idx = base + n
        while len(queue) > 2:
            x, y = queue.pop(0), queue.pop(0)
            z = 1 << idx
            idx += 1
            clauses.extend([[x, x | z], [y, y | z], [z, x | z, y | z, x | y | z]])
            queue.append(z)
        x, y = queue
        clauses.append([0, x, y, x | y])
        check(idx == base + stride, "tree size")
    pivots = {}
    pending = []

    def add(v):
        v = reduce_row(v, pivots)
        if v:
            pivots[v.bit_length()-1] = v
            if v.bit_length() <= cut:
                pending.append(v)

    for clause in clauses:
        add(sum(1 << ids[x] for x in clause))
    while pending and 0 not in pivots:
        v = pending.pop()
        masks = [labels[j] for j in bits(v)]
        for i in range(m):
            add(xor_all(1 << ids[x | (1 << i)] for x in masks))
    if 0 in pivots:
        return 0
    check(all(not reduce_row(sum(1 << ids[x] for x in clause), pivots)
              for clause in clauses), "ordinary clause images")
    for v in pivots.values():
        if v.bit_length() <= cut:
            for i in range(m):
                prod = xor_all(1 << ids[labels[j] | (1 << i)] for j in bits(v))
                check(not reduce_row(prod, pivots), "ordinary PC closure")
    check(any(reduce_row(1 << ids[(1 << a) | (1 << b)], pivots)
              for a, b in combinations(range(n), 2)), "surviving repeated row hit")
    return cut - sum(k < cut for k in pivots)


def quotient5(sealed, banned=(), export=False):
    n = 5
    letters = list(range(30))
    faces = []
    for k in range(4):
        for rows in combinations(range(6), k):
            for cols in permutations(range(5), k):
                faces.append(sum(1 << (5 * i + h) for i, h in zip(rows, cols)))
    ids = {f: j for j, f in enumerate(faces)}
    cut = sum(f.bit_count() <= 2 for f in faces)
    table = [[1 << ids[f | (1 << i)] if f | (1 << i) in ids else 0
              for i in letters] for f in faces[:cut]]

    def times(v, i):
        return xor_all(table[j][i] for j in bits(v))

    rel = [1 ^ sum(1 << ids[1 << (5 * i + h)] for h in range(n))
           for i in range(6)]
    rel += [1 ^ sum(1 << ids[1 << (5 * i + h)] for i in range(6))
            for h in range(sealed)]
    rel += [1 << ids[1 << i] for i in banned]
    pivots = {}
    todo = rel.copy()
    while todo:
        v = reduce_row(todo.pop(), pivots)
        if not v:
            continue
        pivots[v.bit_length() - 1] = v
        if v.bit_length() <= cut:
            todo.extend(times(v, i) for i in letters)
    check(all(not reduce_row(f, pivots) for f in rel), "extra equations")
    check(all(not reduce_row(times(v, i), pivots) for v in pivots.values()
              if v.bit_length() <= cut for i in letters), "matching closure")
    if 0 in pivots:
        return (0, 0, 0, 0)
    dims = tuple(sum(j not in pivots and f.bit_count() <= k
                     for j, f in enumerate(faces)) for k in range(4))
    # Linear retraction onto the filtration through 2.
    nf = []
    for j in range(len(faces)):
        if j in pivots:
            nf.append(xor_all(nf[k] for k in bits(pivots[j] ^ (1 << j))))
        else:
            nf.append(1 << j if j < cut else 0)
    check(all(not xor_all(nf[k] for k in bits(v)) for v in pivots.values()),
          "retraction kills discarded rows")

    def apply(v, i):
        return xor_all(nf[j] for j in bits(times(v, i)))

    words = {0: 1}
    dense = 0
    for _ in range(3):
        new = {}
        for mask, v in words.items():
            for i in letters:
                dest = mask | (1 << i)
                actual = apply(v, i)
                expected = nf[ids[dest]] if dest in ids else 0
                check(actual == expected, "ordered Boolean word")
                new[dest] = actual
                dense += int(actual.bit_count() > 1)
        words.update(new)
    check(rank(words.values()) == dims[2] and dense > 0, "non-coordinate actions")
    for i in range(6):
        a = 5 * i
        nodes = [{a}, {a + 1}, {a + 2}, {a + 3}, {a + 4}]
        while len(nodes) > 1:
            x, y = nodes.pop(0), nodes.pop(0)
            z = x | y
            nodes.append(z)

            def action(v, cells):
                return xor_all(apply(v, j) for j in cells)

            parent = action(1, z)
            check(action(parent, x) == action(1, x)
                  and action(parent, y) == action(1, y), "upward clauses")
            left = parent ^ action(parent, x)
            check(left == action(left, y), "downward clause")
        check(parent == 1, "true root")
    if export:
        # Find actual failure of a global law outside the start.
        basis = [1 << j for j in range(cut) if j not in pivots]
        check(any(apply(apply(v, i), j) != apply(apply(v, j), i)
                  for v in basis for i, j in combinations(letters, 2)),
              "globally noncommuting")
        return dims, words
    return dims


def matrix_quotients():
    check(quotient5(0) == (1, 25, 190, 470), "dense n=5")
    check(quotient5(1) == (0, 0, 0, 0), "one sealed column")
    check(quotient5(0, (0, 1)) == (1, 23, 158, 338), "row with three options")
    check(quotient5(0, (0, 1, 2)) == (0, 0, 0, 0), "row with two options")
    banned = tuple(5*i + (i+j) % 5 for i in range(5) for j in (0, 1))
    dims, words = quotient5(0, banned, True)
    check(dims == (1, 15, 65, 75), "sparse quotient")
    extra = [i for i in range(30) if i not in banned]
    check(len(extra) == 20, "remaining cells")
    for i in extra:
        check(not any(quotient5(0, banned + (i,))), "essential allowed cell")
    lo = Fraction(2) + 6 * Fraction(5, 3) * Fraction(7, 4) / 5
    check(lo == Fraction(11, 2), "two-step conditional rank charge")
    print("5-hole PC sealed=0 two-options=0 sparse", *dims,
          "essential", len(extra), "growth interval", lo, dims[2])
    return words


def scalar_lift(words):
    # Scalar moment of the real 5-hole quotient. Symbol 0 pads with I.
    alphabet = range(31)
    cube = list(product(alphabet, repeat=3))

    def moment(a, b, c):
        mask = 0
        for i in (a, b, c):
            if i:
                mask |= 1 << (i - 1)
        return words[mask] & 1

    values = [moment(*abc) for abc in cube]
    check(0 < sum(values) < len(values) and values[0] == 1, "scalar moments")
    # d_i(b) = [b=i] + [b=0 and i>0]. All d_i(0)=1.
    # Solve for the coefficients on axes 2 and 3 by binary inversion.
    terms = []
    for i, j in product(alphabet, repeat=2):
        u = [i] if i else alphabet
        v = [j] if j else alphabet
        coefs = [xor_all(moment(a, b, c) for b in u for c in v) for a in alphabet]
        if any(coefs):
            terms.append((i, j, coefs))
    # Original input list plus order/repetition identities. To keep the
    # experiment small use row equations and the two kinds of conflicts.
    relations = []
    for i in range(6):
        relations.append([(0, 0, 0)] + [(5*i + h + 1, 0, 0) for h in range(5)])
    for a, b in combinations(range(1, 31), 2):
        i, h = divmod(a-1, 5)
        j, k = divmod(b-1, 5)
        if i == j or h == k:
            relations.append([(a, b, 0)])
    for a in range(1, 31):
        relations.extend([[(a, 0, 0), (0, a, 0)], [(a, a, 0), (a, 0, 0)]])
    check(all(not xor_all(moment(*w) for w in rel) for rel in relations),
          "filter fixes true moments")
    # Pair terms and insert invertible switches between positions.
    # First channel pair is mixed by S, then S^{-1} and T, then T^{-1}.
    def s(x):
        return x ^ ((x & 1) << 1)

    def t(x):
        return x ^ ((x & 2) >> 1)

    reconstructed = [0] * len(values)
    tally = [0, 0, 0]
    live = mixed = cancelled = 0
    for offset in range(0, len(terms), 2):
        block = terms[offset:offset+2]
        a_map = [s(sum(f[a] << k for k, (_, _, f) in enumerate(block)))
                 for a in alphabet]
        b_map = [[t(s(x) & sum(int(b in (0, i)) << k
                              for k, (i, _, _) in enumerate(block)))
                  for x in range(4)] for b in alphabet]
        c_map = [[t(x) & sum(int(c in (0, j)) << k
                             for k, (_, j, _) in enumerate(block))
                  for x in range(4)] for c in alphabet]

        def channel(a, b, c):
            return c_map[c][b_map[b][a_map[a]]]

        mixed += int(any(b_map[b][c_map[c][x]] != c_map[c][b_map[b][x]]
                         for b, c, x in product(alphabet, alphabet, (1, 2))))
        for ix, (a, b, c) in enumerate(cube):
            y = channel(a, b, c)
            reconstructed[ix] ^= y.bit_count() & 1
        unit = channel(0, 0, 0)
        images = [xor_all(channel(*w) for w in rel) for rel in relations]
        space = {0}
        for v in images:
            space |= {x ^ v for x in space}
        check(unit in space and len(space) == 1 << rank(images), "prefix capture")
        if unit:
            live += 1
            tally[rank(images)] += 1
            check(sum((x ^ unit) == 0 for x in space) == 1, "kill probability")
        cancelled += int(any(v.bit_count() == 1 for v in images))
    check(reconstructed == values and tally == [0, 2, 57] and live == 59
          and mixed == 117 and cancelled == 109, "genuinely mixed factorization")
    print("lift words", len(values), "terms", len(terms), "live ranks", *tally,
          "noncommuting", mixed, "blocks with projected violations", cancelled)


def hankel():
    # A combined witness on the 5-cube. Compare all shifts with the matrix.
    m, q, t = 5, 3, 4
    support = [x for x in range(32) if x.bit_count() <= 3] + [15]
    moment = [sum((x & s) == s for x in support) & 1 for s in range(32)]
    check(moment[0] == 1, "normalized functional")
    cols = subsets(m, q)
    large = subsets(m, t)
    matrix = [sum(moment[x | y] << j for j, y in enumerate(cols)) for x in cols]
    target = cols[-1]
    pivots = {}
    for i, row in enumerate(matrix):
        insert((row << len(cols)) | 1 << i, pivots)
    witness = reduce_row((1 << (2*len(cols) - 1)), pivots)
    check(0 < witness < 1 << len(cols) and witness.bit_count() > 1, "dual witness")
    tests = [cols[j] for j in bits(witness)]
    chosen = [s for s in cols if not s & ~target and (target ^ s).bit_count() <= t-q]
    triangle = [sum(xor_all(moment[x | (target ^ y) | a] for a in tests) << j
                    for j, x in enumerate(chosen)) for y in chosen]
    check(len(chosen) == 4 and rank(triangle) == len(chosen)
          and all(z & ((1 << (j+1))-1) == 1 << j for j, z in enumerate(triangle)),
          "shifted independence")
    r = rank(sum(moment[x | y] << j for j, y in enumerate(large)) for x in large)
    check(len(tests) == 4 and len(chosen) < r == len(support) < len(large),
          "nontrivial Hankel defect")
    print("Hankel dual support", len(tests), "shifted", len(chosen), "rank", r)


def repeated_rows():
    # Two disjoint positive rows. Restrict to mixed affine and bilinear starts.
    def coeff(x, degree):
        return sum(comb(x.bit_count(), i) for i in range(degree + 1)) % 2

    pairs = list(product(range(1, 32), range(1, 16)))
    rows = [(1 | (x << 1) | (y << 6) | ((x & 1) * (y & 1) << 10))
            for x, y in pairs]
    tag = [v for (x, y), v in zip(pairs, rows) if coeff(x, 2) and coeff(y, 1)]
    b = rank(tag)
    d = rank(rows)
    check(1 < b < d == 11, "proper two-row tag")
    complement = []
    start = {}
    for v in tag:
        insert(v, start)
    for v in rows:
        if insert(v, start):
            complement.append(v)
    costs = []
    for axis, n, t in ((0, 5, 2), (1, 4, 1)):
        bases = {}
        for v in complement:
            insert(v, bases)
        selected = []
        unaugmented = {}
        ranks = []
        for J in combinations(range(n), t+1):
            mask = sum(1 << h for h in J)
            replacements = [v for p, v in zip(pairs, rows)
                            if (p[axis] & mask) == mask and coeff(p[1-axis], 3-t)]
            ranks.append(rank(replacements))
            for v in replacements:
                insert(v, unaugmented)
                if insert(v, bases):
                    selected.append((J, v))
        check(len(selected) == b and max(ranks) < b, "multiple replacements needed")
        check(all(not reduce_row(v, unaugmented) for v in tag), "replacement spans")
        for p in pairs:
            x = p[axis]
            for h in range(n):
                k = (x >> h) & 1
                old = k * coeff(x, t)
                new = sum(all(x & (1 << j) for j in J)
                          for J in combinations(range(n), t+1) if h in J) % 2
                check(old == new, "multiply a coefficient by a chosen cell")
        total = 0
        for h in range(n):
            single = [v for p, v in zip(pairs, rows) if p[axis] & (1 << h)]
            tagged = [v for J, v in selected if h in J]
            check(rank(single + tagged) == rank(single) and rank(tagged) == len(tagged),
                  "selected incidence")
            total += rank(single)
        check(total >= d + t*b, "row rank charge")
        costs.append(total)
    check(b == 10 and costs == [49, 39], "two different rank totals")
    print("repeated tag", b, "of", d, "rank sums", *costs)


def xor_noise(words):
    cells = [5*i + (i+j) % 5 for i in range(5) for j in (2, 3)]
    # The first two negated variables share a row, so every clause holds.
    # Its spare literal is positive exactly when r=1.
    clauses = [(2*i, 2*i+1, j, int((i*j+j*j+i+2*i*i+j**3) % 7 < 3))
               for i in range(5) for j in range(10) if j // 2 != i]
    masks = [(1 << a | 1 << b | 1 << c, r) for a, b, c, r in clauses]
    check(len(set(m for m, _ in masks)) == 40, "different triples")
    distance = min(sum(((m & x).bit_count() & 1) ^ r for m, r in masks)
                   for x in range(1024))
    check(distance == 11, "XOR distance by full enumeration")
    factors = []
    for a, b, c, r in clauses:
        x, y, z = [1 << cells[j] for j in (a, b, c)]
        check(all(words[j] for j in (x, y, z)), "active literal")
        check(not words[x | y] and not words[x | y | z], "clause")
        f = [x, y, z] + ([0] if r else [])
        # Exactly two true literals, computed via pairwise products plus
        # the all-three product in characteristic two.
        lits = [[0, x], [0, y], [z] if r else [0, z]]
        two = xor_all(words[i | j] for u, v in combinations(lits, 2)
                      for i, j in product(u, v))
        two ^= xor_all(words[i | j | k] for i, j, k in product(*lits))
        check(two == xor_all(words[i] for i in f) and two, "nonzero XOR defect")
        factors.append(f)
    bad = []
    for I in combinations(range(len(factors)), 3):
        if xor_all(words[i | j | k] for i, j, k in product(*(factors[a] for a in I))):
            bad.append(I)
    covered = set().union(*(set(i) for i in bad))
    check(len(bad) == 9693 < comb(40, 3) and len(covered) == 40, "triple coverage")
    check(2 * 3**8 < 4**8 // 2, "nonzero random distance exponent")
    print("XOR distance", distance, "of", len(masks), "surviving triples", len(bad))


def or_test():
    # F4 = F2[z]/(z^2+z+1). On seven bits use the linear pencil
    # Q = [[1,x0],[0,1]], P = [[1,x1],[x2,z]].
    def mul(a, b):
        p = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return p ^ (7 if p & 4 else 0)

    check(mul(2, 2) == 3 and mul(2, 3) == 1, "order three")
    m = 7
    full = (1 << m) - 1
    hist = [0, 0, 0]
    used = 0
    for x in range(full + 1):
        q = x & 1
        b = (x >> 1) & 1
        c = (x >> 2) & 1
        f = (1, 2, 3)[x.bit_count() % 3]
        kernel = [(u, v) for u, v in product(range(4), repeat=2)
                  if (u ^ mul(b, v)) == mul(f, u ^ mul(q, v))
                  and (mul(c, u) ^ mul(2, v)) == mul(f, v)]
        nullity = {1: 0, 4: 1, 16: 2}[len(kernel)]
        hist[nullity] += 1
        for u, v in kernel[1:]:
            for a in range(full + 1):
                if a.bit_count() <= m // 2:
                    continue
                y = (1, 2, 3)[(x & a).bit_count() % 3]
                inv = (1, 3, 2)[(x & (full ^ a)).bit_count() % 3]
                check(mul(y, u ^ mul(q, v)) == mul(inv, u ^ mul(b, v))
                      and mul(y, v) == mul(inv, mul(c, u) ^ mul(2, v)),
                      "matrix pencil reduction")
                used += int(q and v and f != 1)
    bound = 2 * len(subsets(m, m // 2 + 1))
    check(used and hist == [63, 65, 0] and 0 < hist[1]+2*hist[2] < bound < 2 << m,
          "nonconstant projective agreement")
    n = 1 << 8
    cutoff = next(d for d in range(n // 2)
                  if 4 * sum(comb(n, j) for j in range(n // 2 + d + 1)) >= 3 << n)
    check(cutoff == 5, "three-quarter split")
    print("F4 pencil nullities", *hist, "bound", bound, "h8 cutoff", cutoff)


if __name__ == "__main__":
    php()
    for holes, rad in product((3, 4), (4, 5)):
        check(not any(bit_case(holes, rad)), "two-bit cutoff")
    tree = [ordinary(n, d) for n, d in ((3, 3), (4, 3), (4, 4))]
    check(tree == [0, 156, 0], "ordinary cutoff")
    print("ordinary (3,3) (4,3) (4,4)", *tree)
    word_table = matrix_quotients()
    scalar_lift(word_table)
    hankel()
    repeated_rows()
    xor_noise(word_table)
    or_test()
