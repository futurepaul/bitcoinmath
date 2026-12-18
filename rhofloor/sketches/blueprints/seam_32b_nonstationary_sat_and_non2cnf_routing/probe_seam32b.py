"""Deterministic finite checks for Seam 32B. No data or dependencies."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("checks require assertions")

BITS = (0, 1)


def cube(n):
    return product(BITS, repeat=n)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def number(row):
    return sum(b << i for i, b in enumerate(row))


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(F, row))
        for i in range(len(row)):
            if row[i]:
                if i not in pivots:
                    pivots[i] = [v / row[i] for v in row]
                    break
                row = [a - row[i] * b for a, b in zip(row, pivots[i])]
    return len(pivots)


def prime_exponents(q):
    assert q > 0
    d = Counter()
    for n, sign in ((q.numerator, 1), (q.denominator, -1)):
        p = 2
        while p * p <= n:
            while n % p == 0:
                d[p] += sign
                n //= p
            p += 1
        if n > 1:
            d[n] += sign
    assert prod(F(p)**a for p, a in d.items()) == q
    return d


def logrank(weights):
    rows = list(map(prime_exponents, weights))
    primes = sorted(set().union(*rows))
    return rank([[r[p] for p in primes] for r in rows])


# Generic finite joins. Each table is (port names, row -> positive weight).
def relation(ports, test):
    return tuple(ports), {a: 1 for a in cube(len(ports)) if test(*a)}


def solve(tables, pins):
    """Propagate every forced port. Branch on a remaining bit, never on rows."""
    a = pins.copy()
    left = tables
    weight = F(1)
    while left:
        todo = []
        progress = False
        for cols, rows in left:
            live = {r: w for r, w in rows.items()
                    if all(k not in a or a[k] == v for k, v in zip(cols, r))}
            if not live:
                return
            for k, vals in zip(cols, zip(*live)):
                if k not in a and min(vals) == max(vals):
                    a[k] = vals[0]
                    progress = True
            if len(live) == 1:
                weight *= next(iter(live.values()))
            else:
                todo.append((cols, live))
        if todo and not progress:
            counts = Counter(k for cols, _ in todo for k in cols if k not in a)
            k = counts.most_common(1)[0][0]
            for b in BITS:
                for ext, w in solve(todo, {**a, k: b}):
                    yield ext, weight * w
            return
        left = todo
    yield a, weight


def check_wires(tables, exterior):
    degrees = Counter(k for cols, rows in tables for k in cols)
    assert all(len(set(cols)) == len(cols) <= 3 for cols, _ in tables)
    assert all(d in (1, 2) for d in degrees.values())
    assert set(exterior) == {k for k, d in degrees.items() if d == 1}
    return len(degrees) + len(tables)


def connected_pieces(tables, pins):
    incident = defaultdict(list)
    for i, (cols, _) in enumerate(tables):
        for k in cols:
            if k not in pins:
                incident[k].append(i)
    remaining = set(range(len(tables)))
    while remaining:
        piece = [min(remaining)]
        remaining.remove(piece[0])
        for i in piece:
            for k in tables[i][0]:
                for j in incident[k]:
                    if j in remaining:
                        remaining.remove(j)
                        piece.append(j)
        yield [tables[i] for i in piece]


def mass(tables, pins):
    return sum(w for _, w in solve(tables, pins))


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def var(self):
        self.n += 1
        return self.n

    def clause(self, *lits):
        assert 1 <= len(lits) <= 3
        self.clauses.append(lits + (lits[-1],) * (3 - len(lits)))

    def gate(self, op, x, y):
        z = self.var()
        for a, b, c in cube(3):
            if c != op(a, b):
                self.clause(*(-v if bit else v
                              for bit, v in zip((a, b, c), (x, y, z))))
        return z

    def some(self, inputs):
        z = inputs[0]
        for x in inputs[1:]:
            z = self.gate(lambda a, b: a | b, z, x)
        self.clause(z)

    def onehot(self, n):
        gates = [self.var() for _ in range(n)]
        used = gates[0]
        for x in gates[1:]:
            self.clause(-used, -x)
            used = self.gate(lambda a, b: a | b, used, x)
        self.clause(used)
        return gates

    def encode(self):
        w = self.n.bit_length()
        return tuple(bits(abs(l), w) + (int(l < 0),)
                     for clause in self.clauses for l in clause)

    def tables(self):
        out = []
        # Read the signed indices back, including repeated literals.
        data = self.encode()
        for i in range(0, len(data), 3):
            lits = [(number(w[:-1]), w[-1]) for w in data[i:i + 3]]
            cols = tuple(dict.fromkeys(v for v, _ in lits))
            out.append(relation(cols, lambda *row: any(
                row[cols.index(v)] != neg for v, neg in lits)))
        assert {k for cols, _ in out for k in cols} == set(range(1, self.n + 1))
        return out


def punctured(m, p, x, y, word, modulus):
    cnf = CNF()

    def inputs(values):
        out = []
        for b in values:
            out.append(cnf.var())
            cnf.clause(out[-1] if b else -out[-1])
        return out

    inputs(bits(p, m))
    cnf.some(inputs(bits(x, m) + bits(y, m)))
    state = [cnf.var() for _ in range(modulus)]
    for j, k in enumerate(state):
        cnf.clause(k if not j else -k)
    for b in inputs(word):
        new = [cnf.var() for _ in range(modulus)]
        for j, k in enumerate(new):
            for c in BITS:
                prev = state[j - c]
                literal = -b if c else b
                cnf.clause(literal, -prev, k)
                cnf.clause(literal, prev, -k)
        state = new
    cnf.clause(state[0])
    free = cnf.var()
    cnf.clause(free, -free)
    return cnf


def mod_cnf_checks():
    checks = 0
    for modulus in (2, 3):
        patterns = set()
        for p in (2, 3):
            for x, y in product(range(p), repeat=2):
                for word in cube(3):
                    c = punctured(2, p, x, y, word, modulus)
                    patterns.add((c.n, len(c.clauses)))
                    got = list(solve(c.tables(), {}))
                    assert len(got) == 2 * int(bool(x or y) and sum(word) % modulus == 0)
                    for z, weight in got:
                        assert weight == 1
                        # Tseitin-style read-bounded lift with one guessed
                        # variable per occurrence and a cycle of implications.
                        copies = [[(abs(l), z[abs(l)]) for l in clause]
                                  for clause in c.clauses]
                        assert all(any(bit != (l < 0) for (_, bit), l in zip(row, clause))
                                   for row, clause in zip(copies, c.clauses))
                    checks += 1
        assert len(patterns) == 1
    # Verify the unique lift and occurrence counts via a separate solve.
    for width in range(2, 8):
        links = [relation((i, (i + 1) % width), lambda a, b: a <= b)
                 for i in range(width)]
        assert {tuple(z[j] for j in range(width)) for z, _ in solve(links, {})} == {
            (b,) * width for b in BITS}
    print("punctured MOD cores, exact CNF counts", checks)


def normal(d, p, x, y):
    return x if d == p else (y - d * x) % p


def plane(p):
    # Hidden labels are permuted. Conditional coin probabilities vary
    # with the offset. Infer the period by exhaustive translation.
    pts = list(product(range(p), repeat=2))
    columns = []
    for label in range(p + 1):
        d = p - label
        for coin in BITS:
            col = {}
            for x, y in pts:
                a = normal(d, p, x, y)
                num = 1 + (a + label) % 3
                col[x, y] = F((4 - num if coin else num) if a else 0, 4 * p)
            columns.append(col)
    for a in pts:
        assert sum(c[a] for c in columns) == int(a != (0, 0))
    bundles = defaultdict(list)
    for col in columns:
        periods = []
        for d in range(p + 1):
            dx, dy = (0, 1) if d == p else (1, d)
            if all(col[x, y] == col[(x + dx) % p, (y + dy) % p] for x, y in pts):
                periods.append(d)
        assert len(periods) == 1
        bundles[periods[0]].append(col)
        assert all(v % p == 0 for v in Counter(col.values()).values())
    for d, group in bundles.items():
        for x, y in pts:
            assert sum(c[x, y] for c in group) == F(int(normal(d, p, x, y) != 0), p)
    extracted = sum(c[1, 0] for c in columns if not c[0, 1])
    assert extracted == F(1, p)
    # Realize the filtered sum with a binary direction code, local pins,
    # a unary lookup factor and an unpinned conditional coin.
    width = p.bit_length()
    keys = [bits(p - d, width) for d in range(p + 1)]
    mask = [key for d, key in enumerate(keys)
            if normal(d, p, 1, 0) and not normal(d, p, 0, 1)]
    assert len(mask) == 1
    key = mask[0]
    tables = [((i,), {(b,): 1}) for i, b in enumerate(key)]
    tables += [(("scale",), {(1,): F(1, p)}),
               (("scale",), {(1,): 1}),
               (("coin",), {(b,): columns[2 * number(key) + b][1, 0] * p for b in BITS}),
               (("coin",), {(0,): 1, (1,): 1})]
    tables += [((i,), {(0,): 1, (1,): 1}) for i in range(width)]
    check_wires(tables, [])
    pins = dict(enumerate(key))
    parts = list(connected_pieces(tables, pins))
    assert max(map(len, parts)) == 2
    assert prod(mass(a, pins) for a in parts) == mass(tables, {}) == extracted
    return extracted, [c[1, 0] for c in columns if c[1, 0]]


def plane_checks():
    primes = [p for p in range(2, 48) if all(p % i for i in range(2, p))]
    extracted, atoms = zip(*(plane(p) for p in primes))
    assert logrank(extracted) == len(primes)
    assert logrank(q for row in atoms for q in row) >= len(primes)
    for p in primes:
        # Each branch is positive precisely off the origin. That singleton
        # zero rules out every nonzero translational period.
        q = (p * p - 1).bit_length()
        assert 1 << (q - 1) <= p * p - 1 < 1 << q
        assert sum(F(2 if j + p * p - 1 < 1 << q else 1, 1 << q)
                   for j in range(p * p - 1)) == 1
        grid = {(x, y) for x, y in product(range(p), repeat=2) if x or y}
        assert len(grid) == p * p - 1 and len(grid) % p == p-1
        for dx, dy in grid:
            assert ((-dx) % p, (-dy) % p) in grid
            assert (0, 0) not in grid
    dyadic = [F(1, 1 << (p * p - 1).bit_length()) for p in primes]
    assert logrank(dyadic) == 1
    print("prime logarithm ranks, lines/atoms/dyadic", len(primes),
          logrank(q for row in atoms for q in row), logrank(dyadic))


def packed(b, w, x, y, pi):
    c = CNF()
    # Force dictionary variables to a consecutive, aligned interval.
    for _ in range((1 << w) - 1):
        c.clause(c.var())
    dictionary = [c.var() for _ in range(1 << w)]
    assert dictionary[0] == 1 << w
    g = c.onehot(b)
    t = c.onehot(w)
    for j, word in enumerate(dictionary):
        for i, selector in enumerate(t):
            c.clause(-selector, word if j >> i & 1 else -word)
    for side, order in ((x, range(b)), (y, pi)):
        for j, i in enumerate(order):
            word = (side >> (w * j)) % (1 << w)
            c.clause(-g[i], dictionary[word], -g[i])
    return c, g, t


def contracted(a, b):
    return sum(x * y for u, v in zip(a, b) for x, y in zip(u, v))


def massive():
    # Integer tensor witness. Test the Gram identity including off-diagonals.
    for k in range(1, 7):
        dim = 1 << k
        vals = range(dim)
        matrix = [[int(bool(x & y)) for y in vals] for x in vals]
        witness = [[prod(((1, 2), (2, -1))[a][b]
                         for a, b in zip(bits(x, k), bits(y, k)))
                    for y in vals] for x in vals]
        assert all(sum(a * b for a, b in zip(witness[x], witness[y]))
                   == (5**k if x == y else 0) for x in vals for y in vals)
        assert contracted(matrix, witness) == 4**k - 5**k
        assert rank(matrix) == dim - 1
        # Support-only guesses, prioritized unit guesses, positive priority
        # rule and singleton-record exact repairs.
        rectangles = []
        positive = []
        unique = []
        for j in range(k):
            rectangles.append([[int(bool((x & y) >> j & 1)) for y in vals] for x in vals])
            positive.append([])
            unique.append([])
            for x in vals:
                row, first = [], []
                for y in vals:
                    a = x & y
                    active = a >> j & 1
                    before = (a % (1 << j)).bit_count()
                    after = a >> (j + 1)
                    row.append(F(active, 1 << (before + int(bool(after)))))
                    first.append(active * int(before == 0))
                positive[-1].append(row)
                unique[-1].append(first)
        for x, y in product(vals, repeat=2):
            assert sum(r[x][y] for r in rectangles) == (x & y).bit_count()
            assert sum(r[x][y] for r in positive) == matrix[x][y]
            assert sum(r[x][y] for r in unique) == matrix[x][y]
        assert all(rank(r) == 1 for r in rectangles)
        assert rank(unique[-1]) == 1 << (k - 1)
        assert rank(positive[-1]) == 1 << (k - 1)
        # Exact singleton weights repair to one trace at the hub.
        spike = {x + dim * y: (x, y) for x, y in product(vals, repeat=2) if x & y}
        assert len(spike) == 4**k - 3**k
        assert (5**k - 4**k)**2 <= 5**k * 4**k * len(spike)**2
        assert all(((id0 ^ (dim**2 - 1)).bit_count() <= 2 * k)
                   for id0 in spike)
        assert sum(comb(2 * k, j) for j in range(2 * k + 1)) == dim**2
    print("intersection ranks through", rank(matrix), "last priorities",
          rank(positive[-1]), "hub preimages", len(spike))


def packed_checks():
    b = w = 2
    count = 0
    for pi in permutations(range(b)):
        key = None
        for x, y in product(range(1 << (b * w)), repeat=2):
            c, g, t = packed(b, w, x, y, pi)
            actual = []
            for z, weight in solve(c.tables(), {}):
                assert weight == 1
                actual.append((next(i for i, k in enumerate(g) if z[k]),
                               next(i for i, k in enumerate(t) if z[k])))
            targets = [(pi[j], l) for j in range(b) for l in range(w)
                       if (y >> (w*j+l)) & (x >> (w*pi[j]+l)) & 1]
            assert sorted(actual) == sorted(targets)
            if key is None:
                key = c.encode()
            delta = [(i, j) for i, (u, v) in enumerate(zip(c.encode(), key))
                     for j, (a, d) in enumerate(zip(u, v)) if a != d]
            assert [((i - len(key)) // 3 + 2*b, j) for i, j in delta] == [
                (l // w, l % w) for l in range(2 * b * w) if (x + (y << (b*w))) >> l & 1]
            count += 1
    # A deterministic adversarial partition of exterior positions into
    # trivalent tables, direct conflicts included. Pick a permutation by
    # counting, then group the surviving matched endpoints independently.
    b, w = 6, 3
    n = b * w
    order = [i + s * n for i in range(n) for s in BITS]
    tables = [order[j:j + 3] for j in range(0, len(order), 3)]
    site = {k: i for i, row in enumerate(tables) for k in row}
    lost = []
    for pi in permutations(range(b)):
        pairs = [(w * pi[j] + i, n + w*j + i) for j in range(b) for i in range(w)]
        lost.append((sum(site[a] == site[v] for a, v in pairs), pairs))
    assert sum(k for k, _ in lost) <= len(lost) * 2 * w
    k, pairs = min(lost)
    used, chosen = set(), []
    for a, v in pairs:
        sites = {site[a], site[v]}
        if len(sites) == 2 and not used.intersection(sites):
            used.update(sites)
            chosen.append((a, v))
    assert 5 * len(chosen) >= n - k
    assert len({site[v] for pair in chosen for v in pair}) == 2 * len(chosen)
    # Project all unretained coordinates to zero and reconstruct the
    # matching on the two physical banks independently.
    dim = 1 << len(chosen)
    left = [sum((x >> j & 1) << u for j, (u, _) in enumerate(chosen)) for x in range(dim)]
    right = [sum((y >> j & 1) << (v - n) for j, (_, v) in enumerate(chosen)) for y in range(dim)]
    restricted = [[int(any((x >> u) & (y >> (v - n)) & 1 for u, v in pairs))
                   for y in right] for x in left]
    assert restricted == [[int(bool(x & y)) for y in range(dim)] for x in range(dim)]
    assert rank(restricted) == dim - 1
    print("packed CNFs, permutations, retained pairs", count, len(lost), len(chosen))


# Incidence compilation with explicit physical wires.
def wire_up(tables, external):
    vertices, copies = [], defaultdict(list)
    for i, (cols, rows) in enumerate(tables):
        actual = []
        for j, col in enumerate(cols):
            key = ("stub", i, j)
            copies[col].append(key)
            actual.append(key)
        vertices.append((tuple(actual), rows))
    assert set(external) <= set(copies)
    for name, ports in copies.items():
        if name in external:
            ports.append(name)
        while len(ports) > 3:
            k = ("copy", name, len(ports))
            a, b = ports.pop(), ports.pop()
            vertices.append(relation((a, b, k), lambda u, v, w: u == v == w))
            ports.append(k)
        vertices.append(relation(ports, lambda *row: len(set(row)) == 1))
    check_wires(vertices, external)
    return vertices


def line_filter():
    # Compile the two enable tests, with the hidden input shared. Leave a
    # coin free. Solve before pinning any hidden label.
    for p in (3, 5, 7, 11, 13):
        n = p.bit_length()
        tables = []
        names = ["z" + str(i) for i in range(n)]

        def truth(rows, prefix):
            terms = []
            for k in rows:
                prev = prefix, k, 0
                tables.append(relation((prev,), lambda a: a))
                for i, val in enumerate(bits(k, n)):
                    nxt = prefix, k, i + 1
                    tables.append(relation((prev, names[i], nxt),
                                           lambda a, b, c: c == (a & (b == val))))
                    prev = nxt
                terms.append(prev)
            out = terms[0]
            for j, u in enumerate(terms[1:]):
                nxt = prefix, "sum", j
                tables.append(relation((out, u, nxt), lambda a, b, c: c == (a | b)))
                out = nxt
            return out

        for tag, pt, bit in (("on", (1, 0), 1), ("off", (0, 1), 0)):
            out = truth([k for k in range(p + 1) if normal(p - k, p, *pt)], tag)
            tables.append(relation((out,), lambda a: a == bit))
        tables += [(("scale",), {(1,): F(1, p)}),
                   (("scale",), {(1,): 1}),
                   (("coin",), {(0,): F(1, 2), (1,): F(1, 2)}),
                   (("coin",), {(0,): 1, (1,): 1})]
        vertices = wire_up(tables, [])
        traces = list(solve(vertices, {}))
        assert len(traces) == 2 and sum(q for _, q in traces) == F(1, p)
        pins = {k: bit for k, bit in traces[0][0].items() if traces[1][0][k] == bit}
        pieces = list(connected_pieces(vertices, pins))
        assert max(map(len, pieces)) <= 3
        assert prod(mass(piece, pins) for piece in pieces) == F(1, p)
    print("wired two-probe filters through", p, "physical tables", len(vertices))


def closed(rows, op, arity):
    return all(tuple(op(*vals) for vals in zip(*triple)) in rows
               for triple in product(rows, repeat=arity))


def horn(rows):
    return closed(rows, min, 2)


def dual(rows):
    return closed(rows, max, 2)


def affine(rows):
    return closed(rows, lambda a, b, c: a ^ b ^ c, 3)


def two(rows):
    return closed(rows, lambda a, b, c: int(a + b + c >= 2), 3)


def clause_cycle(rows):
    # Forbid every missing tuple by its own clause. Extra tautological
    # occurrences make every cycle simple even for the full relation.
    tables = []
    uses = [[i] for i in range(3)]
    forbidden = sorted(set(cube(3)) - set(rows))
    for i, bad in enumerate(forbidden):
        ports = [("literal", i, j) for j in range(3)]
        tables.append(relation(ports, lambda *x: x != bad))
        for j, k in enumerate(ports):
            uses[j].append(k)
    for j, ports in enumerate(uses):
        if len(ports) < 3:
            tail = [("tautology", j, i) for i in range(3)]
            tables.append(relation(tail, lambda a, b, c: a or not b or c))
            ports.extend(tail)
        cycle = [("cycle", j, i) for i in range(len(ports))]
        for i, x in enumerate(ports):
            tables.append(relation((cycle[i - 1], x, cycle[i]), lambda a, b, c: a <= b <= c))
    return tables


def resets(rows):
    return [pat for pat in product((-1, 0, 1), repeat=3)
            if all(tuple(b if c == -1 else c for b, c in zip(row, pat)) in rows
                   for row in rows)]


def catalogue():
    totals = Counter()
    holes = 0
    for mask in range(256):
        rows = {row for row in cube(3) if mask >> number(row) & 1}
        flags = [horn(rows), dual(rows), two(rows), affine(rows)]
        for name, flag in zip(("meet", "join", "majority", "affine"), flags):
            totals[name] += int(flag)
        totals["union"] += int(any(flags[:3]))
        # Independent pair-projection characterization of 2-CNF.
        hull = {v for v in cube(3) if all(any(
            (v[i], v[j]) == (r[i], r[j]) for r in rows)
            for i, j in combinations(range(3), 2))}
        assert (hull == rows) == flags[2]
        pats = resets(rows)
        totals["partial"] += int(any(0 < p.count(-1) < 3 for p in pats))
        for a in pats:
            for b in pats:
                c = tuple(j if j >= 0 else i for i, j in zip(a, b))
                assert c in pats
        if flags[0] or flags[1]:
            for row in rows:
                b = 0 if flags[0] else 1
                assert tuple(b if v == b else -1 for v in row) in pats
        compiled = clause_cycle(rows)
        check_wires(compiled, range(3))
        assert all((horn(r) or dual(r)) and not affine(r) for _, r in compiled)
        out = Counter()
        for a, w in solve(compiled, {}):
            out[tuple(a[i] for i in range(3))] += w
        assert out == Counter({r: 1 for r in rows})
        holes += 8 - len(rows)
    assert totals["majority"] == 166 and holes == 1024
    print("all 256 supports, empty included", dict(totals))


def paths(tables, a, b, source, target):
    diff = {k for k in a if a[k] != b[k]}
    assert source in diff
    adj = defaultdict(set)
    for ports, _ in tables:
        live = diff.intersection(ports)
        for k in live:
            adj[k].update(live)
    pred = {source: None}
    q = deque([source])
    while q:
        k = q.popleft()
        for v in sorted(adj[k], key=repr):
            if v not in pred:
                q.append(v)
                pred[v] = k
    path = []
    v = target
    while v is not None:
        path.append(v)
        v = pred[v]
    assert len(set(path)) == len(path)
    return set(path)


def routing_masks(mixed):
    n = 4
    xs = [("x", i) for i in range(n)]
    ys = [("y", i) for i in range(n)]
    cs = [("c", i) for i in range(2)]
    raw, prev = [], xs
    for j, c in enumerate(cs):
        dest = ys if j else [("h", i) for i in range(n)]
        for i in range(n):
            for b in BITS:
                raw.append(relation((c, prev[(i - (b << j)) % n], dest[i]),
                                    lambda e, u, v: e != b or u == v))
        prev = dest
    for i, j in combinations(range(n), 2):
        raw.append(relation((xs[i], xs[j], ("and", i, j)), lambda a, b, v: v == a*b))
    if mixed:
        raw.append(relation((xs[2], xs[3], "xor"), lambda a, b, v: v == a ^ b))
    physical = wire_up(raw, xs + ys + cs)
    path_count = 0
    for s in range(n):
        ext = list(solve(physical, dict(zip(cs, bits(s, 2)))))
        traces = {number(a[x] for x in xs): a for a, _ in ext}
        assert len(ext) == len(traces) == 1 << n
        for x, a in traces.items():
            assert all(a[ys[(i+s) % n]] == a[xs[i]] for i in range(n))
        pins = {k: v for k, v in traces[0].items() if all(a[k] == v for a in traces.values())}
        local = [(cols, {r for r in rows if all(k not in pins or pins[k] == b
                                                for k, b in zip(cols, r))})
                 for cols, rows in physical]
        assert all(horn(rows) for _, rows in local) == (not mixed)
        # Infer simultaneous resets from physical solutions. Then verify
        # preservation even on unused rows at every local table.
        def apply(mask, a):
            return {k: mask.get(k, v) for k, v in a.items()}

        masks = {}
        for i in range(n):
            mask = {}
            ok = True
            for k in traces[0]:
                pairs = {(a[k], traces[x & ~(1 << i)][k]) for x, a in traces.items()}
                if any(x != y for x, y in pairs):
                    if len({y for x, y in pairs}) != 1:
                        ok = False
                        break
                    mask[k] = next(iter(pairs))[1]
            if not ok:
                continue
            assert all(tuple(mask.get(k, b) for k, b in zip(cols, row)) in rows
                       for cols, rows in local for row in rows)
            masks[i] = mask
        assert set(masks) == set(range(2 if mixed else 4))
        used = set()
        for i, mask in masks.items():
            a = traces[15]
            b = apply(mask, a)
            for j, other in masks.items():
                if i != j:
                    a, b = apply(other, a), apply(other, b)
            for endpoint in (a, b):
                assert all(tuple(endpoint[k] for k in cols) in rows for cols, rows in local)
            path = paths(physical, a, b, xs[i], ys[(i+s) % n])
            assert path <= set(mask) and not used.intersection(path)
            used |= path
            path_count += 1
    print("wired reset paths", "mixed" if mixed else "Horn", path_count)


def shattering():
    # VC inequality for all 3-bit set families.
    words = range(8)
    for case in range(256):
        family = [x for x in words if (case >> x) & 1]
        shattered = [u for u in words if len({u & x for x in family}) == 1 << u.bit_count()]
        assert len(shattered) >= len(family)
    # For complete AND tests, independently maximize a bijunctive cell
    # by branching over its data projection.
    for width in range(2, 5):
        allowed = []
        for i, j in combinations(range(width), 2):
            bad = sum(1 << u for u in (1, 2, 3))
            mask = [1 << (((x >> i) & 1) + 2*((x >> j) & 1)) for x in range(1 << width)]
            assert not two([(0, 1, 0), (1, 0, 0), (1, 1, 1)])
            allowed.append((mask, bad))

        def grow(idx, size, masks):
            if idx == 1 << width:
                return size
            best = grow(idx + 1, size, masks)
            new = [m | a[idx] for m, (a, _) in zip(masks, allowed)]
            if all((m & bad) != bad for m, (_, bad) in zip(new, allowed)):
                best = max(best, grow(idx + 1, size + 1, new))
            return best

        assert grow(0, 0, [0] * len(allowed)) == width + 1
    # Finite constant-rate toy for the dense half, described by its
    # parity checks and solved with information bits pinned.
    tables = []
    for mask in (3, 5, 6, 7):
        i = mask & -mask
        tables.append(relation((i, mask - i, mask), lambda a, b, c: a ^ b == c))
    code = []
    for word in cube(3):
        ext = list(solve(tables, dict(zip((1, 2, 4), word))))
        assert len(ext) == 1
        code.append(number(ext[0][0][k] for k in range(1, 8)))
    assert {(a ^ b).bit_count() for a, b in combinations(code, 2)} == {4}
    print("VC families 256, AND blocks through 4, code distance 4")


def coded(n, reuse=False):
    # Input A is stationary. Move B by rotations, or by disjoint swaps
    # programmed with all selector parities. Then multiply.
    d = (n.bit_length() - 1) - int(reuse)
    a = [("a", i) for i in range(n)]
    b = [("b", i) for i in range(n)]
    y = [("y", i) for i in range(n)]
    c = [("c", j) for j in range(d)]
    tables = []

    def gate(x1, x2, op, z=None):
        if z is None:
            z = ("w", len(tables))
        tables.append(relation((x1, x2, z), lambda u, v, w: w == op(u, v)))
        return z

    def xor(u, v):
        return u ^ v

    def swap(u, v, control):
        neck = gate(gate(u, v, xor), control, lambda r, f: r & (1 - f))
        return gate(v, neck, xor), gate(u, neck, xor)

    if reuse:
        program = ["zero"]
        tables.append(relation(("zero",), lambda x: x == 0))
        for digit in c:
            program += [gate(h, digit, xor) for h in program]
        moved = [z for i, ctrl in enumerate(program)
                 for z in swap(b[2*i], b[2*i+1], ctrl)]
    else:
        moved = b
        for j, ctrl in enumerate(c):
            if (1 << j) == n // 2:
                pairs = [swap(moved[i], moved[i + n//2], ctrl) for i in range(n//2)]
                moved = [pair[side] for side in BITS for pair in pairs]
            else:
                new = []
                for i, u in enumerate(moved):
                    h = gate(u, moved[(i+(1 << j)) % n], xor)
                    new.append(gate(u, gate(h, ctrl, lambda v, z: v*z), xor))
                moved = new
    for i in range(n):
        gate(a[i], moved[i], lambda u, v: u*v, y[i])
    return wire_up(tables, a + b + c + y), a, b, c, y


def directions(table, traces):
    cols, rows = table
    attained = {number(a[k] for k in cols) for a in traces}
    anchor = number(traces[0][k] for k in cols)
    u = {v ^ anchor for v in attained}
    assert all(i ^ j in u for i in u for j in u)
    assert all(bits(anchor ^ v, len(cols)) in rows for v in u)
    return u


def coset_groups(tables, spaces, records):
    groups = defaultdict(list)
    encoding = []
    for (cols, rows), u in zip(tables, spaces):
        codes = {r: min(number(r) ^ v for v in u) for r in rows}
        if len(set(codes.values())) > 1:
            encoding.append((cols, codes))
    for datum, ext in records.items():
        key = tuple(codes[tuple(ext[k] for k in cols)] for cols, codes in encoding)
        groups[key].append(datum)
    return list(groups.values())


def nonlinear(reuse):
    n = 4
    tables, a, b, c, y = coded(n, reuse)
    d = len(c)
    traces, spaces, moves = {}, {}, {}

    def read(ext, ports):
        return number(ext[k] for k in ports)

    for s in range(1 << d):
        perm = [i ^ (((i//2) & s).bit_count() % 2) if reuse else (i+s) % n
                for i in range(n)]
        moves[s] = perm
        records, diagonal = {}, []
        for z, w in solve(tables, dict(zip(c, bits(s, d)))):
            x, v = read(z, a), read(z, b)
            rot = number((v >> j) & 1 for j in perm)
            assert read(z, y) == x & rot and w == 1 and (x, v) not in records
            records[x, v] = z
            if x == rot:
                diagonal.append(z)
        assert len(records) == 4**n and len(diagonal) == 2**n
        traces[s] = records
        spaces[s] = [directions(tab, diagonal) for tab in tables]
    loads, translated = Counter(), 0
    for s, t in product(traces, repeat=2):
        groups = coset_groups(tables, spaces[t], traces[s])
        load = 0
        for u, v in zip(spaces[s], spaces[t]):
            load += len(u).bit_length() - len(u & v).bit_length()
        loads[load] += 1
        moved = sum(i != j for i, j in zip(moves[s], moves[t]))
        expected = defaultdict(set)
        weights = Counter()
        for x, v in traces[s]:
            noise = x ^ number((v >> j) & 1 for j in moves[s])
            expected[noise, x & noise].add((x, v))
            weights[x, v] = 31**(n - noise.bit_count())
        assert sum(weights.values()) == 64**n
        if s == t:
            assert {frozenset(g) for g in groups} == {frozenset(g) for g in expected.values()}
        # Compute the splitting of each s-coset under the t-quotient.
        split = Counter()
        for group in groups:
            seen = set()
            by_noise = defaultdict(list)
            for x, v in group:
                noise = x ^ number((v >> j) & 1 for j in moves[s])
                by_noise[noise].append(x)
                seen.add((noise, x & noise))
            split.update(seen)
            for i in range(n):
                assert len({((x >> i) & 1, (v >> moves[t][i]) & 1)
                            for x, v in group}) <= 2
            for vs in by_noise.values():
                assert len(vs)**2 <= 1 << (2*n - moved)
            for one, other in combinations(group, 2):
                ext = {k: u ^ traces[s][other][k] ^ traces[t][0, 0][k]
                       for k, u in traces[s][one].items()}
                assert all(tuple(ext[k] for k in cols) in rows for cols, rows in tables)
                assert read(ext, c) == t
                assert ext == traces[t][one[0] ^ other[0], one[1] ^ other[1]]
                translated += 1
        assert max(split.values()) <= 1 << load
    print("nonlinear", "parities" if reuse else "shifts",
          "traces", sum(map(len, traces.values())), "glued", translated, "loads", dict(loads))


def hostile():
    # All anchors of the local AND graph and every subset of data pairs.
    rows = list(cube(2))
    for anchor in rows:
        for mask in range(16):
            sub = [u for j, u in enumerate(rows) if (mask >> j) & 1]
            if all((anchor[0] ^ x ^ r) * (anchor[1] ^ y ^ s)
                   == (anchor[0]*anchor[1] ^ x*y ^ r*s)
                   for (x, y), (r, s) in combinations(sub, 2)):
                assert len(sub) <= 2
    # One linear-size controller with repeated changes at every level.
    for d in range(1, 8):
        n = 2 << d
        net, a, b, c, y = coded(n, True)
        assert check_wires(net, a+b+c+y) <= 100*n
        for s in range(1 << d):
            values = [0]
            for digit in bits(s, d):
                values += [v ^ digit for v in values]
            assert values == [(j & s).bit_count() % 2 for j in range(1 << d)]
            for j in range(d):
                t = s ^ (1 << j)
                assert 2*sum(v != ((i & t).bit_count() % 2)
                             for i, v in enumerate(values)) == n//2
    # log-free h(1/32) + 1/32 < 1/4 by raising to the 32nd power.
    assert 32**32 * 2 < 2**8 * 31**31
    print("all AND anchors, reused selector loads through", n, "data positions")



def lifted_equation():
    # A shared nonlinear DAG with multiple uses of both the guesses
    # and the input. First construct its clauses by enumerating false rows.
    dag = [("u", "a", "b", lambda a, b: a ^ b),
           ("v", "u", "c", lambda a, b: a | b),
           ("w", "v", "b", lambda a, b: a & b),
           ("e", "w", "u", lambda a, b: a | b)]
    clauses = []
    for z, x, y, op in dag:
        for row in cube(3):
            if row[2] != op(*row[:2]):
                clauses.append(tuple(zip((x, y, z), row)))
    clauses.append((("e", 0),))
    selectors = [("u", F(2, 3)), ("w", F(4, 7)), ("u", F(3, 4)), ("a", F(5, 3))]
    uses = defaultdict(list)
    lifted = []
    for i, clause in enumerate(clauses):
        cols = []
        for j, (name, _) in enumerate(clause):
            k = ("occ", i, j)
            uses[name].append(k)
            cols.append(k)
        bad = tuple(b for _, b in clause)
        lifted.append(relation(cols, lambda *r: r != bad))
    for i, (name, value) in enumerate(selectors):
        k = ("lambda", i)
        uses[name].append(k)
        lifted.append(((k,), {(0,): 1, (1,): value}))
    for name, cols in uses.items():
        if name in "abc":
            cols.append(name)
        if len(cols) > 1:
            for a, b in zip(cols, cols[1:] + cols[:1]):
                lifted.append(relation((a, b), lambda x, y: x <= y))
    occurrences = Counter(k for cols, _ in lifted for k in cols)
    assert max(occurrences.values()) == 3
    for row in cube(3):
        original = dict(zip("abc", row))
        ext = list(solve(lifted, original))
        res = original.copy()
        for z, x, y, op in dag:
            res[z] = op(res[x], res[y])
        value = prod(w for k, w in selectors if res[k])
        assert len(ext) == res["e"] and sum(w for _, w in ext) == value * res["e"]
        for a, _ in ext:
            assert all(a[k] == res[name] for name, cols in uses.items() for k in cols)
    print("read-three weighted lift", len(lifted), "constraints")


def group_tests():
    # Split each line into two unequal profiles whose
    # sum is periodic. No constituent needs to have any period.
    for p in (3, 5, 7):
        points = list(product(range(p), repeat=2))
        profiles = []
        for d in range(p + 1):
            f = {u: F(int(bool(normal(d, p, *u))), p) for u in points}
            one = {u: v * F(1 + ((u[0]+2*u[1]+d) % 3), 4) for u, v in f.items()}
            other = {u: v - one[u] for u, v in f.items()}
            profiles.append((one, other))
        assert any(all(any(c[x, y] != c[(x+a) % p, (y+b) % p] for x, y in points)
                       for a, b in points if a or b) for group in profiles for c in group)
        for pt in points:
            assert sum(c[pt] for group in profiles for c in group) == int(any(pt))
        for k, group in enumerate(profiles):
            sums = [sum(c[x, y] for y in range(p) for c in group) for x in BITS]
            assert sums[1] - sums[0] == int(k == p)
        # The exceptional group can even be identified by a single
        # disabled enable, despite the aperiodic refinements.
        assert sum(c[1, 0] for g in profiles for c in g if not c[0, 1]) == F(1, p)
    print("aperiodic split profiles through", p)


def repair_tests():
    # A deterministic record of all x,y has rank-one summands. Relaxing
    # a block to all ones changes at most w stored bits. Count actual
    # antecedents and compare with the ball bound for each partial hub.
    w, b = 2, 2
    n = w * b
    enabled = [x + (y << n) for x, y in product(range(1 << n), repeat=2) if x & y]
    for subset in range(1 << (2*b)):
        mask = sum(((1 << w) - 1) << (w * i) for i in range(2*b) if subset >> i & 1)
        images = Counter()
        for z in enabled:
            t = z | mask
            assert (t ^ z).bit_count() <= w * subset.bit_count()
            assert (t & (t >> n)) & ((1 << n) - 1)
            images[t] += 1
        assert max(images.values()) <= sum(comb(2*n, j)
                                           for j in range(w * subset.bit_count()+1))
    # A trace constant on all completions of a chosen intersection
    # survives every enlargement, but fails exact normalization.
    assert len(images) == 1 and sum(images.values()) == 4**n - 3**n
    for x, y in product(range(1 << n), repeat=2):
        active = x & y
        for block in range(b):
            change = ((1 << w)-1) << (w * block)
            assert active & ~((x | change) & y) == 0
            assert active & ~(x & (y | change)) == 0
    print("partial hub masks", 1 << (2*b), "terminal records", sum(images.values()))



def weighted_clauses(values):
    # Make a flag for each supported assignment by two binary gates
    # encoded by the clauses excluding their incorrect triples.
    tables, factors = [], {}
    uses = defaultdict(list)
    for i in range(3):
        uses[i] = [i]

    def forbid(names, bad):
        ports = [("lit", len(tables), j) for j in range(3)]
        tables.append(relation(ports, lambda *row: row != bad))
        for k, v in zip(names, ports):
            uses[k].append(v)

    for row in cube(3):
        if row not in values:
            forbid((0, 1, 2), row)
            continue
        u, v = ("prefix", row), ("flag", row)
        for a, b, c in cube(3):
            if c != int((a, b) == row[:2]):
                forbid((0, 1, u), (a, b, c))
            if c != (a & (b == row[2])):
                forbid((u, 2, v), (a, b, c))
        factors[v] = values[row]
    for j, ports in uses.items():
        assert len(ports) >= 3
        cycle = [("ring", j, i) for i in range(len(ports))]
        for i, port in enumerate(ports):
            cols, rows = relation((cycle[i-1], port, cycle[i]), lambda a, b, c: a <= b <= c)
            if not i and j in factors:
                rows[1, 1, 1] = factors[j]
            tables.append((cols, rows))
    return tables


def weighted_checks():
    total = 0
    # Every tuple receives different rational weights. Include XOR, AND,
    # their complements, empty, full and every singleton support.
    xor = sum(1 << number(r) for r in cube(3) if sum(r) % 2 == 0)
    mul = sum(1 << number(r) for r in cube(3) if r[0] * r[1] == r[2])
    masks = [0, 255, xor, xor ^ 255, mul, mul ^ 255] + [1 << i for i in range(8)]
    for mask in masks:
        values = {r: F(2*number(r)+1, 11) for r in cube(3) if mask >> number(r) & 1}
        tables = weighted_clauses(values)
        check_wires(tables, range(3))
        assert all((horn(t) or dual(t)) and not affine(t) for _, t in tables)
        for row in cube(3):
            live = [q for _, q in solve(tables, dict(enumerate(row)))]
            assert live == ([values[row]] if row in values else [])
            total += 1
    print("weighted clause-cycle boundary tests", total)


def power_tests():
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        moments = [sum(pow(x, j, p) for x in range(p)) % p for j in range(p*2)]
        for i, j in product(range(2*p), repeat=2):
            if i + j < 2*(p-1):
                assert moments[i] * moments[j] % p == 0
        assert moments[p-1]**2 % p == 1
        for x, y in product(range(p), repeat=2):
            a, b = pow(x, p-1, p), pow(y, p-1, p)
            assert (a + b - a*b) % p == int(bool(x or y))
    print("power-sum degree obstruction through", p)


def permuted_inner_product():
    for n in (2, 4):
        tables, a, b, c, y = coded(n)
        # Attach the actual parity tree to the unpinned product outputs.
        prev = y[0]
        for j, bit in enumerate(y[1:]):
            out = ("acc", j)
            tables.append(relation((prev, bit, out), lambda x, v, z: x ^ v == z))
            prev = out
        check_wires(tables, a + b + c + [prev])
        reached = set()
        for z, mass0 in solve(tables, {}):
            s = number(z[k] for k in c)
            key = s, tuple(z[k] for k in a + b)
            assert key not in reached and mass0 == 1
            reached.add(key)
            assert z[prev] == sum(z[a[i]] * z[b[(i+s) % n]] for i in range(n)) % 2
            if all(z[k] == 1 for k in a):
                assert all(z[y[i]] == z[b[(i+s) % n]] for i in range(n))
        assert len(reached) == n * 4**n
    print("wired permuted inner products through", len(reached))

if __name__ == "__main__":
    weighted_checks()
    power_tests()
    permuted_inner_product()
    lifted_equation()
    group_tests()
    repair_tests()
    mod_cnf_checks()
    plane_checks()
    line_filter()
    massive()
    packed_checks()
    catalogue()
    shattering()
    routing_masks(False)
    routing_masks(True)
    nonlinear(False)
    nonlinear(True)
    hostile()
    print("Seam 32B OK")
