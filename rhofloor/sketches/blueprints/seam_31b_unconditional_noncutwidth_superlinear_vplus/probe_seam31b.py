"""Finite checks for Seam 31B. Run with Python 3 and assertions enabled."""

if not __debug__:
    raise RuntimeError("Seam 31B requires assertions")

from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod


def bits(x, n):
    return tuple((x >> j) & 1 for j in range(n))


def word(xs):
    return sum(bit << j for j, bit in enumerate(xs))


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def parity(x):
    return x.bit_count() % 2


def rot(x, s, n):
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def unit(rows):
    return {tuple(row): Q(1) for row in rows}


COPY = unit([(0, 0, 0), (1, 1, 1)])
EQUAL = unit([(0, 0), (1, 1)])
XOR = unit((a, b, a ^ b) for a, b in product(range(2), repeat=2))
AND = unit((a, b, a & b) for a, b in product(range(2), repeat=2))
INV = unit([(0, 1), (1, 0)])


class Network:
    """Indexed tables. Exterior indices occur once and internal ones twice."""

    def __init__(self):
        self.tables = []
        self.names = []

    def wire(self, name=None):
        self.names.append(name)
        return len(self.names) - 1

    def put(self, table, ports):
        assert 1 <= len(ports) <= 3 and len(set(ports)) == len(ports)
        assert table and all(len(row) == len(ports) and set(row) <= {0, 1}
                             and a > 0 for row, a in table.items())
        self.tables.append((tuple(ports), table))

    def check(self):
        endpoints = [[] for _ in self.names]
        for v, (ports, _) in enumerate(self.tables):
            for e in ports:
                endpoints[e].append(v)
        self.ext = {}
        for e, name in enumerate(self.names):
            if name is not None:
                assert name not in self.ext and len(endpoints[e]) == 1
                self.ext[name] = e
                endpoints[e].append(len(self.tables) + len(self.ext))
            else:
                assert len(endpoints[e]) == 2
        self.ends = endpoints
        return self

    def solve(self, pins):
        """Exhaust the join by unit propagation and disjoint binary branches."""
        def extend(x):
            pending = list(range(len(self.tables)))
            while pending:
                changed = False
                new = []
                for v in pending:
                    ports, table = self.tables[v]
                    rows = [r for r in table if all(x[e] in (-1, b)
                                                    for e, b in zip(ports, r))]
                    if not rows:
                        return
                    if len(rows) > 1:
                        new.append(v)
                    for j, e in enumerate(ports):
                        if x[e] == -1 and all(r[j] == rows[0][j] for r in rows):
                            x[e] = rows[0][j]
                            changed = True
                if not changed:
                    break
                pending = new
            if -1 in x:
                e = x.index(-1)
                for b in range(2):
                    y = x.copy()
                    y[e] = b
                    yield from extend(y)
            else:
                values = tuple(table[tuple(x[e] for e in ports)]
                               for ports, table in self.tables)
                yield tuple(x), values
        start = [-1] * len(self.names)
        for name, b in pins.items():
            start[self.ext[name]] = b
        yield from extend(start)

    def distances(self, name):
        adj = defaultdict(list)
        for u, v in self.ends:
            adj[u].append(v)
            adj[v].append(u)
        a = self.ends[self.ext[name]][1]
        dist = {a: 0}
        queue = deque([a])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return {label: dist[self.ends[e][1]] for label, e in self.ext.items()}

    def changed(self, trace, other):
        return {e for e, (a, b) in enumerate(zip(trace, other)) if a != b}

    def component(self, edges, name):
        a = self.ends[self.ext[name]][1]
        seen = {a}
        adj = defaultdict(list)
        for e in edges:
            u, v = self.ends[e]
            adj[u].append(v)
            adj[v].append(u)
        queue = deque([a])
        while queue:
            for v in adj[queue.popleft()]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        return {label for label, e in self.ext.items() if self.ends[e][1] in seen}


class Builder:
    """Use explicit equality trees, including at shared control wires."""

    def __init__(self):
        self.g = Network()
        self.uses = {}

    def signal(self, name=None):
        v = self.g.wire(name)
        self.uses[v] = []
        return v

    def read(self, a):
        v = self.g.wire()
        self.uses[a].append(v)
        return v

    def gate(self, table, *args):
        w = self.signal()
        self.g.put(table, [self.read(a) for a in args] + [w])
        return w

    def output(self, a, name):
        self.g.put(EQUAL, [self.read(a), self.g.wire(name)])

    def finish(self):
        for a, uses in self.uses.items():
            assert uses
            while len(uses) > 1:
                v = self.g.wire()
                self.g.put(COPY, [a, uses.pop(), v])
                a = v
            self.g.put(EQUAL, [a, uses[0]])
        return self.g.check()


def shift(n, stages):
    b = Builder()
    x = [b.signal(("x", i)) for i in range(n)]
    for j in range(stages):
        c = b.signal(("s", j))
        d = 1 << j
        if 2 * d == n:
            # One parity bottleneck per pair, crossed side information.
            off = b.gate(INV, c)
            out = [None] * n
            for i in range(d):
                h = b.gate(AND, b.gate(XOR, x[i], x[i + d]), off)
                out[i] = b.gate(XOR, h, x[i + d])
                out[i + d] = b.gate(XOR, h, x[i])
            x = out
        else:
            out = []
            for i in range(n):
                h = b.gate(XOR, x[i], x[(i - d) % n])
                out.append(b.gate(XOR, x[i], b.gate(AND, c, h)))
            x = out
    for i, a in enumerate(x):
        b.output(a, ("y", i))
    return b.finish()


def all_shifts(n, stages):
    g = shift(n, stages)
    bank = []
    for s in range(1 << stages):
        pins = {("s", j): b for j, b in enumerate(bits(s, stages))}
        traces = []
        for x in range(1 << n):
            pins.update({("x", i): b for i, b in enumerate(bits(x, n))})
            paths = list(g.solve(pins))
            assert len(paths) == 1
            trace, weights = paths[0]
            assert prod(weights) == 1
            assert word(trace[g.ext["y", i]] for i in range(n)) == rot(x, s, n)
            traces.append(trace)
        bank.append(traces)
    print("unit shift", n, "selectors", len(bank), "volume", len(g.names) + len(g.tables),
          "extensions", sum(map(len, bank)))
    return g, bank


def butterfly():
    edges = {"AC", "BC", "CD", "DE", "DF", "AF", "BE"}

    def paths(a, b):
        if a == b:
            yield a
        for u, v in sorted(edges):
            if u == a:
                for tail in paths(v, b):
                    yield a + tail
    for u, v in ("AE", "BF"):
        found = list(paths(u, v))
        assert found and all("CD" in path for path in found)
    loads = Counter()
    for pair, twins in (("AE", ("ACBE", "AFDE")), ("BF", ("BCAF", "BEDF"))):
        for path in twins:
            assert path[0] + path[-1] == pair
            for a, b in zip(path, path[1:]):
                e = a + b if a + b in edges else b + a
                assert e in edges
                loads[e] += Q(1, 2)
    assert max(loads.values()) <= 1 and not loads["CD"]
    print("butterfly directed common neck, undirected fractional peak", max(loads.values()))


def sparse_changes(g, bank):
    """Resample exactly three positions preserving global parity, at n=8."""
    n = len(bank)
    ds = [g.distances(("x", i)) for i in range(n)]
    lower = observed = cert_upper = trials = 0
    m = 3
    for s, traces in enumerate(bank):
        base = traces[0]
        # Independently recover the affine wire expressions at this setting.
        masks = [word(traces[1 << i][e] ^ a for i in range(n))
                 for e, a in enumerate(base)]
        for x, t in enumerate(traces):
            assert all(a ^ parity(mask & x) == b for a, b, mask in zip(base, t, masks))
            diff = g.changed(base, t)
            for i in range(n):
                if x >> i & 1:
                    assert ("y", (i + s) % n) in g.component(diff, ("x", i))
        certs = [a if 2 * a.bit_count() <= n else a ^ ((1 << n) - 1) for a in masks]
        for choice in combinations(range(n), m):
            I = sum(1 << i for i in choice)
            radii = {i: min(ds[i]["y", (i + s) % n],
                            min(ds[i]["x", j] // 2 for j in choice if j != i))
                     for i in choice}
            for delta in subsets(I):
                if parity(delta):
                    continue
                diff = g.changed(base, traces[delta])
                bill = sum(r for i, r in radii.items() if delta >> i & 1)
                assert bill <= len(diff)
                assert all(certs[e] & I for e in diff)
                lower += bill
                observed += len(diff)
                cert_upper += sum((I & a).bit_count() for a in certs)
                trials += 1
    assert 0 < lower <= observed <= cert_upper
    print("parity conditioned mean distance / changes / certificates",
          *(Q(value, trials) for value in (lower, observed, cert_upper)))
    assert 16**16 < (1 << 8) * 15**15  # h(1/16) < 1/2
    for m in range(2, 11):
        # Every even perturbation is invisible to an all-bit parity trunk.
        counts = Counter()
        for x in range(1 << m):
            for i in range(m):
                counts[parity(x) ^ parity(x ^ (1 << i))] += 1
        assert counts[1] == m << m
        assert all(parity(x) == parity(x ^ 3) for x in range(1 << m))


def gluing_triangle():
    equal = {(0, 0), (1, 1)}
    unequal = {(0, 1), (1, 0)}
    rows = list(product(range(2), repeat=3))
    checks = [{r for r in rows if (r[i], r[(i + 1) % 3]) in rel}
              for i, rel in enumerate([equal, equal, unequal])]
    assert all(len(a & b) == 2 for a, b in combinations(checks, 2))
    assert not set.intersection(*checks)
    hole = set(rows) - {(0, 0, 0)}
    for i, j in combinations(range(3), 2):
        assert len({(a[i], a[j]) for a in hole}) == 4
    assert any(tuple(x ^ y ^ z for x, y, z in zip(a, b, c)) not in hole
               for a, b, c in combinations(hole, 3))
    # One equality wire per left-right pair in a hierarchy with shores at the root.
    n = 16
    old, fresh = [], []
    for depth in range(1, 6):
        width = (2 * n) >> depth
        old.append(sum(i // width != (n + i) // width for i in range(n)))
        fresh.append(sum(i // width != (n + i) // width
                         and i // (2 * width) == (n + i) // (2 * width)
                         for i in range(n)))
    assert sum(fresh) == n and sum(old) == 5 * n
    print("triangle empty, hierarchy boundaries / first splits", old, fresh)


def dim(space):
    assert 0 in space and all(x ^ y in space for x in space for y in space)
    return len(space).bit_length() - 1


def charts(g, bank):
    """Full local affine slices and all ordered pairs of selectors."""
    n = len(bank)
    rows, spaces = [], []
    for traces in bank:
        view = [tuple(word(x[e] for e in ports) for x in traces) for ports, _ in g.tables]
        rows.append(view)
        spaces.append([{r ^ local[0] for r in local} for local in view])
    for ss in spaces:
        for space in ss:
            dim(space)
    counts, tariffs = Counter(), Counter()
    for s, t in product(range(n), repeat=2):
        if s == t:
            continue
        defect = n - gcd(n, s - t)
        bill = 0
        tags = [0] * (1 << n)
        for v, (u, w) in enumerate(zip(spaces[s], spaces[t])):
            l = dim(u) - dim(u & w)
            if l:
                bill += l
                ids = {a: min(a ^ b for b in w) for a in set(rows[s][v])}
                for x, a in enumerate(rows[s][v]):
                    tags[x] = (tags[x] << 3) | ids[a]
        fibers = defaultdict(list)
        for x, tag in enumerate(tags):
            fibers[tag].append(x)
        assert len(fibers) >= 1 << defect and bill >= defect
        syndromes = set()
        for group in fibers.values():
            a = group[0]
            syndromes.add(rot(a, s, n) ^ rot(a, t, n))
            for b in group:
                # Actual row-wise three-trace translation at anchor zero of t.
                assert rot(a ^ b, s, n) == rot(a ^ b, t, n)
                for v, (_, table) in enumerate(g.tables):
                    z = rows[s][v][a] ^ rows[s][v][b] ^ rows[t][v][0]
                    assert bits(z, len(next(iter(table)))) in table
        assert len(syndromes) == 1 << defect
        counts[defect] += 1
        if not ((s ^ t) & ((s ^ t) - 1)):
            tariffs[bill] += 1
    print("three-trace ranks", sorted(counts.items()), "cube tariffs", sorted(tariffs.items()))


def f4_program():
    # Multiplication by w where w^2=w+1, on coordinates 1,w.
    def scale(k, x):
        for _ in range(k % 3):
            a, b = bits(x, 2)
            x = b | ((a ^ b) << 1)
        return x

    def fft(x, sign):
        current = list(x)
        for axis in range(2):
            out = []
            for j in indices:
                a = []
                for t in range(3):
                    key = list(j)
                    key[axis] = t
                    a.append(scale(sign * j[axis] * t, current[indices.index(tuple(key))]))
                out.append(a[0] ^ a[1] ^ a[2])
            current = out
        return current
    indices = list(product(range(3), repeat=2))
    labels = [tuple(sum(a * b for a, b in zip(s, j)) % 3 for j in indices)
              for s in indices]
    assert {sum(x != y for x, y in zip(l, r)) for l, r in combinations(labels, 2)} == {6}
    graphs = [{x | (scale(k, x) << 2) for x in range(4)} for k in range(3)]
    assert all(dim(a) == 2 and dim(a & b) == 0 for a, b in combinations(graphs, 2))
    for x in range(1 << len(indices)):
        data = bits(x, len(indices))
        encoded = fft(data, 1)
        for s, label in zip(indices, labels):
            shifted = fft([scale(k, a) for k, a in zip(label, encoded)], -1)
            expected = [data[indices.index(tuple((a - b) % 3 for a, b in zip(j, s)))]
                        for j in indices]
            assert expected == shifted
    print("F4 two-axis Fourier shift: 4608 evaluations, pairwise program distance 6")


def code_obstruction():
    """A [7,3,4] code and a pruned set of AND tests. Check all possible anchors."""
    n = 3
    words = [word(parity(i & a) for i in range(1, 8)) for a in range(1 << n)]
    assert len(set(words)) == 8 and min(x.bit_count() for x in words[1:]) == 4
    pairs = list(combinations(range(7), 2))

    def meeting(links):
        return all(any((a >> i & 1 and b >> j & 1) or
                       (a >> j & 1 and b >> i & 1) for i, j in links)
                   for a in range(128) if a.bit_count() >= 2
                   for b in range(128) if b.bit_count() >= 4)
    for link in pairs.copy():
        trial = [p for p in pairs if p != link]
        if meeting(trial):
            pairs = trial
    assert meeting(pairs)
    allowed = set(map(word, AND))
    assert not any(all(z ^ h in allowed for h in (0, a, b, a ^ b))
                   for z in allowed for a, b in combinations(range(1, 8), 2))
    builder = Builder()
    inputs = [builder.signal(("x", i)) for i in range(n)]
    r = builder.signal("r")
    code = []
    for i in range(1, 8):
        parts = [a for j, a in enumerate(inputs) if i >> j & 1]
        acc = parts[0]
        for a in parts[1:]:
            acc = builder.gate(XOR, acc, a)
        code.append(acc)
    # Mask and restore an extra bit using duplicate computation.
    for _ in range(2):
        for i, j in pairs:
            r = builder.gate(XOR, r, builder.gate(AND, code[i], code[j]))
            r = builder.gate(XOR, r, builder.gate(XOR, code[i], code[j]))
    for i, a in enumerate(inputs):
        builder.output(a, ("y", i))
    builder.output(r, "r_out")
    g = builder.finish()
    tested, all_rows = [], []
    for x in range(8):
        pins = {("x", i): b for i, b in enumerate(bits(x, n))}
        for r in range(2):
            ((trace, weights),) = g.solve({**pins, "r": r})
            assert prod(weights) == 1 and trace[g.ext["r_out"]] == r
            assert word(trace[g.ext["y", i]] for i in range(n)) == x
            if not r:
                assert word(trace[e] for e in code) == words[x]
                all_rows.append(trace)
                tested.append([word(trace[e] for e in ports)
                               for ports, table in g.tables if table == AND])
    triples = 0
    for group in combinations(all_rows, 3):
        med = [int(sum(col) >= 2) for col in zip(*group)]
        assert any(tuple(med[e] for e in ports) not in table
                   for ports, table in g.tables if table == XOR)
        triples += 1
    print("majority violations on distinct code triples", triples)
    collisions = 0
    for anchor, rows in enumerate(tested):
        for x, y in combinations(range(8), 2):
            possible = all(z ^ a ^ b in allowed
                           for z, a, b in zip(rows, tested[x], tested[y]))
            assert possible == (anchor in (x, y))
            collisions += possible
    print("code obstruction AND links", len(pairs), "possible anchored collisions", collisions)


def clause_test(m, k):
    """Tseitin CNF of a strict comparator. Low bits are processed first."""
    clauses = []
    last = m

    def fresh():
        nonlocal last
        last += 1
        return last

    acc = fresh()
    clauses.append((-acc,))
    for i in range(m):
        out = fresh()
        a = -(i + 1)
        if k >> i & 1:
            clauses.extend([(-a, out), (-acc, out), (a, acc, -out)])
        else:
            clauses.extend([(a, -out), (acc, -out), (-a, -acc, out)])
        acc = out
    clauses.append((acc,))
    return clauses, last


def models(clauses, n):
    """Count without reading the construction of the CNF."""
    def search(fixed):
        fixed = fixed.copy()
        while True:
            unit_lit = None
            for c in clauses:
                if any(a in fixed for a in c):
                    continue
                open_lits = {a for a in c if -a not in fixed}
                if not open_lits:
                    return
                if len(open_lits) == 1:
                    unit_lit = open_lits.pop()
                    break
            if unit_lit is None:
                break
            fixed.add(unit_lit)
        if len(fixed) == n:
            yield word(i in fixed for i in range(1, n + 1))
            return
        j = next(i for i in range(1, n + 1) if i not in fixed and -i not in fixed)
        for lit in (j, -j):
            yield from search(fixed | {lit})
    yield from search(set())


def primes_to(u):
    return [p for p in range(2, u + 1) if all(p % d for d in range(2, p) if d * d <= p)]


def val(p, x):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def rank(mat):
    rows = [[Q(x) for x in row] for row in mat]
    r = 0
    for j in range(len(mat[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        pivot = rows[r][j]
        rows[r] = [x / pivot for x in rows[r]]
        for i in range(r + 1, len(rows)):
            c = rows[i][j]
            rows[i] = [a - c * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def sat_family():
    m = 7
    N = 1 << m
    primes = primes_to(N - 1)
    exact, biased = [], []
    for k in range(N):
        clauses, last = clause_test(m, k)
        assert last == 2 * m + 1 and len(clauses) == 3 * m + 2
        sols = list(models(clauses, last))
        branch = Counter(x % N for x in sols)
        assert branch == Counter(range(k))
        if not k:
            continue
        width = (k - 1).bit_length()
        atoms = Counter(a if a < k else a - k for a in range(1 << width))
        assert set(atoms) == set(branch)
        probs = {a: Q(t, 1 << width) for a, t in atoms.items()}
        assert sum(probs.values()) == 1 and max(probs.values()) <= 2 * min(probs.values())
        # Arbitrarily accurate dyadic sampler with more random bits.
        fine = Counter(a % k for a in range(1 << (m + 4)))
        assert max(abs(Q(k * fine[a], 1 << (m + 4)) - 1) for a in branch) < Q(1, 16)
        if k in primes:
            # A single marginal for an arbitrary proper, nonempty witness subset.
            d = (k + 1) // 2
            exact.append([val(p, d) - val(p, k) for p in primes])
            b = probs[0]
            biased.append([val(p, b.numerator) - val(p, b.denominator) for p in primes])
    assert rank(exact) == len(primes) and rank(biased) == 1
    for l in range(3, 11):
        u = (1 << l) - 2
        pp = primes_to(u)
        center = comb(u, u // 2)
        assert prod(p ** val(p, center) for p in pp) == center
        assert (1 << u) <= (u + 1) * center
        assert all(p ** val(p, center) <= u for p in pp)
    print("CNF comparator instances", N, "ranks exact/biased", rank(exact), rank(biased))


def forest_cnf(m, k):
    """Ideals of an implication forest. Pad to fixed counts of variables and clauses."""
    assert 1 <= k < 1 << m
    cap = 2 * m
    roots = []
    clauses = []
    v = 0
    for bit in bin(k)[3:]:
        v += 1
        roots.append(v)
        if bit == "1":
            v += 1
            clauses.extend([(-v, leaf) for leaf in roots])
            roots = [v]
    clauses.extend([(-j,) for j in range(v + 1, cap + 1)])
    assert 0 < len(clauses) <= cap
    clauses += [clauses[-1]] * (cap - len(clauses))
    return [c + (c[-1],) * (3 - len(c)) for c in clauses]


def read_forest(clauses, cap):
    """Recover a mixed radix ordering from the padded instances alone."""
    child = {v: [] for v in range(1, cap + 1)}
    roots = set(child)
    for a, b, c in sorted(set(clauses)):
        assert a < 0 and b == c
        if a == b:
            roots.remove(-a)
        else:
            assert 0 < b < -a
            child[-a].append(b)
            roots.remove(b)
    counts, full = {}, {}
    for v in child:
        counts[v] = 1 + prod(counts[u] for u in child[v])
        full[v] = (1 << (v - 1)) | sum(full[u] for u in child[v])

    def unrank(forest, j):
        x = 0
        for v in forest:
            j, r = divmod(j, counts[v])
            x |= full[v] if r == counts[v] - 1 else unrank(child[v], r)
        assert j == 0
        return x
    size = prod(counts[v] for v in roots)
    return [unrank(sorted(roots), j) for j in range(size)]


def forest_check():
    m = 7
    cap = 2 * m
    for k in range(1, 1 << m):
        clauses = forest_cnf(m, k)
        assert len(clauses) == cap and all(len(c) == 3 for c in clauses)
        sat = set(models(clauses, cap))
        assert len(sat) == k and 0 in sat
        order = read_forest(clauses, cap)
        assert len(order) == k and set(order) == sat
        z = 1 << (k - 1).bit_length()
        mass = {x: Q(1 + int(i + k < z), z) for i, x in enumerate(order)}
        assert sum(mass.values()) == 1
        assert max(mass.values()) <= 2 * min(mass.values())
        fine = Counter(order[i % k] for i in range(1 << (m + 4)))
        assert set(fine) == sat
        assert all(abs(Q(fine[x] * k, 1 << (m + 4)) - 1) < Q(1, 16) for x in sat)
        seen, pending = {0}, [0]
        incoming, biased = Counter(), Counter()
        while pending:
            x = pending.pop()
            for i in range(cap):
                y = x ^ (1 << i)
                if y not in sat:
                    y = x
                incoming[y] += 1
                biased[y] += mass[x] / cap
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
        assert sat == seen and all(incoming[y] == cap for y in sat)
        assert (dict(biased) == mass) == (k == z)
        if k < 25:
            lap = [[sum((x ^ (1 << i)) in sat for i in range(cap)) if x == y
                    else -int((x ^ y).bit_count() == 1) for y in sorted(sat)]
                   for x in sorted(sat)]
            assert rank(lap) == k - 1
    print("connected 3-CNF witness graphs", (1 << m) - 1, "stationary nullities checked to 24")


def positive_sampler():
    """Explicit lookup weights, plus nontrivial conditionally independent hidden pairs."""
    m = 3
    b = Builder()
    ks = [b.signal(("k", i)) for i in range(m)]
    ws = [b.signal() for _ in range(m)]
    # The witness signals get unary free input factors.
    for a in ws:
        b.g.put(unit([(0,), (1,)]), [a])
    less = b.signal()
    b.g.put(unit([(0,)]), [less])
    for u, v in zip(ks, ws):
        # Update lower-bit comparison exactly when the new bits are equal.
        both = b.gate(AND, u, b.gate(INV, v))
        same = b.gate(INV, b.gate(XOR, u, v))
        less = b.gate(XOR, both, b.gate(AND, same, less))
    b.g.put(unit([(1,)]), [b.read(less)])
    for k in range(2, 1 << m):
        match = [u if flag else b.gate(INV, u) for flag, u in zip(bits(k, m), ks)]
        pred = b.gate(AND, b.gate(AND, *match[:2]), match[2])
        b.g.put({(0,): Q(1), (1,): Q(1, k)}, [b.read(pred)])
    for i, a in enumerate(ws):
        h = b.g.wire()
        p = b.g.wire()
        b.g.put({(v, bit): Q(1 + i + v if bit else 1, 2 + i + v)
                 for v, bit in product(range(2), repeat=2)}, [b.read(a), h])
        b.g.put({(v, bit): Q(2 + v if bit else 1, 3 + v)
                 for v, bit in product(range(2), repeat=2)}, [h, p])
        b.g.put(unit([(0,), (1,)]), [p])
    return b.finish(), ws


def residual_factors(g, paths):
    fixed = {e: col[0] for e, col in enumerate(zip(*(trace for trace, _ in paths)))
             if len(set(col)) == 1}
    adj = [set() for _ in g.tables]
    for e, (v, w) in enumerate(g.ends):
        if e not in fixed:
            adj[v].add(w)
            adj[w].add(v)
    remaining = set(range(len(adj)))
    total = 1
    scalars = {}
    widths = []
    while remaining:
        component = {remaining.pop()}
        stack = list(component)
        while stack:
            v = stack.pop()
            for w in adj[v] & remaining:
                remaining.remove(w)
                component.add(w)
                stack.append(w)
        ports = {e for v in component for e in g.tables[v][0]}
        unknown = sorted(ports - fixed.keys())
        value = 0
        for state in product(range(2), repeat=len(unknown)):
            trial = fixed | dict(zip(unknown, state))
            value += prod(g.tables[v][1].get(tuple(trial[e] for e in g.tables[v][0]), 0)
                          for v in component)
        key = tuple(sorted(component)), tuple(sorted((e, fixed[e]) for e in ports & fixed.keys()))
        scalars[key] = value
        widths.append(len(component))
        total *= value
    return scalars, total, widths


def positive_check():
    g, ws = positive_sampler()
    pricebook = {}
    for k in range(8):
        paths = list(g.solve({("k", j): bit for j, bit in enumerate(bits(k, 3))}))
        assert sum(prod(factors) for _, factors in paths) == int(k != 0)
        groups = defaultdict(list)
        for trace, factors in paths:
            groups[word(trace[e] for e in ws)].append((trace, factors))
        assert set(groups) == set(range(k))
        for group in groups.values():
            assert len(group) == 64 and len({prod(f) for _, f in group}) > 1
            scalars, total, widths = residual_factors(g, group)
            assert max(widths) == 3 and widths.count(3) == 3
            assert total == Q(1, k) == sum(prod(f) for _, f in group)
            for key, cost in scalars.items():
                assert pricebook.setdefault(key, cost) == cost
    print("exact positive sampler fiber size 64, residual size 3, scalar keys", len(pricebook))


def isolation():
    m = 3
    hist = {}
    for j in range(1, m + 2):
        q = 1 << j
        masks = Counter()
        # One affine output coordinate per four-bit row.
        for rows in product(range(1 << (m + 1)), repeat=j):
            bucket = sum(1 << x for x in range(1 << m)
                         if all(not parity(a & ((1 << m) | x)) for a in rows))
            masks[bucket] += 1
        total = sum(masks.values())
        for x, y in combinations(range(1 << m), 2):
            both = (1 << x) | (1 << y)
            assert q * q * sum(v for a, v in masks.items() if a & both == both) == total
        hist[j] = masks
    least = Q(1)
    for S in range(1, 1 << (1 << m)):
        j = 1 + (S.bit_count() - 1).bit_length()
        counts = Counter()
        for a, v in hist[j].items():
            counts[(S & a).bit_count()] += v
        prob = Q(counts[1], sum(counts.values()))
        least = min(least, prob)
        assert prob >= Q(1, 8) and counts[0] > 0
    # A complete list of affine buckets with simultaneous misses, hits and collisions.
    tests = [sum(1 << x for x in range(8) if x % 4 == t) for t in range(4)]
    tests += [1 << x for x in range(8)]
    assert all(t in hist[2] for t in tests[:4]) and all(t in hist[3] for t in tests[4:])
    collisions = 0
    for S in range(256):
        hits = [(S & t).bit_count() for t in tests]
        assert 1 - prod(1 - c for c in hits) == int(S != 0)
        if {0, 1, 2} <= set(hits):
            collisions += 1
            assert sum(hits) > 1
    assert collisions > 0
    # A nonnegative polynomial on two counts vanishing at zero that is 1
    # on the axes must be >=2 on (1,1). Check the disjoint supports directly.
    powers = [(i, j) for i in range(7) for j in range(7) if i + j]
    supports = [{(i, j) for i, j in powers if a**i * b**j}
                for a, b in [(1, 0), (0, 1), (1, 1)]]
    assert not (supports[0] & supports[1]) and supports[0] | supports[1] <= supports[2]
    print("affine isolation minimum", least, "mixed lists", collisions)


def spectral_check():
    # Exact Boolean energy of resampling two out of three coordinates.
    n, m = 3, 2
    cube = range(1 << n)
    trials = list(combinations(range(n), m))
    strict = 0
    for table in range(1 << len(cube)):
        f = bits(table, len(cube))
        spectrum = [Q(sum((-1)**(f[x] ^ parity(a & x)) for x in cube), len(cube))
                    for a in cube]
        actual = conditional = 0
        for choice in trials:
            I = sum(1 << i for i in choice)
            for x in cube:
                for d in subsets(I):
                    if f[x] != f[x ^ d]:
                        actual += 1
                        if not parity(d):
                            conditional += 2
        predicted = sum(c*c*(1-Q(comb(n-a.bit_count(), m), len(trials)))
                        for a, c in enumerate(spectrum)) / 2
        assert conditional <= actual
        strict += conditional < actual
        assert predicted == Q(actual, len(trials)*len(cube)*(1 << m))
    assert strict > 0
    print("Boolean spectra checked 256, strict conditioning gains", strict)


def conditional_prices():
    pp = primes_to(63)
    ratios, rows = [], []
    for p in pp:
        # A path can lose p from its denominator. Some path must retain p.
        coins = [Q(p, p + 2), Q(1, p + 2), Q(1, p + 2)]
        assert sum(coins) == 1
        vals = [c / p for c in coins]
        assert vals[0].denominator % p or p == 2
        choose = next(z for z in vals if z.denominator % p == 0)
        ratios.append(choose)
        rows.append([val(q, choose.numerator) - val(q, choose.denominator) for q in pp])
    # Force a dependency by making two normalizations share the same denominator.
    rows[0] = rows[1] = [val(p, 1) - val(p, 6) for p in pp]
    ratios[:2] = [Q(1, 6)] * 2
    assert all(z.denominator % p == 0 for p, z in zip(pp, ratios))
    base = []
    used = set()
    for row in rows:
        if rank(base + [row]) > len(base):
            base.append(row)
            used |= {p for p, a in zip(pp, row) if a}
    assert len(base) < len(rows) and used == set(pp)
    print("conditional prime coverage", len(used), "valuation basis", len(base))


def implications(rows, n):
    """Pairwise projection closure, encoded as implications including units."""
    clauses = []
    for u in range(n):
        for v in range(u, n):
            for a, b in product(range(2), repeat=2):
                if not any(x[u] == a and x[v] == b for x in rows):
                    clauses += [((u, a), (v, 1 - b)), ((v, b), (u, 1 - a))]
    return clauses


def extend_pins(clauses, pins, baseline):
    seen = set(pins)
    while True:
        new = seen | {q for p, q in clauses if p in seen}
        if new == seen:
            break
        seen = new
    assert not any((i, 1 - b) in seen for i, b in seen)
    result = list(baseline)
    for i, b in seen:
        result[i] = b
    return tuple(result)


def bijunctive_check():
    cube = list(product(range(2), repeat=3))
    yes = trials = 0
    for mask in range(1, 256):
        rows = {x for i, x in enumerate(cube) if (mask >> i) & 1}
        clauses = implications(rows, 3)
        closure = {x for x in cube if all(x[i] != a or x[j] == b
                                         for (i, a), (j, b) in clauses)}
        if closure != rows:
            continue
        yes += 1
        for state in product((-1, 0, 1), repeat=3):
            pins = [(i, a) for i, a in enumerate(state) if a >= 0]
            allowed = {x for x in rows if all(x[i] == a for i, a in pins)}
            if allowed:
                for baseline in sorted(rows):
                    result = extend_pins(clauses, pins, baseline)
                    assert result in allowed
                    trials += 1
    assert 0 < yes < 255
    for k in range(1, 12):
        inspected = sum(next((i + 1 for i, a in enumerate(bits(x, k)) if a), k)
                        for x in range(1 << k))
        assert inspected < 2 << k
    print("bijunctive ternary supports", yes, "legal extensions tested", trials)


def pin_paths(g, pins, traces, n, s):
    """Extract literal paths from each feasible cell, including unit pins."""
    adj = defaultdict(set)
    for ports, table in g.tables:
        rows = {z for z in table if all(pins.get(e, a) == a for e, a in zip(ports, z))}
        block = implications(rows, len(ports))
        closure = {z for z in product(range(2), repeat=len(ports))
                   if all(z[i] != a or z[j] == c for (i, a), (j, c) in block)}
        assert closure == rows
        for (i, a), (j, c) in block:
            adj[ports[i], a].add((ports[j], c))
    used, classes = set(), set()
    for i in range(n):
        start = (g.ext["x", i], 1)
        goal = (g.ext["y", (i + s) % n], 1)
        col = tuple(row[start[0]] for row in traces)
        if len(set(col)) == 1:
            continue
        key = tuple(v ^ col[0] for v in col)
        if key in classes:
            continue
        classes.add(key)
        parent = {start: None}
        queue = deque([start])
        while queue and goal not in parent:
            a = queue.popleft()
            for b in sorted(adj[a]):
                if b not in parent:
                    parent[b] = a
                    queue.append(b)
        assert goal in parent
        v = goal
        while v is not None:
            e, bit = v
            assert tuple(int(row[e] == bit) for row in traces) == col
            assert e not in used
            used.add(e)
            v = parent[v]
    assert 1 << len(classes) >= len({tuple(row[g.ext["x", i]] for i in range(n))
                                     for row in traces})
    return len(classes)


def hybrid_shift():
    """Two arbitrary XORs and a network of controlled equalities."""
    b = Builder()
    n = 4
    x = [b.signal(("x", i)) for i in range(n)]
    x[0] = b.gate(XOR, b.gate(XOR, x[0], x[1]), x[1])
    controls = []
    for j in range(2):
        s = b.signal(("s", j))
        nxt = [b.signal() for _ in range(n)]
        for a in nxt:
            b.g.put(unit([(0,), (1,)]), [a])
        for i in range(n):
            for bit in range(2):
                table = unit((c, a, y) for c, a, y in product(range(2), repeat=3)
                             if c != bit or a == y)
                t = b.read(s)
                controls.append((t, j))
                b.g.put(table, [t, b.read(x[(i - (bit << j)) % n]), b.read(nxt[i])])
        x = nxt
    for i, a in enumerate(x):
        b.output(a, ("y", i))
    g = b.finish()
    bills = Counter()
    for s in range(n):
        fixed = {e: s >> j & 1 for e, j in controls}
        clauses, exceptional, selected = [], set(), []
        for ports, table in g.tables:
            rows = {z for z in table if all(fixed.get(e, a) == a for e, a in zip(ports, z))}
            block = implications(rows, len(ports))
            accepted = {z for z in product(range(2), repeat=len(ports))
                        if all(z[i] != a or z[j] == c for (i, a), (j, c) in block)}
            if accepted != rows:
                assert table == XOR
                exceptional.update(ports)
                selected.append(ports[0])
            else:
                clauses.extend(((ports[i], a), (ports[j], c)) for (i, a), (j, c) in block)
        assert len(exceptional) == 6
        cells = defaultdict(list)
        for w in range(1 << n):
            pins = {("s", j): a for j, a in enumerate(bits(s, 2))}
            pins.update({("x", i): a for i, a in enumerate(bits(w, n))})
            ((trace, _),) = g.solve(pins)
            assert word(trace[g.ext["y", i]] for i in range(n)) == rot(w, s, n)
            if not w:
                baseline = trace
            active = set(g.ext.values()) | exceptional | fixed.keys()
            restored = extend_pins(clauses, [(e, trace[e]) for e in active], baseline)
            assert restored == trace
            cells[tuple(trace[e] for e in selected)].append(trace)
        for assignment, traces in cells.items():
            t = fixed | dict(zip(selected, assignment))
            bill = pin_paths(g, t, traces, n, s)
            bills[bill] += 1
    assert min(bills) >= n - 2
    print("edge-disjoint path counts by cell", sorted(bills.items()))
    print("controlled equalities plus two XOR exceptions: 64 unique extensions")


def main():
    butterfly()
    all_shifts(2, 1)
    all_shifts(8, 1)
    g, bank = all_shifts(8, 3)
    sparse_changes(g, bank)
    spectral_check()
    bijunctive_check()
    hybrid_shift()
    gluing_triangle()
    charts(g, bank)
    f4_program()
    code_obstruction()
    sat_family()
    forest_check()
    positive_check()
    conditional_prices()
    isolation()
    print("Seam 31B finite checks passed")


if __name__ == "__main__":
    main()
