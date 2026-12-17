"""Exact finite checks for Seam 39J. Only the standard library is used."""

from collections import Counter
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Checks require Python without -O")


def xor_sum(values):
    v = 0
    for x in values:
        v ^= x
    return v


def space(gens):
    out = [0]
    for x in gens:
        out += [y ^ x for y in out]
    return out


def reduce_by(basis, x):
    while x and x.bit_length() in basis:
        x ^= basis[x.bit_length()]
    return x


def insert(basis, x):
    x = reduce_by(basis, x)
    if not x:
        return False
    basis[x.bit_length()] = x
    return True


def rank(gens):
    basis = {}
    for x in gens:
        insert(basis, x)
    return len(basis)


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def interval_bill(h):
    # Integer optimum for constraints on disjoint open intervals of grades.
    D = max(h, default=1)
    f = [0] * (D + 1)
    for b in range(2, D + 1):
        f[b] = f[b - 1]
        for a in range(1, b - 1):
            gap = (b - 1) // a - 1 - sum(h[i] for i in range(a + 1, b))
            f[b] = max(f[b], f[a + 1] + gap)
    return sum(h.values()) + f[D]


class Cube:
    """Truth tables are bitsets indexed by points, ANF by variable masks."""

    def __init__(self, n):
        self.n = n
        self.one = (1 << (1 << n)) - 1
        self.x = [self.one // ((1 << (1 << i)) + 1) << (1 << i)
                  for i in range(n)]
        self.A = [self.one, *self.x]
        self.degree_mask = [0] * (n + 1)
        for i in range(1 << n):
            self.degree_mask[i.bit_count()] |= 1 << i

    def anf(self, x):
        for i, mask in enumerate(self.x):
            x ^= (x << (1 << i)) & mask
        return x

    def degree(self, x):
        return max((i.bit_count() for i in indices(self.anf(x))), default=-1)

    def profile(self, wires):
        # Rank of the joint projection to all degrees >= d, then difference.
        polys = [self.anf(w) for w in wires]
        mask = prev = 0
        out = Counter()
        for d in range(self.n, 1, -1):
            mask |= self.degree_mask[d]
            new = rank(w & mask for w in polys)
            if new != prev:
                out[d] = new - prev
            prev = new
        assert sum(out.values()) == rank(self.A + wires) - len(self.A)
        return out

    def program(self, pairs, outputs, strict=True):
        basis = {}
        gates = []
        prev = Counter()
        for w in self.A:
            assert insert(basis, w)
        for u, v in pairs:
            assert not reduce_by(basis, u) and not reduce_by(basis, v)
            fresh = insert(basis, u & v)
            assert fresh or not strict
            gates.append(u & v)
            now = self.profile(gates)
            assert prev <= now and sum((now - prev).values()) == int(fresh)
            assert interval_bill(now) == sum(now.values())
            prev = now
        assert all(not reduce_by(basis, w) for w in outputs)
        h = self.profile(outputs)
        assert h <= prev and interval_bill(h) <= sum(prev.values())
        return prev, h


def grades():
    c = Cube(12)
    a, b, *z = c.x
    p = a & b
    pairs = [(a, b)] + [(p ^ z[i], z[i + 1]) for i in range(0, 10, 2)]
    g = [u & v for u, v in pairs[1:]]
    pairs += [(g[0], g[1]), (g[0] & g[1], g[2])]
    w, h = c.program(pairs, g + [g[0] & g[1] & g[2]])
    assert h == {3: 5, 7: 1} and w == {2: 1, 3: 5, 5: 1, 7: 1}
    assert interval_bill(h) == 8
    print("Interval example", dict(h), dict(w), "tail 7, disjoint 8")

    # For each n,d the two lists have n distinct available monomials.
    for n in range(3, 33):
        for d in range(2, n):
            forms = {(1 << i) - 1 | (((1 << (d - i)) - 1) << (n - d + i))
                     for i in range(d + 1)}
            forms |= {((1 << (d - 1)) - 1) | (1 << j) for j in range(d - 1, n)}
            assert len(forms) == n and all(x.bit_count() == d for x in forms)

    for v in range(4, 65):
        for k in range(2, v + 1):
            def total(n):
                return sum(comb(n, i) for i in range(k + 1))
            assert 5 * (total(v//2) + total(v-v//2)) <= 4 * total(v)
            if 3*k <= v:
                assert total(v) <= 2 * comb(v, k)

    # Every strict reachable wire span on three bits, including all subtargets.
    c = Cube(3)
    low = sum(c.degree_mask[:2])
    todo = [frozenset([0])]
    visited = set(todo)
    targets = {}
    while todo:
        W = todo.pop()
        words = [c.anf(x) for x in W]
        assert interval_bill(c.profile(words)) == len(W).bit_length() - 1
        for u, v in combinations((x ^ y for x in words for y in space(c.A)), 2):
            p = c.anf(u & v) & ~low
            if p not in W:
                T = W.union(x ^ p for x in W)
                if T not in visited:
                    visited.add(T)
                    todo.append(T)
        for k in range(len(W).bit_length()):
            for basis in combinations(W - {0}, k):
                if rank(basis) == k:
                    h = c.profile([c.anf(x) for x in basis])
                    assert interval_bill(h) <= len(W).bit_length() - 1
                    T = frozenset(space(basis))
                    targets[T] = min(targets.get(T, 5), len(W).bit_length() - 1)
    assert len(visited) == 59 and len(targets) == 67
    print("3-bit reachable spans, subtargets", len(visited), len(targets))
    verify_frontier(c, visited, targets)


def minimum_cover(sets, need):
    covered = {0}
    for size in range(need.bit_count() + 1):
        if need in covered:
            return size
        covered |= {x | y for x in covered for y in sets}
    return None


def verify_frontier(c, visited, targets):
    # All 256 zero sets, including those contained in proper affine flats.
    A = space(c.A)
    banks = {W: [c.anf(v) ^ a for v in W for a in A] for W in visited}
    cases = exact = 0
    for Z in range(c.one + 1):
        hull = c.one
        for v in A:
            if not v & Z:
                hull &= ~v
        need = hull ^ Z
        base = len({v & Z for v in A})
        r_max = (c.one ^ Z).bit_count() - (len(c.A) - (base.bit_length()-1))
        # Direct optimum among output spaces. All affine identities are free.
        available = {}
        for v in range(c.one + 1):
            if not v & Z:
                available[c.anf(v) & ~sum(c.degree_mask[:2])] = v & hull
        direct = {}
        for T, cost in targets.items():
            if T <= available.keys():
                support = 0
                for v in T:
                    support |= available[v]
                if support == need:
                    r = len(T).bit_length()-1
                    direct[r] = min(direct.get(r, 5), cost)
        assert max(direct) == r_max
        # Independent optimization over lifts and ordinary set covers.
        lifts = []
        for W, words in banks.items():
            trace = {v & Z: v & hull for v in words}
            if len(trace) != base * len(W):
                continue
            tests = set()
            if need:
                for u, v in combinations(trace.values(), 2):
                    z = u & v
                    if z & Z in trace:
                        tests.add(z ^ trace[z & Z])
            tau = minimum_cover(tests, need)
            if tau is not None:
                lifts.append((len(W).bit_length()-1, tau))
        assert direct[r_max] == r_max + min(k for k, _ in lifts)
        assert min(direct.values()) == min(k + q for k, q in lifts)
        for r, cost in direct.items():
            lb = min(k + max(r, q) for k, q in lifts)
            ub = min(k + max(r, q) + max(0, q-r) for k, q in lifts)
            assert lb <= cost <= ub <= 2 * lb
            cases += 1
            exact += lb == cost
    print("All 256 zero sets, feasible ranks tested, sharp lower bounds", cases, exact)


def transport():
    c = Cube(6)
    f = c.x[0] & c.x[1]
    for k in (1, 2, 3):
        p, q = [0, 4, 8][:k], [1, 6, 24][:k]
        masks = [c.one ^ (1 << i) ^ (1 << j) for i, j in zip(p, q)]
        states = [f ^ sum(1 << i for i in p[j:]) for j in range(k + 1)]
        outside = c.one ^ sum(1 << i for i in p + q)
        assert rank(v & outside for v in c.A + [f]) == len(c.A) + 1
        start = masks + states[:1]
        assert all(c.degree(m) == 5 for m in masks)
        assert sum(v for d, v in c.profile(start).items() if d >= 5) > max(0, 5-k+2-5)
        for j, m in enumerate(masks):
            a, z = states[j:j+2]
            assert a & m == z and z & a == z and z & m == z
            assert rank([c.one, a, m]) == 3
            before = c.A + masks + states[:j+1]
            assert rank(before + [z]) == rank(before) + 1
        print("58 strict", k, "start, finish", dict(c.profile(start)),
              dict(c.profile(masks + states)))
    f = masks[0]
    assert (f ^ 1) & masks[0] == f
    assert rank(c.A + [masks[0], f ^ 1, f]) == rank(c.A + [masks[0], f ^ 1])

    for m in (2, 4):
        c = Cube(2 * m + 2)
        x, y = c.x[:m+1], c.x[m+1:]
        p = x[0] & y[0]
        Y = [v ^ xor_sum(x[1:]) for v in x[1:]]
        Z = y[1:]
        wild = [(p ^ xor_sum(Y), xor_sum(Z))] + [(p ^ v, z) for v, z in zip(Y, Z)]
        s = xor_sum(a & b for a, b in zip(x, y))
        assert p ^ xor_sum(a & b for a, b in wild) == s
        w, _ = c.program([(x[0], y[0]), *wild], [s])
        assert all(c.degree(u & v) == 3 for u, v in wild)
        assert w == {2: 2, 3: m}
        print("61 wild count, excess, increments", m+1, m, dict(w))


def closure(c, target):
    # Least space generated from affines by single products landing in target.
    allowed = {}
    got = {}
    for x in c.A + target:
        insert(allowed, x)
    for x in c.A:
        insert(got, x)
    while True:
        n = len(got)
        for u, v in combinations(space(got.values()), 2):
            if not reduce_by(allowed, u & v):
                insert(got, u & v)
        if len(got) == n:
            return len(allowed) - len(got)


def separators(c, Z, hs, need_list=False):
    # Constants can be omitted from u and v since w absorbs their contributions.
    H = space(c.x + hs)
    by_trace = {v & Z: v for v in H}
    assert len(by_trace) == len(H) and Z & 1 and not any(h & 1 for h in hs)
    covered = 0
    seeds = []
    for u, v in combinations(H, 2):
        p = u & v
        w = by_trace.get(p & Z)
        if w is not None and (p ^ w) & ~covered:
            covered |= p ^ w
            seeds.append(p ^ w)
            if covered == c.one ^ Z:
                break
    return seeds if need_list else covered


def lift():
    c = Cube(6)
    a, b, *z = c.x
    core = a & b
    outs = [core & t for t in z]
    assert closure(c, outs) == 4 and closure(c, [core] + outs) == 0
    assert c.program([(a, b)] + [(core, t) for t in z], outs)[0] == {2: 1, 3: 4}

    # Enumerate affine-product classes modulo affines, normalized at zero.
    for n, count, good, best in [(3, 7, 7, 1), (4, 35, 10, 5),
                                  (5, 155, 0, 15), (6, 651, 0, 38)]:
        c = Cube(n)
        Z = sum(c.degree_mask[:3])
        A = space(c.x)
        classes = {}
        for u, v in combinations(A[1:], 2):
            q = u & v
            classes.setdefault(c.anf(q) & c.degree_mask[2], q)
        scores = {q: separators(c, Z, [q]).bit_count() for q in classes.values()}
        hits = [q for q, size in scores.items() if size == (c.one ^ Z).bit_count()]
        assert (len(classes), len(hits), max(scores.values())) == (count, good, best)
        if hits:
            hs = hits[:1]
        else:
            pair = {5: [(24, 21), (30, 17)], 6: [(35, 44), (7, 13)]}[n]
            hs = [A[i] & A[j] for i, j in pair]
        seeds = separators(c, Z, hs, True)
        # Build the entire ideal by multiplying only by single input variables.
        basis = {}
        for f in seeds:
            assert not f & Z
            insert(basis, f)
        last = -1
        while last != len(basis):
            last = len(basis)
            for f, x in product(list(basis.values()), c.x):
                insert(basis, f & x)
        r = (1 << n) - 1 - n - comb(n, 2)
        assert len(basis) == r
        W = c.profile(hs + list(basis.values()))
        assert W[2] == len(hs) and all(W[d] == comb(n, d) for d in range(3, n+1))
        print("Lift n, classes, hits, best, sigma, exact MC", n, count, good, best,
              len(hs), r + len(hs))


def parity(mask):
    return mask.bit_count() & 1


def coded_checks(n):
    k = n.bit_length()
    # The columns are the nonzero labels 1,...,n. Greedy deterministic cover.
    todo = {(s, i, j) for i, j in combinations(range(1, n+1), 2)
            for s in range(1, 1 << k) if s != i ^ j}
    probes = []
    while todo:
        def covers(a, b, s, i, j):
            return (parity(a & s) and parity(a & i) and parity(a & j)
                    and parity(b & (i ^ j)))
        rows = ((a, b) for a in range(1, 1 << k) for b in range(1, 1 << k))
        a, b = max(rows, key=lambda row: sum(covers(*row, *case) for case in todo))
        missed = {case for case in todo if not covers(a, b, *case)}
        assert 16 * len(missed) <= 15 * len(todo)
        probes.append((a, b))
        todo = missed
    c = Cube(n)
    s_bits = [xor_sum(v for j, v in enumerate(c.x, 1) if j >> t & 1)
              for t in range(k)]
    u = c.one ^ s_bits[0]
    gates = []
    for y in s_bits[1:]:
        gates.append((u, c.one ^ y))
        u &= c.one ^ y
    checks = []
    for x in c.x:
        checks.append((u, x))
    for a, b in probes:
        p, q = (xor_sum(x for j, x in enumerate(c.x, 1)
                        if parity(a & j) and parity(b & j) == bit) for bit in (0, 1))
        gates.append((p, q))
        for j, x in enumerate(c.x, 1):
            if parity(a & j):
                other = p if parity(b & j) else q
                checks.append((x, (p & q) ^ other))
    Z = sum(c.degree_mask[:3])
    seen = 0
    for x, y in checks:
        seen |= x & y
    assert seen == c.one ^ Z
    assert all(not ((u & v) & Z) for u, v in checks)
    c.program(gates + checks, [u & v for u, v in checks], strict=False)
    # A separate homogeneous cubic target using disjoint three-color classes.
    triples = set(combinations(range(n), 3))
    outputs = []
    multiplications = []
    while triples:
        def hit(col, t):
            return len({col[i] for i in t}) == 3
        # Conditional expectations scaled by 27, all scores integral.
        def score(prefix):
            result = 0
            for triple in triples:
                fixed = [prefix[i] for i in triple if i < len(prefix)]
                if len(fixed) == len(set(fixed)):
                    result += (6, 6, 9, 27)[len(fixed)]
            return result
        colors = []
        for _ in range(n):
            colors.append(max(range(3), key=lambda j: score(colors + [j])))
        rest = {t for t in triples if not hit(colors, t)}
        assert 9 * len(rest) <= 7 * len(triples)
        triples = rest
        p, q, r = (xor_sum(c.x[j] for j in range(n) if colors[j] == i) for i in range(3))
        multiplications.extend([(p, q), (p & q, r)])
        outputs.append(p & q & r)
    w, h = c.program(multiplications, outputs, strict=False)
    assert h == {3: len(outputs)}
    assert all(any(f >> i & 1 for f in outputs) for i in indices(c.degree_mask[3]))
    assert 2 * 3**w[2] >= n
    print("Coding n, syndrome probes, cubic outputs, cubic wire profile",
          n, len(probes), len(outputs), dict(w))


def disjoint_pairs():
    for t in range(1, 6):
        c = Cube(2*t)
        pairs = list(zip(c.x[::2], c.x[1::2]))
        terms = [x & y for x, y in pairs]
        Z = c.one
        for f in terms:
            Z &= ~f
        assert c.degree(Z) == 2*t
        assert rank(x & Z for x in c.A) == len(c.A)
        assert minimum_cover(terms, c.one ^ Z) == t
        for r in range(1, t+1):
            groups = terms[:r]
            gates = pairs[:]
            for z in terms[r:]:
                gates.append((z, groups[0]))
                groups[0] |= z
            assert c.program(gates, groups)[1].total() == r
            assert len(gates) == 2*t-r and r + len(gates) == c.degree(Z)
            outside = 0
            for x in groups:
                outside |= x
            assert outside == c.one ^ Z
    print("Disjoint pairs through t=5, first gap B=2 versus MC=3 on four bits")


def matching_data():
    c = Cube(9)
    a, b, e, *x = c.x
    f = a & b & e
    g = c.one
    for y in x:
        g &= y
    h = x[0] & x[1] ^ x[2] & x[3] ^ x[4] & x[5]
    other = g ^ (f & h)
    assert g != other and (f | g) == (f | other)
    assert c.profile([f, g]) == c.profile([f, other]) == {3: 1, 6: 1}
    assert c.degree(g ^ other) < 6 and c.degree((g ^ other) & f) < 9
    assert c.degree(f & g) == c.degree(f & other) == 9
    # Exponential derivative span of one AND chain, counted jointly.
    full = 1 << ((1 << c.n) - 1)
    assert rank(full ^ (1 << i) for i in range(1 << c.n)) == (1 << c.n) - 1
    print("Top symbols and zero locus agree, product degree 9, derivative rank 511")


def broken_cycle(m, t, a):
    # Sparse ANF, bit a left unused for the missing control, y_j at bit m+j.
    M = {j*m//t for j in range(t)}
    assert a in M and 2 <= t < m
    H = sum(1 << j for j in M - {a})
    gap = (m + t - 1) // t
    outputs, tests, degrees = [], [], []
    for i in range(m):
        path = {0}
        poly = set()
        for l in range(m):
            j = (i + l) % m
            poly ^= {v | (1 << (m+j)) for v in path}
            updated = set()
            for v in path:
                for w in ((0, H) if j == a else (1 << j,)):
                    updated ^= {v | w}
            path = updated
        assert not path
        outputs.append(poly)
        d = next(h for h in range(1, m) if (i-h) % m in M)
        b = (i-d) % m
        S = {(i+l) % m for l in range(m-d)} - M
        key = H | (1 << (m+b)) | sum(1 << j for j in S)
        assert key in poly and key.bit_count() == m-d+1 == max(v.bit_count() for v in poly)
        tests.append(key)
        degrees.append(key.bit_count())
    rows = [sum(1 << j for j, f in enumerate(outputs) if v in f) for v in tests]
    for i, row in enumerate(rows):
        assert row >> i & 1
        until_free = next(l for l in range(m) if (i+l) % m not in M)
        assert set(indices(row)) <= {(i+l) % m for l in range(until_free+1)}
    assert rank(rows) == m
    # Independently recover the degree filtration by elimination of ANF columns.
    cols = Counter()
    for j, f in enumerate(outputs):
        for v in f:
            cols[v] |= 1 << j
    basis = {}
    grades = Counter()
    for v in sorted(cols, key=int.bit_count, reverse=True):
        if insert(basis, cols[v]):
            grades[v.bit_count()] += 1
    assert grades == Counter(degrees)
    bill = interval_bill(grades)
    assert bill == 2*m-gap-1
    if m <= 6:
        # Direct permutation and dirty sweep on all inputs.
        for word in range(1 << (2*m)):
            if word >> a & 1:
                continue
            u = word & ((1 << m) - 1)
            x = word >> m
            controls = u | (int(u & H != H) << a)
            y = sum((((x >> j) ^ ((controls >> j) & (x >> ((j+1) % m)))) & 1) << j
                    for j in range(m))
            sweep = x
            saved = x & 1
            for j in range(m):
                v = saved if j == m-1 else (sweep >> (j+1)) & 1
                sweep ^= ((controls >> j) & v) << j
            assert sweep == y
            point = u | y << m
            back = sum((sum(v & point == v for v in f) % 2) << i
                       for i, f in enumerate(outputs))
            assert back == x
    return grades, bill


def cliff():
    cases = 0
    for m in range(3, 15):
        for t in range(2, m):
            for i in range(t):
                broken_cycle(m, t, i*m//t)
                cases += 1
    m, t = 64, 6
    for i in range(t):
        h, bill = broken_cycle(m, t, i*m//t)
        assert h == {54: 4, **{d: 6 for d in range(55, 65)}}
        assert (m+t-2, m+2*(t-2), 2*m-2*t-(m+t-1)//t, bill) == (68, 72, 105, 116)
    print("84 symbolic cases", cases, "+ 6 full, profile", dict(h),
          "forward, dirty, old LB, new LB", 68, 72, 105, bill)


def book(L):
    # A common book in descending weight order, eight payload values per patch.
    words = {}
    groups = Counter()
    for w in (1, 0):
        for patch in combinations(range(L), w):
            bit = sum(1 << j for j in patch)
            free = [j for j in range(L) if not bit >> j & 1]
            eligible = [i for i in range(1 << L) if not i & bit
                        and (i.bit_count() > 4 if L == 12 else 1000*i.bit_count() > 416*L)]
            if L == 17:
                assert 2*len(eligible) >= 1 << (L-w)
            for payload in range(8):
                if L == 17:
                    assert len(groups) <= L+1
                    assert all(8*(L+1)*count <= 1 << (L-w) for count in groups.values())
                used = {x & ~bit for x in words}
                base = next(x for x in eligible if x not in used)
                for x in {base, base | bit}:
                    assert x not in words
                    words[x] = (patch, payload)
                    groups[w] += 1
                assert len(free) + w == L
    assert len(words) == 16*L+8 and len(set(words.values())) == 8*(L+1)
    if L == 12:
        for w in (2, 3):
            for patch in combinations(range(L), w):
                mask = sum(1 << i for i in patch)
                for j in [i for i in range(L) if i not in patch][:8]:
                    for x in space(1 << i for i in patch):
                        word = x | (1 << j)
                        assert x & mask == x and word.bit_count() <= 4 and word not in words
    print("90 book length, requests, disjoint words", L, len(set(words.values())), len(words))


if __name__ == "__main__":
    grades()
    transport()
    cliff()
    book(12)
    book(17)
    lift()
    for size in (5, 7):
        coded_checks(size)
    disjoint_pairs()
    matching_data()
    print("All checks passed.")
