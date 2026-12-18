#!/usr/bin/env python3
"""Exact finite tests for Seam 38G. No external packages or random sampling."""
if not __debug__:
    raise RuntimeError("Seam 38G requires assertions")

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def ceildiv(a, b):
    return (a + b - 1) // b


def lg(n):
    return (n - 1).bit_length()


def bits(w):
    while w:
        i = w & -w
        yield i.bit_length() - 1
        w -= i


def subsets(n, k):
    for indices in combinations(range(n), k):
        yield sum(1 << i for i in indices)


def pack(values):
    return sum(int(b) << j for j, b in enumerate(values))


def clipped(x, a, b, pred):
    return int(x.bit_count() > b or (x.bit_count() >= a and pred(x)))


class Net:
    """Wires 0 and 1 are constants. Parallel evaluation by integer truth columns."""
    def __init__(self, n):
        self.n = n
        self.x = list(range(2, n + 2))
        self.gates = []
        self.nots = 0
        self.comps = 0

    def gate(self, op, a, b=0):
        assert op in "&|!" and 0 <= min(a, b) <= max(a, b) < self.n + 2 + len(self.gates)
        self.gates.append((op, a, b))
        self.nots += op == "!"
        return self.n + 1 + len(self.gates)

    def fold(self, op, inputs):
        it = iter(inputs)
        a = next(it, int(op == "&"))
        for b in it:
            a = self.gate(op, a, b)
        return a

    def evaluate(self, rows):
        mask = (1 << len(rows)) - 1
        v = [0, mask] + [pack(x >> i & 1 for x in rows) for i in range(self.n)]
        for op, a, b in self.gates:
            v.append(v[a] & v[b] if op == "&" else v[a] | v[b] if op == "|" else mask ^ v[a])
        return v

    def proof(self, v, row, node):
        """First true OR branch. Keep every occurrence, including shared subtrees."""
        assert v[node] >> row & 1
        if node < self.n + 2:
            return (0 if node == 1 else 1 << (node - 2), ())
        op, a, b = self.gates[node - self.n - 2]
        assert op != "!"
        children = (a, b) if op == "&" else (a if v[a] >> row & 1 else b,)
        sub = tuple(self.proof(v, row, c) for c in children)
        return (sub[0][0] | sub[-1][0], sub)


def sorting(c, inputs):
    """Batcher odd-even merges, padded with zeros. Return comparator history too."""
    size = 1 << lg(max(1, len(inputs)))
    lines = list(inputs) + [0] * (size - len(inputs))
    hist = []

    def compare(i, j):
        a, b = lines[i], lines[j]
        hist.append((i, j, a, b))
        c.comps += 1
        lines[i], lines[j] = c.gate("|", a, b), c.gate("&", a, b)

    def merge(i, length, stride):
        if 2 * stride < length:
            merge(i, length, 2 * stride)
            merge(i + stride, length, 2 * stride)
            for j in range(i + stride, i + length - stride, 2 * stride):
                compare(j, j + stride)
        else:
            compare(i, i + stride)

    def sort(i, length):
        if length > 1:
            sort(i, length // 2)
            sort(i + length // 2, length // 2)
            merge(i, length, 1)

    sort(0, size)
    return lines, hist


def threshold(lines, t):
    return 1 if t <= 0 else 0 if t > len(lines) else lines[t - 1]


def reverse(c, hist, size, layer):
    neg = [int(i >= layer) for i in range(size)]
    for i, j, a, b in reversed(hist):
        u, v = neg[i], neg[j]
        neg[i] = c.gate("|", u, c.gate("&", b, v))
        neg[j] = c.gate("|", u, c.gate("&", a, v))
    return neg


def b2(c, code, x, y):
    """Dual rails for every 2-input truth table, indexed by 2*x+y."""
    if code in (0, 15):
        return (int(code == 15), int(code == 0))
    if code in (12, 3, 10, 5):
        pair = x if code in (12, 3) else y
        return pair if code in (12, 10) else pair[::-1]
    if code in (6, 9):
        z = tuple(c.gate("|", c.gate("&", x[0], y[1 - i]),
                         c.gate("&", x[1], y[i])) for i in (0, 1))
        return z if code == 6 else z[::-1]
    if code.bit_count() == 3:
        return b2(c, 15 ^ code, x, y)[::-1]
    i, j = divmod(code.bit_length() - 1, 2)
    return c.gate("&", x[1 - i], y[1 - j]), c.gate("|", x[i], y[j])


def invert_chain(c, ts):
    """Complement a decreasing string of 2^d - 1 thresholds with d NOTs."""
    if not ts:
        return []
    m = len(ts) // 2
    assert len(ts) == 2 * m + 1
    pivot = c.gate("!", ts[m])
    folded = [c.gate("|", b, c.gate("&", a, pivot)) for a, b in zip(ts, ts[m + 1:])]
    low = invert_chain(c, folded)
    return ([c.gate("&", pivot, z) for z in low] + [pivot]
            + [c.gate("|", pivot, z) for z in low])


def offsets(c, a, b, d):
    r = (b - a) // (1 << d)
    last = b - r
    starts = list(range(a, last, r + 1)) + [last]
    assert len(starts) <= 1 << d
    if len(starts) == 1:
        return [], r
    lines, _ = sorting(c, c.x)
    ts = [threshold(lines, t) for t in starts[1:]]
    padded = ts + [0] * ((1 << lg(len(starts))) - 1 - len(ts))
    inv = invert_chain(c, padded)
    return [inv[j] for j in range(len(ts)) for _ in range(starts[j + 1] - starts[j])], r


def compile_window(n, a, b, d, core, negative=None):
    c = Net(n)
    neg_set = set(range(n) if negative is None else negative)
    pad, r = offsets(c, a, b, d)
    assert len(pad) == b - a - r
    base = b - r

    @lru_cache(None)
    def sub(fixed):
        free = [i for i in range(n) if not (fixed >> i & 1)]
        lines, hist = sorting(c, [c.x[i] for i in free] + pad)
        depth = fixed.bit_count()
        neg = {}
        if depth == r:
            neg.update(zip(free, reverse(c, hist, len(lines), base)))
        else:
            for i in free:
                if i in neg_set:
                    neg[i] = sub(fixed | 1 << i)
        rails = [(c.x[i], neg.get(i, 0)) if i in free else (0, 1) for i in range(n)]
        body = core(c, rails)
        return c.gate("|", threshold(lines, base + r - depth + 1),
                      c.gate("&", threshold(lines, base), body))

    out = sub(0)
    assert sub.cache_info().currsize == sum(comb(len(neg_set), j)
                                           for j in range(min(r, len(neg_set)) + 1))
    assert c.nots <= d
    return c, out, pad


def from_table(table):
    def core(c, rails):
        return c.fold("|", (c.fold("&", (pair[1 - (x >> j & 1)]
                                         for j, pair in enumerate(rails))) for x in bits(table)))
    return core


def check_compiler():
    tests = 0
    for n in range(2, 11):
        rows = range(1 << n)
        for a in range(1, n):
            c = Net(n)
            lines, hist = sorting(c, c.x)
            neg = reverse(c, hist, len(lines), a)
            assert len(c.gates) == 6 * c.comps
            wires = [b2(c, code, (c.x[0], neg[0]), (c.x[1], neg[1])) for code in range(16)]
            assert len(c.gates) <= 6 * c.comps + 16 * 6 and c.nots == 0
            v = c.evaluate(rows)
            for i in range(n):
                assert v[neg[i]] == pack((x & ~(1 << i)).bit_count() >= a for x in rows)
            layer = pack(x.bit_count() == a for x in rows)
            for code, (p, q) in enumerate(wires):
                expect = pack(code >> (2 * (x & 1) + (x >> 1 & 1)) & 1 for x in rows)
                assert v[p] & layer == expect & layer == ~v[q] & layer
            tests += len(rows)
    print("I  reverse sorting and all B2 tables, input/layer pairs", tests)


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    piv = 0
    for j in range(len(a[0])):
        i = next((i for i in range(piv, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[piv], a[i] = a[i], a[piv]
        d = a[piv][j]
        a[piv] = [v / d for v in a[piv]]
        for i in range(piv + 1, len(a)):
            d = a[i][j]
            a[i] = [v - d * w for v, w in zip(a[i], a[piv])]
        piv += 1
    return piv


def check_rank():
    for m in range(1, 7):
        def ip(c, rails):
            acc = (0, 1)
            for j in range(m):
                acc = b2(c, 6, acc, b2(c, 8, rails[2*j], rails[2*m + 2*j]))
            return acc[0]

        def code(x):
            return sum(1 << (2*i + 1 - (x >> i & 1)) for i in range(m))

        def value(x):
            return sum((x >> (2*j) & 1) * (x >> (2*m + 2*j) & 1) for j in range(m)) % 2

        n = 4*m
        c, out, _ = compile_window(n, 2*m, 2*m, 0, ip)
        words = range(1 << m)
        rows = [code(x) | code(y) << (2*m) for x in words for y in words]
        v = c.evaluate(rows)[out]
        matrix = [[1 - 2 * (v >> (x*(1 << m) + y) & 1) for y in words] for x in words]
        assert all(matrix[x][y] == (-1)**((x & y).bit_count() % 2) for x in words for y in words)
        assert rank(matrix) == 1 << m
        if m <= 3:
            cube = range(1 << n)
            assert c.evaluate(cube)[out] == pack(clipped(x, n//2, n//2, value) for x in cube)
        assert len(c.gates) <= 6 * c.comps + 8*m + 2
    print("I  dual-rail inner product rank", rank(matrix), "monotone gates", len(c.gates))


def balanced_contexts(tree, active, length):
    def visit(node, outside):
        present, children = node
        p = present & active
        if length <= 3 * p.bit_count() < 2 * length:
            yield p, outside & active
        for i, child in enumerate(children):
            rest = outside | (children[1-i][0] if len(children) == 2 else 0)
            yield from visit(child, rest)
    return list(visit(tree, 0))


def onehot(word, q):
    return sum(1 << (q*j + a) for j, a in enumerate(word))


def linear_code(q, length):
    # Systematic affine polynomials on distinct points over a prime field.
    assert length <= q
    return [onehot([(a + j*(b-a)) % q for j in range(length)], q)
            for a, b in product(range(q), repeat=2)]


def check_splicing():
    q = length = 5
    code = linear_code(q, length)
    assert len(set(code)) == q**2
    assert max((x & y).bit_count() for x in code for y in code if x != y) == 1
    # Every balanced context, including every way its leaves can overlap the subtree.
    entries = []
    for word in code:
        for p0 in range(1 << length):
            p = sum(1 << i for j, i in enumerate(bits(word)) if p0 >> j & 1)
            t = p.bit_count()
            if length <= 3*t < 2*length:
                r = p
                while True:
                    entries.append((word, p, (word ^ p) | r, r))
                    if not r:
                        break
                    r = (r - 1) & p
    pairs = 0
    for x, p, ctx, r in entries:
        for y, u, _, _ in entries:
            if x == y or u.bit_count() > p.bit_count() or r & ~u:
                continue
            splice = u | ctx
            assert splice.bit_count() <= length and splice not in code
            pairs += 1
    # Concrete upper constructions. The repeated labels are confined to d systematic positions.
    active = (1 << (q * length)) - 1
    ones = ((1 << ((q-2)*length)) - 1) << (q*length)
    n = 2*(q-1)*length
    k = n // 2
    rows = [x | ones for x in code] + [ones | onehot(w, q) for w in product(range(q), repeat=length)]
    rows += [x ^ (1 << j) for x in rows[:len(code)] for j in range(n)]
    rows += [ones | ((1 << length) - 1), (1 << k) - 1]
    want = pack(clipped(x, k, k, lambda v: v & active in code and v & ones == ones) for x in rows)
    for d in range(3):
        c = Net(n)
        threshold_lines, _ = sorting(c, c.x)
        groups = {}
        for x in code:
            key = x & ((1 << ((2-d)*q)) - 1)
            groups.setdefault(key, []).append(x)
        assert len(groups) == q**(2-d)
        branches = []
        for key, group in groups.items():
            terms = [c.x[j] for j in bits(key | ones)]
            free = ((1 << (2*q)) - 1) ^ ((1 << ((2-d)*q)) - 1)
            for row in range(2-d, length):
                options = []
                for x in group:
                    this = x & (((1 << q) - 1) << (q*row))
                    reads = this | (x & free if row >= 2 else 0)
                    options.append(c.fold("&", (c.x[j] for j in bits(reads))))
                terms.append(c.fold("|", options))
            branches.append(c.fold("&", terms))
        out = c.gate("|", threshold(threshold_lines, k+1), c.fold("|", branches))
        v = c.evaluate(rows)
        assert v[out] == want
        for j, x in enumerate(code):
            tree = c.proof(v, j, out)
            assert tree[0] == x | ones
            cuts = balanced_contexts(tree, active, length)
            assert cuts and all((p & ctx).bit_count() <= d for p, ctx in cuts)
    # Feed exactly this code predicate through an unrestricted binary circuit and pseudo-NOTs.
    def body(c, z):
        return c.fold("|", (c.fold("&", (z[j][0 if x >> j & 1 else 1] for j in range(n)))
                            for x in (y | ones for y in code)))

    c, out, _ = compile_window(n, k, k, 0, body)
    v = c.evaluate(rows)
    assert v[out] == want
    hist = Counter()
    for j, x in enumerate(code):
        tree = c.proof(v, j, out)
        assert tree[0] == x | ones
        cuts = balanced_contexts(tree, active, length)
        assert cuts
        hist[min((p & ctx).bit_count() for p, ctx in cuts)] += 1
    assert (length-1)*3 > 2*length
    # Fixed alphabet asymptotic construction. Check all rational exponent comparisons.
    assert 256 == 2**8 and 3*186 > 2*257
    assert 2**8 * 256**6 * 256 <= 256**8
    assert 3*4*257*256 <= 2**20 and 20 < 8*4
    # A larger finite example where the tradeoff lower bound is nontrivial.
    q0, length0, dim = 257, 255, 85
    lower = [ceildiv(q0**dim, sum(comb(length0, i)*q0**i for i in range(d+1)))
             for d in (0, 10, 40)]
    assert all(lo <= q0**(dim-d) for lo, d in zip(lower, (0, 10, 40)))
    assert [x.bit_length() for x in lower] == [681, 543, 205]
    print("II splice obstructions", pairs, "compiled minimum overlap histogram", sorted(hist.items()),
          "finite lower bound bit lengths", [x.bit_length() for x in lower])


def check_windows():
    n = 4
    rows = range(1 << n)
    masks = [t for t in range(1 << (1 << n))
             if all(t >> x & 1 <= (t >> (x | (1 << j)) & 1) for x in rows for j in range(n))]
    assert len(masks) == 168
    tests = 0
    for a in range(n + 1):
        for b in range(a, n + 1):
            for d in range(lg(b-a+1)+1):
                c = Net(n)
                pad, r = offsets(c, a, b, d)
                v = c.evaluate(rows)
                levels = [x.bit_count() + sum(v[u] >> x & 1 for u in pad)
                          for x in ((1 << j) - 1 for j in range(a, b+1))]
                assert max(levels) - min(levels) == r
                assert len(pad) == b-a-r and r+1 == ceildiv(b-a+1, 1 << d)
                # Independent lower bound via every nondecreasing transcript sequence.
                def largest_run(seq):
                    return max(Counter(seq).values())
                runs = [largest_run(s) for s in product(range(1 << d), repeat=b-a+1)
                        if list(s) == sorted(s)]
                assert min(runs) == r+1
                for t in masks:
                    c, out, _ = compile_window(n, a, b, d, from_table(t))
                    want = pack(clipped(x, a, b, lambda y: t >> y & 1) for x in rows)
                    assert c.evaluate(rows)[out] == want
                    tests += 1
    # Bad extension at the next layer, even for a monotone core whose truth table is x_0.
    def redundant(c, z):
        return c.gate("|", z[0][0], c.gate("&", *z[1]))
    bad = Net(n)
    lines, hist = sorting(bad, bad.x)
    neg = reverse(bad, hist, len(lines), 1)
    wrong = redundant(bad, list(zip(bad.x, neg)))
    x = 6
    assert x.bit_count() == 2 and x & 1 == 0 and bad.evaluate([x])[wrong] == 1
    good, out, _ = compile_window(n, 1, 2, 0, redundant, [1])
    assert good.evaluate(rows)[out] == pack(clipped(x, 1, 2, lambda y: y & 1) for x in rows)
    for d in range(1, 8):
        m = (1 << d) - 1
        c = Net(m)
        inv = invert_chain(c, c.x)
        vals = c.evaluate([(1 << j)-1 for j in range(m+1)])
        assert c.nots == d and len(c.gates) == 4*m - 3*d
        assert all((vals[x] ^ vals[y]) == (1 << (m+1))-1 for x, y in zip(c.x, inv))
    print("III all four-variable monotone cores, windows and budgets", tests,
          "naive false positive", x)


def check_trimming():
    # Cycle triples accepted on layers 3 and 4. Use exactly the bottom and top layers.
    n = 8
    yes = [sum(1 << ((j+s) % n) for s in range(3)) for j in range(n)]
    pred = lambda x: any(y & x == y for y in yes)
    no = [z for z in subsets(n, 4) if not pred(z)]
    assert len(no) == 38
    cyl = min(F(sum(z & t == t and not z & e for z in no), len(no))
              for t in [0] + list(subsets(n, 1)) for e in subsets(n, 2) if not t & e)
    assert cyl == F(3, 38) >= F(1, 16)
    # The first two set bits fix the two unit charges in a 4-block profile.
    def profile(y):
        chosen = sum(1 << i for i in list(bits(y))[:2])
        return tuple((chosen >> (2*j) & 3).bit_count() for j in range(4))
    counts = Counter(map(profile, yes))
    target = max(counts, key=counts.get)
    def h(x):
        return all((x >> (2*j) & 3).bit_count() >= a for j, a in enumerate(target))
    assert F(sum(map(h, yes)), len(yes)) >= F(1, comb(5, 2))
    for mask in range((1 << n) + 1):
        dnf = lambda z: mask == 1 << n or bool(z & mask)
        loss = F(sum(h(x) and not dnf(x) for x in yes), len(yes))
        gain = F(sum(dnf(z) and not h(z) for z in no), len(no))
        assert loss >= F(1, comb(5, 2)) or gain >= cyl
    # Exact layer shortcut may still compile a dense DNF for the full predicate.
    table = pack(pred(x) for x in range(1 << n))
    c, out, _ = compile_window(n, 3, 4, 0, from_table(table))
    rows = range(1 << n)
    assert c.evaluate(rows)[out] == pack(clipped(x, 3, 4, pred) for x in rows)
    for t in range(2, 100):
        for a in (t, 2*t, t*t, t**3):
            m = 2*(a + t*t)
            length = min(m, ceildiv(2*t*m, a))
            blocks = ceildiv(length, t)
            assert blocks-1 <= 4+4*t
            assert F(1, 2*comb(t+blocks-1, t)) > F(1, 1 << (8*t))
            assert F(2*t, (t+1)**2) <= F(1, 2)
    print("IV cycle triple cylinder", cyl, "short DNFs checked", (1 << n)+1)


def toeplitz(seed, r, m):
    return [pack(seed >> (m-1+i-j) & 1 for i in range(r)) for j in range(m)]


def spans(columns, target, x):
    sums = {0}
    for i in bits(x):
        sums |= {s ^ columns[i] for s in sums}
    return target in sums


def gap(yes, no, masks):
    return max(F(sum(t >> x & 1 for x in yes), len(yes)) -
               F(sum(t >> x & 1 for x in no), len(no)) for t in masks)


def check_span():
    # Small Toeplitz instance. This is a test of reductions, not the asymptotic estimate.
    m, r = 6, 4
    seed, target = 44, 7
    cols = toeplitz(seed, r, m)
    core = lambda x: spans(cols, target, x)
    rows = range(1 << m)
    yes = [x for x in subsets(m, 2) if core(x)]
    no = [pack((col & u).bit_count() % 2 == 0 for col in cols)
          for u in range(1 << r) if (u & target).bit_count() % 2]
    assert len(yes) == 3 and len(no) == 8 and all(not core(x) for x in no)
    table = pack(map(core, rows))
    c, out, _ = compile_window(m, 2, 2, 0, from_table(table))
    assert c.evaluate(rows)[out] == pack(clipped(x, 2, 2, core) for x in rows)
    # Full encoding with valid dual rails, invalid pairs and spare padding coordinates.
    w, n = 8, 64
    k = (n-w)//2
    rails = m + 2*r
    data_bits = seed | (target << (m+r))
    valid = onehot([(data_bits >> i) & 1 for i in range(rails)], 2)
    def decode(z, x):
        pairs = [z >> (2*i) & 3 for i in range(rails)]
        if 3 in pairs:
            return True
        if 0 in pairs:
            return False
        code = pack(a == 2 for a in pairs)
        return spans(toeplitz(code, r, m), code >> (m+r), x)
    for x in rows:
        assert decode(valid, x) == core(x)
        for i in bits(valid):
            assert not decode(valid ^ (1 << i), x)
            assert decode(valid | (1 << (i ^ 1)), x)
    frozen = (valid << m) | (((1 << (k-rails-2)) - 1) << (m+2*rails))
    def full(x):
        return clipped(x, k, k+w, lambda y: decode(y >> m, y & ((1 << m) - 1)))
    assert all((frozen | x).bit_count() == k and full(frozen | x) for x in yes)
    for z in no:
        padded = frozen | z | (((1 << (w+2-z.bit_count())) - 1) << (n-w-2))
        assert padded.bit_count() == k+w and not full(padded) and padded & z == z
    # Enumerate the exact size-1 directed gap.
    base = {0, (1 << len(rows))-1} | {pack(x >> i & 1 for x in rows) for i in range(m)}
    masks = base | {v for a, b in product(base, repeat=2) for v in (a & b, a | b)}
    advantage = gap(yes, no, masks)
    assert advantage == F(1, 3)
    for a, b, d in product(base, repeat=3):
        # Two dependent NOTs, with first and second inputs recomputed at a frozen prefix.
        for x in rows:
            for y in rows:
                if x & y != x:
                    continue
                ux = (a >> x & 1, ((1 ^ (a >> x & 1)) & (b >> x & 1)))
                uy = (a >> y & 1, ((1 ^ (a >> y & 1)) & (b >> y & 1)))
                true_y = (1 ^ uy[1]) & (d >> y & 1)
                first, second = a >> y & 1, (1 ^ ux[0]) & (b >> y & 1)
                frozen_y = (1 ^ ux[1]) & (d >> y & 1)
                test = frozen_y or (not ux[0] and first) or (not ux[1] and second)
                assert ux <= uy and test == (true_y or uy > ux)
    for ell in (60, 61, 80, 128):
        scale = 1 << ell
        m, r, t = scale**2, scale*ell, scale >> 44
        assert r*2 <= m and 2*scale <= m
        assert 404*t < 2*scale and F(1, 3) - F(1, 1 << 12) > F(1, 4)
        for d in (0, 1, 19, 70):
            for width in (8*m << d, (32*m << d)-1):
                assert m <= width//(8 << d) < 4*m
                assert width//(2*m) >= 4 << d
                assert (t * (1 << 47))**2 * (1 << d) > width
                assert 2*(m + 2*r) <= width//2
    print("V  Toeplitz columns", cols, "one-gate gap", advantage, "endpoint weights", k, k+w)


def check_kw():
    # Exhaustive bucket maps at small symmetric differences. Outside bits cancel.
    for u in range(1, 3):
        b = 8*u
        for positive in range(1, 2*u + 1):
            for negative in range(2*u-positive+1):
                total = positive + negative
                if negative > positive+u:
                    continue
                misses = 0
                for labels in product(range(b), repeat=total):
                    counts = Counter(labels[:positive])
                    counts.subtract(labels[positive:])
                    misses += max(counts.values()) <= 0
                    assert sum(map(abs, counts.values())) <= 2*u
                assert F(misses, b**total) <= F(total-1, b)
        # Stars and bars counts all pairs with l1 <= 2u, overcounting signed vectors.
        assert comb(2*b+2*u, 2*u) <= 1 << (18*u)
    for diff in range(2, 257):
        j = lg(4*diff)
        p = F(1, 1 << j)
        assert F(1, 8) < p*diff <= F(1, 4)
        assert F(1, 4)*diff*p*(1-p)**(diff-1)*(1-diff*p) >= F(9, 512)
    assert (1 - F(9, 512))**128 < F(1, 3)
    # Exact-slice parity on one rail in each pair. Every hypercube edge is unique-output KW.
    m = 5
    rows = range(1 << (2*m))
    def parity(c, z):
        a = (0, 1)
        for j in range(m):
            a = b2(c, 6, a, z[2*j])
        return a[0]
    c, out, _ = compile_window(2*m, m, m, 0, parity)
    v = c.evaluate(rows)[out]
    words = {x: onehot([(x >> j & 1) ^ 1 for j in range(m)], 2) for x in range(1 << m)}
    edges = []
    for x, word in words.items():
        assert v >> word & 1 == x.bit_count() % 2
        if x.bit_count() % 2:
            for j in range(m):
                y = words[x ^ (1 << j)]
                assert (word & ~y).bit_count() == 1
                edges.append((word, y))
    assert F(len(edges)**2, (1 << (m-1))**2) == m*m
    for i in range(2*m):
        here = [(x, y) for x, y in edges if (x & ~y) >> i & 1]
        assert len(here) == len({x for x, _ in here}) == len({y for _, y in here})
    # Rosenbloom's two integer sums encode an antichain on each weight.
    shift = 1 << (2*m)
    points = [(x, x.bit_count()*shift - x) for x in rows]
    for x, (a, b) in enumerate(points):
        for y, (d, e) in enumerate(points):
            if a <= d and b <= e:
                assert (v >> x & 1) <= (v >> y & 1)
    print("VI parity KW edges", len(edges), "leaf floor", m*m, "real grid pairs", len(rows)**2)


def check_andreev():
    def address(c, z):
        parities = [b2(c, 6, z[j], z[j+1]) for j in (4, 6)]
        data = z[:4]
        for p in parities:
            data = [(c.gate("|", c.gate("&", p[1], x[0]), c.gate("&", p[0], y[0])), 0)
                    for x, y in zip(data[::2], data[1::2])]
        return data[0][0]

    c, out, _ = compile_window(16, 8, 8, 0, address)
    def lookup(x):
        j = ((x >> 4 & 3).bit_count() % 2) + 2*((x >> 6 & 3).bit_count() % 2)
        return x >> j & 1
    rows = range(1 << 16)
    assert c.evaluate(rows)[out] == pack(clipped(x, 8, 8, lookup) for x in rows)
    print("VI Andreev full cube", len(rows), "DAG gates", len(c.gates))


def check_indirect():
    # h=2, two pointer blocks, four table bits, one address bit.
    def select(c, p, a, b):
        return tuple(c.gate("|", c.gate("&", p[1], a[j]), c.gate("&", p[0], b[j]))
                     for j in (0, 1))
    def indirect(c, z):
        u, v = (select(c, z[0], z[j], z[j+2]) for j in (1, 2))
        return select(c, v, select(c, u, z[5], z[6]), select(c, u, z[7], z[8]))[0]
    c, out, _ = compile_window(18, 9, 9, 0, indirect)
    rows = [x | (((1 << 9)-1-x) << 9) for x in range(512)]
    v = c.evaluate(rows)[out]
    for block in (0, 1):
        subtables = {pack(v >> (block | (z << (1+2*block)) | (t << 5)) & 1
                          for z in range(4)) for t in range(16)}
        assert subtables == set(range(16))
    # Negative literal replacement in a rational span program for NOT x_0.
    n, k = 6, 3
    vectors = [[i**j for j in range(k)] for i in range(1, n)]
    target = [1, 0, 0]
    for x in range(1 << n):
        chosen = [vectors[i-1] for i in bits(x) if i]
        in_span = bool(chosen) and rank(chosen + [target]) == rank(chosen)
        assert in_span == ((x & ~1).bit_count() >= k)
        if x.bit_count() == k:
            assert in_span == (x % 2 == 0)
    for h in range(12, 120):
        q = 1 << h
        b = q//h
        assert b*h >= q//2
        # Strictly below the counting thresholds, rounded down.
        for t in (1, (1 << (h//2))//4):
            assert (2*t+2)**2 < q and (t+1)**2 < q
        t = (1 << ((h-lg(h))//2))//4
        degree = 4*(t+1)**2*q
        variables = (t+1)**2
        assert degree + variables <= 1 << (4*h)
        assert 4*h*variables < q
    print("VI both pointer blocks realize all 16 tables, rational span replacement checked")


if __name__ == "__main__":
    check_compiler()
    check_rank()
    check_splicing()
    check_windows()
    check_trimming()
    check_span()
    check_kw()
    check_andreev()
    check_indirect()
    print("Seam 38G PASS")
