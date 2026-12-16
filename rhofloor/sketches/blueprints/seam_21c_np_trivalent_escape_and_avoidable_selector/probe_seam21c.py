"""Seam 21C. Run with assertions, one CPU, no external dependencies."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import os
import random

rng = random.Random(2103)


def parity(x):
    return x.bit_count() & 1


def ball(n, d):
    return sum(comb(n, k) for k in range(min(n, d) + 1))


def binary_rank(rows):
    pivots = {}
    for a in rows:
        while a:
            j = a.bit_length()
            if j not in pivots:
                pivots[j] = a
                break
            a ^= pivots[j]
    return len(pivots)


def rational_rank(rows):
    # Rational matrices have the same rank over C.
    base = {}
    for a in rows:
        a = list(map(Fraction, a))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in base:
                base[i] = [x / a[i] for x in a]
                break
            a = [x - a[i] * y for x, y in zip(a, base[i])]
    return len(base)


class Net:
    """Functional gates plus free internal bits. Contract by unique traces."""
    def __init__(self, outer, free):
        self.ext = outer
        self.free = free
        self.ops = []
        self.minus = []

    def gate(self, a, b, op):
        out = self.ext + self.free + len(self.ops)
        assert 0 <= a < out and 0 <= b < out
        self.ops.append((a, b, op))
        return out

    def volume(self):
        # Each variable has one leg per occurrence. Add equality trees to
        # join them. An internal degree-two variable is a single wire.
        deg = [1] * self.ext + [0] * self.free + [1] * len(self.ops)
        for a, b, _ in self.ops:
            deg[a] += 1
            deg[b] += 1
        for i in self.minus + [len(deg) - 1]:
            deg[i] += 1
        assert min(deg) >= 1
        copies = sum(max(0, v - 2) for v in deg)
        ends = deg.count(1)  # all-ones pins
        tables = len(self.ops) + len(self.minus) + 1 + copies + ends
        wires = sum(max(1, 2*v - 3) for v in deg)
        assert 2*wires == 3*(len(self.ops) + copies) + ends + len(self.minus) + 1 + self.ext
        return tables + wires

    def contract(self, x):
        total = 0
        for y in product((0, 1), repeat=self.free):
            u = list(x) + list(y)
            for a, b, op in self.ops:
                u.append((op >> (2*u[a] + u[b])) & 1)
            total += u[-1] * (-1)**sum(u[i] for i in self.minus)
        return total


def toy_net(signed):
    # Exterior x0,x1,y0,y1. Witness w chooses an intersection.
    # Signed filters are all, then w=0. 0b0100 means a AND NOT b.
    g = Net(4, 5 if signed else 1)
    a = g.gate(0, 2, 8)
    b = g.gate(1, 3, 8)

    def check(w):
        return g.gate(g.gate(a, w, 4), g.gate(b, w, 8), 14)

    if not signed:
        check(4)
        return g
    root = 4
    g.minus.append(root)
    both = []
    for j, (take, w) in enumerate(((5, 6), (7, 8))):
        g.minus.append(take)
        hit = check(w) if j == 0 else g.gate(a, w, 4)
        chosen = g.gate(g.gate(root, take, 8), hit, 8)
        both.append(g.gate(chosen, g.gate(take, w, 1), 14))
    g.gate(*both, 8)
    return g


def tensors():
    a, b = toy_net(False), toy_net(True)
    for x in product((0, 1), repeat=4):
        expected = x[0]*x[2] + x[1]*x[3]
        assert a.contract(x) == expected
        assert b.contract(x) == int(expected > 0)
    print("trivalent volumes (direct, signed)", a.volume(), b.volume())
    for k in range(1, 6):
        n = 1 << k
        cnt = [[(x & y).bit_count() for y in range(n)] for x in range(n)]
        ind = [[int(c > 0) for c in row] for row in cnt]
        assert rational_rank(cnt) == k and rational_rank(ind) == n - 1
        for m, expected in ((cnt, k), (ind, n-1)):
            assert binary_rank(sum((c & 1) << j for j, c in enumerate(row))
                               for row in m) == expected
        for x, y in product(range(n), repeat=2):
            hits = [((x & y) >> i) & 1 for i in range(k)]
            assert ind[x][y] == int(any(hits)) == 1-prod(1-c for c in hits)
            assert (min(0 if z else float("inf") for z in hits) == 0) == bool(ind[x][y])
        assert all(ind[1 << i][1 << j] == int(i == j) for i, j in product(range(k), repeat=2))
        # Unique symmetric multilinear interpolant for OR on k inputs.
        assert sum((-1)**(k-x.bit_count()) * int(x != 0) for x in range(n)) == (-1)**(k-1)
    print("intersection widths 1..5, final ranks (count, support, Boolean)", k, n-1, k)


def isolation():
    # All 256 predicates on three witness bits and all binary affine maps.
    # Store a histogram of zero fibers, including empty fibers.
    masks = [sum((parity(a & w) ^ c) << w for w in range(8))
             for a in range(8) for c in (0, 1)]
    hist = {255: 1}
    sources = [[] for _ in range(256)]
    chosen = set()
    worst = Fraction(1)
    for k in range(1, 5):
        nxt = {}
        for a, cnt in hist.items():
            for v in masks:
                nxt[a & v] = nxt.get(a & v, 0) + cnt
        hist = nxt
        assert sum(hist.values()) == 16**k
        for w in range(1, 256):
            s = w.bit_count()
            if k != (s-1).bit_length() + 1:
                continue
            singles = sum(c for f, c in hist.items() if (w & f).bit_count() == 1)
            p = Fraction(singles, 16**k)
            worst = min(worst, p)
            assert p >= Fraction(s, 2**k)*(1-Fraction(s-1, 2**k)) >= Fraction(1, 8)
            sources[w] = [f for f in hist if (w & f).bit_count() == 1]
            chosen.add(max(sources[w], key=lambda f: (f.bit_count(), f)))
    assert all(sources[1:])
    def lift(w):
        return 1-prod(1-(w & f).bit_count() for f in chosen)
    for w in range(256):
        assert lift(w) == int(w != 0)
    assert 1-(1-2)*(1-3) != 1  # no isolated slice
    # No set of <M masks can isolate all nonempty subsets of an M-set.
    for m in range(1, 6):
        assert all(any(all((v & x).bit_count() != 1 for x in group)
                       for v in range(1, 1 << m))
                   for group in combinations(range(1, 1 << m), m-1))
        assert all(any((v & (1 << i)).bit_count() == 1 for i in range(m))
                   for v in range(1, 1 << m))
    for table in range(1 << 16):
        inner = sum((1-lift((table >> (4*i)) & 15)) << i for i in range(4))
        assert 1-lift(inner) == int(all((table >> (4*i)) & 15 for i in range(4)))
    for n in range(1, 30):
        assert 2**n * 7**(8*(n+1)) < 8**(8*(n+1))
    print("isolation min", worst, "filters", len(chosen), "alternating predicates", 1 << 16)


def two_local():
    path = {a*b + 2*b*c + 4*c*d for a, b, c, d in product((0, 1), repeat=4)}
    assert set(range(8)) - path == {5}
    assert all(len({(parity(x & i), parity(x & j)) for x in path}) == 4
               for i, j in combinations(range(1, 8), 2))
    # Normalize by flipping each output and permuting distinct outputs.
    # A map on three seeds has 18 nonconstant two-local functions modulo NOT.
    funcs = set()
    for a, b in combinations(range(3), 2):
        for op in range(16):
            col = sum(((op >> (2*((i >> a) & 1) + ((i >> b) & 1))) & 1) << i
                      for i in range(8))
            funcs.add(min(col, 255 ^ col))
    funcs.remove(0)
    assert len(funcs) == 18
    checked = survivors = 0
    for fs in combinations(sorted(funcs), 4):
        checked += 1
        if binary_rank(fs) < 4:
            continue
        survivors += 1
        triples = (set(sum(((f >> i) & 1) << j for j, f in enumerate(t)) for i in range(8))
                   for t in combinations(fs, 3))
        assert any(len(p) < 8 for p in triples)
    print("two-local normalized tuples", checked, "full affine rank", survivors)

    # A three-local near-counterexample. Image is a quadratic graph.
    # All projections onto three independent forms surject by character bounds.
    words = []
    for z in range(512):
        a, b, c = z & 7, (z >> 3) & 7, z >> 6
        h = (a & b) ^ c
        words.append(a | (b << 3) | (h << 6) | (parity(c) << 9))
    assert len(set(words)) == len(words)
    bias = max(abs(sum((-1)**parity(v & y) for y in words)) for v in range(1, 1024))
    assert 7*bias < len(words)
    print("three-local quadratic graph max Walsh sum", bias, "of", len(words))


def mc_dimension():
    # Random affine-AND circuits. Project to input-form quotient implicitly
    # by grouping seeds with identical nonlinear input forms.
    for n in range(2, 9):
        for s in range(1, 5):
            for stretch in (1, 2, 3):
                m = n + stretch
                gates = [(rng.randrange(1 << (n+j)), rng.randrange(1 << (n+j)))
                         for j in range(s)]
                out = [rng.randrange(1 << (n+s)) for _ in range(m)]
                raw = [a % (1 << n) for g in gates for a in g]
                h = binary_rank(raw)
                ker = [x for x in range(1 << n) if all(not parity(a & x) for a in raw)]
                def evaluate(x):
                    for j, (a, b) in enumerate(gates):
                        x |= (parity(a & x) & parity(b & x)) << (n+j)
                    return sum(parity(a & x) << j for j, a in enumerate(out))
                vals = [evaluate(x) for x in range(1 << n)]
                for k in ker:
                    assert all(vals[x ^ k] == vals[x] ^ vals[k] for x in range(1 << n))
                dirs = [vals[k] for k in ker]
                masks = [a for a in range(1, 1 << m) if all(not parity(a & u) for u in dirs)]
                assert len(masks) + 1 >= 1 << (h + stretch)
                use = []
                for a in masks:
                    if binary_rank(use + [a]) > len(use):
                        use.append(a)
                    if len(use) == h+stretch:
                        break
                images = {sum(parity(a & x) << j for j, a in enumerate(use)) for x in vals}
                assert len(images) <= 1 << h
                d = next(j for j in range(h+2) if ball(h+stretch, j) > (1 << h))
                assert d <= s+1 and not all(x in vals for x in range(1 << m) if x.bit_count() <= d)
    print("nonlinear input quotients", 7*4*3)


class Field:
    def __init__(self, d, p):
        self.d, self.q = d, 1 << d
        self.mul = []
        for a in range(self.q):
            row = []
            for b in range(self.q):
                z, x = 0, a
                for i in range(d):
                    if b & (1 << i):
                        z ^= x
                    x <<= 1
                    if x >= self.q:
                        x ^= p
                row.append(z)
            self.mul.append(row)
        assert all(len(set(row)) == self.q for row in self.mul[1:])
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

    def ev(self, c, x):
        out = 0
        for a in reversed(c):
            out = self.mul[x][out] ^ a
        return out

    def interpolate(self, pairs, size):
        assert len(pairs) <= size
        poly, van = [0]*size, [1]
        for x, y in pairs:
            alpha = self.mul[y ^ self.ev(poly, x)][self.inv[self.ev(van, x)]]
            for i, f in enumerate(van):
                poly[i] ^= self.mul[f][alpha]
            van = [self.mul[f][x] ^ g for f, g in zip(van + [0], [0] + van)]
        assert all(self.ev(poly, x) == y for x, y in pairs)
        return poly

    def forms(self, x, count, start):
        f = [0]*self.d
        c = 1
        for j in range(count):
            for k in range(self.d):
                digit = self.mul[c][1 << k]
                for h in range(self.d):
                    if (digit >> h) & 1:
                        f[h] |= 1 << (start + self.d*j + k)
            c = self.mul[c][x]
        return f, c


def small_fibers():
    # The 256 actual binary-linear masks including lambda=0.
    weights = [sum(1-parity(x & y) for x in range(256)) for y in range(256)]
    assert weights == [256]+[128]*255
    assert Fraction(sum(weights), 256) == Fraction(257, 2)
    # First GS transition over F_256. Verify the stated source/child counts.
    field = Field(8, 0x11B)
    def power(x, n):
        y = 1
        for _ in range(n):
            y = field.mul[y][x]
        return y
    traces = [power(x, 16) ^ x for x in range(256)]
    sources = [x for x in range(256) if traces[x]]
    assert len(sources) == 240
    for x in sources:
        rhs = field.mul[power(x, 16)][field.inv[power(x, 15) ^ 1]]
        assert rhs and traces.count(rhs) == 16
    f = Field(2, 7)
    # Short Reed-Solomon model, mask is a monic quadratic.
    count = 0
    for shift in product(range(4), repeat=4):
        for j in range(4):
            words = []
            for b in range(4):
                a = shift[j] ^ f.ev([0, b, 1], j)
                vals = [f.ev([a, b, 1], x) ^ shift[x] for x in range(4)]
                assert vals[j] == 0
                words.append(vals)
            assert sum(w.count(0) for w in words) == 4 + 3
            assert min(8 + 2*w.count(0) for w in words) <= 11
            count += 1
    print("all small selector shifts and forced positions", count)


def pack(d, digits):
    return sum(x << (d*i) for i, x in enumerate(digits))


def support(value):
    while value:
        p = value & -value
        yield p.bit_length() - 1
        value ^= p


class Local:
    """All additional wires are guesses. Emit one check per guess."""
    def __init__(self):
        self.F, self.H = Field(3, 0b1011), Field(6, 0b1000011)
        self.base = 12 + 48*6 + 6
        self.ops, self.out, self.cw, self.vw = [], [], [], []
        for i in range(8):
            forms, v = self.F.forms(i, 4, 0)
            self.cw.append([self.linear(a, (v >> j) & 1) for j, a in enumerate(forms)])
        for i in range(64):
            forms, _ = self.H.forms(i, 48, 12)
            self.vw.append([self.linear(a, 0) for a in forms])
            for j, w in enumerate(self.vw[-1]):
                u = [self.gate(w, w, True, 0)] + [self.gate(c, w, True, 0) for t, c in enumerate(self.cw[i//8])
                           if (i >> t) & 1]
                u.append(self.base-6+j)  # per-column constant baseline
                self.out.append(self.fold(u, 0))

    def gate(self, a, b, mul, flip):
        j = self.base + len(self.ops)
        assert 0 <= a < j and 0 <= b < j
        self.ops.append((a, b, mul, flip))
        return j

    def fold(self, u, flip):
        t = u[0]
        for j, v in enumerate(u[1:]):
            t = self.gate(t, v, False, flip if j == 0 else 0)
        if len(u) == 1 and flip:
            raise AssertionError("unexpected unary negation")
        return t

    def linear(self, mask, flip):
        return self.fold(list(support(mask)), flip)

    def trace(self, seed, e, skip=False):
        a = [(seed >> j) & 1 for j in range(self.base)]
        checks = format(e, '0%db' % len(self.ops))[::-1]
        for err, (u, v, mul, flip) in zip(checks, self.ops, strict=True):
            val = (a[u] & a[v] if not skip else 0) if mul else (a[u] ^ a[v])
            a.append(val ^ flip ^ (err == "1"))
        return a

    def output(self, a):
        return pack(1, [a[i] for i in self.out])

    def syndromes(self, a):
        return int("".join(str(a[self.base+j] ^ flip ^ ((a[u] & a[v]) if mul else (a[u] ^ a[v])))
                           for j, (u, v, mul, flip) in enumerate(self.ops))[::-1], 2)

    def symbols(self, bits, positions):
        return [pack(1, [bits[i] for i in js]) for js in positions]

    def realize(self, e, baseline, errs):
        a = self.trace(0, e)
        off = self.nominal
        delta = [x ^ y for x, y in zip(self.symbols(a, self.cw), self.symbols(off, self.cw))]
        ve = self.symbols(a, self.vw)
        # Remove just the additive post-product translation.
        tau = self.output(self.trace(0, e, skip=True))
        blocks = {x//8 for x in errs}
        assert len(blocks) <= 3
        for j in range(8):
            if len(blocks) == 4:
                break
            blocks.add(j)
        # Vary the prescription on one non-required block if necessary.
        spare = next(x for x in blocks if not any(y//8 == x for y in errs))
        for value in range(8):
            s = self.F.interpolate([(i, delta[i] ^ self.F.ev([0]*4+[1], i)
                                     ^ (value if i == spare else 0)) for i in sorted(blocks)], 4)
            c = [self.F.ev(s+[1], i) ^ delta[i] for i in range(8)]
            active = [i for i in range(64) if not parity(c[i//8] & (i % 8))]
            if len(active) <= 48:
                break
        assert len(active) <= 48 and set(errs) <= set(active)
        v = self.H.interpolate([(i, ve[i] ^ errs.get(i, 0)) for i in active], 48)
        seed = pack(3, s) | (pack(6, v+[baseline]) << 12)
        a = self.trace(seed, e)
        assert self.syndromes(a) == e and self.symbols(a, self.cw) == c
        goal = pack(6, [baseline ^ errs.get(i, 0) for i in range(64)])
        assert self.output(a) ^ tau == goal
        return len(active), tau


def coded():
    p = Local()
    p.nominal = p.trace(0, 0)
    maximum = 0
    target = pack(6, range(64))
    for w in range(4096):
        s = [(w >> (3*j)) & 7 for j in range(4)] + [1]
        c = [p.F.ev(s, i) for i in range(8)]
        assert c.count(0) <= 4
        active = [i for i in range(64) if not parity(c[i//8] & (i % 8))]
        assert len(active) == 32 + 4*c.count(0) <= 48
        # Every inactive row must equal one common constant. Our target
        # uses distinct symbols, including on any two inactive rows.
        assert len({(target >> (6*i)) & 63 for i in set(range(64))-set(active)}) >= 2
        maximum = max(maximum, len(active))
    trials = 0
    for k in range(4):
        for inds in combinations(range(8), k):
            for _ in range(2):
                errs = {i*8+rng.randrange(8): rng.randrange(1, 64) for i in inds}
                e = rng.getrandbits(len(p.ops))
                p.realize(e, rng.randrange(64), errs)
                trials += 1
    for _ in range(20):
        e = sum(1 << i for i in rng.sample(range(len(p.ops)), rng.randrange(4)))
        _, tau = p.realize(e, 0, {})
        assert tau.bit_count() <= e.bit_count()
        raw = sum(1 << i for i in rng.sample(range(384), 3-e.bit_count()))
        err = {j: ((raw ^ tau) >> (6*j)) & 63 for j in range(64)}
        p.realize(e, 0, {j: v for j, v in err.items() if v})
    assert p.base == 306 and len(p.out) == 384
    print("RS selector seeds", 4096, "largest mask", maximum, "reconstructions", trials,
          "checks", len(p.ops), "stretch", len(p.out)-p.base)


def majority():
    # Exhaust all affine polynomials on seven bits, and pairs of affine
    # outputs on two disjoint triples (all cross terms allowed at degree 1).
    for h in (3, 5, 7, 9):
        half = (h-1)//2
        vals = sum((x.bit_count() > half) << x for x in range(1 << h))
        full = (1 << (1 << h))-1
        forms = [sum(parity(a & x) << x for x in range(1 << h)) for a in range(1 << h)]
        assert min((vals ^ u ^ c).bit_count() for u in forms for c in (0, full)) >= (
            2*ball(h, (h-2)//2) - (1 << (h-1)))
    x1 = sum(((x & 7).bit_count() > 1) << x for x in range(64))
    x2 = sum(((x >> 3).bit_count() > 1) << x for x in range(64))
    forms = [sum((parity(a & x) ^ c) << x for x in range(64)) for a in range(64) for c in (0, 1)]
    uni = 64
    for u, v in product(forms, repeat=2):
        r, s = u ^ x1, v ^ x2
        assert min(r.bit_count(), s.bit_count(), (r ^ s).bit_count()) >= 16
        assert 2*(r | s).bit_count() == r.bit_count() + s.bit_count() + (r ^ s).bit_count()
        uni = min(uni, (r | s).bit_count())
    print("joint affine-vs-majority trials", len(forms)**2, "minimum row distance", uni, "/64")


def sparse_lookup():
    queries = 0
    for n in (3, 5, 8):
        if n == 3:
            sets = [set(support(v)) for v in range(256)]
        else:
            sets = [set(rng.sample(range(1 << n), i)) for i in range(1, 1 << n, 7)]
        for s in sets:
            remaining = set(s)
            stages = []
            while remaining:
                w = len(remaining)
                p = (2*w-1).bit_length()
                for _ in range(100):
                    forms = [rng.randrange(1 << n) for _ in range(p)]
                    groups = {}
                    for x in remaining:
                        a = pack(1, [parity(x & f) for f in forms])
                        groups.setdefault(a, []).append(x)
                    single = {i: g[0]+(1 << n) for i, g in groups.items() if len(g) == 1}
                    if 2*len(single) >= w:
                        break
                assert 2*len(single) >= w
                remaining -= {v-(1 << n) for v in single.values()}
                # Split into a low address and a high one. Vector lookup
                # by the two sets of indicators and one final selection.
                u = min(p, (((1 << p)*(n+1)).bit_length()-1)//2)
                blocks = [[single.get(a | (b << u), 0) for a in range(1 << u)]
                          for b in range(1 << (p-u))]
                stages.append((forms, u, blocks))
            assert len(stages) <= len(s).bit_length()
            for x in range(1 << n):
                count = 0
                for forms, u, blocks in stages:
                    index = pack(1, [parity(x & f) for f in forms])
                    word = blocks[index >> u][index & ((1 << u)-1)]
                    count += int(word == x+(1 << n))
                assert count == int(x in s)
                queries += 1
    print("sparse membership queries", queries)


def selection():
    # Form exact one-gate family on three bits and screen a list.
    xs = [sum(((i >> j) & 1) << i for i in range(8)) for j in range(3)]
    small = set()
    for a, b, gate in product(xs, xs, range(16)):
        small.add(sum(((gate >> (2*((a >> i) & 1)+((b >> i) & 1))) & 1) << i
                      for i in range(8)))
    candidate = next(x for x in (0, xs[0], xs[0] ^ xs[2], 0x80) if x not in small)
    assert candidate == 128
    assert all(((candidate >> (i & 7)) & 1) == int((i & 7) == 7) for i in range(128))
    # Every independent system on three table forms has a sparse witness.
    systems = 0
    for masks in combinations(range(1, 32), 3):
        if binary_rank(masks) != 3:
            continue
        assert len({tuple(parity(a & x) for a in masks) for x in range(32)
                    if x.bit_count() <= 3}) == 8
        systems += 1
    for k in range(5, 51, 5):
        n = 1 << (10*k)
        s = 1 << (11*k)
        b = (2*s+1)*(s+n+1).bit_length()+4*s
        d = (2*b-1).bit_length()
        assert d < n and 2*b <= (1 << d) < 4*b and n < b
        if k >= 15:
            assert 2*d*32*n < s
    # Edge-score Lipschitz test on a nonuniform endpoint law.
    edges = [(0, 1, -2, 0), (1, 3, 5, 1), (1, 5, 1, 0)]
    def score(z):
        return sum(c*(((z >> i) ^ (z >> j) ^ f) & 1) for i, j, c, f in edges)
    for x, y in product(range(64), repeat=2):
        v = x ^ y
        loss = sum(abs(c)*(((v >> i) & 1)+((v >> j) & 1)) for i, j, c, _ in edges)
        assert abs(score(x)-score(y)) <= loss
    # A low-mass subcube can be one entire projected image.
    for k in range(1, 8):
        assert sum((i >> 2) == 0 for i in range(4 << k)) == 4
        assert all((i >> 2) == 0 for i in range(4))
    # Show the true failure probabilities for random parity zero tests.
    for n in range(1, 6):
        for z in range(1, 1 << n):
            zeros = sum(parity(a & z) == 0 for a in range(1 << n))
            assert zeros**4 * 16 == 1 << (4*n)
    # Involution with one spare bit. All table choices of two-bit functions.
    for table in range(16):
        perm = [i ^ (((table >> (i & 3)) & 1) << 2) for i in range(16)]
        assert all(perm[perm[i]] == i for i in range(16))
        assert sum(perm[i] > i for i in range(16)) % 2 == 0
    print("screened table", hex(candidate), "independent systems", systems, "edge pairs", 64**2)


def budgets():
    for j in (1, 2, 7, 31, 255, 4095):
        r = 8 * 16**(j+1)
        t = 256*r
        m = t.bit_length()-1
        assert r == (1 << (4*j+7)) and t == 1 << m
        assert r <= 240 * 16**j and t <= 240 * 16**(j+2)
        assert 5*r//16 - 2*(r//8) >= r//32 + 1
        assert 29*t//32 - 1 - 21*t//32 >= 2*(t//8)-1
        assert 256*r//32 + Fraction(31*r, 32)*Fraction(257, 2) < 21*t//32
        d = max(k for k in range(m+1) if k**3 <= m)
        assert 5*r//16 + 29*t//32 + ball(m, d) < t
    # Exact binomial central-strip check where the crude distance proof works.
    for h, d in ((10001, 2), (50001, 5), (100001, 10)):
        strip = sum(comb(h, i) for i in range((h-d-1)//2+1, (h+1)//2))
        assert 3*((1 << (h-1))-2*strip)*32 > 42*(1 << h)
    for a in (1, 2, 4):
        for p in (12, 24, 48, 96):
            n = 1 << p
            s = n**a
            def desc(x):
                return x*(2*n+x+1)+n+x+1
            A = desc(s)+desc(n)+1
            d = (32*A-1).bit_length()
            assert d <= 3*a*p and s == 1 << (a*p)
            assert 32*A <= (1 << d) < 64*A
            short = max(128*A, 4096*n*n)*2*n
            assert 256*A*n <= short <= 8192*A*n
            assert 2*d < s and 3*n < (1 << d)
            assert 951301 > 256909 and (951301*n+256908)//256909 > n+1
            assert all(ball(n+1, j) <= ball(n, 2*j) for j in range(1, 5))
    for h in (1, 2, 3, 4):
        for power in (1, 16, 64, 256):
            d = (16+power)**h
            m = d**3 + (3-d**3) % 4
            assert d**3 <= m < (d+1)**3 and m % 4 == 3
            assert (16+power)**h <= d and (17+power)**h > d
            assert Fraction(1 << power, 1 << (16+power)) == Fraction(1, 65536)
    print("tower, majority tail and matching parameter checks passed")


if __name__ == "__main__":
    assert os.sched_getaffinity(0) == {6}
    assert __debug__
    tensors()
    isolation()
    two_local()
    mc_dimension()
    small_fibers()
    coded()
    majority()
    sparse_lookup()
    selection()
    budgets()
    print("PASS")
