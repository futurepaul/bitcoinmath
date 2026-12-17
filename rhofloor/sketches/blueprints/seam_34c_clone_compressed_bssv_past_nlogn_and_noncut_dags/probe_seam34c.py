if not __debug__: raise RuntimeError("checks require assertions")

"""Finite checks for Seam 34C. No external packages or numerical approximation."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, gcd
from random import Random

rng = Random(340034)


def bits(n):
    return product(range(2), repeat=n)


def indices(s):
    return tuple(i for i in range(s.bit_length()) if s >> i & 1)


def take(s, k):
    for sel in combinations(indices(s), k):
        yield sum(1 << i for i in sel)


def parity(s):
    return s.bit_count() & 1


def word(x, d, offsets, h):
    assert all(0 <= a < d and 0 <= b < d for a, b in offsets)
    return sum((sum((x >> (a ^ j)) & (x >> (b ^ j)) & 1
                    for a, b in offsets) & 1) << j for j in range(h))


def code(i, width):
    assert 0 <= i < 1 << width
    return format(i, "0%db" % width)


def core_length(f, clauses):
    return f + 1 + 2 * clauses.bit_length() - 1 + 3 * clauses * (f + 1)


def scales():
    fits = rejected = 0
    for a in (128, 256, 512, 1024, 2048, 4096):
        n, b = 1 << a, 1 << (a // 2)
        u = 1 << ((a // 2).bit_length() - 1)
        v = 1 << ((a // 8).bit_length() - 1)
        d, ell = n * u, (n * u).bit_length() - 1
        q = 1 << (a // 64)
        h = 4 * ell * q
        j = 2 * q * h
        assert d == 1 << ell and 2 * ell * q * 2 == h
        assert j**8 <= n and n * b * j**8 * 2 < b**8
        assert j*j*100 < d
        # Costs for a shared-minterm library, high indicators, name output,
        # flag mux, dictionary and generous address/comparison circuitry.
        lib = v * v.bit_length() + v * (1 << v)
        per = lib + (8*b // v) * 3*a + 24*b + 2*(1 << u)
        req = 64*j*b*(a+u+ell)
        assert lib < b and req < n
        gates = b*per + req
        clauses = 4*gates + 16*n + 3*b + h + 2
        names = gates + b*((1 << u) + 8*b + u + a) + h + 2*ell*q + 3
        f = a + 20
        budget = (1 << 20) * n * a
        assert clauses < 65536*n and names < 1 << f
        assert core_length(f, clauses) <= budget
        assert 2**21*d <= budget and (1 << 20)*4*n*(a+2) < (1 << 25)*d
        # A private gate for each bit with a binary name costs a fresh log.
        assert core_length(f, d) > 3*a*d
        for num in (1, 2, 3):
            s = 1 << (a*num // 4)
            for k in (2, 4, 8, 16, 32, 64):
                for denom in (k**10, 2):
                    e = k**4 * denom**k
                    floor = F(d, 2*denom**k)
                    if 100*e*(s + budget.bit_length() + 1) < floor:
                        fits += 1
                        assert e <= d
                        t = (k-2)*d
                        assert ((t+d+e-1)//e)*e <= k*d
                    else:
                        rejected += 1
    assert fits and rejected
    print("ledger", fits, rejected)


class CNF:
    """Signed names are +/- (index+1) internally. The wire name starts at 0."""
    def __init__(self, count):
        self.n = count
        self.ops = []
        self.clauses = []

    def new(self):
        self.n += 1
        return self.n

    def add(self, *ls):
        assert 1 <= len(ls) <= 3
        self.clauses.append(ls + (ls[-1],)*(3-len(ls)))

    def binary(self, a, b, op):
        y = self.new()
        self.ops.append((y, a, b, op))
        for i, j in bits(2):
            self.add(-a if i else a, -b if j else b,
                     y if op >> (2*i+j) & 1 else -y)
        return y

    def both(self, a, b):
        return self.binary(a, b, 8)

    def either(self, a, b):
        return self.binary(a, b, 14)

    def xor(self, a, b):
        return self.binary(a, b, 6)

    def mux(self, sel, ins):
        for t in sel:
            ins = [self.either(self.both(-t, x), self.both(t, y))
                   for x, y in zip(ins[::2], ins[1::2])]
        assert len(ins) == 1
        return ins[0]

    def serialize(self, f):
        c = len(self.clauses)
        hdr = "1"*f + "0" + "0"*(c.bit_length()-1) + bin(c)[2:]
        body = "".join(str(int(t < 0)) + code(abs(t)-1, f)
                       for cl in self.clauses for t in cl)
        assert len(hdr+body) == core_length(f, c)
        return hdr + body

    def run(self, init):
        vals = [None] * (self.n+1)
        for wire, val in init.items():
            vals[wire] = val

        def get(lit):
            return vals[abs(lit)] ^ int(lit < 0)

        for y, a, b, op in self.ops:
            vals[y] = (op >> (2*get(a)+get(b))) & 1
        assert all(v is not None for v in vals[1:])
        return all(get(i) or get(j) or get(k) for i, j, k in self.clauses)


def instance(x, target):
    # N=16, u=2. Each bucket sees all cells twice via eight rotations.
    # Tiny muxes replace the asymptotic high/low library.
    f = CNF(16)
    root = f.new()
    f.add(root)
    words, slots, names = [], [], []
    for b in range(4):
        w = [f.new(), f.new()]
        words.append(w)
        for top in range(2):
            prev = f.both(root, w[1] if top else -w[1])
            for low in range(2):
                y = 1 + 4*b + 2*top + low
                a = w[0] if low else -w[0]
                f.ops.append((y, prev, a, 8))
                f.add(-y, prev)
                f.add(-y, a)
                f.add(y, -prev, -a)
        slot = [f.new() for _ in range(5)]
        slots.append(slot)
        cells = [(4*b + 4*(i//4) + i % 4) % 16 for i in range(32)]
        flags = []
        for cell in cells:
            y = f.new()
            idx = 1 + 4*b + ((x >> (2*cell)) & 3)
            f.add(-y, idx)
            f.add(y, -idx)
            f.ops.append((y, idx, idx, 8))
            flags.append(y)
        f.add(f.mux(slot, flags))
        names.append([f.mux(slot, [root if cell >> j & 1 else -root for cell in cells])
                      for j in range(4)])
    off = [[f.new() for _ in range(5)] for _ in range(2)]
    for j in range(2):
        pair = []
        for addr in off:
            hit, value = -root, -root
            for name, w in zip(names, words):
                eq = root
                for p, t in zip(addr[1:], name):
                    eq = f.both(eq, -f.xor(p, t))
                hit = f.either(hit, eq)
                value = f.either(value, f.both(eq, f.mux(
                    [-addr[0] if j else addr[0]], w)))
            f.add(hit)
            pair.append(value)
        out = f.both(*pair)
        f.add(out if target >> j & 1 else -out)

    def assignment(a, b, corrupt=False):
        used = list(dict.fromkeys([a//2, b//2]))
        init = {root: 1}
        for wires, value in zip(off, (a, b)):
            for pos, wire in enumerate(wires):
                init[wire] = value >> pos & 1
        for i, (slot, w) in enumerate(zip(slots, words)):
            cell = used[i] if i < len(used) else 0
            s = (cell - 4*i) % 16
            for pos, wire in enumerate(slot):
                init[wire] = s >> pos & 1
            for pos, wire in enumerate(w):
                init[wire] = ((x >> (2*cell+pos)) & 1) ^ int(corrupt and i == pos == 0)
        return init
    return f, assignment


def encoded():
    x = 0x928DE497
    base, _ = instance(x, 0)
    enc = base.serialize(24)
    seen = set()
    for i in range(32):
        other = instance(x ^ (1 << i), 0)[0].serialize(24)
        diff = {j for j in range(len(enc)) if enc[j] != other[j]}
        # Eight copies, two implications per copy, repeated final literal.
        assert len(diff) == 32 and not (seen & diff)
        seen.update(diff)
    assert len(seen) == 32*32
    tested = successes = wrong = 0
    for target in range(4):
        f, assign = instance(x, target)
        assert len(f.serialize(24)) == len(enc)
        for a in range(32):
            for b in (a, a ^ 1, (7*a+11) % 32, 31-a):
                expected = word(x, 32, [(a, b)], 2) == target
                assert f.run(assign(a, b)) == expected
                if expected:
                    successes += 1
                    assert not f.run(assign(a, b, True))
                else:
                    wrong += 1
                tested += 1
    assert tested == successes + wrong and wrong == 3*successes
    print("CNF", len(enc), len(base.clauses), len(seen), tested, successes)


def run_blocks(x, fixed=None):
    # Each epoch sweeps two bits and adds one adaptive read. Checkpoints
    # are public levels carrying the one-bit state. Do not abort on failure.
    state, hist, traces, counts = 0, [], [], [0]*8
    for i in range(4):
        if fixed is not None:
            state = fixed[i-1] if i else 0
        a, b = 2*i, 2*i+1
        c = (2*i+2+((x >> a ^ state) & 1)) % 8
        state ^= ((x >> b) & (x >> c)) & 1
        hist.append(state)
        traces.append((a, b, c))
        for t in traces[-1]:
            counts[t] += 1
    return tuple(hist), tuple(traces), tuple(counts)


def split(traces, colors):
    red, blue, grey = [sum(1 << i for i in {j for l, t in enumerate(traces)
                                           if colors[l] == color for j in t})
                       for color in range(3)]
    assert red | blue | grey == 255
    return 255 ^ (blue | grey), 255 ^ (red | grey), red & ~grey


def partitions():
    runs = [run_blocks(x) for x in range(256)]
    checkpoints = {run[0] for run in runs}
    assert len(checkpoints) > 1
    for hist in checkpoints:
        for x in range(256):
            assert (run_blocks(x, hist)[0] == hist) == (runs[x][0] == hist)
    rectangles = changes = crosses = unsafe = ambig = badsmall = 0
    for colors in product(range(3), repeat=4):
        labels = [split(t, colors) for _, t, _ in runs]
        # Independent stem volume check for a fixed forest, including failures.
        hist = (0,)*4
        fixed = [split(run_blocks(x, hist)[1], colors) for x in range(256)]
        for side in (0, 1):
            stems = defaultdict(list)
            for x, lab in enumerate(fixed):
                mask = lab[side]
                stems[mask, x & ~mask].append(x)
            assert sum(1 << mask.bit_count() for mask, _ in stems) == 256
            for (mask, _), xs in stems.items():
                assert len(xs) == 1 << mask.bit_count()
                if side == 1:
                    assert len({fixed[x][2] for x in xs}) == 1
                else:
                    ambig += len({fixed[x][1] for x in xs}) > 1
        for ratio in (1, 2):
            groups = defaultdict(set)
            active = set()
            for x, (red, v, pool) in enumerate(labels):
                r, b = red.bit_count(), v.bit_count()
                m = ratio*b
                if not b or m > r or pool.bit_count() > 2*r:
                    continue
                active.add(x)
                for u in take(red, m):
                    groups[runs[x][0], r, b, u, v, x & ~(u | v)].add(x)
            mass = Counter()
            fails = Counter()
            for key, xs in groups.items():
                hist, r, b, u, v, out = key
                m = u.bit_count()
                left, right = {x & u for x in xs}, {x & v for x in xs}
                assert xs == {out | l | t for l in left for t in right}
                weight = F(1, comb(r, m))
                rectangles += 1
                for x in xs:
                    mass[x] += weight
                if 2*len(left) < 1 << m:
                    fails[hist, r, b, 0] += weight*len(xs)
                if 2*len(right) < 1 << b:
                    fails[hist, r, b, 1] += weight*len(xs)
                if min(len(left), len(right)) < 2:
                    continue
                for y, z in product(xs, repeat=2):
                    t = out | (y & u) | (z & v)
                    assert runs[t][0] == hist and t in xs
                    assert labels[t] == (labels[z][0], v, labels[y][2])
                    for i, color in enumerate(colors):
                        assert runs[t][1][i] == runs[z if color == 1 else y][1][i]
                    changes += labels[y][0] != labels[z][0]
                    crosses += 1
            assert mass == Counter({x: 1 for x in active})
            for (_, r, b, side), amount in fails.items():
                m = ratio*b
                bound = comb(8, b) if not side else F(comb(2*r, m), comb(r, m))
                assert amount <= 128*bound
                badsmall += 1
        # Negative control. Ignore the red-path constraint on the blue core.
        for x, (red, v, _) in enumerate(labels):
            if not red or not v:
                continue
            y = x ^ red
            if runs[y][0] == runs[x][0] and labels[y][1] != v:
                t = y ^ v
                unsafe += any(colors[i] == 0 and any((v >> j) & 1 for j in runs[y][1][i])
                              for i in range(4)) and runs[t] != runs[y]
    assert crosses and unsafe and ambig and badsmall
    print("replay", rectangles, crosses, changes, ambig, unsafe, badsmall)



def exact_sampling():
    good = fail = envelope = 0
    # Exact binomial ratios, with the real m=k^3 b and excess k^-6.
    for k in range(2, 9):
        for b in (1, 2, 4):
            m = k**3*b
            r = max(2*m, k**6)
            excess = r // k**6
            ratio = F(comb(r+excess, m), comb(r, m))
            bound = (1+F(2, k**6))**m
            assert 1 < ratio <= bound
            assert (1+F(2, k**6))**(k**6) <= 16
            good += 1
            # Oversample the entire red core. The estimate can break.
            fail += r+1 > (1+F(2, k**6))**r
    assert fail > 0
    for k in (4, 8, 16):
        p, q = F(1, k**10), F(1, 4)
        for hist in ((k,)*8, (1, 2*k-1)*4, (1, 1, 1, 4*k-3)*2):
            mean = lambda z: sum(z**j for j in hist)
            for z in (p, q, q+p):
                assert mean(z) >= len(hist)*z**k
                assert sum(j*z**j for j in hist) <= k*mean(z)
            assert F(mean(p), mean(q)) <= 4*p
            assert mean(p+q)-mean(p)-mean(q) <= 8*k*p*mean(q)
            assert (1+F(p, q))**k-1 <= 8*k*p
            assert F((q+q)**k, q**k) - 1 == 2**k-1
            envelope += 1
    # Exhaust the nonuniform color law on a small adaptive trace. Check
    # the moment formulas and the Lipschitz constants used for tiny gaps.
    colors = list(product(range(3), repeat=4))
    k, p, q = 4, F(1, 4**10), F(1, 4)
    weights = {}
    for col in colors:
        wt = F(1)
        for c in col:
            wt *= (q, p, 1-q-p)[c]
        weights[col] = wt
    assert sum(weights.values()) == 1
    for x in (0, 7, 54, 73, 88, 123, 191, 255):
        paths = run_blocks(x)[1]
        mult = [sum(i in t for t in paths) for i in range(8)]
        vals = {}
        for col in colors:
            a, b, pool = split(paths, col)
            vals[col] = (a.bit_count(), b.bit_count(), (pool ^ a).bit_count())
        for col, vec in vals.items():
            for i in range(4):
                other = col[:i] + ((col[i]+1) % 3,) + col[i+1:]
                assert max(abs(a-b) for a, b in zip(vec, vals[other])) <= len(paths[i])
        for idx, z in enumerate((q, p)):
            mean = sum(z**j for j in mult)
            var = sum(weights[c]*(vals[c][idx]-mean)**2 for c in colors)
            assert sum(weights[c]*vals[c][idx] for c in colors) == mean
            assert var <= 3*sum(j*z**j for j in mult)
        assert sum(weights[c]*vals[c][2] for c in colors) == sum(
            (q+p)**j-q**j-p**j for j in mult)
    print("sampling", good, fail, envelope, len(colors))


def profile_hash():
    # Red and blue each have one private control and two common bits.
    def counts(x, side):
        v = x >> side & 1
        return (1-side, side, 2-v, 1+v)

    def total(x):
        return tuple(a+b for a, b in zip(counts(x, 0), counts(x, 1)))

    universe = set(range(16))
    profiles = {total(x) for x in universe}
    assert len(profiles) == 3
    seeds = {x for x in universe if total(x) == total(1)}
    assert 1 in seeds and 2 in seeds and 3 not in seeds
    book = profiles - {total(0)}
    mod = 8
    multiplicity, overflow = Counter(), 0
    for a, b in product(range(mod), repeat=2):
        def h(v):
            return (a*v[2]+b*v[3]) % mod
        for c in book:
            groups = defaultdict(set)
            for x in universe:
                if h(total(x)) == h(c):
                    groups[h(counts(x, 0)), x & 12].add(x)
            for (_, outside), xs in groups.items():
                if not any(total(x) == c for x in xs):
                    continue
                assert xs == {outside | (y & 1) | (z & 2) for y in xs for z in xs}
                for x in xs:
                    multiplicity[x] += 1
                    overflow += total(x) != c
    assert overflow
    for x in universe:
        correct = int(total(x) in book)
        assert correct <= F(multiplicity[x], mod**2) <= correct + F(2*len(book), mod)
    for delta in range(1, 8):
        assert sum(a*delta % mod == 0 for a in range(mod)) == gcd(delta, mod)
    # A uniform final profile (one or two reads) can have many attachments.
    for k in range(1, 9):
        patterns = {tuple(z for v in xs for z in (1+v, 2-v)) for xs in bits(k)}
        assert len(patterns) == 1 << k and len({tuple(sorted(t)) for t in patterns}) == 1
        assert k*comb(2*k, k) >= 1 << k
        if k >= 3:
            assert (1 << (10*k))*k**4 < k**(10*k+4)
    # Local nondeterministic accept-on-one has exponentially overlapping stems.
    assert sum((1 << i.bit_count()) for i in range(16)) == 3**4
    overlap = [sum(all((x >> (2*j+v)) & 1 for j, v in enumerate(w)) for w in bits(4))
               for x in range(256)]
    assert max(overlap) == 16 and sum(overlap) == 256 and sum(t > 0 for t in overlap) == 81
    print("profiles", overflow, sorted(set(multiplicity.values())), max(overlap))


def heavy(xs, mask):
    for size in range(1, mask.bit_count()+1):
        for subset in take(mask, size):
            values = Counter(x & subset for x in xs)
            for val, count in values.items():
                if (count**8 << (7*size)) > len(xs)**8:
                    return subset, val
    return None


def slice_mass():
    # This mixture has a heavy atom on the first bit. The final slices
    # are separate uniform cubes after choosing the bit, with unequal masses.
    xs = set(range(128)) | set(range(128, 192))
    start = set(xs)
    pieces = []
    while xs:
        part = set(xs)
        mask = 255
        while outcome := heavy(part, mask):
            subset, val = outcome
            reduced = {x for x in part if x & subset == val}
            k = subset.bit_count()
            assert (len(reduced)**8 << (7*k)) > len(part)**8
            mask ^= subset
            part = reduced
        assert not any((x ^ y) & ~mask for x, y in product(part, repeat=2))
        assert heavy(part, mask) is None
        xs -= part
        pieces.append(part)
    assert set.union(*pieces) == start and sum(map(len, pieces)) == len(start)
    assert len(pieces) >= 2 and len(pieces[0]) < len(start)
    print("slicing", [len(p) for p in pieces])


def planted():
    # Exhaust all ordered offsets. Compare the two actual measures on a
    # disjoint family of products, using the exact worst likelihood ratio.
    d, h = 8, 2
    kernel = [[0]*4 for _ in range(256)]
    for x in range(256):
        for a, b in product(range(d), repeat=2):
            kernel[x][word(x, d, [(a, b)], h)] += 1
    assert all(sum(row) == d*d for row in kernel)
    mu = F(1, 256*4)
    nu = lambda x, y: F(kernel[x][y], 256*d*d)
    assert sum(nu(x, y) for x, y in product(range(256), range(4))) == 1
    # Tiny parameters deliberately fail the asymptotic missing-word estimate.
    missing = sum(c == 0 for row in kernel for c in row)
    assert 0 < missing < 1024
    totals = []
    for u, v in ((7, 56), (21, 42), (51, 204)):
        ratios = []
        a0 = a1 = F(0)
        for y in range(4):
            groups = defaultdict(list)
            for x in range(256):
                groups[x & ~(u | v), parity(x & u), parity(x & v)].append(x)
            for (out, l, r), xs in groups.items():
                assert len(xs) == len({x & u for x in xs}) * len({x & v for x in xs})
                delta = sum(nu(x, y) for x in xs)
                ratios.append(F(delta, len(xs)*mu))
                if (out + l + y + 2*r) % 3 == 0:
                    a0 += len(xs)*mu
                    a1 += delta
        assert min(ratios)*a0 <= a1 <= 1-min(ratios)*(1-a0)
        totals.append((a0, a1))
    assert any(a0 != a1 for a0, a1 in totals)
    # Mixture over public coins preserves one-sided inequalities.
    assert sum(a for a, _ in totals) != sum(b for _, b in totals)
    # Conditional offsets with two rows and one ordered cross per row.
    good = collisions = 0
    for a, b in product(range(8), repeat=2):
        addr = [a, b, a ^ 1, b ^ 1]
        if len(set(addr)) < 4:
            collisions += 1
            continue
        if a < 4 <= b:
            good += 1
            table = Counter(word(x, 8, [(a, b)], 2) for x in range(256))
            assert sorted(table.values()) == [16, 48, 48, 144]
    assert good and collisions
    # Independent source pairs with parity constraints. Signed local factors
    # depend on the cross endpoints and the unused coordinates simultaneously.
    leg = [x for x in range(256) if not parity(x)]
    assert heavy(leg, 255) is None
    masses = Counter()
    for x, z in product(leg, repeat=2):
        cross = x & z
        p = parity(cross & 15) ^ ((x & 1) & (x >> 5)) ^ parity(z & 0x31)
        q = parity(cross & 240) ^ ((z >> 2) & (z >> 6) & 1) ^ parity(x & 0x27)
        masses[p | (q << 1)] += 1
    norm = len(leg)**2
    for subset in (1, 2, 3):
        diff = sum(n*(-1 if parity(y & subset) else 1) for y, n in masses.items())
        endpoints = 4*subset.bit_count()
        assert (abs(diff)**8 << (3*endpoints)) <= norm**8
    assert min(masses.values()) > 0 and len(masses) == 4
    # A single satisfiable corner may still carry tiny probability.
    assert F(1, norm) < F(1, 10000)
    print("planted", missing, good, collisions, totals, sorted(masses.values()))


def hostile_blocks():
    # Tiny deterministic hostile lookup. Every row has a two-bit seed.
    # Two passes, first and crossed partitions. Enumerate full products.
    blocks = [(0, 1), (2, 3), (0, 2), (1, 3)]
    def path(block, x):
        i, j = block
        seed = ((x >> i) & 1) + 2*((x >> j) & 1)
        return (1 << i) | (1 << j) | (1 << seed) | (1 << (seed ^ 3))
    separated = blocked = spread = 0
    for u in range(1, 16):
        count = sum(2*(u & ((1 << i) | (1 << j))).bit_count()*4 >=
                    2*u.bit_count() for i, j in blocks)
        assert count >= 2
        spread += 1
        for v in range(1, 16):
            if u & v or u.bit_count() > v.bit_count():
                continue
            for fixed in range(16):
                if fixed & (u | v):
                    continue
                entries = [x for x in range(16) if x & ~(u | v) == fixed]
                separate = True
                for block in blocks:
                    touched = 0
                    for x in entries:
                        touched |= path(block, x)
                    separate &= not (touched & u and touched & v)
                if separate:
                    separated += 1
                else:
                    blocked += 1
    assert blocked
    # Check projection product bound on every subset of a four-bit leg.
    for size in range(1, 17):
        for xs in combinations(range(16), size):
            for m, t in ((3, 12), (5, 10)):
                assert size <= len({x & m for x in xs}) * len({x & t for x in xs})
    # Exact count of avoiding seeds for independent address choices.
    for b in (2, 3):
        for v in (1, 2, 3):
            dist = Counter(sum(all(x >= v for x in row) for row in (xs[:b], xs[b:]))
                           for xs in product(range(4), repeat=2*b))
            for j in range(3):
                aa = (4-v)**b
                assert dist[j] == comb(2, j)*aa**j*(4**b-aa)**(2-j)
    for k in range(2, 10):
        for p in (2, 3, 4):
            assert F((p-1)**k, p**k) >= F(1, 2**k)
            assert (F(1, 2)*F(1, p))**k == F(1, 2**k)*F(1, p**k)
    kk = 128
    assert 2**640 < kk**kk
    assert F(1, 2**kk) < F(15, 16)**kk
    # Check actual two-child table addressing on all depth-two one-bit trees
    # for a representative set of tables, including constants and XOR.
    tests = 0
    for leaf in range(16):
        for t1, t2, root in product((0, 1, 6, 8, 14, 15), repeat=3):
            stack = []
            for i, t in enumerate((t1, t2)):
                stack.extend([(leaf >> (2*i)) & 1, (leaf >> (2*i+1)) & 1])
                right, left = stack.pop(), stack.pop()
                stack.append(t >> (2*left+right) & 1)
            answer = root >> (2*stack[0]+stack[1]) & 1
            x = list(bits(4))[leaf]
            idx = 2*((t1 >> (2*x[3]+x[2])) & 1) + ((t2 >> (2*x[1]+x[0])) & 1)
            assert answer == (root >> idx & 1)
            tests += 1
    print("hostile", spread, separated, blocked, tests)



def strong_ledger():
    # Simultaneously price witnesses, names, matching, trial code and routing.
    # Sigma=num/8, lambda=1/512, xi=(1+sigma)/2, eta=(sigma+1)/2.
    # Choose delta with delta+eta < 1. Negative controls violate that budget.
    accepted = fail = 0
    for num in (2, 4, 6, 7):
        for a in (65536, 98304, 131072):
            t = 16
            n, w = 1 << a, 1 << (a//512)
            h0 = 1 << (a*num//(8*t))
            r = (16*h0)**t
            l, k = w**8, w**2
            width = 2*a
            buckets = 1 << ((8+num)*a//16)
            per = n//buckets
            u = 1 << ((per.bit_length()-1).bit_length()-1)
            d, ell = n*u, (n*u).bit_length()-1
            h = k*h0**t
            g = r*w*(2*ell+l.bit_length()-1)
            j = 2*r*w*l
            assert j < buckets and buckets <= n
            assert g*2 < h
            assert (r*w*k*l*l + k*t*r*h0 + (buckets+j)*a*a)*100 < n
            assert l == 1 << (a//64) and d > j
            assert 128*(buckets.bit_length()-j.bit_length()-1) > a+buckets.bit_length()
            assert r*3*w**4 > 64*(4**t)*h
            assert 2*r*w*l < d
            assert u*buckets <= n and u*32 >= a
            v = 1 << ((per.bit_length()-1).bit_length()-3)
            assert (1 << v)*v <= per
            names = 1024*n*(1+a//v)
            assert names < 1 << width
            cost = core_length(width, 8*names)
            assert cost < (1 << 28)*d and d < cost
            # A bad all-pairs name search would be too expensive at high sigma.
            if num >= 6:
                assert j*buckets > n
            for ds in (1, 8, 16):
                space = 1 << (ds*a//32)
                epochs = buckets
                if epochs*space < d:
                    accepted += 1
                else:
                    fail += 1
    assert accepted and fail
    print("strong ledger", accepted, fail)


def combine(rows, x):
    a = 0
    for i in indices(x):
        a ^= rows[i]
    return a


def tensor_checks():
    # [3,2,2] binary map, repeated along both axes.
    base = (3, 6)
    outer = [sum(1 << (3*u+v) for u in indices(base[i]) for v in indices(base[j]))
             for i in range(2) for j in range(2)]
    assert min(combine(outer, x).bit_count() for x in range(1, 16)) == 4
    for x in range(16):
        for y in range(512):
            transpose = sum(parity(a & y) << i for i, a in enumerate(outer))
            assert parity(y & combine(outer, x)) == parity(x & transpose)
    # All column subsets of size at least four, including hostile choices
    # after the public list of matrices is known.
    def works(mat, sel):
        return all(4*(combine(mat, z) & sel).bit_count() >= sel.bit_count()
                   for z in range(1, 4))

    subsets = [x for x in range(256) if x.bit_count() >= 4]
    candidates = [(u, v) for u in take(255, 4) for v in take(255, 4)
                  if (u ^ v).bit_count() == 6]
    gen = Random(3444)
    for _ in range(100):
        matrices = gen.sample(candidates, 8)
        good = {sel: [i for i, mat in enumerate(matrices) if works(mat, sel)]
                for sel in subsets}
        if min(map(len, good.values())) >= 4:
            break
    assert min(map(len, good.values())) >= 4
    assert not works((0, 1), 255)
    bad_single = [(sel, mat) for sel in subsets for mat in matrices if not works(mat, sel)]
    assert bad_single
    # One wholly failed group. The rest have one good trial each.
    failed = 5
    slots = []
    for i in range(9):
        sel = subsets[(17*i) % len(subsets)]
        slots.append((sel, matrices[good[sel][0]]) if i != failed else (0, (0, 0)))
    smallest = 1000
    for char in range(1, 256):
        row = [combine(outer, char & 15), combine(outer, char >> 4)]
        weights = [sum((r >> j & 1) << i for i, r in enumerate(row))
                   for j in range(9)]
        assert sum(v != 0 for v in weights) >= 4
        crossing = sum((combine(mat, v) & sel).bit_count()
                       for v, (sel, mat) in zip(weights, slots))
        assert crossing >= 3
        smallest = min(smallest, crossing)
        # Check transpose and inner products as full signed characters.
        raw_products = [gen.randrange(256) for _ in range(9)]
        output = 0
        for i in range(2):
            trial = sum(parity(x & mat[i]) << j for j, (x, (_, mat)) in
                        enumerate(zip(raw_products, slots)))
            output |= sum(parity(trial & e) << j for j, e in enumerate(outer)) << (4*i)
        assert parity(output & char) == sum(parity(x & combine(mat, v))
                                              for x, (_, mat), v in
                                              zip(raw_products, slots, weights)) % 2
    # High parts sampled without replacement, with two blocks already used.
    pool = list(range(2, 8))
    left, right = {0, 2, 4, 8, 11, 12, 15}, {1, 3, 5, 6, 10, 13, 14}
    counts = Counter()
    for i, j in permutations(pool, 2):
        for a, b in bits(2):
            aa = [2*i+(a ^ r) for r in (0, 1)]
            bb = [2*j+(b ^ r) for r in (0, 1)]
            assert len(set(aa+bb)) == 4
            counts[sum(x in left and y in right for x, y in zip(aa, bb))] += 1
    mean = F(sum(k*v for k, v in counts.items()), sum(counts.values()))
    assert mean >= F(2*len(left)*len(right), 4*16*16)
    assert F(counts[1]+counts[2], sum(counts.values())) >= F(mean, 2)
    assert (0 ^ 1) == (1 ^ 0)  # reusing a high part permits cancellation
    print("tensor", len(subsets), len(bad_single), smallest, mean)


def switch_images(size):
    if size == 1:
        return {(0,)}
    half = size//2
    sub = switch_images(half)
    ans = set()
    for first in bits(half):
        top = [2*i+v for i, v in enumerate(first)]
        bottom = [i ^ 1 for i in top]
        for pi, tau in product(sub, repeat=2):
            pairs = [(top[i], bottom[j]) for i, j in zip(pi, tau)]
            for last in bits(half):
                ans.add(tuple(x for p, v in zip(pairs, last) for x in (p[v], p[v ^ 1])))
    return ans


def routing():
    images = switch_images(8)
    assert len(images) == 40320
    assert all(tuple(sorted(seq)) == tuple(range(8)) for seq in images)
    def check(records):
        # Record (cell, -1, value) supplies a word. Other pins are requests.
        prev = -1
        supplied = None
        for cell, idx, val in records:
            if cell < prev:
                return False
            if cell != prev:
                if idx != -1:
                    return False
                supplied = val
            if idx == -1:
                if val != supplied:
                    return False
            elif supplied >> idx & 1 != val:
                return False
            prev = cell
        return True
    accepted = rejected = 0
    for names in product(range(3), repeat=2):
        supplied = [(n, -1, (n+1) & 3) for n in names]
        for addr in product(range(6), repeat=2):
            for values in bits(2):
                requests = [(a//2, a % 2, v) for a, v in zip(addr, values)]
                records = supplied+requests
                outcome = any(check(p) for p in permutations(records))
                true = all(a//2 in names and ((a//2+1) >> (a % 2)) & 1 == v
                           for a, v in zip(addr, values))
                assert outcome == true
                accepted += outcome
                rejected += not outcome
    assert not check([(2, -1, 3), (2, -1, 2)])
    assert not check([(3, 1, 0), (3, -1, 0)])
    assert accepted and rejected
    print("routing", len(images), accepted, rejected)


def raw(i):
    return ("x", i)


def incoming(i):
    return ("z", i)


def gate(kind, *args):
    return (kind, args)


def oracle(s, pins):
    if s == 0:
        return 0
    if s == 1:
        return sum(pins) & 1
    if s == 2:
        return pins[-1]
    y = sum(t << i for i, t in enumerate(pins))
    return parity((y + 3*len(pins))*(s+1) ^ (y*7 + s))


def ev(t, x, z, s, placeholder=None):
    op, a = t
    if op == "x":
        return x >> a & 1
    if op == "z":
        return z >> a & 1
    if op == "arg":
        return placeholder >> a & 1
    vals = tuple(ev(b, x, z, s, placeholder) for b in a)
    if op == "xor":
        return vals[0] ^ vals[1]
    if op == "and":
        return vals[0] & vals[1]
    if op == "neg":
        return 1-vals[0]
    assert op == "call"
    return oracle(s, vals)


def simulate(stages, x, s):
    z = 0
    for stage in stages:
        z = sum(ev(t, x, z, s) << i for i, t in enumerate(stage))
    return z


def raw_leaves(t):
    op, args = t
    if op == "x":
        return [args]
    if op == "z":
        return []
    return [i for a in args for i in raw_leaves(a)]


def unary(i):
    return "1"*i + "0"


def encode(stages, fixed, mask, s, stats):
    def inactive(t):
        return not any(mask >> i & 1 for i in raw_leaves(t))

    def emit(t, nin):
        def table(expr, argc):
            return "".join(str(ev(expr, fixed, z, s, a))
                           for z in range(1 << nin) for a in range(1 << argc))
        if inactive(t):
            stats["constant"] += 1
            return "00" + table(t, 0)
        op, args = t
        if op == "x":
            return "01" + code(args, 3)
        # Follow a whole unary chain, constructing a one-argument context.
        def peel(node):
            tp, pins = node
            if tp == "x":
                return ("arg", 0), node, 0
            live = [i for i, a in enumerate(pins) if not inactive(a)]
            if len(live) > 1:
                return ("arg", 0), node, 0
            j = live[0]
            ctx, below, consumed = peel(pins[j])
            return (tp, pins[:j]+(ctx,)+pins[j+1:]), below, consumed+1
        ctx, below, consumed = peel(t)
        if consumed:
            stats["chains"] += 1
            stats["length"] += consumed
            return "10" + table(ctx, 1) + emit(below, nin)
        active = [a for a in args if not inactive(a)]
        c = len(active)
        assert c >= 2
        suffix = "".join(emit(a, nin) for a in active)
        if op != "call" or 1 << c <= len(args):
            stats["table"] += 1
            i = iter(range(c))
            expr = (op, tuple(a if inactive(a) else ("arg", next(i)) for a in args))
            return "110"+unary(c)+table(expr, c)+suffix
        stats["star"] += 1
        pins = "".join("0"+table(a, 0) if inactive(a) else "1" for a in args)
        return "111"+unary(len(args))+pins+suffix

    out = []
    k = nin = active_stages = 0
    while k < len(stages):
        stage = stages[k]
        if all(inactive(t) for t in stage):
            j = k+1
            while j < len(stages) and all(inactive(t) for t in stages[j]):
                j += 1
            stats["runs"] += 1
            stats["saved"] += j-k-1
            rows = []
            for z in range(1 << nin):
                for layer in stages[k:j]:
                    z = sum(ev(t, fixed, z, s) << i for i, t in enumerate(layer))
                rows.append(z)
            nout = len(stages[j-1])
            out.append("1"+unary(nout)+"".join(
                "00"+"".join(str(z >> i & 1) for z in rows) for i in range(nout)))
            nin = nout
            k = j
        else:
            active_stages += 1
            out.append("1"+unary(len(stage))+"".join(emit(t, nin) for t in stage))
            nin = len(stage)
            k += 1
    assert len(out) <= 2*active_stages+1
    return "".join(out)+"0"


def decode(record, x, s, erase=False):
    pos, nin, z = 0, 0, 0

    def read(n):
        nonlocal pos
        pos += n
        assert pos <= len(record)
        return record[pos-n:pos]

    def nat():
        i = 0
        while read(1) == "1":
            i += 1
        return i

    def expr():
        op = read(2)
        if op == "00":
            return int(read(1 << nin)[z])
        if op == "01":
            return x >> int(read(3), 2) & 1
        if op == "10":
            vals = read(2 << nin)
            return int(vals[2*z + expr()])
        branch, size = read(1), nat()
        if branch == "0":
            vals = read(1 << (nin+size))
            addr = (z << size) + sum(expr() << i for i in range(size))
            return int(vals[addr])
        flags = []
        for _ in range(size):
            if read(1) == "1":
                flags.append(None)
            else:
                val = int(read(1 << nin)[z])
                flags.append(0 if erase else val)
        return oracle(s, tuple(expr() if t is None else t for t in flags))

    while read(1) == "1":
        nout = nat()
        z = sum(expr() << i for i in range(nout))
        nin = nout
    assert pos == len(record) and nin == 1
    return z


def xor_tree(args):
    if len(args) == 1:
        return args[0]
    k = len(args)//2
    return gate("xor", xor_tree(args[:k]), xor_tree(args[k:]))


def graph_record():
    p, q = incoming(0), incoming(1)
    first = (xor_tree([raw(i) for i in range(3)]),
             xor_tree([raw(i) for i in range(3, 6)]))
    switch = (gate("call", p, q, p), gate("xor", p, q))
    flip = (gate("neg", q), p)
    sites = [gate("xor", gate("xor", p, q), raw(i)) for i in range(6)]
    pairs = [gate("call", sites[i], sites[(i+1) % 6]) for i in range(6)]
    last = gate("call", xor_tree(pairs), gate("neg", sites[0]), sites[2],
                sites[5], gate("call", p, q, q), p, q)
    stages = [first, switch, flip, switch, (last,)]
    paths = Counter(i for stage in stages for t in stage for i in raw_leaves(t))
    assert sorted(paths.values()) == [3, 3, 3, 4, 4, 4]
    stats = Counter()
    rows = errors = records = 0
    for s in range(5):
        answers = [simulate(stages, x, s) for x in range(64)]
        for size in (0, 1, 2, 3, 5, 6):
            loads = []
            for mask in take(63, size):
                free = sum(paths[i] for i in indices(mask))
                loads.append(free)
                for fixed in range(64):
                    if fixed & mask:
                        continue
                    record = encode(stages, fixed, mask, s, stats)
                    records += 1
                    assert len(record) <= (free+1)*100
                    for x in range(64):
                        if x & ~mask != fixed:
                            continue
                        assert decode(record, x, s) == answers[x]
                        errors += decode(record, x, s, True) != answers[x]
                        rows += 1
            assert min(loads) == sum(sorted(paths.values())[:size])
            assert F(sum(loads), len(loads)) == F(size*sum(paths.values()), 6)
    assert errors and stats["table"] and stats["star"] and stats["saved"]
    assert stats["length"] > stats["chains"]
    # Verify the two choices of branch description at every toy arity.
    for r in range(2, 129):
        for c in range(1, r+1):
            assert min(1 << c, r)*r.bit_length() <= 3*c*r
    print("records", records, rows, errors, dict(stats))


def expansion():
    n = 8
    all_sets = [s for s in range(1 << n) if 2 <= s.bit_count() <= 6]
    cycle = [(i, (i+1) % n) for i in range(n)]
    def crossing(s, edges):
        return sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
    def balanced(edges):
        return min(crossing(s, edges) for s in all_sets)
    best = balanced(cycle)
    for _ in range(200):
        pi = rng.sample(range(n), n)
        edges = cycle + [(i, j) for i, j in enumerate(pi) if i != j]
        if balanced(edges) > best:
            best = balanced(edges)
            saved = list(edges)
    assert best > balanced(cycle)
    degree = Counter(i for pair in saved for i in pair)
    assert max(degree.values()) <= 4
    # An actual single-reference choice can be any bit function on the mask.
    hits = fail = 0
    for mask in take(255, 3):
        xs = [x for x in range(256) if not (x & ~mask)]
        p = sum(parity(x & 15) << i for i, x in enumerate(xs))
        q = sum(parity(x & 240) << i for i, x in enumerate(xs))
        assert bool(p and q) == bool(mask & 15 and mask & 240)
        least = min(sum(v not in (0, 255, h, 255 ^ h) for v in (p, q))
                    for h in range(256))
        assert least == int(bool(p and q))
        hits += least
        fail += 1-least
    assert fail == 2*comb(4, 3)
    for x in range(256):
        p, q = parity(x & 15), parity(x & 240)
        full = xor_tree([gate("call", gate("xor", gate("xor", incoming(0),
                                                            incoming(1)), raw(i)),
                              gate("xor", gate("xor", incoming(0), incoming(1)), raw(j)))
                         for i, j in saved])
        sites = [(x >> i & 1) ^ p ^ q for i in range(n)]
        assert ev(full, x, p+2*q, 3) == sum(oracle(3, (sites[i], sites[j]))
                                               for i, j in saved) % 2
    # Butterfly wiring counts all paths, regardless of cancellations.
    for l in range(1, 7):
        n = 1 << l
        vec = [1] + [0]*(n-1)
        for j in range(l):
            vec = [vec[i]+vec[i ^ (1 << j)] for i in range(n)]
        assert vec == [1]*n
    print("expansion", balanced(cycle), best, hits, fail)


def splitter():
    # Construct a finite family of fibers with exact conditional expectation.
    n = 4
    fibers = {tuple(x for x in range(16) if parity(x & m) == bit)
              for m in range(1, 16) for bit in (0, 1)}
    events = [(f, c) for f in fibers for c in (0, 1)]
    def score(prefix):
        result = F(0)
        for f, c in events:
            if not any(prefix[x] != c for x in f if x < len(prefix)):
                result += F(1, 1 << sum(x >= len(prefix) for x in f))
        return result
    prefix = []
    initial = score(prefix)
    assert initial < 1
    for _ in range(1 << n):
        choices = [score(prefix+[v]) for v in (0, 1)]
        assert sum(choices) == 2*score(prefix)
        prefix.append(int(choices[1] < choices[0]))
    assert score(prefix) == 0
    assert all({prefix[x] for x in f} == {0, 1} for f in fibers)
    events.extend([((2,), c) for c in (0, 1)])
    assert score(prefix) == 1 and score([]) > 1
    print("splitter", len(fibers), initial)


if __name__ == "__main__":
    scales()
    encoded()
    partitions()
    exact_sampling()
    profile_hash()
    slice_mass()
    planted()
    hostile_blocks()
    strong_ledger()
    tensor_checks()
    routing()
    graph_record()
    expansion()
    splitter()
    print("all checks passed")
