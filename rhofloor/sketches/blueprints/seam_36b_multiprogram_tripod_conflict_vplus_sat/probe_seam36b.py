if not __debug__: raise RuntimeError("checks require assertions")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from operator import and_, or_, xor


def cube(n):
    return product((0, 1), repeat=n)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def pack(xs):
    return sum(x << i for i, x in enumerate(xs))


def complement(row):
    return tuple(1-x for x in row)


def excess(table):
    if not table or len(next(iter(table))) != 3:
        return {}
    u = {x: table.get(x, 0)*table.get(complement(x), 0)
         for x in cube(3) if x[0] == 0}
    m = max(u.values())
    if 2*m <= sum(u.values()):
        return {}
    a = max(u, key=u.get)
    d = F(2*m-sum(u.values()), m)
    return {a: d, complement(a): d}


def indicator(n, f):
    return {x: 1 for x in cube(n) if f(*x)}


EQ = indicator(3, lambda x, y, z: x == y == z)
XOR = indicator(3, lambda x, y, z: x ^ y == z)
OR = indicator(3, lambda x, y, z: x | y == z)
PIN = [{(v,): 1} for v in range(2)]
ID = {(0, 0): 1, (1, 1): 1}


# Each wire has its own number. Steps produce candidate internal assignments.
# The incidence and weight checks use the actual unoriented factor tables.
class Net:
    def __init__(self, n):
        self.n = self.size = n
        self.tables = []
        self.steps = []

    def new(self, fn, *args):
        w = self.size
        assert all(0 <= i < w for i in args)
        self.steps.append((fn, args))
        self.size += 1
        return w

    def add(self, t, *ws):
        assert 1 <= len(ws) <= 3 and len(set(ws)) == len(ws)
        assert all(len(r) == len(ws) and z > 0 for r, z in t.items())
        self.tables.append((t, ws))
        return len(self.tables)-1

    def gate(self, fn, a, b):
        c = self.new(fn, a, b)
        self.add(indicator(3, lambda x, y, z: fn(x, y) == z), a, b, c)
        return c

    def copy(self, a, count):
        if count == 0:
            self.add({(0,): 1, (1,): 1}, a)
            return []
        out = []
        for _ in range(count-1):
            b, c = self.new(int, a), self.new(int, a)
            self.add(EQ, a, b, c)
            a = b
            out.append(c)
        return out+[a]

    def fold(self, fn, ws):
        a, *rest = ws
        for b in rest:
            a = self.gate(fn, a, b)
        return a

    def parity(self, ws):
        if len(ws) == 1:
            self.add(PIN[0], *ws)
        elif len(ws) == 2:
            self.add(ID, *ws)
        else:
            self.add(XOR, self.fold(xor, ws[:-2]), *ws[-2:])

    def finish(self, sinks=0):
        ends = [[] for _ in range(self.size)]
        self.trip = {}
        for i, (t, ws) in enumerate(self.tables):
            for w in ws:
                ends[w].append(i)
            d = excess(t)
            if d:
                assert all(v == 1 for v in d.values())
                self.trip[i] = d
        for w in range(self.n):
            ends[w].append(-1-w)
        assert all(len(j) == 2 for j in ends)
        self.ends = ends
        self.vol = self.size+len(self.tables)+2*sinks
        return self

    def fill(self, x, coins=()):
        a = list(x)
        assert len(a) == self.n
        it = iter(coins)
        for fn, args in self.steps:
            a.append(next(it) if fn is None else fn(*(a[j] for j in args)))
        assert next(it, None) is None
        return tuple(a)

    def contract(self, a):
        z = F(1)
        for t, ws in self.tables:
            v = t.get(tuple(a[w] for w in ws), 0)
            if not v:
                return F(0)
            if v != 1:
                z *= v
        return z

    def split(self, a, b):
        # Used only where every observed three-flip has unit excess.
        # Two flips join by observed XOR, including in a two-port check.
        adj = defaultdict(list)
        for w, (v, u) in enumerate(self.ends):
            if a[w] != b[w]:
                adj[u].append(v)
                adj[v].append(u)
        forks = {v for v in adj if v >= 0 and len(adj[v]) == 3}
        for v in forks:
            assert tuple(a[w] for w in self.tables[v][1]) in self.trip[v]
        todo = set(adj)
        counts = []
        while todo:
            stack = [todo.pop()]
            j = r = 0
            while stack:
                v = stack.pop()
                j += v < 0
                r += v in forks
                for u in adj[v]:
                    if u in todo:
                        todo.remove(u)
                        stack.append(u)
            if j:
                assert r >= j-2
                counts.append(j)
        assert sum(counts) == sum(x != y for x, y in zip(a[:self.n], b[:self.n]))
        return counts, forks


def padded(*a):
    return a+(a[-1],)*(3-len(a))


def anchor():
    # T=true, D_j=[j=0]. Vary one literal sign and the low address bits.
    w = 6
    m = 1 << w
    pins = {1: 1, **{m+i: int(i == 0) for i in range(m)}}
    fixed = [padded(j if v else -j) for j, v in pins.items()]
    assert all(len(set(c)) == 1 for c in fixed)
    g = Net(w+1)
    z = g.fold(or_, list(range(w)))
    g.add(indicator(2, lambda x, f: f or not x), z, w)
    g.finish(3*(w+2)*(len(fixed)+1)-g.n)
    accepted = {}
    for x in cube(w+1):
        last = (m+pack(x[:w]), 1 if x[w] else -1, -1)
        sat = any(pins[abs(l)] == (l > 0) for l in last)
        t = g.fill(x)
        assert g.contract(t) == sat
        if sat:
            accepted[x] = t
    a = accepted[(0,)*(w+1)]
    for x, b in accepted.items():
        if x[-1]:
            cc, tr = g.split(a, b)
            assert cc == [sum(x)] and len(tr) == max(0, sum(x)-2)
    print("anchor yes/no/volume", len(accepted), 2*m-len(accepted), g.vol)


def q(tag, x):
    a, b = bits(x, 2)
    return (a & b) ^ (tag & b)


def colored_cnf():
    # Two blocks, threshold one, one label. One low index bit reads the lift by
    # selecting one of two tag/bit dictionary entries via the low index.
    # In this finite instance gamma is fixed, and the tag is the next bit.
    clauses = []
    top = 63

    def fresh():
        nonlocal top
        top += 1
        return top

    def register(xs):
        u = fresh()
        clauses.append(padded(-u))
        for x in xs:
            v = fresh()
            cs = [padded(-u, v), padded(-x, v), (u, x, -v), padded(-u, -x)]
            for a in cube(3):
                ass = dict(zip((u, x, v), a))
                assert all(any(ass[abs(i)] == (i > 0) for i in c) for c in cs) == (
                    a[0]+a[1] == a[2])
            clauses.extend(cs)
            u = v
        clauses.append(padded(u))

    L, R, C = [[j+i for i in range(4)] for j in (8, 16, 24)]
    G = [32, 33]
    for r in (L, R, C, G):
        register(r)
    good = [(a, b, c) for a, b, c in product(range(4), repeat=3)
            if q(c >> 1, a ^ b) ^ (c & 1)]
    ts = [fresh() for _ in good]
    register(ts)
    rows = set()
    for t, (a, b, c) in zip(ts, good):
        clauses.extend(padded(-t, d) for d in (L[a], R[b], C[c]))
        assert all(i == -t and j == k for i, j, k in clauses[-3:])
        rows.add(tuple(j for _, j, _ in clauses[-3:]))
    # True filler T gives a false literal. Every varying field occurs once.
    T = fresh()
    clauses.append(padded(T))

    def formula(x):
        w = [pack(x[j:j+2]) for j in range(0, 8, 2)]
        ctl = [(-G[i], C[2*x[8+i]+x[10+i]], -T) for i in range(2)]
        left = [(-G[i], L[w[i]], -T) for i in range(2)]
        right = [(-G[j ^ x[12]], R[w[2+j]], -T) for j in range(2)]
        # Enumerate the selected guard and look up its three forced entries.
        return int(any((u, v, c) in rows for g, u, _ in left for h, v, _ in right
                       for f, c, _ in ctl if g == h == f))

    return 3*(top.bit_length()+1)*(len(clauses)+6), formula


def colored():
    ext, sat = colored_cnf()
    g = Net(13)
    # xor shift, holding tag and lift separate. Two outputs per Y bit.
    controls = iter(g.copy(12, 8))
    right = [g.copy(i, 2) for i in range(4, 8)]
    hits = []
    for i in range(2):
        z = []
        for j in range(2):
            a, b = [g.gate(and_ if u else lambda c, y: (1-c) & y,
                           next(controls), right[2*(i ^ u)+j][i]) for u in range(2)]
            z.append(g.gate(xor, 2*i+j, g.gate(or_, a, b)))
        hits.append(g.gate(xor, 10+i, g.gate(and_, g.gate(xor, z[0], 8+i), z[1])))
    g.add(PIN[1], g.gate(or_, *hits))
    g.finish(ext-g.n)
    count = Counter()
    for x in cube(13):
        val = g.contract(g.fill(x))
        assert val == sat(x)
        count[val] += 1
    # Invert the two private lift fields given the desired profile.
    traces = {}
    for h in range(256):
        row = bits(h, 8)
        for tag, shift, hit in cube(3):
            u = tuple(q(tag, pack(row[2*i:2*i+2]) ^
                        pack(row[4+2*(i ^ shift):6+2*(i ^ shift)])) ^ (hit == i)
                      for i in range(2))
            x = row+(tag, tag)+u+(shift,)
            a = g.fill(x)
            assert g.contract(a) == sat(x) == 1
            traces[h, tag, shift, hit] = a
    # Record actual three-flips, including switches on the controls.
    samples = []
    for h in range(256):
        for mask in (1, 85, 170, 255):
            a, b = traces[h, 0, 0, 0], traces[h ^ mask, 1, 1, 1]
            _, tr = g.split(a, b)
            samples.append(len(tr))
    assert count == {1: 6144, 0: 2048}
    print("colored yes/no/volume/pairs/fork range", count[1], count[0], g.vol,
          len(samples), min(samples), max(samples))


# A path can pass only under its enabling control. The disabled in and
# out are both pinned. XOR at the source thus forces the entire split.
def pass_table(i):
    return indicator(3, lambda a, b, p: a == b and (p == i or not a))


def routes(g, src, ctl):
    f = [lambda a, p: a ^ (a & p), and_]
    u = [g.new(f[j], src, ctl[j]) for j in range(2)]
    g.add(XOR, src, *u)
    out = []
    for j in range(2):
        v = g.new(int, u[j])
        g.add(pass_table(j), u[j], v, ctl[j])
        out.append(v)
    return out


def verify_routes():
    for x, p in cube(2):
        sols = [(a, b, c, d) for a, b, c, d in cube(4)
                if (x, a, b) in XOR and (a, c, p) in pass_table(0)
                and (b, d, p) in pass_table(1)]
        assert sols == [((x, 0) if p == 0 else (0, x))*2]


# K_{2,4}, with tree edges 0 through 4, twist 5 and selectable 6,7.
EDGES = [(i, 2+j) for i in range(2) for j in range(4)]
INC = [[e for e, uv in enumerate(EDGES) if v in uv] for v in range(6)]


def valid_p(p):
    return not p[5] and not any(sum(p[e] for e in row) % 2 for row in INC)


def sheet(e, p):
    return int(e == 5) if e < 6 else p[e]


def allowed(p, x):
    if not valid_p(p):
        return False
    return not any(sum(x[2*e+(j ^ (sheet(e, p) if v >= 2 else 0))]
                       for e in row) % 2 for v, row in enumerate(INC) for j in range(2))


def lifted(steer):
    g = Net(24)
    ctrl = []
    at = defaultdict(list)
    for e, (u, v) in enumerate(EDGES):
        count = 2+(e == 5)+4*(e >= 6)+4*(steer == 1)
        a, b, *cs = g.copy(e, count)
        at[u].append(a)
        at[v].append(b)
        if e == 5:
            g.add(PIN[0], cs.pop())
        ctrl.append(cs)
    for row in at.values():
        g.parity(row)
    at.clear()
    forks = {}
    for e, (u, v) in enumerate(EDGES):
        def get():
            return [ctrl[e].pop(), ctrl[e].pop()]
        z = []
        for j in range(2):
            a = 8+2*e+j
            if steer == 1 or (steer == 2 and e >= 6):
                srcs = routes(g, a, get())
                # Recombine separately on the two incidence legs.
                for s, src in enumerate(srcs):
                    forks[e, j, s] = len(g.tables)+s
                (l0, r0), (l1, r1) = [g.copy(src, 2) for src in srcs]
                l = g.gate(xor, l0, l1)
                r = [r0, r1] if steer == 2 else g.gate(xor, r0, r1)
            else:
                forks[e, j, 0] = len(g.tables)
                l, r = g.copy(a, 2)
            at[u, j].append(l)
            z.append(r)
        if e >= 6:
            a, b = z if steer == 2 else [routes(g, src, get()) for src in z]
            z = [g.gate(xor, a[j], b[1-j]) for j in range(2)]
        elif e == 5:
            z.reverse()
        assert not ctrl[e]
        for j in range(2):
            at[v, j].append(z[j])
    for row in at.values():
        g.parity(row)
    # One dictionary unit triple per possible address and one true pin.
    # All unused fixed positions are separate unary sinks, counted in bulk.
    g.finish(((1 << 24)+2)*3*26-24)
    return g, forks


def lanes(n, j):
    # One bit of each integer index in 0,...,2^n-1, least lane first.
    run = 1 << j
    return (((1 << (1 << n))-1)//((1 << (2*run))-1))*(((1 << run)-1) << run)


def parallel(g, p):
    # All 65,536 contractions in parallel. The gates and split at fixed p
    # have unique extensions. Intersect the actual table supports by lane.
    allbits = (1 << 65536)-1
    a = g.fill([b*allbits for b in p]+[lanes(16, j) for j in range(16)])
    ok = allbits
    for t, ws in g.tables:
        union = 0
        for row, weight in t.items():
            mask = allbits
            assert weight == 1
            for j, b in zip(ws, row):
                mask &= a[j] if b else allbits ^ a[j]
            union |= mask
        ok &= union
    return ok


def lift_check():
    verify_routes()
    programs = [p for p in cube(8) if valid_p(p)]
    assert len(programs) == len({p[6:] for p in programs}) == 4
    graphs = [lifted(s) for s in range(3)]
    # Verify the rejecting program projection before any data check.
    for p in cube(8):
        for g, _ in graphs:
            assert bool(parallel(g, p)) == valid_p(p)
    expected = {}
    words = []
    for p in programs:
        # The only consulted dictionary pin has index 2^24+pack(p+x).
        # Clause (D_index, -T, -T) is satisfiable exactly at positive pins.
        truth = 0
        for j in range(65536):
            x = bits(j, 16)
            idx = (1 << 24)+pack(p+x)
            assert idx == (1 << 24)+pack(p)+(j << 8)
            pin = idx if allowed(p, x) else -idx
            if pin == idx:
                truth |= 1 << j
                words.append(p+x)
        expected[p] = truth
        assert truth.bit_count() == 32
        for g, _ in graphs:
            assert parallel(g, p) == truth
    assert len(set(expected.values())) == 4
    assert len(words) == 128
    assert min(sum(i != j for i, j in zip(a, b)) for a, b in combinations(words, 2)) == 4
    overlaps = {(expected[p] & expected[r]).bit_count() for p, r in combinations(programs, 2)}
    for steer, (g, forks) in enumerate(graphs):
        trace = {x: g.fill(x) for x in words}
        assert all(g.contract(t) == 1 for t in trace.values())
        comp = {}
        pairs = mixed = 0
        least = 24
        for a, b in combinations(words, 2):
            sizes, used = g.split(trace[a], trace[b])
            least = min(least, min(sizes))
            assert min(sizes) >= 4 and len(used) >= sum(j-2 for j in sizes)
            if a[:8] == b[:8]:
                pairs += 1
                def selected(i):
                    e = i//2
                    return a[e] if steer == 1 or (steer == 2 and e >= 6) else 0
                assert used == {forks[i//2, i % 2, selected(i)]
                                for i in range(16) if a[8+i] != b[8+i]}
                if len(used) == 16:
                    comp[a[:8]] = used
            else:
                mixed += 1
        shifts = {len(comp[a] ^ comp[b]) for a, b in combinations(programs, 2)}
        for a, b in combinations(programs, 2):
            dist = sum(i != j for i, j in zip(a[6:], b[6:]))
            assert (expected[a] & expected[b]).bit_count() == 32 >> dist
            diff = sum(i != j for i, j in zip(a, b))
            assert len(comp[a] ^ comp[b]) == [0, 4*diff, 4*dist][steer]
        print("lift", steer, "yes/no", len(words), (1 << 24)-len(words),
              "tables+wires/volume", g.size+len(g.tables), g.vol,
              "same/cross/min", pairs, mixed, least, "intersections", sorted(overlaps),
              "fork movement", sorted(shifts))


def cycle_check():
    g = Net(8)
    at = defaultdict(list)
    for e, (u, v) in enumerate(EDGES):
        a, b = g.copy(e, 2)
        at[u].append(a)
        at[v].append(b)
    for row in at.values():
        g.parity(row)
    g.finish(((1 << 8)+2)*3*10-8)
    words = {}
    for x in cube(8):
        sat = int(all(sum(x[e] for e in row) % 2 == 0 for row in INC))
        address = 256+pack(x)
        pin = address if sat else -address
        t = g.fill(x)
        assert g.contract(t) == (pin == address)
        if sat:
            words[x] = t
    assert len({x[5:] for x in words}) == len(words) == 8
    for x, y in combinations(words, 2):
        sizes, used = g.split(words[x], words[y])
        assert min(sizes) >= 4
        assert used == {i for i in range(8) if x[i] != y[i]}
    print("cycle yes/no/programs/volume", len(words), 256-len(words),
          len({x[:5] for x in words}), g.vol)


def masked_table(table, order):
    # One copy of an arbitrary ternary table. Last share determined by
    # the other shares and the exterior bit. The constant is on one unary.
    g = Net(3)
    mx = max(table.values())
    assert mx > 0
    read = []
    for i in range(3):
        pads = []
        for j in range(order):
            r = g.new(None)
            s = g.new(int, r)
            weight = F(mx if i == j == 0 else 1, 2)
            g.add({(x,): weight for x in (0, 1)}, r)
            # Use separate ports for the continuation to its XOR
            # and its row reads through a ternary fork.
            u = g.new(int, r)
            g.add(EQ, r, s, u)
            pads.append((s, u))
        last = g.fold(xor, [i]+[s for s, _ in pads])
        buses = [g.copy(u, 8) for _, u in pads]+[g.copy(last, 8)]
        read.append([g.fold(xor, list(col)) for col in zip(*buses)])
    for j, row in enumerate(cube(3)):
        t = {a: F(table.get(a, 0), mx) if a == row else 1 for a in cube(3)}
        g.add({a: b for a, b in t.items() if b}, *(read[i][j] for i in range(3)))
    g.finish()
    assert all((t == EQ) == (v in g.trip) for v, (t, _) in enumerate(g.tables))
    return g


def privacy():
    # Actual SAT relation OR: a,b signs at two copies of true, third false.
    # Contract an auxiliary bit r with two nonconstant, rational weights
    # adding to 1 for each true pair. Test the protected port laws given r.
    p = {(1, 0): F(1, 5), (0, 1): F(2, 7), (1, 1): F(3, 8)}
    t = {(a, b, r): (1-v if r else v) for (a, b), v in p.items() for r in range(2)}
    g = masked_table(t, 2)
    ids = sorted(g.trip)
    # Close port 2 with a unary all-ones table. Add it to the volume.
    ref = None
    rows = 0
    for a, b in cube(2):
        val = F(0)
        for r in range(2):
            zs = []
            sub = F(0)
            for pads in cube(6):
                u = g.fill((a, b, r), pads)
                v = g.contract(u)
                assert v == F(t.get((a, b, r), 0), 64)
                sub += v
                rows += 1
                zs.append(tuple(u[g.tables[i][1][0]] for i in ids))
                # For each port the three different shares reveal it.
                assert all(zs[-1][j*23] ^ zs[-1][j*23+1] ^ zs[-1][j*23+16] == bit
                           for j, bit in enumerate((a, b, r)))
            val += sub
            if sub:
                hist = [Counter(zip(*pair)) for pair in combinations(list(zip(*zs)), 2)]
                assert all(sum(h.values()) == 64 for h in hist)
                if ref is None:
                    ref = hist
                assert hist == ref
        assert val == int(bool(a or b))
    print("privacy rows/forks/site pairs/volume", rows, len(ids), len(ref), g.vol+1)


def spectral():
    # Conditional joint law of two signs, disagreement with rho=-1/2.
    # Check all deterministic partial labels on 2 bits. Also average two
    # programs with independent randomness conditional on the data.
    data = list(cube(2))
    labels = list(product((-1, 0, 1), repeat=4))
    weights = [[3**sum(u != v for u, v in zip(x, y)) for y in data] for x in data]
    tight = switched = 0
    for a, b in product(labels, repeat=2):
        s = [i+j for i, j in zip(a, b)]
        t = [abs(i)+abs(j) for i, j in zip(a, b)]
        duty = F(sum(t), 8)
        w1 = sum(F(sum(v*(-1)**x[j] for v, x in zip(s, data)), 8)**2 for j in (0, 1))
        opp = F(sum(weights[i][j]*(t[i]*t[j]-s[i]*s[j])
                    for i, j in product(range(4), repeat=2)), 512)
        bound = duty-F(1, 2)*duty*(1-duty)-F(1, 4)*(duty-w1)
        assert 4*opp <= 3*bound <= 3*duty
        if duty and 4*opp == 3*duty:
            assert a == b and w1 == 1
            tight += 1
        if a != b and duty and 4*opp == 3*bound:
            switched += 1
    assert tight == 4
    print("spectral pairs/nonzero duty equality/switched refined equality", len(labels)**2,
          tight, switched)


def rank(rows):
    pivots = {}
    for a in rows:
        while a:
            i = a.bit_length()
            if i not in pivots:
                pivots[i] = a
                break
            a ^= pivots[i]
    return len(pivots)


def shared_profile():
    # Two layers and a reversed matching with shared variables, not two
    # separate Fourier estimates. Include a translation on the second layer.
    n = 12
    polys = []
    for x in cube(n):
        a, b, c, d = (pack(x[i:i+3]) for i in range(0, n, 3))
        z = [a ^ c, b ^ d, a ^ d ^ 3, b ^ c ^ 5]
        polys.append(pack(((y >> 2) ^ (y & (y >> (2 if i < 2 else 1)))) & 1
                          for i, y in enumerate(z)))
    cnt = Counter(polys)
    assert len(cnt) == 16
    ranks = []
    for s in range(1, 16):
        p = [(v & s).bit_count() & 1 for v in polys]
        r = rank([pack(p[0] ^ p[1 << i] ^ p[1 << j] ^ p[(1 << i) ^ (1 << j)]
                       for j in range(n)) for i in range(n)])
        bias = F(sum((-1)**v for v in p), 1 << n)
        assert bias*bias in (0, F(1, 1 << r))
        ranks.append(r)
    rho = min(F(cnt[v], cnt[v ^ (1 << j)]) for v in cnt for j in range(4))
    print("two overlapping layers ranks/rho", sorted(set(ranks)), rho)


def extensions():
    # Product law on two minimal profiles. Use the priority partition:
    # the term exposes every label through the threshold hit, independently
    # in each copy. Count parents of every (extended pair, term), not just
    # of the pair itself.
    L, n, a = 5, 2, 2

    def profiles(j):
        for inds in combinations(range(L), j):
            for loc in product(range(n), repeat=j):
                yield tuple(sorted(zip(inds, loc)))

    def prefix(row):
        return row[:a]

    base = list(profiles(a))
    totals = []
    for r in (1, 2, 3):
        seen = set()
        for p, q in product(base, repeat=2):
            cut = p[-1][0]+1
            for inds in combinations(range(cut, L), r):
                for vals in product(range(n), repeat=r):
                    ext = p+tuple(zip(inds, vals))
                    assert prefix(ext) == p
                    key = ext, q, prefix(ext), prefix(q)
                    assert key not in seen
                    seen.add(key)
        total = comb(L, a+r)*n**(a+r)*len(base)
        assert len(seen) == total
        totals.append(total)
    print("two-profile extension charges", totals)


def split_checks():
    # Support pruning and fractional splitting are different operations.
    # Test every support and all antipodal product lists over 0,...,4.
    support = near = 0
    for values in cube(8):
        t = {x: v for x, v in zip(cube(3), values) if v}
        seen = [x for x in t if complement(x) in t]
        assert bool(excess(t)) == (len(seen) == 2)
        support += bool(excess(t))
    for u in product(range(5), repeat=4):
        z = max(0, 2*max(u)-sum(u))
        v = list(u)
        v[v.index(max(u))] -= z
        mid = F(sum(v), 2)
        a = [sum(v[:i]) for i in range(4)]
        sums = [F(0)]*4
        for i, j in combinations(range(4), 2):
            b = a[j]-mid
            c = max(0, min(a[i]+v[i], b+v[j])-max(a[i], b))
            sums[i] += c
            sums[j] += c
        assert sums == v
        near += z > 0
    print("unit supports/positive excess lists", support, near)


if __name__ == "__main__":
    split_checks()
    anchor()
    colored()
    shared_profile()
    extensions()
    spectral()
    cycle_check()
    lift_check()
    privacy()
