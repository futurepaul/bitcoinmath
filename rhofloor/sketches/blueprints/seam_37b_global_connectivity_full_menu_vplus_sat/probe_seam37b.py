if not __debug__: raise RuntimeError("exact checks require assertions")

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from operator import and_, or_, xor


def cube(n):
    return product((0, 1), repeat=n)


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def pack(seq):
    return sum(int(b) << i for i, b in enumerate(seq))


def table(n, fn):
    return tuple(F(fn(*bits(i, n))) for i in range(1 << n))


EQ = table(3, lambda x, y, z: x == y == z)
SINK = (F(1), F(1))


def excess(t):
    if len(t) != 8:
        return False
    p = [t[i]*t[7-i] for i in range(4)]
    return 2*max(p) > sum(p)


# The graph uses unoriented tables. A straight-line certificate of forced
# outputs lets us sum the uniquely extendible part by substitution.
class Graph:
    def __init__(self, n):
        self.n = self.size = n
        self.nodes = []
        self.steps = []

    def fresh(self):
        self.size += 1
        return self.size-1

    def put(self, t, *ws):
        assert len(t) == 1 << len(ws) and len(set(ws)) == len(ws) <= 3
        assert all(x >= 0 for x in t)
        self.nodes.append((t, ws))

    def gate(self, fn, x, y):
        z = self.fresh()
        self.steps.append((z, fn, (x, y)))
        self.put(table(3, lambda a, b, c: fn(a, b) == c), x, y, z)
        return z

    def fan(self, x, count):
        if count == 0:
            self.put(SINK, x)
            return []
        out = []
        for _ in range(count-1):
            a, b = self.fresh(), self.fresh()
            self.steps.extend([(a, int, (x,)), (b, int, (x,))])
            self.put(EQ, x, a, b)
            out.append(a)
            x = b
        return out+[x]

    def fold(self, fn, xs):
        x, *rest = xs
        for y in rest:
            x = self.gate(fn, x, y)
        return x

    def pin(self, x, val):
        self.put(table(1, lambda b: b == val), x)

    def finish(self):
        count = Counter(w for _, ws in self.nodes for w in ws)
        assert set(count) == set(range(self.size))
        assert all(v == 2-(i < self.n) for i, v in count.items())
        self.volume = self.size+len(self.nodes)
        return self

    def fill(self, word):
        a = list(word)
        assert len(a) == self.n
        for i, fn, src in self.steps:
            assert i == len(a)
            a.append(fn(*(a[j] for j in src)))
        assert len(a) == self.size
        return tuple(a)

    def contract(self, a):
        weight = F(1)
        for t, ws in self.nodes:
            z = t[pack(a[j] for j in ws)]
            if not z:
                return F(0)
            if z != 1:
                weight *= z
        return weight


# Literal one-pad instance of the 36B compiler. All wire IDs of the
# original graph survive. With a fixed port word, the pads are the only
# free internal bits. Each call appends a complete physical gadget.
def gadget(g, t, ws):
    peak = max(t)
    assert peak
    buses, sites, seeds = [], [], []
    for i, w in enumerate(ws):
        r = g.fresh()
        seeds.append(r)
        g.put(((peak if not i else F(1))/2,)*2, r)
        g.steps.append((r, None, ()))
        j = len(g.nodes)
        start, read = g.fan(r, 2)
        last = g.gate(xor, w, start)
        p, q = g.fan(read, len(t)), g.fan(last, len(t))
        sites.append((j, len(g.nodes)-1))
        buses.append([g.gate(xor, x, y) for x, y in zip(p, q)])
    for i, ports in enumerate(zip(*buses)):
        g.put(tuple(z/peak if i == j else F(1) for j, z in enumerate(t)), *ports)
    return seeds, sites


def padded(g, word, seed):
    a = list(word)
    for i, fn, js in g.steps:
        assert i == len(a)
        a.append(fn(*(a[j] for j in js)) if fn else seed(i))
    assert len(a) == g.size
    return tuple(a)


@lru_cache(None)
def marginal(t):
    n = len(t).bit_length()-1
    g = Graph(n)
    seeds, sites = gadget(g, t, range(n))
    g.finish()
    assert all(not excess(a) or a == EQ for a, _ in g.nodes)
    out = []
    for j, z in enumerate(t):
        total = F(0)
        hist = Counter()
        for r in cube(n):
            a = padded(g, bits(j, n), dict(zip(seeds, r)).__getitem__)
            mass = g.contract(a)
            assert mass == z/(1 << n)
            total += mass
            for i, (u, v) in enumerate(sites):
                assert a[g.nodes[u][1][0]] ^ a[g.nodes[v][1][0]] == a[i]
            for h, (f, ws) in enumerate(g.nodes):
                if f == EQ:
                    hist[h] += a[ws[0]]
        assert total == z and set(hist.values()) == {1 << (n-1)}
        out.append(total)
    return tuple(out)


def protect(g):
    h = Graph(g.size)
    for t, ws in g.nodes:
        assert marginal(t) == t
        gadget(h, t, ws)
    h.n = g.n
    h.finish()
    assert all(not excess(t) or t == EQ for t, _ in h.nodes)
    return h


def components(g, x, y):
    # A support split on the actual padded graph. With 3 flips at
    # a non-equality use a second positive antipodal class.
    links = defaultdict(set)
    for t, ws in g.nodes:
        a = [w for w in ws if x[w] != y[w]]
        for w in a:
            links[w]
        if len(a) == 3 and t != EQ:
            i = pack(x[w] for w in ws)
            assert t[i]*t[i ^ 7]
            j = next(j for j in range(4) if j not in (i, i ^ 7) and t[j]*t[7-j])
            u = bits(i ^ j, 3)
            a = [w for w, d in zip(ws, u) if u.count(d) == 2]
        for w in a[1:]:
            links[w].add(a[0])
            links[a[0]].add(w)
    seen = {}
    for root in links:
        if root in seen:
            continue
        todo = [root]
        while todo:
            w = todo.pop()
            if w not in seen:
                seen[w] = root
                todo.extend(j for j in links[w] if j not in seen)
    return seen


def mesh(g, inputs):
    # Finite systematic markers on a four-bit information set.
    rows = [bits(i, len(inputs)) for i in range(1, 1 << len(inputs))]
    source = [iter(g.fan(w, sum(col))) for w, col in zip(inputs, zip(*rows))]
    marks = [g.fold(xor, [next(a) for a, d in zip(source, row) if d]) for row in rows]
    copies = [iter(g.fan(z, len(marks)-1)) for z in marks]
    for i, j in combinations(range(len(marks)), 2):
        g.put(SINK, g.gate(xor, next(copies[i]), next(copies[j])))
    return marks


def switched():
    # Two base vertices, three parallel edges. Tree 0, twist 1, switch 2.
    # Exterior is p0,p1,p2 then the two data bits of each edge.
    g = Graph(9)
    old = list(range(9))
    taps = []
    for i in (2, 3, 5, 4, 6):
        old[i], tap = g.fan(i, 2)
        taps.append(tap)
    marks = mesh(g, taps[:3]+[g.gate(xor, *taps[3:])])
    p0, p1, p2, *data = old
    pc, *ctrl = g.fan(p2, 5)
    g.pin(p1, 0)
    g.put(table(2, lambda a, b: a == b), p0, pc)
    left = [[], []]
    right = [[], []]
    for i, z in enumerate(data):
        e, j = divmod(i, 2)
        if e != 2:
            l, r = g.fan(z, 2)
            left[j].append(l)
            right[j ^ e].append(r)
            continue
        # Equivalent to the selected-path split. Only the live fork
        # carries data. Each of its branches has a different destination.
        ls = []
        for h, read in enumerate(g.fan(z, 2)):
            on = g.gate(lambda a, b, value=h: a & (b == value), read, ctrl.pop())
            l, r = g.fan(on, 2)
            ls.append(l)
            right[j ^ h].append(r)
        left[j].append(g.gate(xor, *ls))
    for row in left+right:
        g.pin(g.fold(xor, row), 0)
    g.finish()
    h = protect(g)
    traces = []
    kernels = defaultdict(set)
    for u in cube(9):
        p, f, c, *x = u
        ok = (p == c and not f and all(
            x[j] == x[2+j] ^ x[4+j] == x[2+(j ^ 1)] ^ x[4+(j ^ c)]
            for j in range(2)))
        a = g.fill(u)
        assert g.contract(a) == int(ok)
        if ok:
            kernels[c].add(tuple(x))
            lifted = padded(h, a, lambda i: (i*17+pack(u)*31).bit_count() & 1)
            assert h.contract(lifted) == F(1, 1 << sum(len(ws) for _, ws in g.nodes))
            traces.append(lifted)
    assert len(traces) == 16 and len(kernels[0] & kernels[1]) == 4
    parts, mixed = [], 0
    for a, b in combinations(traces, 2):
        active = {w for w in marks if a[w] != b[w]}
        change = {i for i in range(9) if a[i] != b[i]}
        assert len(active) == 8
        cc = components(h, a, b)
        assert len({cc[i] for i in active | change}) == 1
        parts.append(active)
        mixed += a[2] != b[2]
    assert min(len(x & y) for x, y in combinations(parts, 2)) == 4
    print("switched YES/NO/pairs/mixed/volumes", len(traces), 512-len(traces),
          len(parts), mixed, g.volume, h.volume)


def rank(rows):
    piv = {}
    for row in rows:
        a = list(map(F, row))
        for i in range(len(a)):
            x = a[i]
            if x:
                if i not in piv:
                    piv[i] = [z/x for z in a]
                    break
                a = [u-x*v for u, v in zip(a, piv[i])]
    return len(piv)


def q2(z, c):
    return ((z & 1) & ((z >> 1) ^ c))


def toy():
    # Two blocks, two tags per block, one free swap and two lifts.
    # A rational 2-port gate splits the accepting weight at the output.
    g = Graph(13)
    controls = iter(g.fan(8, 8))
    yy = [g.fan(j, 2) for j in range(4, 8)]
    hits = []
    for i in range(2):
        z = []
        for j in range(2):
            a, b = [g.gate(lambda v, c, h=i ^ d: v & (c == h), yy[2*d+j][i],
                           next(controls)) for d in range(2)]
            z.append(g.gate(xor, 2*i+j, g.gate(or_, a, b)))
        val = g.gate(and_, z[0], g.gate(xor, z[1], 9+i))
        hits.append(g.gate(xor, val, 11+i))
    out = g.gate(or_, *hits)
    r = g.fresh()
    g.put(table(2, lambda v, a: v*F(2+a, 5)), out, r)
    g.put(SINK, r)
    g.finish()
    h = protect(g)
    signed = {}
    yes = no = 0
    for s, c, d in cube(3):
        rows = []
        for x in range(16):
            row = []
            for y in range(16):
                q = [q2(((x >> (2*i)) ^ (y >> (2*(i ^ s)))) & 3, e)
                     for i, e in enumerate((c, d))]
                z = F(0)
                for lifts in cube(2):
                    u = bits(x, 4)+bits(y, 4)+(s, c, d)+lifts
                    a = list(u)
                    for j, fn, args in g.steps:
                        assert j == len(a)
                        a.append(fn(*(a[i] for i in args)))
                    assert len(a) == r
                    mass = sum(g.contract(a+[b]) for b in range(2))
                    ok = any(i != j for i, j in zip(q, lifts))
                    assert mass == ok
                    yes += ok
                    no += not ok
                    z -= mass*(-1)**sum(lifts)
                assert z == (-1)**sum(q)
                row.append(z)
            rows.append(row)
        assert rank(rows) == 16
        signed[s, c, d] = rows
    print("toy YES/NO/programs/rank/volumes", yes, no, len(signed), 16, g.volume, h.volume)
    return signed


def move_bit(x, i, j):
    return x ^ (((x >> i) & 1) << j)


def coded_ranks(signed):
    # Coded input bit 0 changes both low offsets. Coded output
    # bit 1 is the XOR of both high offsets. All translations preserve
    # the one-dimensional restricted row space at that pin.
    losses = Counter()
    for (s, c, d), a in signed.items():
        for hx in range(16):
            for hy in range(16):
                x = [hx, hx ^ 5]
                y = [move_bit(i, 3, 1) ^ hy for i in range(16) if not i & 2]
                raw = [i ^ hy for i in range(16) if not i & 2]
                bad = rank([[a[i][j] for j in y] for i in x])
                old = rank([[a[i][j] for j in raw] for i in (hx, hx ^ 1)])
                assert bad == 1 and old == 1+s
                losses[old, bad] += 1
    print("raw/coded ranks over programs and masks", sorted(losses.items()))


def threshold():
    # Thrice two tests. One global threshold, not the product of
    # the three local answers. Each omitted profile could change the sum.
    def hit(p):
        return sum(bool((p >> i) & 3) for i in (0, 2, 4)) >= 2

    def character(p):
        return (-1)**p.bit_count()

    for p in range(64):
        val = sum(F(hit(p ^ u))*character(u) for u in range(64))
        assert val == 2*character(p)
    print("threshold profiles/coefficient", 64, 2)


def dot(a, b):
    return (a & b).bit_count() & 1


def quad4(c, x):
    return sum((c >> h) & (x >> i) & (x >> j) & 1
               for h, (i, j) in enumerate(combinations(range(4), 2))) & 1


def polar(q):
    return tuple(pack(q[x] ^ q[1 << j] ^ q[x ^ (1 << j)]
                      for j in range(4)) for x in range(16))


def bias2(bucket, width):
    return [F(sum((-1)**dot(v, y) for y in bucket), len(bucket))**2
            for v in range(1 << width)]


def gram(rows):
    n = len(rows[0])
    dots = [[sum(u*v for u, v in zip(x, y)) for y in rows] for x in rows]
    return F(sum(x*x for row in dots for x in row), (len(rows)*n)**2)


def krawtchouk(bucket, beta, b, w):
    # Exact degree-d identity and the positive elementary-symmetric bound.
    m = (1 << w)-1
    count = Counter(sum(bool((x >> (i*w)) & m) for i in range(b))
                    for x in (a ^ a1 for a, a1 in product(bucket, repeat=2)))
    assert sum(beta) == F(1 << (b*w), len(bucket))
    ans = []
    for d in range(1, b+1):
        avg = sum(p for x, p in enumerate(beta)
                  if sum(bool((x >> (i*w)) & m) for i in range(b)) == d)
        avg /= comb(b, d)*m**d
        expected = F(0)
        for j, cnt in count.items():
            term = sum(comb(j, i)*comb(b-j, d-i)*F(-1, m)**i
                       for i in range(d+1))/comb(b, d)
            assert abs(term) <= (F(b-j, b)+F(j, b*m))**d
            expected += cnt*term
        assert avg == expected/len(bucket)**2
        ans.append(avg)
    return ans


def perm8(i):
    # A nonlinear permutation, including a 0 <-> 1 transposition.
    n = ((i + 79)*109) % 256
    return n ^ (n <= 1)


def spectral():
    qs = [tuple(quad4(c, i) for i in range(16)) for c in range(64)]
    forms = [(q, polar(q)) for q in qs if len(set(polar(q))) == 16]
    assert len(forms) == 28
    for x in range(1, 16):
        assert Counter(p[x] for q, p in forms) == Counter(
            {i: 4 for i in range(1, 16) if not dot(i, x)})
    # Two irregular pin fibers. Include some one-block differences.
    a = [0, 1, 2, 5, 17, 48, 203, 211]
    b = list(map(perm8, range(32)))
    beta = bias2(b, 8)
    rho = krawtchouk(b, beta, 2, 4)
    diffs = Counter(u ^ v for u, v in product(a, repeat=2))
    total = Counter()
    ranks = Counter()
    swap = lambda x: (x >> 4) | ((x & 15) << 4)
    for (q, p), (q1, p1), s in product(forms, forms, range(2)):
        freq = {d: p[d & 15] | (p1[d >> 4] << 4) for d in diffs}
        if s:
            freq = {d: swap(v) for d, v in freq.items()}
        val = F(0)
        for d, cnt in diffs.items():
            total[d] += beta[freq[d]]
            val += cnt*beta[freq[d]]
        val /= len(a)**2
        rows = [[(-1)**(q[(x ^ y) & 15] ^ q1[(x ^ y) >> 4])
                 for y in (map(swap, b) if s else b)] for x in a]
        assert val == gram(rows)
        r = rank(rows)
        assert r*val >= 1
        ranks[r] += 1
    for d in diffs:
        if d:
            h = int(bool(d & 15))+int(bool(d >> 4))
            assert total[d]/sum(ranks.values()) <= F(15, 7)**h*rho[h-1]
    print("polar forms/rank histogram/level means", len(forms), sorted(ranks.items()),
          *(str(x) for x in rho))


def branch_test():
    # Rank one rectangle per good subset (arbitrary real coefficients).
    # This toy term collection really can change the partition per term.
    k, m, cut = 12, 4, 3
    exceptions = [{(i+j) % k for i in range(4)} for j in (0, 3, 6)]
    bad = 0
    for sub in combinations(range(k), m):
        mixed = [[0]*16 for _ in range(16)]
        sizes = []
        for j, exc in enumerate(exceptions):
            mask = pack(i in exc for i in sub)
            sizes.append(mask.bit_count())
            for i, row in enumerate(mixed):
                for l in range(16):
                    row[l] += (-1)**(dot(i & mask, l)+j)
        r = rank(mixed)
        assert r <= sum(1 << h for h in sizes)
        bad += max(sizes) >= cut
    assert bad <= sum(comb(m, cut)*F(len(d), k)**cut for d in exceptions)*comb(k, m)
    print("adaptive subset exceptions/total", bad, comb(k, m))


def restore_check():
    # Four words of width 4. Restore whole pairs, then check the
    # stronger guarantee for individual surviving word subsets.
    a = [0, 1, 7, 15, 0x20, 0x34, 0x89, 0x91, 0xff, 0x107, 0x521, 0x996,
         0xb78, 0xc34, 0xdee, 0xf012]
    b = [i << 8 | j for i in range(256) if i % 5 != 2 for j in (11, 23)]
    pairs = {0, 1}

    def proj(x, sample):
        return tuple((x >> (4*i)) & 15 for i in sample)

    def violation():
        for h in range(1, len(pairs)+1):
            for u in combinations(sorted(pairs), h):
                words = [2*i+j for i in u for j in range(2)]
                v, n = Counter(proj(x, words) for x in b).most_common(1)[0]
                if n*(1 << (7*h)) > len(b):
                    return u, v, words
        return None

    size = len(b)
    while violation():
        u, v, words = violation()
        b = [x for x in b if proj(x, words) == v]
        pairs -= set(u)
    assert pairs == {1} and len(b) == 205
    assert size*(2**(2-len(pairs))) <= 65536
    for js in ((2,), (3,), (2, 3)):
        counts = Counter(proj(x, js) for x in b)
        assert max(counts.values())*2**(3*len(js)) <= len(b)
    # Product form of the projection cardinality inequality.
    prod = 1
    for shift in range(4):
        good = [i ^ shift for i in (2, 3)]
        for sw in cube(2):
            assert set(good) == {i ^ sw[i//2] ^ shift for i in (2, 3)}
        prod *= len(set(proj(x, good) for x in a))
    assert prod >= len(a)**2
    print("restored size/good words/projection product", len(b), 2, prod)


def raw_restrictions():
    # Eliminate the constant right vector at every block with
    # column differences. Independent pins may depend on the instance.
    qs = (tuple(quad4(c, i) for i in range(16)) for c in range(64))
    q = next(t for t in qs if len(set(polar(t))) == 16)
    for h in range(1, 16):
        xs = [i for i in range(16) if not i & ~h]
        r = rank([[q[i ^ j]-q[i] for j in range(1, 16)] for i in xs])
        assert r == min(len(xs), 15)
    ranks = []
    for u in cube(2):
        rows = []
        for x in product(range(4), range(2)):
            def f(y0, y1):
                return (q[x[0] ^ y0] ^ u[0]) | (q[x[1] ^ y1] ^ u[1])
            rows.append([f(i, j)-f(i, 0)-f(0, j)+f(0, 0)
                         for i, j in product(range(1, 16), repeat=2)])
        ranks.append(rank(rows))
    assert ranks == [8]*4
    print("pinwise ranks after column differences", ranks)


def coded_graph():
    # A genuinely used code. The seven parities all occur in the
    # output as independently programmed bilinear terms.
    g = Graph(14)
    xs = [iter(g.fan(i, 4)) for i in range(3)]
    ys = [iter(g.fan(3+i, len(range(i, 7, 3)))) for i in range(3)]
    terms = []
    for i in range(7):
        u = g.fold(xor, [next(xs[j]) for j in range(3) if (i+1) >> j & 1])
        terms.append(g.gate(and_, g.gate(and_, u, 6+i), next(ys[i % 3])))
    g.put(table(2, lambda a, b: a != b), g.fold(xor, terms), 13)
    g.finish()
    h = protect(g)

    def vec(x, z):
        a = 0
        for j in range(7):
            a ^= ((z >> j) & dot(j+1, x)) << (j % 3)
        return a

    hist = Counter()
    yes = 0
    bucket = [0, 1, 3, 7]
    beta = bias2(bucket, 3)
    for z in range(128):
        rows = []
        for x in range(8):
            row = []
            for y in range(8):
                vals = [g.contract(g.fill(bits(x, 3)+bits(y, 3)+bits(z, 7)+(v,)))
                        for v in range(2)]
                assert sum(vals) == 1
                yes += sum(vals)
                t = vals[1]-vals[0]
                assert t == (-1)**dot(y, vec(x, z))
                row.append(int(t))
            rows.append(row)
        sub = [[rows[i][j] for j in bucket] for i in (0, 3, 4, 6)]
        hist[rank(sub)] += 1
    for d in range(1, 8):
        cnt = Counter(vec(d, z) for z in range(128))
        assert len(cnt) >= 4 and len(set(cnt.values())) == 1
        assert sum(beta[v]*n for v, n in cnt.items())/128 <= F(2, len(cnt))
    print("coded YES/NO/ranks/volumes", yes, 16384-yes, sorted(hist.items()),
          g.volume, h.volume)


def flow(g, inputs, outputs):
    ends = [[] for _ in range(g.size)]
    for i, (_, ws) in enumerate(g.nodes):
        for w in ws:
            ends[w].append(i)
    for i in range(g.n):
        ends[i].append(-1-i)
    source, sink = -g.n-1, -g.n-2
    edges = defaultdict(Counter)
    for i in inputs:
        edges[source][-1-i] = 1
    for j in outputs:
        edges[-1-j][sink] = 1
    for x, y in ends:
        edges[x][y] += 1
        edges[y][x] += 1
    count = 0
    while True:
        queue = deque([source])
        prev = {source: None}
        while queue and sink not in prev:
            x = queue.popleft()
            for y, cap in edges[x].items():
                if cap and y not in prev:
                    prev[y] = x
                    queue.append(y)
        if sink not in prev:
            return count
        y = sink
        while y != source:
            x = prev[y]
            edges[x][y] -= 1
            edges[y][x] += 1
            y = x
        count += 1


def universal_cuts():
    # The eight evaluations of an affine function on a three-bit cube.
    g = Graph(8)
    ins = [iter(g.fan(i, 4 if i else 8)) for i in range(4)]
    outs = [iter(g.fan(i, 2)) for i in range(4, 8)]
    word = []
    for j in range(8):
        read = [next(ins[0])]+[next(ins[i+1]) for i, d in enumerate(bits(j, 3)) if d]
        v = g.fold(xor, read)
        word.append(v)
        g.put(SINK, g.gate(xor, v, next(outs[j % 4])))
    g.finish()
    h = protect(g)
    for u in cube(8):
        a = g.fill(u)
        assert g.contract(a) == 1
        assert sum(a[i] for i in word) >= 4*any(u[:4])
    checks = 0
    for s in (1, 2):
        for x in combinations(range(4), s):
            for t in range(3-s):
                for drop in combinations(range(4, 8), t):
                    keep = set(range(4, 8))-set(drop)
                    assert flow(g, x, keep) == flow(h, x, keep) == s
                    checks += 1
    print("constant mincut tests/volumes", checks, g.volume, h.volume)


if __name__ == "__main__":
    switched()
    signed_toy = toy()
    coded_ranks(signed_toy)
    threshold()
    raw_restrictions()
    spectral()
    restore_check()
    branch_test()
    universal_cuts()
    coded_graph()
