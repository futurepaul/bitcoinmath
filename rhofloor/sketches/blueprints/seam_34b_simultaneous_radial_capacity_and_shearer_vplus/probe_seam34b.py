if not __debug__: raise RuntimeError("checks require assertions")
"""Finite checks for Seam 34B. All probabilities are rational."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def bits(x, n):
    return tuple((x >> j) & 1 for j in range(n))


def words(n):
    return range(1 << n)


def rank(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def parity(x):
    return x.bit_count() % 2


def onehot(c, bank, fresh):
    pre = None
    for x in bank:
        y = fresh()
        if pre is None:
            c.extend([(-x, y, y), (x, -y, -y)])
        else:
            c.extend([(-pre, y, y), (-x, y, y), (pre, x, -y),
                      (-pre, -x, -x)])
        pre = y
    c.append((pre,) * 3)


def formula(b, w, q=None, separate=False, palette=None):
    # L starts at M, R at 2M. g starts at 9M with colors, else 4M. All the remaining
    # variables are also allocated before writing the variable slots.
    m = 1 << w
    base_g = (9 if palette else 4)*m
    g = list(range(base_g, base_g+b))
    right = [j+b for j in g] if separate else g
    top = right[-1]

    def fresh():
        nonlocal top
        top += 1
        return top

    colors = [8*m+j for j in range(len(palette))] if palette else []
    if colors:
        assert len(colors) == 2
        assert colors[-1] < g[0]
    c = []
    onehot(c, g, fresh)
    if separate:
        assert q is None
        onehot(c, right, fresh)
    if q is None and not colors:
        t = [fresh() for _ in range(w)]
        onehot(c, t, fresh)
        for j in range(w):
            for a in range(m):
                d = (m+a) * (1 if a >> j & 1 else -1)
                c.append((-t[j], d, d))
    else:
        onehot(c, list(range(m, 2*m)), fresh)
        onehot(c, list(range(2*m, 3*m)), fresh)
        t = []
        if colors:
            onehot(c, colors, fresh)
        for color, f in enumerate(palette or [q]):
            for a, z in product(range(m), repeat=2):
                if f(a ^ z):
                    t.append(fresh())
                    c.extend([(-t[-1], m+a, m+a), (-t[-1], 2*m+z, 2*m+z)])
                    if colors:
                        d = colors[color]
                        c.append((-t[-1], d, d))
        onehot(c, t, fresh)
    start = len(c) + (b if colors else 0)
    width = top.bit_length()

    def instantiate(x, y, s, mask=0):
        out = c.copy()
        if colors:
            for j in range(b):
                d = colors[(mask >> j) & 1]
                out.append((-g[j], d, d))
        for bank, data in enumerate([x, y]):
            base = m if bank == 0 or (q is None and not colors) else 2*m
            for j in range(b):
                guard = (right if bank else g)[(j-s*bank) % b]
                out.append((-guard, -guard, base + ((data >> (j*w)) & (m-1))))
        assert len(out) == start+2*b
        return out

    def encode(cnf):
        return tuple(v for row in cnf for t in row for v in
                     (int(t < 0),) + bits(abs(t), width))

    roles = {}
    for bank, name in enumerate("xy"):
        for j in range(b):
            pos = 3*(start+bank*b+j)*(width+1)
            for h in range(w):
                roles[pos+2*(width+1)+1+h] = name+str(j*w+h)
            if bank and b == 2:
                for h in range(2):
                    roles[pos+h*(width+1)+1] = "s"+str(2*j+h)
    if colors:
        for j in range(b):
            for h in (1, 2):
                roles[(3*(start-b+j)+h)*(width+1)+1] = "c"+str(2*j+h-1)
    assert len(roles) == 2*b*w + (4 if b == 2 else 0) + (2*b if colors else 0)
    names = [roles.get(i, "p"+str(i)) for i in range(len(encode(instantiate(0, 0, 0))))]
    assert len(names) == len(set(names))
    return instantiate, encode, names


def sat(cnf):
    # Unit propagation and a split exhaust all alternatives, including
    # the three physically separate slots of a repeated literal.
    def solve(val):
        while True:
            pivot = None
            more = False
            for row in cnf:
                if any(t in val for t in row):
                    continue
                live = {t for t in row if -t not in val}
                if not live:
                    return False
                if len(live) == 1:
                    val.update(live)
                    more = True
                elif pivot is None:
                    pivot = min(live)
            if not more:
                return pivot is None or solve(val | {pivot}) or solve(val | {-pivot})
    return solve(set())


class Net:
    """Single-output tables, explicit equality fanouts added at sealing.
    A free unary source is enumerated, including every failed guess."""
    def __init__(self, names):
        self.names = names
        self.gates = []
        self.src = {t: (-1, i) for i, t in enumerate(names)}
        self.pins = []
        self.draws = []

    def gate(self, args, fn, tag):
        assert 1 <= len(args) <= 2 and all(a in self.src for a in args)
        y = len(self.gates)
        self.src[y] = (y, len(args))
        self.gates.append((args, fn, tag))
        return y

    def coin(self, paid=True):
        y = len(self.gates)
        self.src[y] = (y, 0)
        self.gates.append(((), None, "draw"))
        self.draws.append((y, F(1, 2) if paid else F(1)))
        return y

    def xor(self, a, b):
        return self.gate((a, b), lambda x, y: x ^ y, "xor")

    def land(self, a, b):
        return self.gate((a, b), lambda x, y: x & y, "and")

    def inv(self, x):
        return self.gate((x,), lambda a: a ^ 1, "inv")

    def mux(self, x, y, s):
        return self.xor(self.land(x, self.inv(s)), self.land(y, s))

    def accept(self, hits):
        t = hits[0]
        for h in hits[1:]:
            t = self.gate((t, h), lambda a, b: a | b, "or")
        self.pins.append((t, 1))

    def seal(self):
        self.weight = F(1)
        for _, w in self.draws:
            self.weight *= w
        self.rows = []
        self.tag = []
        self.edges = []
        self.ext = {}
        reads = defaultdict(list)

        def table(tag, rows):
            v = len(self.rows)
            self.rows.append(rows)
            self.tag.append(tag)
            return v

        for i, (args, fn, tag) in enumerate(self.gates):
            rows = {(0,), (1,)} if fn is None else {
                b+(fn(*b),) for b in product((0, 1), repeat=len(args))}
            assert table(tag, rows) == i
            for j, a in enumerate(args):
                reads[a].append((i, j))
        for a, bit in self.pins:
            reads[a].append((table("pin", {(bit,)}), 0))

        def wire(a, start, end):
            if start[0] == -1:
                self.ext[a] = len(self.edges)
            self.edges.append((start, end, a))

        for a, start in self.src.items():
            dst = reads[a]
            if not dst:
                dst.append((table("free", {(0,), (1,)}), 0))
            for target in dst[:-1]:
                v = table("copy", {(0, 0, 0), (1, 1, 1)})
                wire(a, start, (v, 0))
                wire(a, (v, 1), target)
                start = (v, 2)
            wire(a, start, dst[-1])
        self.inc = [[None]*len(next(iter(rows))) for rows in self.rows]
        for e, (a, b, _) in enumerate(self.edges):
            for v, j in (a, b):
                if v >= 0:
                    assert self.inc[v][j] is None
                    self.inc[v][j] = e
        assert set(self.ext) == set(self.names)
        assert all(1 <= len(p) <= 3 and None not in p for p in self.inc)
        assert all(len(row) == len(p) for rows, p in zip(self.rows, self.inc)
                   for row in rows)
        return self

    def traces(self, inp, audit, choices=None):
        assert len(inp) == len(self.names)
        val = dict(zip(self.names, inp))
        for r in (words(len(self.draws)) if choices is None else choices):
            for bit, (y, _) in enumerate(self.draws):
                val[y] = (r >> bit) & 1
            for i, (args, fn, _) in enumerate(self.gates):
                if fn is not None:
                    val[i] = fn(*(val[a] for a in args))
            if all(val[a] == b for a, b in self.pins):
                row = tuple(val[a] for _, _, a in self.edges)
                if audit:
                    assert all(tuple(row[e] for e in p) in t
                               for p, t in zip(self.inc, self.rows))
                yield row, self.weight

    def shell(self, name, r):
        seed = self.edges[self.ext[name]][1][0]
        dist = {seed: 1}
        todo = deque([seed])
        cut = set()
        while todo:
            u = todo.popleft()
            for e in self.inc[u]:
                (v, _), (z, _), _ = self.edges[e]
                if v == -1:
                    continue
                t = v if z == u else z
                if t in dist:
                    continue
                if dist[u] == r:
                    cut.add(e)
                else:
                    dist[t] = dist[u]+1
                    todo.append(t)
        return tuple(sorted(cut)), set(dist)

    def volume(self):
        return len(self.rows)+len(self.edges)


def code(net, name):
    # Two [8,4,4] codes. Equations d_i = sum_{j != i} p_j.
    # Each p_j is guessed once, with unit weight.
    a = [net.coin() for _ in range(4)]
    c = [net.xor(x, name+str(i)) for i, x in enumerate(a)]
    for data in [a, c]:
        p = [net.coin(False) for _ in range(4)]
        for i, d in enumerate(data):
            u, v, z = [p[j] for j in range(4) if j != i]
            val = net.xor(net.xor(u, v), z)
            net.pins.append((net.xor(val, d), 0))


def make_net(names, quadratic, with_code=False, branch=False):
    n = Net(names)
    if with_code:
        code(n, "x")
    x = ["x"+str(i) for i in range(4)]
    y = ["y"+str(i) for i in range(4)]
    if branch:
        # Each discarded AND connects successive differing terminals.
        for u, v in zip(x+y, (x+y)[1:]):
            n.land(u, v)
    if not with_code:
        y = [n.mux(y[i], y[i ^ 2], "s0") for i in range(4)]
    if quadratic:
        z = [n.xor(a, b) for a, b in zip(x, y)]
        hits = [n.land(z[i], z[i+1]) for i in (0, 2)]
        if "c0" in names:
            hits = [n.mux(hits[i//2], n.xor(z[i], z[i+1]), "c"+str(i))
                    for i in (0, 2)]
    else:
        hits = [n.land(a, b) for a, b in zip(x, y)]
    n.accept(hits)
    return n.seal()


def two_copies(n, a, b):
    diff = {e for e, (x, y) in enumerate(zip(a, b)) if x != y}
    parent = {e: e for e in diff}

    def root(e):
        while parent[e] != e:
            e = parent[e]
        return e

    triples = 0
    for p in n.inc:
        es = [e for e in p if e in diff]
        if es:
            triples += int(len(es) == 3)
            for e in es[1:]:
                parent[root(e)] = root(es[0])
    groups = defaultdict(list)
    for t, e in n.ext.items():
        if e in diff:
            groups[root(e)].append(t)
    assert sum(map(len, groups.values())) == 8
    assert sum(len(g) for g in groups.values() if len(g) > 2) <= 3*triples
    return sorted(sorted(g) for g in groups.values()), triples


def test_layout():
    q = lambda x: int(x == 3)
    for quadratic in (False, True):
        cnf, enc, names = formula(2, 2, q if quadratic else None)
        base = make_net(names, quadratic)
        other = make_net(names, True, branch=True) if quadratic else None
        ref = enc(cnf(0, 0, 0))
        counts = Counter()
        samples = {}
        for s, x, y in product(range(2), words(4), words(4)):
            c = cnf(x, y, s)
            obs = enc(c)
            assert len(ref) == len(c) * 3*(max(abs(j) for t in c for j in t).bit_length()+1)
            for v, v0, name in zip(obs, ref, names):
                if name.startswith("p"):
                    assert v == v0
                elif name.startswith("s"):
                    assert v == s ^ (int(name[1:]) // 2)
                else:
                    assert v == ((x if name[0] == "x" else y) >> int(name[1:])) & 1
            z = ((y & 3) << 2 | (y >> 2)) if s else y
            target = int(bool((q((x ^ z) & 3) or q((x ^ z) >> 2))
                              if quadratic else (x & z)))
            assert sat(c) == bool(target)
            counts[target] += 1
            for net in ([base, other] if quadratic else [base]):
                traces = list(net.traces(obs, True))
                assert sum((a for _, a in traces), F()) == target == len(traces)
                if quadratic and target:
                    samples[s, x, y, net] = traces[0][0]
        assert min(counts[0], counts[1]) > 0 and counts.total() == 512
        print("Q" if quadratic else "OR", "NO/YES", counts[0], counts[1],
              "bits", len(names), "V", base.volume())
        if quadratic:
            sizes = Counter()
            for (s, x, y, net), row in samples.items():
                mate = samples[s, 15 ^ x, 15 ^ y, net]
                groups, t = two_copies(net, row, mate)
                if net is base:
                    assert groups == [["x"+str(i), "y"+str(i ^ (2*s))] for i in range(4)]
                    assert t == 4
                else:
                    assert len(groups) == 1 and t >= 6
                sizes[len(groups)] += 1
            assert len(sizes) == 2 and sizes[1] == sizes[4] == counts[1]
            print("paired groups", sorted(sizes.items()))
    balanced = lambda x: ((x >> 2) & 1) ^ q(x & 3)
    c3, _, _ = formula(1, 3, balanced)
    assert sum(balanced(t) for t in words(3)) == 4
    assert all(sat(c3(x, y, 0)) == balanced(x ^ y) for x, y in product(words(3), repeat=2))


def test_palette():
    # Two tiny polar forms are different. Balance is checked separately.
    fs = [lambda z: int(z == 3), lambda z: parity(z)]
    cnf, enc, names = formula(2, 2, palette=fs)
    net = make_net(names, True)
    ref = enc(cnf(0, 0, 0))
    counts = Counter()
    for mask, s in product(words(2), range(2)):
        traces = {}
        for x, y in product(words(4), repeat=2):
            c = cnf(x, y, s, mask)
            inp = enc(c)
            assert len(inp) == len(ref) == len(names)
            for a, b0, t in zip(inp, ref, names):
                h = int(t[1:])
                if t[0] == "c":
                    assert a == (mask >> (h//2)) & 1
                elif t[0] == "s":
                    assert a == s ^ (h//2)
                elif t[0] in "xy":
                    assert a == ((x if t[0] == "x" else y) >> h) & 1
                else:
                    assert a == b0
            z = x ^ (((y & 3) << 2 | (y >> 2)) if s else y)
            target = int(any(fs[mask >> j & 1]((z >> (2*j)) & 3)
                             for j in range(2)))
            assert sat(c) == bool(target)
            sol = list(net.traces(inp, True))
            assert len(sol) == sum((v for _, v in sol), F()) == target
            counts[target] += 1
            if target:
                traces[x, y] = sol[0][0]
        for (x, y), row in traces.items():
            groups, _ = two_copies(net, row, traces[15 ^ x, 15 ^ y])
            assert groups == [["x"+str(i), "y"+str(i ^ (2*s))] for i in range(4)]
    assert counts.total() == 2048 and min(counts.values()) > 0
    print("palette NO/YES", counts[0], counts[1], "bits", len(names), "V", net.volume())


def test_snapshot():
    names = [s+str(i) for s in "xy" for i in range(4)]
    n = make_net(names, False, with_code=True)
    wt = lambda p: sum(parity(p & (15 ^ (1 << j))) << j for j in range(4))
    assert all(wt(wt(p)) == p for p in words(4))
    assert min(p.bit_count()+wt(p).bit_count() for p in range(1, 16)) == 4
    db = {}
    count = Counter()
    for x, y in product(words(4), repeat=2):
        traces = list(n.traces(bits(x, 4)+bits(y, 4), True))
        target = int(bool(x & y))
        assert sum((t for _, t in traces), F()) == target
        assert len(traces) == 16*target
        count[target] += 1
        if target:
            db[x, y] = [row for row, _ in traces]
    # Retain just the code subjoin. Code outputs have IDs < first AND.
    stop = next(j for j, (_, _, tag) in enumerate(n.gates) if tag == "and")
    coded = {e for e, (_, (_, _), a) in enumerate(n.edges)
             if isinstance(a, int) and a < stop}
    shells = []
    uses = Counter()
    for j in range(4):
        seen = set()
        for r in range(1, 14):
            full, inside = n.shell("x"+str(j), r)
            assert not (set(full) & seen)
            seen.update(full)
            cut = tuple(e for e in full if e in coded)
            if not cut or not set(range(4, 8)).intersection(inside):
                continue
            # Joint support separation over all accepted x and all masks
            # (using one successful y per nonzero x).
            support = [set(), set()]
            for x in range(1, 16):
                rows = db[x, 15]
                for e in cut:
                    assert len({row[e] for row in rows}) <= 2
                    assert sum(row[e] for row in rows) in (0, 8, 16)
                    assert sum(row[e] for row in rows) == sum(row[e] for row in db[1, 15])
                for row in rows:
                    support[(x >> j) & 1].add(tuple(row[e] for e in cut))
            if support[0].isdisjoint(support[1]):
                shells.append((j, r, cut))
                uses.update(cut)
    assert min(Counter(j for j, _, _ in shells).values()) >= 2
    assert len({j for j, _, _ in shells}) == 4 and max(uses.values()) >= 2
    # One planted hit; owners and free bits as in (6). All laws
    # are fair, so information is 1 for disjoint support, 0 for equality.
    info = 0
    experiments = 0
    for hit in range(4):
        js = [j for j in range(4) if j != hit]
        for owners in words(3):
            for j, _, cut in shells:
                if j == hit:
                    continue
                h = js.index(j)
                laws = [Counter(), Counter()]
                for data in words(3):
                    x, y = 1 << hit, 1 << hit
                    for a, i in enumerate(js):
                        bit = (data >> a & 1) << i
                        if owners >> a & 1:
                            x |= bit
                        else:
                            y |= bit
                    for row in db[x, y]:
                        laws[data >> h & 1][tuple(row[e] for e in cut)] += F(1, 64)
                assert all(p.total() == 1 for p in laws)
                if owners >> h & 1:
                    assert not (laws[0].keys() & laws[1].keys())
                    info += 1
                else:
                    assert laws[0] == laws[1]
                experiments += 1
    assert info*2 == experiments and info
    print("coded", count[0], count[1], "V", n.volume(), "cuts",
          [(j, r) for j, r, _ in shells], "reuse", max(uses.values()),
          "info", F(info, 32), "over", experiments)
    # Check the prefix innovation bound for all source subsets
    # and every one-bit linear advice. Conditional entropy of
    # uniform linear forms is a difference of binary ranks.
    for mask in words(4):
        rs = [i for i in range(4) if mask >> i & 1]
        rows = [1 << i for i in rs] + [(15 ^ (1 << i)) & mask for i in range(4)]
        assert rank(rows) == len(rs)
        for advice in words(4):
            pre = [advice & mask]
            charged = 0
            for i in rs:
                step = rank(pre + [1 << i]) - rank(pre)
                assert step in (0, 1)
                charged += step
                pre.append(1 << i)
                assert rank(pre + [1 << i]) == rank(pre)
            assert charged == len(rs)-rank([advice & mask])


def test_separate():
    cnf, enc, names = formula(2, 2, separate=True)
    n = Net(names)
    code(n, "x")
    stop = len(n.gates)
    hits = []
    for j in range(2):
        a, b = [n.gate((t+str(j), t+str(j+2)), lambda u, v: u | v, "or")
                for t in "xy"]
        hits.append(n.land(a, b))
    n.accept(hits)
    n.seal()
    # At every fixed x, exhaust all unary assignments against the
    # code checks once. These checks see no y or program bits.
    valid = {}
    assert len(n.draws) == 12 and stop == 40
    def parity_map(p):
        return sum(parity(p & (15 ^ (1 << j))) << j for j in range(4))
    for x in words(4):
        valid[x] = [r for r in words(12)
                    if parity_map((r >> 4) & 15) == (r & 15)
                    and parity_map(r >> 8) == (r & 15) ^ x]
        assert len(valid[x]) == 16
    # On actual radial cuts use the subtuple of share wires.
    cuts = {}
    for j in range(4):
        for rad in range(2, 6):
            edges, _ = n.shell("x"+str(j), rad)
            cuts[j, rad] = [e for e in edges if isinstance(n.edges[e][2], int)
                            and n.edges[e][2] < stop]
    supports = {key: [set(), set()] for key in cuts}
    singles = {}
    yes = miss = planted = 0
    for s, x, y in product(range(2), words(4), words(4)):
        c = cnf(x, y, s)
        val = int(bool((x | (x >> 2)) & (y | (y >> 2)) & 3))
        assert sat(c) == val
        traces = list(n.traces(enc(c), True, valid[x]))
        assert sum((t for _, t in traces), F()) == val
        assert len(traces) == 16*val
        if val:
            for key, cut in cuts.items():
                token = (x >> key[0]) & 1
                assert cut
                for row, _ in traces:
                    supports[key][token].add(tuple(row[e] for e in cut))
                for e in cut:
                    ones = sum(row[e] for row, _ in traces)
                    assert ones == singles.setdefault(e, ones)
        match = x & (((y & 3) << 2 | (y >> 2)) if s else y)
        if match.bit_count() == 1:
            assert val
            planted += 1
        miss += int(not match and val)
        yes += val
    assert 0 < miss < yes < 512 and planted > 0
    assert all(z and o and z.isdisjoint(o) for z, o in supports.values())
    assert any(v == 8 for v in singles.values())
    print("separate", 512-yes, yes, "one hit", planted, "extra YES", miss,
          "coded V", n.volume(), "cuts", len(cuts))


def test_sizes():
    # Union-bound summands at actual positive lengths, never rounding.
    q = 1 << 18
    prev = 1
    for u in range(1, 17):
        a = F(comb(2*q, u)*comb(q, 3*u)*(3*u)**(6*u), q**(6*u))
        assert 0 < a < F(54*3**4*u*u, q*q)**u and a < prev
        prev = a
    # one greedy degree loss bound, and an explicit big-size
    # inequality in the robust alternating matrix union bound
    w = 1 << 60
    h = 1 << 45
    assert h**4 == w**3
    m = h // 4096
    assert 2*w+8*m*w.bit_length()+m+2 < (m//2)**2
    print("integer bounds checked", q, w)


def test_pair_splitting():
    # Antipodal classes named 000,001,010,011. A term with equal
    # mass on two classes constrains exactly one pair of the three.
    def split(h):
        s = sum(h)
        cap = max(0, 2*max(h)-s)
        z = list(h)
        if cap:
            z[h.index(max(h))] -= cap
        mass = sum(z)
        assert 2*max(z) <= mass
        # Place 2*z_i unit arcs on a circle, join opposite arcs.
        line = [i for i in range(4) for _ in range(2*z[i])]
        rec = Counter()
        for j in range(mass):
            i, k = line[j], line[j+mass]
            assert i != k
            keys = [tuple((v >> x & 1) ^ (v >> y & 1) for v in (i, k))
                    for x, y in combinations(range(3), 2)]
            assert sum(a == b for a, b in keys) == 1
            rec[i] += F(1, 2)
            rec[k] += F(1, 2)
        if cap:
            rec[h.index(max(h))] += cap
        assert tuple(rec[j] for j in range(4)) == h
        return cap

    failed = 0
    for mask in words(8):
        failed += int(bool(split(tuple((mask >> i & 1)*(mask >> (7 ^ i) & 1)
                                       for i in range(4)))))
    assert failed == 4*3**3
    count = sum(bool(split(h)) for h in product(range(7), repeat=4))
    assert 0 < count < 7**4
    print("tripod needed", failed, "of 256 and", count, "of", 7**4)


def test_geometry():
    # A cycle in each bank, identical cross links. Average all shifts
    # and all color lists, retaining adversarially many near blocks.
    b, ncolors = 6, 4
    def near(t, u):
        if (t < b) == (u < b):
            return (t-u) % b in (1, b-1)
        return t % b == u % b
    d = max(sum(near(i, j) for j in range(2*b)) for i in range(2*b))
    assert d == 3
    total = collisions = trials = 0
    for shift in range(b):
        blocks = [(i, b+(i+shift) % b) for i in range(b)]
        neighbors = [{j for j, q in enumerate(blocks) if i != j
                      and any(near(t, u) for t in p for u in q)}
                     for i, p in enumerate(blocks)]
        assert all(len(g) <= 2*d for g in neighbors)
        for color in product(range(ncolors), repeat=b):
            bad = {i for i, p in enumerate(blocks) if near(*p)}
            for i, g in enumerate(neighbors):
                for j in g:
                    if color[i] == color[j]:
                        bad.add(i)
                        collisions += 1
            assert all(not near(*p) and all(color[i] != color[j] for j in neighbors[i])
                       for i, p in enumerate(blocks) if i not in bad)
            total += len(bad)
            trials += 1
    assert trials == b*ncolors**b and 0 < total < b*trials
    assert 0 < F(collisions, trials) <= F(2*b*d, ncolors)
    print("geometry", trials, F(total, trials), "collisions", F(collisions, trials))


def quadratic_matrix(w, rng):
    rows = [0]*w
    for i, j in combinations(range(w-1), 2):
        if rng.randrange(2):
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows


def cross_rank(a, u, v):
    def act(z):
        ans = 0
        while z:
            t = z & -z
            ans ^= a[t.bit_length()-1]
            z ^= t
        return ans
    return rank([sum(parity(act(x) & y) << j for j, y in enumerate(v)) for x in u])


def moment(rows, linear, const):
    # Average of (-1)^q. Remove a term uv+uA+vB by averaging
    # over u,v, obtaining (-1)^(AB)/2, even with affine A and B.
    r = rows.copy()
    n = len(r)
    num = F(1)
    while any(r):
        i = next(i for i, row in enumerate(r) if row)
        j = (r[i] & -r[i]).bit_length()-1
        di, dj = 1 << i, 1 << j
        a, b = r[i] ^ dj, r[j] ^ di
        ai, bj = (linear >> i) & 1, (linear >> j) & 1
        const ^= ai*bj
        linear &= ~(di | dj)
        linear ^= (a*bj) ^ (b*ai) ^ (a & b)
        for h in range(n):
            r[h] &= ~(di | dj)
            if a >> h & 1:
                r[h] ^= b
            if b >> h & 1:
                r[h] ^= a
        r[i] = r[j] = 0
        num /= 2
    return F(0) if linear else (-num if const else num)


def test_moments():
    rng = Random(340)
    for n in range(1, 10):
        for _ in range(12):
            a = quadratic_matrix(n+1, rng)[:-1]
            l, c = rng.randrange(1 << n), rng.randrange(2)
            def q(x):
                return (parity(l & x) + c + sum(
                    parity(x & row & ((1 << h)-1)) for h, row in enumerate(a)
                    if x >> h & 1)) % 2
            mu = moment(a, l, c)
            assert mu == F(sum((-1)**q(x) for x in words(n)), 1 << n)
            assert mu**2 in (0, F(1, 1 << rank(a)))
    # Small cross-rank examples, including overlapping spans.
    # Length 6 uses the nonsingular alternating form on its first 6 axes.
    a = [1 << (j ^ 1) for j in range(6)] + [0]
    vectors = [t for t in words(7) if 1 <= t.bit_count() <= 2]
    bases = [v for v in combinations(vectors, 4)
             if sum(t.bit_count() for t in v) == sum(v).bit_count()]
    assert len(bases) > 1
    # Check against an independent elimination-free minor test.
    for u in bases[::5]:
        for v in bases[::7]:
            cr = cross_rank(a, u, v)
            rows = [sum(parity(sum(a[i] for i in range(7) if x >> i & 1) & y) << j
                        for j, y in enumerate(v)) for x in u]
            span = {0}
            for row in rows:
                span |= {t ^ row for t in span}
            assert 1 << cr == len(span)
    print("moments", 9*12, "disjoint bases", len(bases))


def peel(ports, w, h):
    # A port is None for a pin and otherwise gives a fair variable ID.
    occurrences = defaultdict(list)
    for i, bank in enumerate(ports):
        assert len(bank) == 2*w
        for t in bank:
            if t is not None:
                occurrences[t].append(i)
    assert all(len(v) <= 2 for v in occurrences.values())
    alive = set(range(len(ports)))
    fixed = set()
    charged = 0
    log = []
    while True:
        groups = {}
        heavy = {}
        loss = {}
        for i in sorted(alive):
            g = defaultdict(list)
            for t in ports[i]:
                if t is None or t in fixed:
                    continue
                other = set(occurrences[t]) - {i}
                group = next(iter(other)) if other else -1-t
                g[group].append(t)
            assert all(len(v) <= 2*w for v in g.values())
            groups[i] = g
            loss[i] = sum(map(len, g.values()))
            for j, part in g.items():
                if 4*len(part) >= h:
                    assert j >= 0
                    heavy[i] = j
        small = {i for i in alive if loss[i] < h}
        if not small:
            break
        drop = {min(small)}
        outside = sum(len(v) for i in drop for j, v in groups[i].items() if j not in drop)
        charged += sum(loss[i] for i in drop) + outside
        assert charged <= 2*h*(len(ports)-len(alive)+1)
        for i in drop:
            fixed.update(t for t in ports[i] if t is not None)
        log.append(sorted(drop))
        alive -= drop
    f = sum(t is None for bank in ports for t in bank)
    assert (2*w-2*h)*(len(ports)-len(alive)) <= f
    return alive, fixed, groups, heavy, log


def test_conditioning():
    # block 0 has just one large bundle to 1, block 1 links to 2,
    # 3 is private, 4 and 5 share all free bits, 6 is mostly fixed.
    w = 65
    ports = [[None]*(2*w) for _ in range(7)]
    free = 0
    for j in range(64):
        for i, k in ((0, 1), (4, 5)):
            ports[i][j] = ports[k][j] = free
            free += 1
        ports[1][w+j] = free
        if j < 32:
            ports[2][j] = free
        free += 1
        for i in (2, 3):
            ports[i][w+j] = free
            free += 1
    ports[6][3] = free
    h = next(j for j in range(w) if (j+1)**4 > w**3)
    alive, fixed, groups, heavy, log = peel(ports, w, h)
    assert alive == set(range(6)) and set(heavy) == {0, 1, 2, 4, 5}
    assert log == [[6]] and len(fixed) == 1
    assert sum(len(g) for g in groups.values()) > 4
    forms = [quadratic_matrix(w, Random(34+i)) for i in range(len(alive))]
    assert all(not a[-1] and all(t < 1 << (w-1) for t in a) for a in forms)
    cols = sorted({t for i in alive for t in ports[i] if t is not None} - fixed)
    ids = {t: j for j, t in enumerate(cols)}
    m = len(cols)
    # Produce the change vectors of Q at each free variable in each block.
    vectors = []
    for i in sorted(alive):
        a = [0]*m
        for j, t in enumerate(ports[i]):
            if t in ids:
                a[ids[t]] ^= 1 << (j % w)
        vectors.append(a)
    assert m == 320
    # Check colored minor witnesses on all surviving subsets.
    n = len(alive)
    constraints = []
    for i in sorted(alive):
        a = vectors[i]
        rows = forms[i]
        def action(z):
            return sum(parity(x & z) << j for j, x in enumerate(rows))
        def quad(z):
            return (sum(parity(x & z & ((1 << j)-1)) for j, x in enumerate(rows)
                        if z >> j & 1) + (z >> (w-1))) & 1
        # Constant offsets chosen separately from fixed variables.
        c = (5 << i) ^ (1 << (w-1))
        polars = [action(t) for t in a]
        r = [sum(parity(z & p) << j for j, z in enumerate(a)) for p in polars]
        l = sum((quad(c ^ t) ^ quad(c)) << j for j, t in enumerate(a))
        constraints.append((r, l, quad(c)))
    moments = {}
    ranks = []
    for mask in words(n):
        a, l, c = [0]*m, 0, 0
        for i, (r, y, d) in enumerate(constraints):
            if mask >> i & 1:
                a = [x ^ z for x, z in zip(a, r)]
                l ^= y
                c ^= d
        rr = rank(a)
        moments[mask] = moment(a, l, c)
        assert moments[mask]**2 in (0, F(1, 1 << rr))
        if not mask:
            continue
        ranks.append(rr)
        assert rr >= 28*mask.bit_count()
        # Block 1 has large groups sent to 0 and to 2. Restricting
        # rows to the first and columns to the second sees only block 1.
        if mask & 2:
            u = [ids[j] for j in groups[1][0]]
            v = [ids[j] for j in groups[1][2]]
            cross = [sum((a[x] >> y & 1) << j for j, y in enumerate(v)) for x in u]
            assert rank(cross) == cross_rank(forms[1], [vectors[1][x] for x in u],
                                            [vectors[1][y] for y in v]) >= 16
        if mask & 1 and not mask & 2:
            u = [ids[j] for j in groups[0][1]]
            assert rank([sum((a[x] >> y & 1) << j for j, y in enumerate(u))
                         for x in u]) >= 32
        if mask & 48 == 48:
            u = [ids[j] for j in groups[4][5]]
            # With the same matrix this entire term would cancel.
            minor = [sum((a[x] >> y & 1) << j for j, y in enumerate(u)) for x in u]
            assert minor == [x ^ y for x, y in zip(forms[4][:-1], forms[5][:-1])]
            assert rank(minor) >= 56
        if mask & 8:
            u = [ids[t] for t in ports[3] if t is not None]
            assert rank([sum((a[x] >> y & 1) << j for j, y in enumerate(u[32:]))
                         for x in u[:32]]) >= 24
        # Greedy disjoint large bundles cover a fraction of heavy starts.
        candidates = [(i,j) for i,j in heavy.items() if mask >> i & 1]
        used = set()
        for i,j in candidates:
            if not used.intersection((i,j)):
                used.update((i,j))
        assert len(used)*(1 + 8*w//h) >= len(candidates)
    assert any(moments[i] for i in range(1, 1 << n))
    neighbors = [sum(1 << j for j in g if j >= 0) for g in groups.values()]
    def component(mask, seed):
        val = seed
        while True:
            old = val
            for i in range(n):
                if val >> i & 1:
                    val |= neighbors[i] & mask
            if old == val:
                return val

    # Exact connected-set recurrence and all conditional odds ratios.
    lam = F(1, 1 << 14)
    epsilon = 4*lam
    assert (1-epsilon)**(2*w+1) > F(3, 4)
    # Use the actual graph degree here (the asymptotic argument uses 2w).
    d = max(v.bit_count() for v in neighbors)
    assert 2*d*d*lam < F(1, 2)
    odds = []
    for y in words(n):
        def signed(t):
            return (-1)**parity(t & y)*moments[t]
        z = {s: sum(signed(t) for t in words(n) if not t & ~s) for s in words(n)}
        assert all(t > 0 for t in z.values())
        for s in range(1, 1 << n):
            for i in range(n):
                h = 1 << i
                if not h & s:
                    continue
                rest = s ^ h
                total = z[rest]
                for t in range(1, 1 << n):
                    if t & ~s or not h & t:
                        continue
                    c = component(t, h)
                    assert moments[t] == moments[c]*moments[t ^ c]
                    if c == t:
                        closed = t
                        for j in range(n):
                            if t >> j & 1:
                                closed |= neighbors[j]
                        total += signed(t)*z[s & ~closed]
                assert total == z[s]
                odd = z[s]/z[rest]
                assert abs(odd-1) <= epsilon
                odds.append(odd)
    assert min(odds) < 1 < max(odds)
    print("peeling", log, "heavy", heavy, "ranks", min(ranks), max(ranks),
          "ratios", len(odds), "max error", max(abs(a-1) for a in odds))


def test_priority():
    # Sharp profile accounting independently of the tiny physical example.
    for b in range(2, 9):
        labels = {}
        for p in words(b):
            h = [i for i in range(b) if p >> i & 1]
            # Split uniformly over forward and reverse priority orders.
            law = Counter()
            for order in (tuple(range(b)), tuple(reversed(range(b)))):
                if h:
                    first = next(j for j, t in enumerate(order) if t in h)
                    law[order, first] += F(1, 2)
            assert law.total() == int(bool(p))
            labels[p] = law
        w = 5
        price = sum(F(2*w*(r+1), b) * mass for i in range(b)
                    for (_, r), mass in labels[1 << i].items())
        assert price == b*w + w
        for m in range(1, b):
            charged = Counter()
            for i in range(b):
                for (order, r), mass in labels[1 << i].items():
                    assert i == order[r]
                    for js in combinations(order[r+1:], m):
                        q = sum(1 << t for t in (i,)+js)
                        assert labels[q][order, r] == mass
                        charged[q, order, r] += mass
            assert all(t == labels[q][order, j] for (q, order, j), t in charged.items())
            assert charged.total() == comb(b, m+1)
            assert F(charged.total(), b*comb(b-1, m)) == F(1, m+1)
    print("profile moments checked through", b)


def main():
    test_layout()
    test_palette()
    test_sizes()
    test_separate()
    test_snapshot()
    test_pair_splitting()
    test_geometry()
    test_moments()
    test_conditioning()
    test_priority()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
