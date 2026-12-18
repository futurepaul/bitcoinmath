if not __debug__: raise RuntimeError("checks require assertions")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from operator import and_, or_, xor


def bits(n, w):
    return tuple((n >> j) & 1 for j in range(w))


def pack(row):
    return sum(v << j for j, v in enumerate(row))


def cube(w):
    return product(range(2), repeat=w)


def majority(a, b, c):
    return (a & b) | ((a | b) & c)


def check_table_splits():
    # Interval intersections with their translates by half the perimeter.
    def check(h):
        H = sum(h)
        D = max(0, 2 * max(h) - H)
        r = list(h)
        m = r.index(max(h))
        r[m] -= D
        s = F(sum(r), 2)
        starts = [sum(r[:i]) for i in range(4)]
        terms = {}
        for i, j in combinations(range(4), 2):
            a, b = starts[i], starts[j] - s
            v = max(F(0), min(a + r[i], b + r[j]) - max(a, b))
            if v:
                terms[i, j] = v
                pair, = [(x, y) for x, y in combinations(range(3), 2)
                         if ((i ^ j) >> x ^ (i ^ j) >> y) & 1 == 0]
                x, y = pair
                assert {c for c in range(4) if ((i ^ c) >> x ^ (i ^ c) >> y) & 1 == 0} == {i, j}
        for i, v in enumerate(h):
            w = sum(t for p, t in terms.items() if i in p)
            assert w + D * (m == i) == v
            if v and D * (m == i) != v:
                assert max(t for p, t in terms.items() if i in p) >= w / F(3)
        return int(D > 0)
    supports = sum(check([r[i] * r[7-i] for i in range(4)]) for r in cube(8))
    lists = sum(check(h) for h in product(range(7), repeat=4))
    assert (supports, lists) == (108, 504)
    print("positive residual supports/lists", supports, lists)


# Straight-line tables with explicitly materialized binary wires. A gate output
# and every branch of its binary copy tree have the same forced logical value.
# A check consumes all its inputs. Unread exterior bits use distinct unary sinks.
class Graph:
    def __init__(self, exterior):
        self.exterior = exterior
        self.ops = []
        self.n = exterior

    def op(self, fn, *args, check=False):
        assert 1 <= len(args) <= (3 if check else 2)
        assert all(0 <= i < self.n for i in args)
        out = None if check else self.n
        self.ops.append((fn, args, out))
        self.n += int(not check)
        return out

    def accept(self, i):
        self.op(bool, i, check=True)

    def compile(self, data):
        self.data = set(data)
        self.used = sorted({a for _, args, _ in self.ops for a in args if a < self.exterior})
        assert self.data <= set(self.used)
        ops = list(self.ops)
        idx = {x: j for j, x in enumerate(self.used)}
        for x in range(self.exterior, self.n):
            idx[x] = len(idx)
        self.fast = [(fn, tuple(idx[x] for x in args), out is None) for fn, args, out in ops]
        # Physical vertex IDs start at zero. Negative endpoint -1-x is exterior x.
        reads = [[] for _ in range(self.n)]
        sources = [-1-x for x in range(self.exterior)]
        for v, (fn, args, out) in enumerate(ops):
            for x in args:
                reads[x].append(v)
            if out is not None:
                assert out == len(sources)
                sources.append(v)
        self.edges = []
        self.tables = []
        for fn, args, out in ops:
            rows = set()
            for row in cube(len(args)):
                val = int(fn(*row))
                if out is not None:
                    rows.add(row + (val,))
                elif val:
                    rows.add(row)
            self.tables.append((list(args) + ([] if out is None else [out]), rows))
        for x, dst in enumerate(reads):
            src = sources[x]
            if not dst:
                assert x < self.exterior
                dst.append(len(self.tables))
                self.tables.append(([x], {(0,), (1,)}))
            for v in dst[:-1]:
                fork = len(self.tables)
                self.tables.append(([x] * 3, {(0, 0, 0), (1, 1, 1)}))
                self.edges.extend(((x, src, fork), (x, fork, v)))
                src = fork
            self.edges.append((x, src, dst[-1]))
        incident = defaultdict(list)
        for x, i, j in self.edges:
            assert i != j
            incident[i].append(x)
            incident[j].append(x)
        assert len(incident) == self.exterior + len(self.tables)
        assert all(incident[-1-x] == [x] for x in range(self.exterior))
        assert all(sorted(incident[v]) == sorted(a) and 1 <= len(a) <= 3 and rows
                   for v, (a, rows) in enumerate(self.tables))
        self.active = [(tuple(idx[x] for x in a), rows) for a, rows in self.tables
                       if len(a) > 1 or a[0] in idx]
        self.links = [(idx[x], s, d) for x, s, d in self.edges if x in idx]
        self.volume = len(self.tables) + len(self.edges)

    def run(self, inputs):
        vals = [inputs[x] for x in self.used]
        for fn, a, check in self.fast:
            if len(a) == 2:
                v = fn(vals[a[0]], vals[a[1]])
            elif len(a) == 1:
                v = fn(vals[a[0]])
            else:
                v = fn(*(vals[i] for i in a))
            if check:
                if not v:
                    return None
            else:
                vals.append(v)
        return vals

    def components(self, l, r, changed=None):
        # Every 3-flip in these deterministic graphs has exactly one positive
        # antipodal class. A 2-flip is split by its observed XOR.
        assert l and r
        adj = defaultdict(list)
        for x, a, b in self.links:
            if l[x] != r[x]:
                adj[a].append(b)
                adj[b].append(a)
        for v, (a, rows) in enumerate(self.active):
            u = tuple(l[i] for i in a)
            z = tuple(r[i] for i in a)
            assert u in rows and z in rows
            if sum(x != y for x, y in zip(u, z)) == 3:
                assert sum(tuple(1-x for x in row) in rows for row in rows) == 2
        todo = set(adj)
        out = []
        while todo:
            stack = [todo.pop()]
            ends = branches = 0
            while stack:
                v = stack.pop()
                if v < 0:
                    assert -1-v in self.data
                    ends += 1
                branches += len(adj[v]) == 3
                for j in adj[v]:
                    if j in todo:
                        todo.remove(j)
                        stack.append(j)
            assert branches + 2 >= ends
            if ends:
                out.append((ends, branches))
        assert sum(a for a, _ in out) == (len(self.data) if changed is None else changed)
        return sorted(out)


def codeword(u, v, t):
    return (u,)*3 + (v,)*3 + (t,)*3 + (majority(u, v, t),)


def address_codes():
    for w in (3, 8, 10):
        M = 1 << w
        yes = {(0,)*3, (1,)*3} if w == 3 else {codeword(*r) for r in cube(3)}
        if w == 8:
            checks = [list(range(8))]+[[j for j in range(8) if j >> i & 1] for i in range(3)]
            checks.append([j for j in range(8) if (1+j.bit_count()) % 2])
            for j in range(8):
                count = sum(c.count(j) for c in checks)
                assert count in (2, 4)
                checks[-1].extend([j]*(6-count))
            assert all(sum(c.count(j) for c in checks) == 6 for j in range(8))
            assert all(len(c) % 2 == 0 for c in checks)
            yes = {r for r in cube(w) if all(sum(r[j] for j in c) % 2 == 0 for c in checks)}
            assert len(yes) == 16
        distance = min(sum(a != b for a, b in zip(r, s)) for r, s in combinations(yes, 2))
        assert distance == (4 if w == 8 else 3)
        if w == 10:
            assert any(tuple(a ^ b for a, b in zip(r, s)) not in yes for r, s in combinations(yes, 2))
        # Pin T at 1, pin dictionary by fixed triples. Data is ONLY the
        # first slot of the last clause. Bit 0 of each slot is its sign.
        fixed = [(1,)*3] + [((M+x if bits(x, w) in yes else -M-x),)*3 for x in range(M)]
        width = w+1
        ext = (len(fixed)+1)*3*(width+1)
        offset = len(fixed)*3*(width+1)+1
        data = list(range(offset, offset+w))
        assignment = {abs(a): a > 0 for a, b, c in fixed if a == b == c}
        assert len(assignment) == M+1
        g = Graph(ext)
        if w == 8:
            for c in checks:
                acc = data[c[0]]
                for i in c[1:]:
                    acc = g.op(xor, acc, data[i])
                g.op(lambda x: not x, acc, check=True)
        else:
            for j in range(0, w-1, 3):
                g.op(lambda a, b, c: a == b == c, *data[j:j+3], check=True)
        if w == 10:
            a, b, c = data[0], data[3], data[6]
            v = g.op(or_, g.op(and_, a, b), g.op(and_, g.op(or_, a, b), c))
            g.op(lambda x, y: x == y, v, data[9], check=True)
        g.compile(data)
        hist = Counter()
        for row in cube(w):
            x = pack(row)
            last = (M+x, -1, -1)
            assert bits(abs(last[0]), width) == row+(1,)
            sat = any(assignment[abs(a)] == (a > 0) for a in last)
            u = g.run(dict(zip(data, row)))
            assert int(u is not None) == int(sat) == int(row in yes)
            if sat:
                r = g.run(dict(zip(data, (1-a for a in row))))
                cs = g.components(u, r)
                assert all(a >= distance for a, _ in cs)
                hist[tuple(cs)] += 1
                for t in range(1, distance):
                    for sub in combinations(range(w), t):
                        assert tuple(a ^ int(j in sub) for j, a in enumerate(row)) not in yes
        assert sum(hist.values()) == len(yes) < M
        print("dictionary width, YES, NO, V, components", w, len(yes), M-len(yes), g.volume, dict(hist))
        if w == 3:
            h = Graph(ext+3*(width+1))
            more = data + list(range(ext+1, ext+1+w))
            h.op(lambda a, b, c: a == b == c, *data, check=True)
            for pos in more[w:]:
                h.op(lambda x: True, pos, check=True)
            h.compile(more)
            count = 0
            for vec in cube(2*w):
                clauses = [(M+pack(vec[:w]), -1, -1), (M+pack(vec[w:]), 1, 1)]
                ok = all(any(assignment[abs(a)] == (a > 0) for a in clause) for clause in clauses)
                u = h.run(dict(zip(more, vec)))
                assert int(u is not None) == int(ok) == int(vec[:w] in yes)
                if ok:
                    v = h.run(dict(zip(more, (1-x for x in vec))))
                    assert h.components(u, v) == [(1, 0)]*3+[(3, 1)]
                    count += 1
            assert count == 16
            print("half free YES, NO, volume", count, 64-count, h.volume)


# Pair of rationals a+b sqrt(2), with exact ordering by squaring opposite signs.
def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def positive(x):
    a, b = x
    if a >= 0 and b >= 0:
        return a+b > 0
    if a <= 0 and b <= 0:
        return False
    return (a*a > 2*b*b) if a > 0 else (a*a < 2*b*b)


def ambiguous_cycles():
    # Each copy of the 3-bit code replaces the first exterior edge by
    # T(a,b,r), EQ(r,c,d), EQ(c,e), EQ(e,d), EQ(b,u,v).
    one, zero = (F(1), F(0)), (F(0), F(0))
    probs = ((F(0), F(1, 2)), (F(1), F(-1, 2)))
    assert plus(*probs) == one and all(positive(x) for x in probs)
    h, g = [times(x, x) for x in probs]
    D = plus(h, times((-1, 0), g))
    assert positive(D) and positive(g) and plus(D, g) == h
    ins = ("abr", "rcd", "ce", "ed", "buv")
    assert all(1 <= len(s) <= 3 for s in ins)
    assert Counter("".join(ins)) == Counter("auvbbrccddee"+"r")
    sums = {}
    for a, u, v in cube(3):
        vals = []
        for b, r, c, d, e in cube(5):
            if a == b and r == c == d and c == e == d and b == u == v:
                vals.append(probs[a ^ r])
        assert len(vals) == 2 * int(a == u == v)
        sums[a, u, v] = vals
    counts = Counter()
    for x, y in product(sums, repeat=2):
        vals = [times(i, j) for i, j in product(sums[x], sums[y])]
        total = zero
        for t in vals:
            assert positive(t)
            total = plus(total, t)
        ok = len(set(x)) == len(set(y)) == 1
        assert total == (one if ok else zero) and len(vals) == 4*int(ok)
        counts[ok] += 1
    assert counts == {False: 60, True: 4}
    print("two cyclic copies, YES, NO, exact 3-flip excess", counts[True], counts[False], D)


def q(c, x):
    return ((x >> 2) & 1) ^ ((1-c) & x & (x >> 1))


def layout(labels, n, colors, shift):
    # One fresh prefix per register entry, preceding P_0 pinned to false.
    # M=8, C has its two actually programmed colors. Registers are local.
    M = 8
    b = labels*n
    stride = 16*M
    top = labels*stride
    def fresh():
        nonlocal top
        top += 1
        return top
    clauses = []
    def clause(*args):
        assert 1 <= len(args) <= 3 and all(args)
        clauses.append(args+(args[-1],)*(3-len(args)))
    def register(xs, required=True):
        p = fresh()
        clause(-p)
        for x in xs:
            v = fresh()
            start = len(clauses)
            clause(-p, v)
            clause(-x, v)
            clause(p, x, -v)
            clause(-p, -x)
            for row in cube(3):
                a = dict(zip((p, x, v), row))
                assert all(any(a[abs(s)] == (s > 0) for s in term) for term in clauses[start:]) == (
                    row[0]+row[1] == row[2])
            p = v
        if required:
            clause(p)
        return p
    flags, blocks, allowed = [], [], []
    for l in range(labels):
        base = l*stride
        L, R, C, G = [[base+j*M+i for i in range(s)] for j, s in ((1, M), (2, M), (8, 2), (9, n))]
        flags.append(register(G, False))
        for xs in (L, R, C):
            register(xs)
        triples = [(c, a, d) for c, a, d in product(range(2), range(M), range(M)) if q(c, a ^ d)]
        sel = [fresh() for _ in triples]
        register(sel)
        rows = set()
        for s, (c, a, d) in zip(sel, triples):
            clause(-s, C[c])
            clause(-s, L[a])
            clause(-s, R[d])
            assert all(x == -s and y == z for x, y, z in clauses[-3:])
            t, u, v = [y for _, y, _ in clauses[-3:]]
            rows.add((t, u, v))
        assert len(rows) == 64
        allowed.append(rows)
        blocks.append((L, R, C, G))
    if labels == 1:
        clause(flags[0])
    else:
        assert labels == 3
        for a, d in combinations(flags, 2):
            clause(a, d)
        for row in cube(3):
            a = dict(zip(flags, row))
            assert all(any(a[x] for x in term) for term in clauses[-3:]) == (sum(row) >= 2)
    controls = []
    for i in range(b):
        L, R, C, G = blocks[i//n]
        controls.append(len(clauses))
        clause(-G[i % n], C[colors[i]], C[colors[i]])
    left, right = [], []
    for i in range(b):
        L, R, C, G = blocks[i//n]
        left.append(len(clauses))
        clause(-G[i % n], -G[i % n], L[0])
    for j in range(b):
        L, R, C, G = blocks[j//n]
        right.append(len(clauses))
        clause(-G[(j-shift) % n], -G[(j-shift) % n], R[0])
    width = top.bit_length()
    ext = 3*len(clauses)*(width+1)
    def field(i, s, j=0):
        return (3*i+s)*(width+1)+1+j
    data = [field(i, 2, j) for i in left+right for j in range(3)]
    inp = {}
    for c, term in enumerate(clauses):
        for s, idx in enumerate(term):
            inp[field(c, s)-1] = int(idx < 0)
            for j, bit in enumerate(bits(abs(idx), width)):
                inp[field(c, s, j)] = bit
    assert len(inp) == ext and not any(inp[i] for i in data)
    # Independently project the encoded formula by enumerating the one
    # selected guard and its only compatible triple in each active label.
    local = []
    for i, key in enumerate(controls):
        g, c, c2 = clauses[key]
        f, f2, u = clauses[left[i]]
        r, = [t for t in right if clauses[t][0] == g]
        h, h2, v = clauses[r]
        assert g == f == f2 == h == h2 < 0 and c == c2 and u % M == v % M == 0
        j = right.index(r)
        assert j//n == i//n
        ok = {(a, d) for a in range(M) for d in range(M) if (c, u+a, v+d) in allowed[i//n]}
        assert len(ok) == 32
        local.append((j, ok))
    def sat(words):
        hits = {i//n for i, (j, ok) in enumerate(local) if (words[i], words[b+j]) in ok}
        return int(len(hits) >= (1 if labels == 1 else 2))
    cp = [(field(i, 1), field(i, 2)) for i in controls]
    gp = [(field(i, 0), field(i, 1)) for i in right]
    assert all(inp[x] == inp[y] for x, y in cp+gp)
    return ext, inp, data, cp, gp, sat


def paired_circuit(labels, n, ext, data, cp, gp, recode):
    b = labels*n
    g = Graph(ext)
    words = [data[3*i:3*i+3] for i in range(2*b)]
    if recode:
        words = [[a, g.op(xor, a, y), g.op(xor, a, z)] for a, y, z in words]
    if n == 2:
        assert labels == 1
        s = gp[0][0]
        ns = g.op(lambda x: 1-x, s)
        def mux(a, d):
            return g.op(or_, g.op(and_, ns, a), g.op(and_, s, d))
        words[b:] = [[mux(a, d) for a, d in zip(words[b+i], words[b+1-i])] for i in range(2)]
    ans = []
    for i in range(b):
        a, u, v = [g.op(xor, x, y) for x, y in zip(words[i], words[b+i])]
        if recode:
            u, v = g.op(xor, a, u), g.op(xor, a, v)
        use = g.op(lambda x: 1-x, cp[i][0])
        ans.append(g.op(xor, v, g.op(and_, g.op(and_, a, u), use)))
    if labels == 1:
        g.accept(g.op(or_, *ans))
    else:
        a, u, v = ans
        g.accept(g.op(or_, g.op(and_, a, u), g.op(and_, g.op(or_, a, u), v)))
    g.compile(data)
    return g


def physical():
    for labels, n in ((1, 2), (3, 1)):
        b = n*labels
        counts = Counter()
        programs = list(product(cube(b), range(n))) if n == 2 else [((0, 1, 0), 0)]
        graphs = []
        quartets = 0
        for colors, shift in programs:
            ext, inp, data, cp, gp, sat = layout(labels, n, colors, shift)
            if not graphs:
                graphs = [paired_circuit(labels, n, ext, data, cp, gp, a) for a in (False, True)]
                ref = (ext, data, cp, gp, inp.copy())
            assert (ext, data, cp, gp) == ref[:4]
            diff = {i for i, bit in inp.items() if bit != ref[4][i]}
            assert diff == {x for pair in gp for x in pair if shift} | {
                x for c, pair in zip(colors, cp) for x in pair if c != ref[4][pair[0]]}
            for words in product(range(8), repeat=2*b):
                # Exactly one of the two complementary rows is first.
                if words[0] >= 4:
                    continue
                other = tuple(7-x for x in words)
                ok = sat(words)
                assert ok == sat(other)
                counts[ok] += 2
                rows = [[], []]
                for vec in (words, other):
                    inp.update(zip(data, (z for x in vec for z in bits(x, 3))))
                    for j, g in enumerate(graphs):
                        v = g.run(inp)
                        assert int(v is not None) == ok
                        rows[j].append(v)
                if ok:
                    for j, g in enumerate(graphs):
                        cs = g.components(*rows[j])
                        assert cs == ([(6, 5 if n == 2 else 4)]*b if j else [(2, 1 if n == 2 else 0)]*(3*b)), cs
                    if words[0] == 0 and words[-1] < 2:
                        # Full quartet at common z. Every pair of these masks
                        # is a fixed mask experiment. Root-zero differences
                        # must give only two-end components, including with muxes.
                        g = graphs[1]
                        group = {}
                        for mask in (0, 1, 6, 7):
                            vec = tuple(x ^ mask for x in words)
                            assert sat(vec)
                            inp.update(zip(data, (z for x in vec for z in bits(x, 3))))
                            group[mask] = g.run(inp)
                        for left, right in combinations(group, 2):
                            h = left ^ right
                            ends = 2*b*h.bit_count()
                            cs = g.components(group[left], group[right], ends)
                            if h == 7:
                                assert [a for a, u in cs] == [6]*b
                            else:
                                assert [a for a, u in cs] == [2]*(ends//2)
                            assert sum(max(0, j-2) for j, u in cs) <= sum(u for j, u in cs)
                        quartets += 1
        assert quartets > 0
        print("verified trace quartets", quartets)
        assert counts == ({0: 8192, 1: 24576} if n == 2 else {0: 131072, 1: 131072})
        print("layout labels, programs, YES, NO, volumes", labels, len(programs), counts[1], counts[0],
              [g.volume for g in graphs])


def rank(rows):
    basis = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in basis:
                basis[j] = r
                break
            r ^= basis[j]
    return len(basis)


def joint_test():
    # Two trios of words. Inside each trio all free variables occur THREE
    # times, with a second occurrence of one variable in a word in a
    # separate test below. The balanced last bit is pinned here.
    m = 48
    # Core i receives the forms x^T S^j y, S the nilpotent down shift.
    w = 2*m+1
    b = 6
    masks = list(range(1 << b))
    mu = []
    ranks = []
    for mask in masks:
        rows = []
        for i in (0, 3):
            for j in range(m):
                row = sum(1 << (i//3*m+j+d) for d in range(3)
                          if j+d < m and mask & (1 << (i+d)))
                rows.append(row)
        r = rank(rows)
        expect = sum(max([m-j for j in range(3) if mask & (1 << (i+j))]+[0]) for i in (0, 3))
        assert r == expect and 2*r >= 30*mask.bit_count()
        ranks.append(2*r)
        # Average over uniform x first, then count y with Ay=0.
        mu.append(F(1, 1 << r))
    assert rank([a ^ a for a in (1, 2, 4)]) == 0
    assert all(mu[a | d] == mu[a]*mu[d] for a in range(8) for d in range(0, 64, 8))
    z = {}
    checks = 0
    err = F(0)
    lam = F(1, 1 << 15)
    delta = 2*w*3
    # Actual degree is 2. Use it to check the finite geometric series majorant.
    assert delta >= 2 and F(2)*lam/(1-8*lam) <= 4*lam
    for s in masks:
        subs = [t for t in masks if not t & ~s]
        for p in subs:
            v = sum((-1 if (p & t).bit_count() % 2 else 1)*mu[t] for t in subs)
            z[s, p] = v
            assert v > 0
            for i in range(b):
                u = 1 << i
                if s & u:
                    relative = abs(v/z[s ^ u, p & ~u]-1)
                    assert relative <= 4*lam
                    err = max(err, relative)
                    checks += 1
    assert checks == 2*b*3**(b-1)
    # Small actual bilinear averages including cancellations.
    trials = 0
    for mask in range(8):
        rows = [sum(1 << (j+d) for d in range(3) if j+d < 4 and mask >> d & 1) for j in range(4)]
        total = 0
        for x, y in product(range(16), repeat=2):
            e = sum((x >> j & 1)*((r & y).bit_count() & 1) for j, r in enumerate(rows))
            total += (-1 if e & 1 else 1)
        assert F(total, 256) == F(1, 1 << rank(rows))
        trials += 1
    assert trials == 8
    print("three-end bundles, polar ranks, relative tests, max error", min(ranks[1:]), max(ranks), checks, err)


def core_extraction():
    # Each list item is the set of words touched by a free orientation.
    # Duplicate items stand for distinct variables. Diffuse neighbors,
    # a forced common core and a second core with no petals.
    t = 4
    cases = [
        [(0, 1, 2, i+3) for i in range(48)],
        [(0, 1, 2)]*48,
        [(0, 1+i, 1+(i+1) % 96) for i in range(96)],
        [(0, 1, i+2) for i in range(48)] + [(0, 50+i) for i in range(48)]
    ]
    for fam in cases:
        core = {0}
        keep = [set(x) for x in fam]
        while True:
            freq = Counter(i for a in keep for i in a-core)
            if not freq or 8*t*max(freq.values()) < len(keep):
                break
            u = max(freq, key=freq.get)
            core.add(u)
            keep = [a for a in keep if u in a]
        assert len(core) <= t and len(keep)*(8*t)**(len(core)-1) >= len(fam)
        good = [(i, j) for i, a in enumerate(keep) for j, d in enumerate(keep)
                if i != j and a & d == core]
        assert 2*len(good) >= len(keep)**2
        # Expected number of ordered pairs of eligible opposite colors.
        e = sum(F(1, 3**len(keep[i] | keep[j])*4) for i, j in good)
        assert e >= F(len(keep)**2, 8*3**(2*t))
    # Explicit colorings with simultaneous cores, private coins and
    # intersecting candidate cores. Off-core neighbors need opposite colors.
    fam = [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5)]
    s = 0
    for colors in product(range(3), repeat=6):
        if colors[0] == colors[1] == 0:
            for i, j in combinations(range(4), 2):
                if {colors[i+2], colors[j+2]} == {1, 2}:
                    assert set(fam[i]) & set(fam[j]) == {0, 1}
                    s += 1
    assert F(s, 3**6) == F(12, 3**4)
    # Repeated slots in one word, disjoint supports for different variables.
    vs = [0b0011, 0b1100, 0b10000, 0b100000]
    assert rank(vs) == len(vs)
    assert all(not (a & d) for a, d in combinations(vs, 2))
    print("cores, opposite ordered pairs over colorings", len(cases), s)


def threshold_check():
    # Positive priority cylinders on the complete profile cube. Each accepted
    # profile fixes whole labels through the a-th active one.
    L, n, a = 6, 2, 3
    b = L*n
    def active(p):
        return [j for j in range(L) if (p >> (n*j)) & ((1 << n)-1)]
    def term(p):
        labels = active(p)
        if len(labels) < a:
            return None
        prefix = n*(1+labels[a-1])
        return prefix, p & ((1 << prefix)-1)
    terms = {term(p) for p in range(1 << b)} - {None}
    counts = Counter()
    extensions = Counter()
    for p in range(1 << b):
        t = term(p)
        hits = active(p)
        assert sum(p & ((1 << j)-1) == v for j, v in terms) == int(len(hits) >= a)
        counts[t is not None] += 1
        if p.bit_count() != a or len(hits) != a:
            continue
        prefix, v = t
        assert v == p
        for r in range(1, L-a+1):
            choices = 0
            for sub in combinations(range(prefix, b), r):
                if len({i//n for i in sub}) != r:
                    continue
                u = p | sum(1 << i for i in sub)
                assert term(u) == t and len(active(u)) == a+r
                choices += 1
            assert choices == comb(L-prefix//n, r)*n**r
            extensions[r] += choices
    assert sum(counts.values()) == 1 << b and min(counts.values()) > 0
    for r in range(1, L-a+1):
        assert extensions[r] == comb(L, a+r)*n**(a+r)
    # Check a nontrivial high-hit tail, by closed finite enumeration of
    # the possible last active labels with their exact multiplicities.
    L, a, n = 4096, 1024, 4
    eta = F(1, 4)
    rho = F(3, 4)
    r = int(eta*a/16)
    assert r > 1
    tail = F(comb(L-int(L*eta), a), comb(L, a))
    budget = F(comb(L, a+r)*n**r, comb(L, a)*comb(int(eta*L), r)*n**r)/rho**r
    assert 0 < tail <= budget <= F(1, 2**r)
    print("threshold priority NO/YES, exact charges, tail exponent", counts[False], counts[True],
          dict(extensions), r)


def advice_test():
    k = 6
    # Three different rank-2 sketches, picked by an input- and trace-dependent
    # record. z stands for a common invariant. Draw the two traces independently.
    forms = ((3, 6), (9, 17), (12, 34))
    weight = (F(1, 3), F(2, 3))
    xs = range(1 << k)
    def law(z, x, j):
        return sum((w for u, w in enumerate(weight)
                    if ((x ^ z).bit_count()+u+(x & z).bit_count()**2) % 3 == j), F(0))
    checks = 0
    for j, sketch in enumerate(forms):
        H = [h for h in xs if all((h & r).bit_count() % 2 == 0 for r in sketch)]
        assert rank(sketch) == 2 and len(H) == 1 << (k-2)
        assert sum(h.bit_count() < 2 for h in H) <= 1+k < len(H)
        p, coll = F(0), F(0)
        for z in range(8):
            v = [law(z, x, j) for x in xs]
            p += sum(v)/len(xs)
            pairs = sum(v[x]*v[x ^ h] for x in xs for h in H)
            cells = Counter()
            for x in xs:
                cells[tuple((x & r).bit_count() % 2 for r in sketch)] += v[x]
            assert pairs == sum(a*a for a in cells.values())
            coll += pairs/(len(xs)*len(H))
            checks += 1
        assert coll/8 >= (p/8)**2 > 0
    assert checks == 24
    # If the sketch depends on x with no common index, picking the
    # kernel before x no longer enforces agreement of the sketches.
    assert any((x & forms[x % 3][0]).bit_count() % 2 !=
               ((x ^ h) & forms[(x ^ h) % 3][0]).bit_count() % 2 for x in xs for h in H)
    print("nonlinear records, coset collision tests", checks)


def transfer():
    # Every node in this cubic ring sees 000 or 111, h=(5,1,1,1).
    # The two ring ports are paired with probability 1/5. Suppressing
    # tripods with this option isolates the external port. The potential
    # components sharing a table must NOT be treated as independent.
    n = 6
    table = [1, 1, 1, 1, 1, 1, 1, 5]
    assert [table[i]*table[7-i] for i in range(4)] == [5, 1, 1, 1]
    p = [F(2, 5), F(1, 5), F(1, 5), F(1, 5)]
    hist = Counter()
    total = F(0)
    for choices in product(range(4), repeat=n):
        mass = F(1)
        adj = defaultdict(set)
        for i, r in enumerate(choices):
            mass *= p[r]
            a, d, c = i, (i+1) % n, n+i
            edges = (((a, d), (a, c)), ((a, d),), ((a, c),), ((d, c),))[r]
            for x, y in edges:
                adj[x].add(y)
                adj[y].add(x)
        total += mass
        todo = set(range(n, 2*n))
        small = 0
        while todo:
            seen = set()
            stack = [next(iter(todo))]
            while stack:
                i = stack.pop()
                if i not in seen:
                    seen.add(i)
                    stack.extend(adj[i])
            ends = seen & todo
            todo -= ends
            small += len(ends) == 1
        assert small >= choices.count(1)
        hist[small] += mass
    assert total == 1 and hist[n] >= F(1, 5**n) and hist[0] >= F(2, 5)**n
    assert sum(j*mass for j, mass in hist.items()) >= F(n, 5)
    # Integer exploration of the greedy disjoint-event bound.
    for D in range(1, 12):
        for T in range(3, 15):
            for a in range(3, 101):
                if a > T:
                    assert F(a-2, a) >= 1-F(2, T)
                assert F(1, 3*D+1) >= F(1, 4*D)
    print("split ring outcomes, all singleton probability", 4**n, hist[n])


def budget_check():
    # Work per k, without allocating the enormous matrices or data cube.
    # w=2^e makes eta, the removal allowance and the transfer budget exact.
    eps, gap, cost = F(1, 4), F(1, 2), 5
    t = 64
    e = 10 * (1 << 18)
    assert t*eps == 16 and e % 160 == 0
    log_e_upper = e.bit_length()
    assert e >= 200*t*log_e_upper
    D = 12*t*cost*eps.denominator
    assert D*eps == 12*t*cost and e % 32 == 0
    p = gap/3
    # D log(1/p) <= e/32, using the actual rational probability.
    assert p.numerator**D << (e//32) >= p.denominator**D
    # Even half the guaranteed expected number of successes exceeds 6 eta k.
    # Variance <= mean, so Chebyshev is nontrivial already for k >= w.
    mean_per_k = eps*p**D/(4*t*(3*D+1))
    assert mean_per_k.numerator << (e//16) > 12*mean_per_k.denominator
    assert mean_per_k.numerator << e > 8*mean_per_k.denominator
    # t H_0/w and t V/(k ell) each at most eta/4.
    assert 4*t < 1 << (e//10-e//16)
    assert 8*t*cost < 1 << (e-e//16)
    # A third eta/4 covers spoiled slots by 2^(-w/4) <= 2^(-e).
    assert 8*t < 1 << (e-e//16)
    # Lower bound on pruned count in units of k at dense masks.
    for m in (F(1, 2), F(3, 4), F(1)):
        assert (1-F(2, t))*(2*m-eps/2) >= 2*m-eps
    # Finite common-record argument, including a strictly positive tail gap.
    # alpha=1/64, sigma=1/2. Direct ball count avoids log evaluations.
    k, s, R = 512, 5, 16
    small = F(sum(comb(k, i) for i in range(k//64)), 1 << (k//2))
    assert small < F(1, 1 << (k//4))
    assert F(1, 1 << (2*s))-small > F(2, 1 << R)
    print("per-k transfer budget log width, size cutoff, collision exponent", e, D, R)


if __name__ == "__main__":
    check_table_splits()
    address_codes()
    ambiguous_cycles()
    physical()
    core_extraction()
    joint_test()
    threshold_check()
    advice_test()
    transfer()
    budget_check()
    print("all exact checks passed")
