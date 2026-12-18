#!/usr/bin/env python3
"""Finite audits for Seam 53S. Python 3 standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import deque


def need(ok, tag):
    if not ok:
        raise RuntimeError(tag)


def bits(n):
    return product(range(2), repeat=n)


def dot(x, y):
    need(len(x) == len(y), "arity")
    return sum(a*b for a, b in zip(x, y))


def dual(rows, x, weights):
    need(len(rows) == len(weights) and min(weights) >= 0, "multipliers")
    need(all(dot(r[:-1], x) <= r[-1] for r in rows), "primal")
    need(tuple(dot(col, weights) for col in zip(*rows)) ==
         (1,)+(0,)*(len(x)-1)+(x[0],), "dual")


def budgets(mut=""):
    count = 0
    for m in range(1, 11):
        for c, a, b, scale in ((1, 2, 3, 1), (2, 3, 3, 1), (2, 2, 2, 1),
                               (1, 1, 3, 1), (1, 2, 4, 1), (1, 2, 3, 2),
                               (1, 2, 3, Q(3, 2)), (1, 1, 3, 2)):
            g = [0]
            rows = []
            for j in range(1, m+1):
                g.append(1+c*g[-1])
                r = [1]+[0]*m
                if j > 1:
                    r[j-1] = c*scale
                r[j] = -scale
                rows.append((*r, 1))
            rows.append((1,)+(0,)*(m-1)+(a, b))
            den = scale+a*g[-1]
            step = Q(b-1, den)
            x = (1+step*scale,)+tuple(step*t for t in g[1:])
            weights = [Q(a*c**j, den) for j in reversed(range(m))]
            dual(rows, x, weights+[Q(scale+int(mut == "dual"), den)])
            count += 1
    dual([(1, 1, 3), (0, -1, -1)], (2, 1), (1, 1))
    dual([(1, 1, 2), (0, -1, -1)], (1, 1), (1, 1))
    return count+2


def residue(old, new, edit, p, mut=""):
    # Test each clause value and the full test vector independently.
    tab = []
    for j in range(p):
        x, z = old == j, old == (j-1) % p
        y = (new == j) ^ (mut == "cell" and j == 1)
        tab.append(y)
        need(y == (z if edit else x), "multiplexer")
        need(all((edit or x or not y, edit or not x or y,
                  not edit or z or not y, not edit or not z or y)), "clauses")
    need(tab == [(old+edit) % p == j for j in range(p)], "all cells")


def forest(mut=""):
    # Square with a redundant edge, repeated child and a disconnected offset.
    edges = [((), 0), ((), 1), ((0,), 1), ((1,), 0), ((0, 1), 0),
             ((0, 0, 1), 2), ((0, 0, 1, 2), 3), ((0, 0, 1, 2, 3), 0),
             ((0, 1, 2, 4), 5), ((0, 1, 2, 4, 5), 0)]
    edges = [(u, tuple(sorted((*u, i))), i) for u, i in edges]
    tree = [e for j, e in enumerate(edges) if j != (4 if mut == "bridge" else 3)]
    verts = {v for u, v, _ in edges} | {u for u, v, _ in edges}
    comp = {v: {v} for v in verts}
    for u, v, i in tree:
        need(v not in comp[u], "forest")
        s = comp[u] | comp[v]
        for w in s:
            comp[w] = s
    need(all(v in comp[u] for u, v, _ in edges), "span")
    # Each tuple specifies *elementary* readings, not the number of children.
    reads = [(0,), (1, 2), (3,), (4,), (5, 6), (7,)]
    price = [1, 2, 1, 1, 2, 1]
    if mut == "cost":
        price[1] -= 1
    for a, r in zip(price, reads):
        need(a == len(r), "elementary")
    def val(x):
        return (x[0], x[1] & x[2], 1-x[3], x[4], x[5] ^ x[6], x[7])
    if mut == "joint cost":
        reads[1] = (1,)
        price[1] = 1
    for i, qs in enumerate(reads):
        table = {}
        for x in bits(8):
            ans = tuple(x[j] for j in qs)
            expected = (x[0], int(x[1]+x[2] == 2), int(not x[3]), x[4],
                        (x[5]+x[6]) % 2, x[7])
            need(val(x) == expected, "child table")
            need(table.setdefault(ans, expected[i]) == expected[i], "support")
        need(len(table) == 1 << price[i], "price")
    def w(u):
        return sum(price[i] for i in set(u))
    def subtotal(u, v, p):
        return sum(v[i] for i in u) % p
    count = mismatch = 0
    for T in (2, 3, 4):
        bills = [0]*len(tree)
        for t in range(T, 2*T):
            paid = set()
            for j, (u, v, i) in enumerate(tree):
                if w(v) <= t:
                    continue
                pay = {i}
                if w(u) <= t and mut != "cross":
                    pay.update(u)
                if w(u) > t and mut == "heavy":
                    pay.clear()
                need(i in pay, "edit")
                need(w(u) > t or set(u) <= pay, "crossing")
                bills[j] += sum(price[k] for k in pay)
                paid.update(q for k in pay for q in reads[k])
            cells = {}
            for x in bits(8):
                cells.setdefault(tuple(x[i] for i in sorted(paid)), []).append(x)
            need(len(cells) == 1 << len(paid), "coverage")
            for cell in cells.values():
                need(cell, "baseline")
                fixed = val(cell[-1])
                for x in cell:
                    z = val(x)
                    for p in (2, 3, 6):
                        data = {v: subtotal(v, z if w(v) <= t else fixed, p)
                                for v in verts}
                        need(data[()] == 0, "empty")
                        for u, v, i in edges:
                            residue(data[u], data[v], z[i], p, mut)
                            count += p
                            mismatch += int(data[v] != subtotal(v, z, p))
        for cost, (u, v, i) in zip(bills, tree):
            need(cost <= 3*price[i]*min(T, w(v)), "averaging")
    need(mismatch > 0, "offset")
    return count, mismatch


def witnesses(mut=""):
    # Signed predicates. Reading 4 gives the *whole* residue of a score.
    def answer(x):
        return x[:4]+((x[4]+2*x[5]+x[0]) % 6,)
    queries = ((0,), (1, 2), (3,), (4,))
    def truth(a):
        return (a[0], int(not (a[1] or a[2])), 1-a[3], int(a[4] in (0, 3)))
    cube = tuple(bits(6))
    if mut == "OR price":
        queries = ((0,), (1,), (3,), (4,))
    for x in cube:
        a = answer(x)
        expected = (x[0], (1-x[1])*(1-x[2]), 1-x[3],
                    int((x[4]+2*x[5]+x[0]) % 3 == 0))
        need(truth(a) == expected, "OR table")
        for i, qs in enumerate(queries):
            preserved = [y for y in cube if all(answer(y)[j] == a[j] for j in qs)]
            need(preserved and all(truth(answer(y))[i] == expected[i] for y in preserved),
                 "OR support")
    need(tuple(map(len, queries)) == (1, 2, 1, 1), "OR costs")
    hits = omitted = total = 0
    for partial in product((-1, 0, 1), repeat=6):
        cell = [x for x in cube if all(b < 0 or x[j] == b for j, b in enumerate(partial))]
        need(cell, "initial fiber")
        live = [i for i in range(4) if any(truth(answer(x))[i] for x in cell)]
        weight = sum(len(queries[i]) for i in live)
        if weight > 3:
            i = min(live, key=lambda j: len(queries[j]))
            target = next(answer(x) for x in cell if truth(answer(x))[i])
            indices = () if mut == "forget" else queries[i]
            fixed = {j: target[j] for j in indices}
            if mut == "empty":
                fixed[4] = 6
            fiber = [x for x in cell if all(answer(x)[j] == b for j, b in fixed.items())]
            need(fiber, "selected fiber")
            need(all(truth(answer(x))[i] for x in fiber), "persistent witness")
            need(len(fixed) == len(queries[i]), "witness price")
            need(len(queries[i])*3 < sum(len(queries[j])**2 for j in live), "OR bill")
            hits += 1
        else:
            omitted += 4-len(live)
            if mut == "omit" and live:
                live.pop()
            for x in cell:
                vals = truth(answer(x))
                need(any(vals[j] for j in live) == any(vals), "live table")
        total += 1
    # A dead child under the game may hold on a snapshot outside that game.
    # Keep stored omissions even there. A higher sum sees the stored OR.
    for a, b, c in bits(3):
        stored = a or (b if mut == "restore" else 0)
        for p in (2, 3, 6):
            need((stored+c) % p == (a+c) % p, "snapshot")
            residue(stored, (stored+c) % p, c, p)
    return total, hits, omitted


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)


def inner(mut=""):
    # All one-row Z6 restrictions of a two-pair rectangle, all nonempty fibers.
    domain = tuple(bits(4))
    cells = 0
    for coeff in product(range(6), repeat=4):
        groups = [[] for _ in range(6)]
        for x in domain:
            groups[dot(x, coeff) % 6].append(x)
        for r, xs in enumerate(groups):
            if not xs:
                continue
            base = xs[0]
            spans = []
            for j in (0, 2):
                zs = []
                for u in range(4):
                    y = tuple(v ^ ((u >> (i-j)) & 1 if j <= i < j+2 else 0)
                              for i, v in enumerate(base))
                    if dot(y, coeff) % 6 == r:
                        zs.append(u)
                need(zs and 0 in zs, "zero family")
                spans.append(zs)
            tab = {x: (x[0]*x[2] ^ x[1]*x[3]) for x in xs}
            for u, v in product(*spans):
                def f(s, t):
                    z = s+4*t
                    x = tuple(a ^ ((z >> i) & 1) for i, a in enumerate(base))
                    need(x in tab, "rectangle")
                    return tab[x]
                need(f(u, v) ^ f(0, v) ^ f(u, 0) ^ f(0, 0) ==
                     ((u & v).bit_count() % 2) ^ int(mut == "mixed"), "difference")
            if len(set(tab.values())) == 1:
                need(sum(map(rank, spans)) <= 2, "orthogonality")
            cells += 1
    # Four pairs in two blocks. Test every pair of independent choices of
    # triangle labels 0/1 and every prefix of both levels, including empty.
    for z in bits(8):
        labels = [[x, x, x] for x in z]
        if mut == "flow":
            labels[0][1] += 1
        need(all((t[i]-t[i-1]) % 5 == 0 for t in labels for i in range(3)), "flow")
        lo = []
        for x, y in zip(z[:4], z[4:]):
            residue(0, x, x, 3)
            residue(x, x+y, y, 3)
            lo.append(int((x+y) % 3 == 2))
        mid = []
        for a, b in (lo[:2], lo[2:]):
            residue(0, a, a, 2)
            residue(a, a ^ b, b, 2)
            mid.append(a ^ b)
        v = mid[0] ^ mid[1] ^ int(mut == "swap" and z[0] != z[1])
        need(v == dot(z[:4], z[4:]) % 2, "hierarchy")
    # The zero-sum span bound at r=1 is nontrivial from length six.
    for a in combinations(range(11), 6):  # nondecreasing columns by stars and bars
        col = [x-i for i, x in enumerate(a)]
        zs = [x for x in range(64)
              if sum(v for i, v in enumerate(col) if x >> i & 1) % 6 == 0]
        need(rank(zs) >= 1, "zero sum")
    return cells


def pebble(pred, cap):
    seen = {0}
    queue = deque([0])
    while queue:
        s = queue.popleft()
        if s >> (len(pred)-1):
            return True
        for i, p in enumerate(pred):
            if (s >> i) & 1 or (s.bit_count() < cap and s & p == p):
                t = s ^ (1 << i)
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
    return False


def marker(mut=""):
    # Two residue tables of the same score with even parity. A marker
    # cannot hold on a one-hot edge, and siblings are disjoint on the cube.
    for x in bits(5):
        for z in range(3):
            r = (3*sum(x)+4*z) % 6
            a, b = r == 0, r == (0 if mut == "twin" else 4)
            need(not (a and b), "marker clash")
            need(sum(x) != 1 or not (a or b), "marker live")
            need((a, b) == (sum(x) % 2 == 0 and z == 0,
                            sum(x) % 2 == 0 and z == 1), "marker cells")
    # Guards and all carried contexts collapsed to their truth bits.
    for d, x, y, a, b in bits(5):
        need(not ((d or x or a) and (d or y or not a)) or d or x or y or b,
             "cut implication")
    for a, b in product(range(6), repeat=2):
        need((a % 2 != 0) != ((a+2*b) % 6 % 2 != 1), "paired scores")


def window(mut=""):
    d = 3
    r = 3*d+3
    width = 2 if mut == "short" else 3
    def line(w):
        return tuple(enumerate(w[-width:], max(0, len(w)-width)))
    states = [tuple(enumerate(s, max(0, j-width))) for j in reversed(range(r+1))
              for s in bits(min(j, width))]
    back = {}
    for v in states:
        j = v[-1][0]+1 if v else 0
        back[v] = {v}
        if j < r:
            for bit in range(2):
                u = (v+((j, bit),))[-width:]
                need(u in back and set(u[:-1]) <= set(v), "window edges")
                back[v].update(back[u])
    def hit(v, f):
        return any(i in f and f[i] != b for i, b in v)
    leaves = []
    def grow(w, path):
        if len(path) == d:
            leaves.append((w, path))
            return
        f = dict(enumerate(w))
        prior = []
        for b in range(2):
            for u in states:
                if u not in back[line(w)] or hit(u, f):
                    continue
                g = f | dict(u)
                if len(g) <= len(f)+2 and all(hit(a, g) for a in prior):
                    break
            else:
                raise RuntimeError("no eligible pivot")
            need(u == line(w+(0, b)), "earliest")
            need(all(any(g.get(i) != z for i, z in t) for t in back[u]-{u}),
                 "eligible")
            grow(w+(0, b), path+(u,))
            prior.append(u)
    grow((), ())
    need(len(leaves) == 1 << d, "ordered")
    test = leaves[0][1]
    need(rank([1 << d | sum(int(hit(t, dict(enumerate(w)))) << i
                           for i, t in enumerate(test)) for w, _ in leaves]) == d+1,
         "trace")
    for w, _ in leaves:
        rows = []
        for z in bits(d):
            for j in range(d):
                prefix = w+z[:j]
                f = dict(enumerate(prefix))
                need(all(not hit(line(prefix+(b,)), f) for b in range(2)), "fork live")
                g = f | {len(prefix): z[j]}
                need(not hit(line(prefix+(z[j],)), g)
                     and hit(line(prefix+(1-z[j],)), g), "fork")
            for u in bits(3):
                need(line(w+z+u) == line((0,)*(3*d)+u), "guard independence")
            rows.append(sum(a << i for i, a in enumerate(z)))
        if mut == "rank":
            rows = [x >> 1 for x in rows]
        need(rank(rows) == d, "minor")
    return len(states), len(leaves)**2


def model(mut=""):
    # Exact finite private-key game. Condition on the three guard answers.
    # B=16, q=4, b=2, k=2, remaining availability deadline 9.
    # Every line here contains D, suppressed in this representation.
    marker(mut)
    key = 0
    def fresh():
        nonlocal key
        key += 1
        return key
    y = [fresh(), fresh()]
    nodes, parents, twins = [], [], []
    sources, original, full = [], [], []
    core_keys, core_masks = [], []
    def node(clause, par=(), pivot=None, twin=None):
        v = len(nodes)
        c = frozenset(clause)
        need(not any(-x in c for x in c), "proper clause")
        need(all(0 <= u < v for u in par), "acyclic")
        if not par:
            sources.append(v)
        elif len(par) == 1:
            need(nodes[par[0]] <= c and twins[par[0]] is None, "weakening")
        elif pivot is None:
            (a, b) = par
            need(twins[a] and twins[a][0] == twins[b][0] and
                 {twins[a][1], twins[b][1]} == {0, 1}, "join marks")
            need(nodes[a] == nodes[b] == c, "join context")
        else:
            a, b = par
            need(twins[a] is None and twins[b] is None, "cut premise")
            need(pivot in nodes[a] and -pivot in nodes[b], "pivot signs")
            need((nodes[a]-{pivot}) | (nodes[b]-{-pivot}) <= c, "carried")
        nodes.append(c)
        parents.append(par)
        twins.append(twin)
        return v
    def cut(a, b, p, extra=(), twin=None):
        return node((nodes[a]-{p}) | (nodes[b]-{-p}) | set(extra), (a, b), p, twin)
    def join(leaves):
        layer = leaves
        while len(layer) > 1:
            nxt = []
            for a, b in zip(layer[::2], layer[1::2]):
                v = node(nodes[a], (a, b))
                nxt.append(v)
            # Choose the output weakenings at the previous joins.
            if len(nxt) > 1:
                for i, u in enumerate(nxt):
                    twins[u] = (nxt[i-i % 2], i % 2)
            layer = nxt
        return layer[0]
    def core(tags, private, side):
        main = {}
        wide = []
        for row in reversed(range(4)):
            for j in range(row+1):
                z = fresh()
                if row == 3:
                    v = node(tags+private+[z])
                else:
                    u, a = main[row+1, j]
                    w, b = main[row+1, j+1]
                    s = side([-a, -b, z])
                    t = cut(u, s, a)
                    v = cut(w, t, b)
                    wide.append(t)
                wide.append(v)
                main[row, j] = v, z
        return main[0, 0], wide
    def price_graph(wide):
        return tuple(sum(1 << wide.index(u) for u in parents[v] if u in wide)
                     for v in wide)
    bank = []
    shape = None
    for a in range(8):
        start = key
        tags = [fresh() for _ in range(3)]
        private = [fresh()]
        def lower(cl):
            return node(tags+cl)
        (v, z), wide = core(tags, private, lower)
        if shape is None:
            shape = price_graph(wide)
            need(len(shape) == 16 and not pebble(shape, 4) and pebble(shape, 5),
                 "price")
        need(price_graph(wide) == shape, "projection")
        need(all(len(nodes[i]) > 2 and len(nodes[i]) <= 9 for i in wide), "width")
        core_masks.append(sum(1 << i for i in wide))
        for p in [z]+private:
            v = cut(v, lower([-p]), p)
        need(nodes[v] == set(tags), "bank output")
        core_keys.append(set(range(start+1, key+1)))
        bank.append((v, tags))
    trie = {}
    escapes = []
    for index, w in enumerate(bits(2)):
        word = [p if not t else -p for p, t in zip(y, w)]
        leaves = []
        for i, (v, tags) in enumerate(bank):
            u = node(word+tags, (v,))
            for j, p in enumerate(tags):
                c = word+[-p]
                if mut == "unguard" and not index and not i and not j:
                    c = [-p]
                s = node(c)
                escapes.append(s)
                twin = (("leaf", index, i//2), i % 2) if j == 2 else None
                u = cut(u, s, p, twin=twin)
            leaves.append(u)
        trie[w] = join(leaves)
        full.append(trie[w])
    for b in range(2):
        trie[b,] = cut(trie[b, 0], trie[b, 1], y[1])
        full.append(trie[b,])
    def upper(cl):
        if mut == "source" and len(cl) == 1:
            return node(cl)
        return cut(trie[0,], trie[1,], y[0], cl)
    upper_leaves = []
    start = len(nodes)
    for i in range(4):
        private = [fresh() for _ in range(4)]
        (v, z), wide = core([], private, upper)
        need(price_graph(wide) == shape, "upper price")
        for j, p in enumerate([z]+private):
            twin = (("top", i//2), i % 2) if j == 4 else None
            v = cut(v, upper([-p]), p, twin=twin)
        upper_leaves.append(v)
    root = join(upper_leaves)
    original.extend(range(start, root+1))
    full.extend(original)
    need(all(len(nodes[s]) >= 3 for s in sources), "short source")
    need(nodes[root] == set(), "root")
    need(len(set(zip(nodes, twins))) == len(nodes), "distinct")
    active = {root}
    for v in reversed(range(len(nodes))):
        if v in active:
            active.update(parents[v])
    need(len(active) == len(nodes), "pruned")
    # Bit-parallel exact search. One bit per signed prescription. A signed
    # key in F means that literal is false. Both marker types are dead.
    runs = 1+2*key+2*key*(key-1)
    raw = {a: bytearray((runs+7)//8) for x in range(1, key+1) for a in (x, -x)}
    j = 0
    for size in range(3):
        for keys in combinations(range(1, key+1), size):
            for signs in product((-1, 1), repeat=size):
                for x, b in zip(keys, signs):
                    raw[x*b][j//8] |= 1 << (j % 8)
                j += 1
    need(j == runs, "prescriptions")
    fixed = {x: int.from_bytes(a, "little") for x, a in raw.items()}
    universe = (1 << runs)-1
    up, blocked = [], []
    for c in nodes:
        need(len(c)+2 <= 9, "deadline")
        free = false = universe
        for x in c:
            free &= ~fixed[-x]
            false &= fixed[x]
        up.append(free)
        blocked.append(false)
    any_bank = [0]*len(nodes)
    for keys, mask in zip(core_keys, core_masks):
        good = universe
        for x in keys:
            good &= ~(fixed[x] | fixed[-x])
        all_wide = [good]*len(nodes)
        for v in range(len(nodes)):
            if not (mask >> v) & 1:
                continue
            need(all(abs(x) in keys for x in nodes[v]), "private width")
            path = [0]*len(nodes)
            path[v] = up[v]
            for i in range(v+1, len(nodes)):
                prev = 0
                for u in parents[i]:
                    prev |= path[u]
                path[i] = up[i] & prev
            for i in range(len(nodes)):
                all_wide[i] &= path[i]
        for i, ok in enumerate(all_wide):
            any_bank[i] |= ok
        for i in full:
            need(not (blocked[i] & good & ~all_wide[i]), "volume")
    if mut == "disconnect":
        any_bank[root] ^= 1
    need(all(not (a & ~b) for a, b in zip(blocked, any_bank)), "ancestry")
    s = escapes[0]
    need(len(nodes[s]) == 3 and not parents[s], "first escape")
    return len(nodes), key, runs, sum(m.bit_count() for m in blocked), len(sources)


def stress(mut=""):
    # Finite rank/distance test: all binary subspaces of dimension <=2
    # generated in F2^6. Three disjoint pairs span the private blocks.
    count = 0
    blocks = [(1 << (2*i), 2 << (2*i)) for i in range(3)]
    if mut == "reuse":
        blocks[2] = blocks[0]
    for span in {frozenset((0, a, b, a ^ b)) for a in range(64) for b in range(64)}:
        lost = 0
        for u, v in blocks:
            bad = bool({u, v, u ^ v} & span)
            lost += bad
            # All answer fibers of the held basis, all images of the block.
            a = next((x for x in span if x), 0)
            b = next((x for x in span if x and x != a), 0)
            fibers = {}
            for x in range(64):
                def value(r):
                    return (x & r).bit_count() % 2
                fibers.setdefault((value(a), value(b)), set()).add((value(u), value(v)))
            need(len(fibers) == len(span) and all(fibers.values()), "rank fibers")
            need(all((f == set(bits(2))) == (not bad) for f in fibers.values()), "images")
        need(lost <= len(span).bit_length()-1, "exception count")
        count += 1
    return count


def accounting(mut=""):
    for x, z, y, d in bits(4):
        clauses = (d or x or not y, d or not x or y,
                   not d or z or not y, not d or y or not z)
        row = tuple(map(int, clauses))
        need(row == (1-int(not d and y and not x), 1-int(not d and x and not y),
                     1-int(d and y and not z), 1-int(d and z and not y)), "signed truth")
        need(all(row) == (y == (z if d else x)), "signed iff")
    # Include inactive keys of zero cost. Delete small ORs, then cover
    # the rest by a most frequent live child with its full query list.
    paths = 0
    for weights in product(range(3), repeat=6):
        names = {i for i, a in enumerate(weights) if a}
        family = [s for j in range(1, len(names)+1) for s in combinations(sorted(names), j)
                  if sum(weights[i] for i in s) > 3]
        while family:
            i = max(names, key=lambda j: sum(j in s for s in family))
            rest = [s for s in family if i not in s]
            need(6*2*(len(family)-len(rest)) > 3*len(family), "greedy")
            family = rest
        if sum(weights) < 4:
            continue
        # Initial common names after deleting at most K=2 mass per step.
        remaining = set(names)
        for j in range(6):
            lost = sum(weights[i] for i in names-remaining)
            need(lost <= 2*j, "drop")
            if 2*j <= sum(weights)//2:
                need(2*sum(weights[i] for i in remaining) >= sum(weights), "persistence")
            remaining.discard(j)
            if mut == "drop":
                remaining.clear()
        paths += 1
    return paths


def main():
    print("LP", budgets(), "forest", *forest(), "OR", *witnesses())
    print("paths", accounting(), "rectangles", inner(), "spaces", stress(), "window", *window())
    print("DAG vertices keys lists obligations sources", *model())
    failures = [(accounting, "drop", "drop"), (budgets, "dual", "dual"), (forest, "bridge", "forest"),
                (forest, "joint cost", "support"), (witnesses, "OR price", "OR support"),
                (forest, "cost", "elementary"), (forest, "cross", "crossing"),
                (forest, "heavy", "edit"), (forest, "cell", "multiplexer"),
                (witnesses, "empty", "selected fiber"), (witnesses, "forget", "persistent witness"),
                (witnesses, "omit", "live table"), (witnesses, "restore", "snapshot"),
                (inner, "mixed", "difference"), (inner, "flow", "flow"),
                (inner, "swap", "hierarchy"), (stress, "reuse", "exception count"),
                (window, "short", "earliest"), (window, "rank", "minor"),
                (model, "twin", "marker clash"), (model, "unguard", "short source"),
                (model, "source", "short source"), (model, "disconnect", "ancestry")]
    for fn, mut, tag in failures:
        try:
            fn(mut)
        except RuntimeError as exc:
            if str(exc) != tag:
                raise
        else:
            raise RuntimeError("accepted mutation " + mut)
    print("PASS seam 53S mutants", len(failures))


if __name__ == "__main__":
    main()
