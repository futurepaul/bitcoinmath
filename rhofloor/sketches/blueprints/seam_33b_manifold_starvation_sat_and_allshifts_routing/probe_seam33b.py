if not __debug__: raise RuntimeError("checks require assertions")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

BIT = (0, 1)


def bits(n):
    return product(BIT, repeat=n)


def vec(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def number(v):
    return sum(x << i for i, x in enumerate(v))


def rotate(x, s, n):
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def parity(x):
    return x.bit_count() & 1


def bxor(x, y):
    return x ^ y


def band(x, y):
    return x & y


def bor(x, y):
    return x | y


def neg(x):
    return x ^ 1


def same(x):
    return x


class Join:
    """Port wiring. Positive rows are (bits, exact weight)."""

    def __init__(self):
        self.nw = 0
        self.tables = []
        self.ext = set()
        self.occ = defaultdict(list)

    def wire(self, external=False):
        w = self.nw
        self.nw += 1
        if external:
            self.ext.add(w)
        return w

    def table(self, ports, fn):
        assert 1 <= len(ports) <= 3 and len(set(ports)) == len(ports)
        rows = []
        for r in bits(len(ports)):
            w = fn(*r)
            assert isinstance(w, (int, F)) and w >= 0
            if w:
                rows.append((r, F(w)))
        assert rows
        for e in ports:
            self.occ[e].append(len(self.tables))
        self.tables.append((tuple(ports), tuple(rows)))

    def check(self):
        for e in range(self.nw):
            assert len(self.occ[e]) == (1 if e in self.ext else 2)
        self.project = []
        for ports, rows in self.tables:
            patterns = {}
            for key in product((-1, 0, 1), repeat=len(ports)):
                live = [(r, w) for r, w in rows
                        if all(a == -1 or a == b for a, b in zip(key, r))]
                if live:
                    forced = tuple((p, live[0][0][j]) for j, p in enumerate(ports)
                                   if key[j] < 0 and len({r[j] for r, _ in live}) == 1)
                    patterns[key] = (forced, live[0][1])
            self.project.append(patterns)
        self.volume = self.nw + len(self.tables)

    def solve(self, pins):
        a = [-1] * self.nw
        for e, v in pins.items():
            assert v in BIT
            a[e] = v

        def rec(x, todo):
            while todo:
                i = todo.pop()
                ports = self.tables[i][0]
                row = self.project[i].get(tuple(x[e] for e in ports))
                if row is None:
                    return
                for e, b in row[0]:
                    x[e] = b
                    todo.extend(j for j in self.occ[e] if j != i)
            if -1 in x:
                e = x.index(-1)
                for b in BIT:
                    y = x.copy()
                    y[e] = b
                    yield from rec(y, self.occ[e].copy())
            else:
                mass = prod(self.project[i][tuple(x[e] for e in p)][1]
                            for i, (p, _) in enumerate(self.tables))
                yield tuple(x), mass
        yield from rec(a, list(range(len(self.tables))))

    def mass(self, x):
        m = F(1)
        for ports, rows in self.tables:
            m *= dict(rows).get(tuple(x[e] for e in ports), 0)
        return m

    def ball(self, e, r):
        assert e in self.ext and r > 0
        v = set(self.occ[e])
        for _ in range(r - 1):
            v.update({j for i in v for w in self.tables[i][0] for j in self.occ[w]})
        return v

    def cut(self, region):
        return tuple(e for e in range(self.nw) if e not in self.ext
                     and sum(j in region for j in self.occ[e]) == 1)


class Builder:
    """Compile signals to separate physical wires with charged copy trees."""

    def __init__(self):
        self.j = Join()
        self.src = {}
        self.reads = defaultdict(list)
        self.inputs = []

    def inp(self):
        wire = self.j.wire(True)
        self.src[wire] = wire
        self.inputs.append(wire)
        return wire

    def read(self, v):
        w = self.j.wire()
        self.reads[v].append(w)
        return w

    def gate(self, fn, *args):
        out = self.j.wire()
        self.src[out] = out
        self.j.table([self.read(a) for a in args] + [out],
                     lambda *r: r[-1] == fn(*r[:-1]))
        return out

    def coin(self, p):
        w = self.j.wire()
        self.src[w] = w
        self.j.table([w], lambda b: p if b else 1-p)
        return w

    def fix(self, v, bit):
        self.j.table([self.read(v)], lambda x: x == bit)

    def reduce(self, op, signals):
        a, *rest = signals
        for b in rest:
            a = self.gate(op, a, b)
        return a

    def mux(self, c, a, b):
        g = self.gate
        return g(bxor, a, g(band, c, g(bxor, a, b)))

    def outputs(self, values):
        outs = [self.j.wire(True) for _ in values]
        for w, v in zip(outs, values):
            self.j.table([self.read(v), w], lambda x, y: x == y)
        return outs

    def finish(self):
        for v, e in self.src.items():
            uses = self.reads[v]
            assert uses
            for w in uses[:-1]:
                q = self.j.wire()
                self.j.table([e, w, q], lambda x, y, z: x == y == z)
                e = q
            self.j.table([e, uses[-1]], lambda x, y: x == y)
        self.j.check()
        return self.j


def projection(x, wires):
    return tuple(x[e] for e in wires)


def solve_graph(j, ins, outs, x, expected):
    assert j.ext == set(ins + outs)
    rows = list(j.solve(dict(zip(ins, x, strict=True))))
    assert len(rows) == 1 and rows[0][1] == 1
    assert projection(rows[0][0], outs) == expected
    return rows[0][0]


# SAT round 1. Fixed program, with a real signed-index 3-CNF on the promise.
def packed_formula(b, w, perm, x, y):
    # Positive integer variable indices. Bit i of a dictionary address
    # is selected by t_i. Exactly one g and one t, by prefix states.
    base = 1 << w
    top = 2*base - 1
    clauses = []

    def fresh():
        nonlocal top
        top += 1
        return top

    def emit(*lits):
        assert 1 <= len(lits) <= 3 and not set(lits).intersection(-a for a in lits)
        clauses.append(lits + (lits[-1],)*(3-len(lits)))

    def onehot(n):
        u = [fresh() for _ in range(n)]
        p = u[0]
        for bit in u[1:]:
            q = fresh()
            emit(-p, -bit)
            emit(-bit, q)
            emit(-p, q)
            emit(-q, p, bit)
            p = q
        emit(p)
        return u

    g, t = onehot(b), onehot(w)
    for l in range(w):
        for a in range(base):
            emit(-t[l], (base+a) if (a >> l) & 1 else -(base+a))
    for data, order in ((x, range(b)), (y, perm)):
        for j, i in enumerate(order):
            emit(-g[i], base + ((data >> (w*j)) & (base-1)))
    return clauses


def sat_count(clauses):
    variables = sorted({abs(x) for c in clauses for x in c})
    remap = {v: 1 << i for i, v in enumerate(variables)}
    masks = [(sum({remap[x] for x in c if x > 0}),
              sum({remap[-x] for x in c if x < 0})) for c in clauses]
    return sum(all(pos & a or minus & ~a for pos, minus in masks)
               for a in range(1 << len(variables)))


def sat_join(k, mode):
    b = Builder()
    g = b.gate
    x = [b.inp() for _ in range(k)]
    y = [b.inp() for _ in range(k)]
    meta = {}
    if mode == "masked":
        key = b.coin(F(1, 2))
        # Long independent arms to the mixing site and to the decoder.
        xhat = []
        for a in x:
            share = key
            for _ in range(4):
                share = g(same, share)
            c = g(bxor, a, share)
            for _ in range(4):
                c = g(same, c)
            xhat.append(g(bxor, c, key))
        x = xhat
        p = b.reduce(bxor, x)
        meta.update(key=key, phase=p, states=[])
        state = p
        for a, d in zip(x, y):
            state = g(bxor, p, g(bor, g(bxor, state, p), g(band, a, d)))
            meta["states"].append(state)
        b.fix(g(bxor, state, p), 1)
    elif mode == "priority":
        state = g(lambda: 0)
        for a, d in zip(x, y):
            active = g(lambda h, z: (1-h) & z, state, d)
            state = g(bor, state, g(band, a, active))
        b.fix(state, 1)
    else:
        # Every hit can be chosen. Split a remaining budget until the last.
        hit = [g(band, a, d) for a, d in zip(x, y)]
        after = [None] * k
        after[-1] = g(lambda: 0)
        for i in reversed(range(k-1)):
            after[i] = g(bor, hit[i+1], after[i+1])
        found = g(lambda: 0)
        choices = []
        meta["coins"] = []
        for h, more in zip(hit, after):
            chosen = b.coin(F(1, 2))
            meta["coins"].append(chosen)
            available = g(lambda r, z: (1-r) & z, found, h)
            # At the last remaining hit choose with certainty.
            take = g(band, available, g(lambda m, c: (1-m) | c, more, chosen))
            choices.append(take)
            found = g(bor, found, take)
        b.fix(found, 1)
        meta["choices"] = choices
    return b.finish(), b.inputs, meta


def sat_traces(k, mode):
    j, ins, meta = sat_join(k, mode)
    pool = {}
    for x, y in product(range(1 << k), repeat=2):
        pins = dict(zip(ins, vec(x, k)+vec(y, k), strict=True))
        rows = list(j.solve(pins))
        assert sum((m for _, m in rows), F(0)) == int(bool(x & y))
        assert all(j.mass(t) == m > 0 for t, m in rows)
        if x & y and mode == "shared":
            masses = Counter()
            for t, m in rows:
                c = projection(t, meta["choices"])
                assert sum(c) == 1
                masses[c.index(1)] += m
            good = [i for i in range(k) if ((x & y) >> i) & 1]
            assert masses == {i: F(1, 1 << min(r+1, len(good)-1))
                              for r, i in enumerate(good)}
        pool[x, y] = rows
    return j, ins, meta, pool


def rectangles(k):
    n = 1 << k
    _, _, _, pool = sat_traces(k, "priority")
    nums = Counter()
    sets = [tuple(i for i in range(n) if a >> i & 1) for a in range(1, 1 << n)]
    for a, b in product(sets, repeat=2):
        v = {int(bool(pool[x, y])) for x in a for y in b}
        if len(v) == 1:
            col = next(iter(v))
            if min(len(a), len(b)) >= 2:
                nums[col] += 1
            if col == 0:
                assert not (sum(1 << i for i in range(k) if any(x >> i & 1 for x in a))
                            & sum(1 << i for i in range(k) if any(y >> i & 1 for y in b)))
            else:
                assert not any(y & ~x == y for x in a for y in b)
    assert (nums[0], nums[1]) == (60, 724)
    return tuple(nums[i] for i in BIT)


def round_s1():
    k = 4
    j, ins, meta, pool = sat_traces(k, "masked")
    counts = Counter()
    for perm in ((0, 1), (1, 0)):
        for x, y in product(range(16), repeat=2):
            yp = sum(((y >> (2*t)) & 3) << (2*i) for t, i in enumerate(perm))
            sol = sat_count(packed_formula(2, 2, perm, x, y))
            assert sol == (x & yp).bit_count()
            assert bool(pool[x, yp]) == bool(sol)
            counts[bool(sol)] += 1
    # One neutral dictionary relaxation 10 -> 11. Both records pay 1/2.
    old, new = pool[2, 2], pool[3, 2]
    assert {t[meta["key"]] for t, _ in old} == set(BIT)
    assert all(all(a[e] != b[e] for e in [meta["phase"]]+meta["states"])
               for a, _ in old for b, _ in new)
    # A shared phase and key still fail to splice
    # the full X and Y banks at a wire cut.
    a = next(t for t, _ in pool[1, 1] if not t[meta["key"]])
    c = next(t for t, _ in pool[1, 3] if not t[meta["key"]])
    d = next(t for t, _ in pool[2, 2] if not t[meta["key"]])
    prefix = [meta["key"], meta["phase"]]
    assert projection(a, prefix) == projection(d, prefix)
    left = set().union(*(j.ball(w, 3) for w in ins[:k]))
    cut = j.cut(left)
    assert projection(a, cut) != projection(d, cut) and not pool[1, 2]
    assert projection(c, cut) == projection(a, cut)
    assert counts == {False: 162, True: 350}
    print("S1 CNF no/yes", counts[False], counts[True], "volume", j.volume,
          "rectangles 0/1", rectangles(3))


def tv(p, q):
    return sum((abs(p[t]-q[t]) for t in p.keys() | q.keys()), F(0)) / 2


def laws(pool, k, i, j, owner, label):
    # i is planted. For all other coordinates except j use independent
    # free bits, one per pair, on the designated bank.
    rest = [r for r in range(k) if r not in (i, j)]
    out = [Counter() for _ in range(4)]
    for free in bits(len(rest)):
        x = y = 1 << i
        for r, side, a in zip(rest, owner, free):
            x |= (a & (1-side)) << r
            y |= (a & side) << r
        for xy, m in enumerate(out):
            for t, p in pool[x | ((xy & 1) << j), y | ((xy >> 1) << j)]:
                m[label(t)] += p / (1 << len(rest))
    assert all(sum(w.values()) == 1 for w in out)
    return out


def bill(law, good):
    a, b, c, d = law
    cost = tv(a, b)+tv(a, c)
    bad = F(0)
    pay = set()
    overlap = F(0)
    for t in set().union(*law):
        if good(t):
            assert a[t]*d[t] == b[t]*c[t]
            overlap += min(a[t], b[t], c[t])
            if a[t] and d[t]:
                pay.add(t)
        else:
            bad += F(2*a[t]+b[t]+c[t], 4)
    q = sum((d[t] for t in pay), F(0))
    assert 1-bad-cost <= overlap and overlap**2 <= q
    return pay, q, bad, cost


def round_s2():
    k = 4
    _, ins, meta, pool = sat_traces(k, "shared")

    def label(t):
        i = projection(t, meta["choices"]).index(1)
        coins = projection(t, meta["coins"])
        check = [r for r in range(k) if (r < i and coins[r]) or
                 (r > i and not coins[i])]
        # Occasionally keep one earlier unhit test as a coupled pair.
        skip = check[0] if coins[i] and check else -1
        return (i, coins, skip, tuple((r, t[ins[r]]) for r in check if r != skip))

    atoms = defaultdict(Counter)
    for xy, rows in pool.items():
        for t, w in rows:
            atoms[label(t)][xy] += w
    # Verify the full factorization for each group at all YES and NO points.
    for (i, coins, skip, pins), profile in atoms.items():
        for x, y in pool:
            live = bool((x & y) >> i & 1)
            if skip >= 0 and (x & y) >> skip & 1:
                live = False
            for r, a in pins:
                live &= ((x >> r) & 1) == a and not (a & (y >> r))
            assert profile[x, y] == F(int(live), 1 << k)
    qtot = bad = cost = count = 0
    for i, j in combinations(range(k), 2):
        for owner in bits(k-2):
            u = laws(pool, k, i, j, owner, label)
            v = laws(pool, k, j, i, owner, label)
            assert u[3] == v[3]
            pays = []
            for law, r in ((u, j), (v, i)):
                pay, q, loss, price = bill(law, lambda t: t[2] != r)
                pays.append(pay)
                qtot += q
                bad += loss
                cost += price
                count += 1
            assert pays[0].isdisjoint(pays[1])
    assert 0 < bad*4 < count and 0 < 2*qtot <= count and cost > 0
    print("S2 adaptive labels", len(atoms), "ordered cases", count,
          "total paid/bad/TV", qtot, bad, cost)


def splice(net, a, b, region):
    assert projection(a, net.cut(region)) == projection(b, net.cut(region))
    return tuple(a[e] if net.occ[e][0] in region else b[e] for e in range(net.nw))


def patch(net, edge, radius):
    group = {edge}
    for _ in range(radius):
        group |= {w for e in group for v in net.occ[e] for w in net.tables[v][0]
                  if w not in net.ext}
    return tuple(sorted(group))


def independent_pair(distribution):
    left, right = Counter(), Counter()
    for (x, y), p in distribution.items():
        left[x] += p
        right[y] += p
    return all(distribution[x, y] == left[x]*right[y] for x, y in bits(2))


def round_s3():
    k = 4
    for mode, radii in (("priority", (2, 3)), ("masked", (2, 3, 4, 5, 6, 7))):
        net, ins, meta, pool = sat_traces(k, mode)
        for r in radii:
            zones = [net.ball(e, r) for e in ins[:k]]
            cuts = [net.cut(z) for z in zones]
            assert all(a.isdisjoint(b) for a, b in combinations(zones, 2))
            assert all({e for e in ins if net.occ[e][0] in z} == {ins[h]}
                       for h, z in enumerate(zones))
            paid = price = count = singles = 0
            for i, j in combinations(range(k), 2):
                for owner in bits(k-2):
                    pp = 0
                    for h, l in ((i, j), (j, i)):
                        law = laws(pool, k, h, l, owner, lambda t: projection(t, cuts[l]))
                        _, q, _, cost = bill(law, lambda _: True)
                        pp += q
                        paid += q
                        count += 1
                        price += cost
                        for e in cuts[l]:
                            a, b, c, _ = laws(pool, k, h, l, owner, lambda t: t[e])
                            singles += tv(a, b)+tv(a, c)
                        if mode == "masked":
                            a, b, _c, _d = law
                            assert len(cuts[l]) == 2 and tv(a, b) == 1
                    assert pp <= 1
            assert 2*paid <= count and 4*price > count
            if mode == "masked":
                assert not paid and not singles
                # Two observations at different sites can remove a common pad.
                pad = meta["key"]
                joint = [laws(pool, k, 0, 1, (0, 0), lambda t: (t[e], t[pad]))
                         for e in cuts[1]]
                assert max(tv(a, b) for a, b, _, _ in joint) == 1
            else:
                assert 2*paid == count and singles
            if r == 4:
                wire_pair = cuts[1]
                assert len(wire_pair) == 2
                channels = laws(pool, k, 0, 1, (0, 0), lambda t: projection(t, wire_pair))
                for e in wire_pair:
                    local = patch(net, e, 1)
                    assert len(local) > 1
                    aa, bb, _, _ = laws(pool, k, 0, 1, (0, 0),
                                         lambda t: projection(t, local))
                    if mode == "masked":
                        assert tv(aa, bb) == 0 and len(set(wire_pair) & set(local)) == 1
                        wide = patch(net, e, 8)
                        aa, bb, _, _ = laws(pool, k, 0, 1, (0, 0),
                                             lambda t: projection(t, wide))
                        assert tv(aa, bb) == 1
                assert all(not independent_pair(c) for c in channels)
            if mode == "priority" and r == 2:
                aa, bb, cc, dd = laws(pool, k, 1, 0, (0, 0),
                                      lambda t: projection(t, cuts[0]))
                assert all(independent_pair(u) for u in (aa, bb, cc, dd))
            print("S3", mode, r, "ordered cases/paid/TV/single", count, paid, price, singles)

        # Actually reassemble internal assignments. A later inactive X is
        # removable. Reversing the priority does not permit the second erasure.
        if mode == "priority":
            active = 3
            shared = pool[active, active][0][0]
            old = pool[1, active][0][0]
            other = pool[2, active][0][0]
            z0, z1 = zones[:2]
            assert projection(other, cuts[0]) != projection(shared, cuts[0])
            mixed = splice(net, old, shared, z1)
            assert net.mass(mixed) == 1 and projection(mixed, ins) == vec(1,k)+vec(3,k)
            # A strict cross, different from both parents.
            p = pool[5, 7][0][0]
            q = pool[3, 3][0][0]
            hybrid = splice(net, p, q, z1)
            assert hybrid not in (p, q) and net.mass(hybrid) == 1
            assert projection(hybrid, ins) == vec(1,k)+vec(3,k)
            assert not pool[0, active]


# Routing round 1. A true product controller on independent pairs.
def controlled_pairs(d):
    b = Builder()
    g = b.gate
    x = [b.inp() for _ in range(2 << d)]
    s = [b.inp() for _ in range(d)]
    controls = [g(lambda: 0)]
    for bit in s:
        controls += [g(bxor, z, bit) for z in controls]
    out = []
    for j, c in enumerate(controls):
        a, z = x[2*j:2*j+2]
        h = g(band, c, g(bxor, a, z))
        out.extend([g(bxor, a, h), g(bxor, z, h)])
    y = b.outputs(out)
    return b.finish(), b.inputs, y


def round_r1():
    d = 2
    n = 2 << d
    j, ins, out = controlled_pairs(d)
    partners = [set() for _ in range(n)]
    fixed = []
    for s in range(1 << d):
        f = 0
        for u in bits(n):
            v = tuple(u[i ^ parity((i//2) & s)] for i in range(n))
            y = solve_graph(j, ins, out, u+vec(s, d), v)
            if sum(u) == 1:
                partners[u.index(1)].add(projection(y, out).index(1))
            f += int(u == v)
        fixed.append(f)
    assert list(map(len, partners)) == [1, 1]+[2]*(n-2)
    assert fixed == [256, 64, 64, 64]
    # Finite factorization obstruction: all small possible relative maps.
    from itertools import permutations
    inventory = {}
    for w in range(1, 4):
        sizes = set()
        for perm in permutations(range(1 << w)):
            if not all(perm[perm[perm[perm[x]]]] == x for x in range(len(perm))):
                continue
            sizes.add(sum(x == y for x, y in enumerate(perm)))
        inventory[w] = sizes
    for a in range(1, 4):
        assert 2 not in {x*y for x in inventory[a] for y in inventory[4-a]}
    print("R1 volume", j.volume, "partner counts", list(map(len, partners)),
          "fixed words", fixed, "fourth-power tests", inventory)


def necklace(n):
    """Map rotations to additions within disjoint dyadic intervals."""
    assert n > 1 and (n & (n-1)) == 0
    next_free = {0: 0}
    for h in range(1, n.bit_length()):
        next_free[h] = 1 << (1 << (h-1))
    enc = {}
    for a in range(1 << n):
        if a in enc:
            continue
        period = next(t for t in range(1, n+1) if rotate(a, t, n) == a)
        h = period.bit_length()-1
        base = next_free[h]
        assert base % period == 0
        for i in range(period):
            enc[rotate(a, i, n)] = base + i
        next_free[h] += period
    assert all(stop == 1 << (1 << h) for h, stop in next_free.items())
    return tuple(enc[x] for x in range(1 << n))


def inverse(p):
    assert set(p) == set(range(len(p)))
    q = [0]*len(p)
    for a, b in enumerate(p):
        q[b] = a
    return tuple(q)


def lookup(b, ports, mapping):
    n = len(ports)
    lo = b.gate(lambda: 0)
    hi = b.gate(lambda: 1)
    def column(i):
        row = [(lo, hi)[(z >> i) & 1] for z in mapping]
        for bit in ports:
            row = [b.mux(bit, a, c) for a, c in zip(row[::2], row[1::2])]
        return row[0]
    return [column(i) for i in range(n)]


def counter(b, word, selector):
    g = b.gate
    d = len(selector)
    enabled = {}
    p = word[-1]
    for j in range(len(word)-1, 0, -1):
        if j != len(word)-1:
            p = g(bor, p, word[j])
        if j & (j-1) == 0:
            enabled[j.bit_length()-1] = p
    carry = g(lambda: 0)
    out = []
    for i, t in enumerate(selector):
        u = g(bxor, word[i], t)
        out.append(b.mux(enabled[i], word[i], g(bxor, u, carry)))
        if i+1 < d:
            carry = g(bor, g(band, word[i], t), g(band, u, carry))
    return out + word[d:]


def copy_switches(b, x, s):
    z = x
    for i, c in enumerate(s):
        opposite = b.gate(neg, c)
        z = [b.gate(bor, b.gate(band, opposite, a),
                    b.gate(band, c, z[(h-(1 << i)) % len(x)])) for h, a in enumerate(z)]
    return z


def coded_network(n, kind):
    b = Builder()
    d = n.bit_length()-1
    x = [b.inp() for _ in range(n)]
    s = [b.inp() for _ in range(d)]
    if kind == "counter":
        z = counter(b, x, s)
    elif kind == "direct":
        mask = [b.inp() for _ in range(n)]
        z = copy_switches(b, x, s)
        z = [b.gate(bxor, a, t) for a, t in zip(z, mask)]
    elif kind == "full":
        enc = necklace(n)
        z = lookup(b, counter(b, lookup(b, x, enc), s), inverse(enc))
    else:
        # Both static nonlinear lookups are INSIDE this candidate center.
        # The exterior coordinates here are already coded.
        mask = [b.inp() for _ in range(n)]
        enc = necklace(n)
        z = lookup(b, x, inverse(enc))
        for i, c in enumerate(s):
            z = [b.mux(c, a, z[(h-(1 << i)) % n]) for h, a in enumerate(z)]
        z = lookup(b, [b.gate(bxor, a, t) for a, t in zip(z, mask)], enc)
    out = b.outputs(z)
    return b.finish(), b.inputs, out


def round_r2():
    for n, mode in ((4, "full"), (4, "counter"), (8, "counter")):
        enc = necklace(n)
        d = n.bit_length()-1
        net, ins, out = coded_network(n, mode)
        moves = set()
        for x, s in product(range(1 << n), range(n)):
            u, v = x, rotate(x, s, n)
            if mode == "counter":
                u, v = enc[u], enc[v]
            t = solve_graph(net, ins, out, vec(u, n)+vec(s, d), vec(v, n))
            moves.update(i for i in range(n) if u >> i & 1 != t[out[i]])
        assert moves == set(range(d if mode == "counter" else n))
        print("R2", n, mode, "volume", net.volume, "moving ports", sorted(moves))
    for d in range(4, 9):
        n = 1 << d
        net, _, _ = coded_network(n, "counter")
        assert net.volume <= 50*n


def rank2(rows):
    basis = {}
    for a in rows:
        while a:
            k = a.bit_length()
            if k not in basis:
                basis[k] = a
                break
            a ^= basis[k]
    return len(basis)


def changed_component(net, a, b, edge):
    stack = [edge]
    visited = set()
    while stack:
        e = stack.pop()
        if e in visited or a[e] == b[e]:
            continue
        visited.add(e)
        for v in net.occ[e]:
            stack.extend(net.tables[v][0])
    return visited


def round_r3():
    for n in (4, 8):
        enc = necklace(n)
        dec = inverse(enc)
        N = 1 << n
        h = n//2
        high = lambda a: rotate(a, h, n) != a
        derivative = [{dec[u] ^ dec[u ^ (1 << i)] for u in range(N)}
                      for i in range(n)]
        assert max(map(len, derivative)) > 2
        nh = sum(high(dec[u] ^ dec[u ^ (1 << i)]) for i in range(n) for u in range(N))
        assert nh >= h*N
        # Test the singleton near sets J_i = {i}.
        passes = Counter()
        for a in range(1, N):
            for y in range(N):
                d = enc[y] ^ enc[y ^ a]
                if d.bit_count() == 1:
                    passes[a, d.bit_length()-1] += 1
        worst = 0
        for a in range(N):
            if high(a):
                orbit = [rotate(a, s, n) for s in range(n)]
                assert rank2(orbit[:h]) == rank2(orbit[h:]) == h
                for i in range(n):
                    c = sum(passes[v, i] for v in orbit)
                    assert c <= 2*N
                    worst = max(worst, c)
        # Count close exceptional derivatives under ordinary and masked shifts.
        plain = masked = 0
        for i, u in product(range(n), range(N)):
            a = dec[u] ^ dec[u ^ (1 << i)]
            if high(a):
                for s in range(n):
                    y, v = rotate(dec[u], s, n), rotate(a, s, n)
                    plain += (enc[y] ^ enc[y ^ v]) == 1 << i
                    masked += passes[v, i]
        assert 0 < masked < plain*N and masked <= 2*nh*N
        print("R3", n, "derivative sizes", list(map(len, derivative)), "high", nh,
              "max close", worst, "plain/masked", F(plain, n*nh), F(masked, n*nh*N))

    n = 4
    enc = necklace(n)
    dec = inverse(enc)
    both = test_components("mask", enc, dec)
    identity = tuple(range(1 << n))
    split = test_components("direct", identity, identity)
    assert both == 6144 and split == 0


def test_components(kind, enc, dec):
    n = 4
    net, ins, out = coded_network(n, kind)
    joined = 0
    price = far = close = 0
    for s, mask in product(range(n), range(1 << n)):
        trace = []
        for u in range(1 << n):
            y = enc[rotate(dec[u], s, n) ^ mask]
            trace.append(solve_graph(net, ins, out,
                                     vec(u, n)+vec(s, 2)+vec(mask, n), vec(y, n)))
        for i, u in product(range(n), range(1 << n)):
            a, b = trace[u], trace[u ^ (1 << i)]
            live = changed_component(net, a, b, ins[i])
            assert live & set(out)
            price += len(live)
            far += bool((live & set(out)) - {out[i]})
            close += (live & set(out)) == {out[i]}
        # Resample two bits at fixed parity, exposing the others.
        for i, j in combinations(range(n), 2):
            for u in range(1 << n):
                a, b = trace[u], trace[u ^ (1 << i) ^ (1 << j)]
                comp = changed_component(net, a, b, ins[i])
                one = trace[u ^ (1 << i)]
                if ins[j] in comp:
                    joined += 1
                else:
                    mixed = tuple(b[e] if e in comp else a[e] for e in range(net.nw))
                    assert mixed == one and mixed not in (a, b)
                    assert {e for e in out if a[e] != one[e]} == set(out) & comp
                assert len(comp) >= 2
    assert far > close > 0
    print("R3", kind, "volume", net.volume, "far/close/component edges/joined",
          far, close, price, joined)
    return joined


# SAT round 4. Reusable data lookup after a narrow address bottleneck.
def access_formula(words, data, i, w):
    size = 1 << w
    d = [size+j for j in range(size)]
    g = [2*size+j for j in range(len(words))]
    clauses = []
    for j, a in enumerate(d):
        z = a if data >> j & 1 else -a
        clauses.append((z, z, z))
    for j, a in enumerate(g):
        z = a if i == j else -a
        clauses.extend([(z, z, z), (-a, -a, d[words[j]])])
    return clauses


def access_join(w):
    size = 1 << w
    b = Builder()
    addr = [[b.inp() for _ in range(w)] for _ in range(size)]
    which = [b.inp() for _ in range(w)]
    data = [b.inp() for _ in range(size)]

    def mux_tree(row, control):
        for c in control:
            row = [b.mux(c, a, z) for a, z in zip(row[::2], row[1::2])]
        return row[0]

    port = [mux_tree(row, which) for row in zip(*addr)]
    b.fix(mux_tree(data, port), 1)
    return b.finish(), b.inputs, port


def round_s4():
    w = 2
    size = 1 << w
    net, ins, ports = access_join(w)
    profiles = []
    for i in range(size):
        family = set()
        for data in range(1 << size):
            truth = []
            for a in range(size):
                words = list(reversed(range(size)))
                words[i] = a
                ext = sum((vec(x, w) for x in words), ()) + vec(i, w) + vec(data, size)
                rows = list(net.solve(dict(zip(ins, ext, strict=True))))
                count = sat_count(access_formula(words, data, i, w))
                assert count == len(rows) == ((data >> a) & 1)
                if rows:
                    t, mass = rows[0]
                    assert mass == 1 and projection(t, ports) == vec(a, w)
                truth.append(count)
            family.add(tuple(truth))
        profiles.append(len(family))
        assert family == set(bits(size))
    print("S4 access volume", net.volume, "profiles", profiles)


def round_r4():
    n = 4
    b = Builder()
    x = [b.inp() for _ in range(n)]
    s = [b.inp() for _ in range(2)]
    key = b.coin(F(1, 2))
    xhat = []
    for a in x:
        k = key
        for _ in range(5):
            k = b.gate(same, k)
        v = b.gate(bxor, a, k)
        for _ in range(5):
            v = b.gate(same, v)
        xhat.append(b.gate(bxor, v, key))
    out = b.outputs(copy_switches(b, xhat, s))
    net = b.finish()
    cases = 0
    for program in range(n):
        pool = {}
        for u in range(1 << n):
            pins = dict(zip(x+s, vec(u, n)+vec(program, 2), strict=True))
            rows = list(net.solve(pins))
            assert len(rows) == 2 and {t[key] for t, _ in rows} == set(BIT)
            for t, mass in rows:
                assert mass == F(1, 2)
                assert projection(t, out) == vec(rotate(u, program, n), n)
            pool[u] = rows
        for i in range(n):
            def observe(taps):
                pair = [Counter(), Counter()]
                for u, records in pool.items():
                    for t, w in records:
                        pair[(u >> i) & 1][projection(t, taps)] += w * F(2, 1 << n)
                assert all(sum(law.values()) == 1 for law in pair)
                return pair
            for r in (3, 4, 5):
                cut = net.cut(net.ball(x[i], r))
                law = observe(cut)
                assert len(cut) == 2 and tv(*law) == 1
                assert all(not independent_pair(p) for p in law)
                for e in cut:
                    assert tv(*observe(patch(net, e, 1))) == 0
                assert max(tv(*observe([e, key])) for e in cut) == 1
                cases += 1
    print("R4 masked arms volume", net.volume, "boundary tests", cases)


if __name__ == "__main__":
    round_s1()
    round_s2()
    round_s3()
    round_s4()
    round_r1()
    round_r2()
    round_r3()
    round_r4()
    print("all exact checks passed")
