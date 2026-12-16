"""Seam 28C. Regression helpers through recursive_tape adapted from Seam 27C."""
import os
import random
import resource
import sys
import warnings
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt

assert __debug__ and sys.flags.dont_write_bytecode and sys.dont_write_bytecode
assert "error" in sys.warnoptions and warnings.filters[0][0] == "error"
assert os.nice(0) >= 10 and os.sched_getaffinity(0) == {4}
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
rng = random.Random(2803)


def bits(n):
    return range(1 << n)


def bit(x, i):
    return (x >> i) & 1


def pack(xs):
    return sum(x << i for i, x in enumerate(xs))


def lg(n):
    return (n - 1).bit_length()


def excess(es):
    return len(es) - len({u for e in es for u in e})


def graph_checks():
    # Contraction and lift, including loops, parallel edges and positive components.
    shapes = list(combinations_with_replacement(range(3), 2))
    tries = lifted = 0
    for m in range(1, 8):
        for es in combinations_with_replacement(shapes, m):
            tries += 1
            if excess(es) < 1:
                continue
            used = set()
            todo = list(es)
            before = 0
            while before < excess(es):
                g = [tuple(-1 if u in used else u for u in e) for e in todo]
                if excess(g) < 1:
                    assert before + 1 >= excess(es)
                    break
                idx = next(ix for k in range(1, len(g)+1)
                           for ix in combinations(range(len(g)), k)
                           if excess([g[i] for i in ix]) > 0)
                old = len(used)
                for i in reversed(idx):
                    used.update(todo.pop(i))
                after = m - len(todo) - len(used)
                assert after - before >= 1
                lifted += int(old > 0)
                before = after
    # Every two triples expand, yet the global excess is large. In fact no
    # five distinct triples on six vertices have positive excess.
    triples = list(combinations(range(6), 3))
    smallest = next(k for k in range(1, 8)
                    if any(excess(s) > 0 for s in combinations(triples, k)))
    assert smallest == 6 and excess(triples) == 14
    # Matching on any <=5 triples by an explicit SDR search (Hall stress).
    for sub in combinations(triples, 5):
        assert any(len(set(p)) == 5 for p in product(*sub))
    print("graph", tries, lifted, "first triple surplus", smallest)


class Net:
    """Pins and outputs are little endian. Negative names are constants."""
    def __init__(self, n):
        self.n = n
        self.pin = [()] * n
        self.kind = ["r"] * n
        self.fun = [None] * n
        self.oracle = {}
        self.cost = self.calls = 0

    def gate(self, p, code=None):
        self.kind.append("a" if code is None else "b")
        if code is None:
            j = len(p)
            assert 1 <= j <= 12
            if j not in self.oracle:
                self.oracle[j] = rng.getrandbits(1 << j)
            code = self.oracle[j]
            self.calls += 1
            self.cost += j
        else:
            assert len(p) == 2
            self.cost += 1
        self.fun.append(code)
        self.pin.append(tuple(p))
        return len(self.pin)-1

    def ready(self):
        self.nodes = set(range(len(self.pin)))
        self.out = len(self.pin)-1
        self.dst = [[] for _ in self.pin]
        c = 0
        for v, ps in enumerate(self.pin):
            for u in ps:
                if u < 0:
                    c += 1
                else:
                    assert u < v
                    self.dst[u].append(v)
        assert all(self.dst[:-1])
        self.w = sum(max(0, len(ds)-1) for ds in self.dst)
        assert self.w+c == self.cost-self.calls-self.n+1
        return self

    def value(self, v, y, x):
        if v < self.n:
            return bit(x, v)
        return bit(self.fun[v], pack(y[u] if u >= 0 else -u-1 for u in self.pin[v]))

    def row(self, x):
        y = []
        for v in range(len(self.pin)):
            y.append(self.value(v, y, x))
        return y


def nets():
    for n in range(4, 9):
        for oracle in (True, False):
            c = Net(n)
            # All variables have fan-out three, with wide packs and a
            # chain of heads. Then a high-arity feedback-free output test.
            a = c.gate(range(n), None) if oracle else None
            if not oracle:
                a = 0
                for i in range(1, n):
                    a = c.gate([a, i], 6)
            b = c.gate([(i+1) % n for i in range(n)])
            d = c.gate([a, b] + list(reversed(range(n))))
            assert d == len(c.pin)-1
            c.ready()
            assert all(len(c.dst[i]) == 3 for i in range(n))
            yield c
        c = Net(n)
        # A terminal bank of fan-out two and extra wires into a single hub.
        p = [c.gate([i, (i+1) % n], 6) for i in range(n)]
        a = c.gate(p)
        b = c.gate(p[::-1])
        c.gate([a, b]+list(range(n)))
        yield c.ready()
    for _ in range(200):
        n = rng.randint(3, 7)
        c = Net(n)
        todo = set(range(n))
        for _ in range(rng.randrange(3, 14)):
            oracle = rng.randrange(3) == 0
            j = rng.randint(1, 8) if oracle else 2
            p = [rng.randrange(-2, len(c.pin)) for _ in range(j)]
            todo.difference_update(p)
            todo.add(c.gate(p, None if oracle else rng.randrange(16)))
        while len(todo) >= 2:
            p = rng.sample(sorted(todo), 2)
            todo.difference_update(p)
            todo.add(c.gate(p, rng.choice([6, 8, 14, None])))
        yield c.ready()


def local(c, H, b, rows, count, mode=0):
    D = H.copy() if mode != 2 else set()
    if mode == 1:
        for u in sorted(c.nodes-H, reverse=True):
            if len(c.dst[u]) == 1 and c.dst[u][0] in D:
                D.add(u)
    live = c.nodes-D
    dst = {u: [v for v in c.dst[u] if v in live] for u in live}
    if mode == 2:
        for u in H:
            dst[u] = []
    dist = {}
    for u in sorted(live, reverse=True):
        dist[u] = 0 if len(dst[u]) != 1 else 1+dist[dst[u][0]]
    freq = Counter(t % b for t in dist.values() if t)
    off = min(range(b), key=lambda t: freq[t])
    roots = {u for u in live if len(dst[u]) != 1 or len(c.dst[u]) > b
             or dist[u] % b == off}
    group = {}
    for u in sorted(live, reverse=True):
        group[u] = u if u in roots else group[dst[u][0]]
    private = defaultdict(list)
    for i in range(c.n):
        if i in live:
            private[group[i]].append(i)
    branches = {u for u in roots if len(dst[u]) >= 2}
    relays = {u for u in roots if len(dst[u]) == 1}
    large = {u for u in roots if len(c.dst[u]) > b}
    paid = branches | relays | large
    B = {u for u in branches if private[u]}
    S = sorted(u for u in B-large if len(dst[u]) == 2)
    for u in live-roots:
        t, v = 0, u
        while v not in roots:
            t += 1
            v = dst[v][0]
        assert t <= b and v == group[u]
    # Test a pooled loss and arbitrary selections of two-headed branches.
    cases = [({i for i in D-H if i < c.n}, set(), set())]
    free = {x for u in roots if u not in paid or len(private[u]) >= 2 for x in private[u]}
    stop = {group[i] for i in free} & paid
    assert len(free)-len(stop) == sum(max(0, len(private[u])-(u in paid)) for u in roots)
    cases.append((free, stop, set()))
    for _ in range(min(5, len(S))):
        U = set(rng.sample(S, rng.randint(1, len(S))))
        V = {group[w] for u in U for w in dst[u]} - U
        Y, Z = V & B, (V & paid)-B
        free = {private[u][0] for u in U | Y}
        assert len(free)-len(Y | Z) == len(U)-len(Z)
        cases.append((free, Y | Z, U))
        count["internal"] += int(any(group[w] in U for u in U for w in dst[u]))
    for free, stop, U in cases:
        if not free:
            continue
        fixed = rng.choice(range(len(rows))) & ~sum(1 << i for i in free)
        X = [x for x in range(len(rows)) if x & ~sum(1 << i for i in free) == fixed]
        keys = sorted(H | stop | {c.out})
        def trans(x):
            return tuple(rows[x][v] for v in keys)
        t = Counter(trans(x) for x in X).most_common(1)[0][0]
        # Freeze only outgoing signals. Compute every checked bit, including
        # at H. The output may be among the chosen ordinary heads.
        guesses = dict(zip(keys, t))
        y0 = None
        actual = []
        active = set(free)
        for v in range(len(c.pin)):
            if any(u in active and u not in guesses for u in c.pin[v]):
                active.add(v)
        assert all(v in roots or v in H or len(c.dst[v]) <= b for v in active)
        if mode == 1:
            # Count active named pins in the absorbed trees after contracting
            # unary paths, and check the forest arity bound.
            enter = sum(i < c.n for i in active & (D-H))
            merge = 0
            for v in D-H:
                a = [u for u in c.pin[v] if u in active and u not in guesses]
                enter += sum(u not in D for u in a)
                if len(a) >= 2:
                    merge += len(a)
            assert merge <= 2*enter
            count["merges"] += int(merge > 0)
        for u in (active & roots) - guesses.keys():
            assert u in U or not dst[u]
        for x in X:
            y = []
            test = []
            for v in range(len(c.pin)):
                z = c.value(v, y, x)
                if v in guesses:
                    test.append(z)
                y.append(guesses.get(v, z))
            if y0 is None:
                y0 = y
            assert all(y[v] == y0[v] for v in c.nodes-active)
            if tuple(test) == t:
                actual.append(x)
        assert actual == [x for x in X if trans(x) == t]
        assert len(actual) * (1 << len(keys)) >= len(X)
        assert len({rows[x][-1] for x in actual}) == 1
        count["fibers"] += 1
        count["mode"+str(mode)] += 1
        count["many"] += int(len(actual) > 1)


def chop(V, es, cutoff, weights):
    adj = {u: [] for u in V}
    for u, v in es:
        adj[u].append(v)
        adj[v].append(u)
    seen = set()
    parts = []
    for u in sorted(V):
        if u in seen:
            continue
        seen.add(u)
        post = [(u, None)]
        for v, p in post:
            for w in adj[v]:
                if w != p:
                    assert w not in seen
                    seen.add(w)
                    post.append((w, v))
        rem = {}
        for v, p in reversed(post):
            sect = {v}
            for w in adj[v]:
                if w != p:
                    sect.update(rem[w])
            if p is None or sum(weights[w] for w in sect) >= cutoff:
                parts.append(sect)
                sect = set()
            rem[v] = sect
    assert sum(map(len, parts)) == len(V)
    return parts


def local_menu():
    # Conditional expectations for cells of shared-slice tests. Reuse the
    # first oracle answer as an input to the second, and allow complements.
    sets = set()
    oracle = {3: 0x69, 4: 0xd1a8}
    for i, j, k, t in product(range(5), range(5), range(5), range(4)):
        X = []
        for x in bits(5):
            a = bit(oracle[3], pack([bit(x, i), bit(x, j), t & 1]))
            if bit(oracle[4], pack([a, bit(x, k), bit(t, 1), bit(x, i)])):
                X.append(x)
        for Y in (frozenset(X), frozenset(set(bits(5))-set(X))):
            if len(Y) >= 9:
                sets.add(Y)
    def mass(ys):
        return sum(1 << (32-len(X)+sum(x < len(ys) for x in X))
                   for X in sets for b in range(2)
                   if all(x >= len(ys) or ys[x] == b for x in X))
    ys = []
    assert 0 < mass(ys) < 1 << 32
    for _ in range(32):
        a, b = mass(ys+[0]), mass(ys+[1])
        assert a+b == 2*mass(ys)
        ys.append(int(b < a))
    assert mass(ys) == 0
    assert all({ys[i] for i in X} == {0, 1} for X in sets)
    # A finite stand-in for the disperser interface on disjoint supports.
    # No implementation of an asymptotic extractor is assumed in the probe.
    tested = 0
    w = 0
    for x in bits(6):
        w |= (comb(x.bit_count(), 2) & 1) << x
    for I in combinations(range(6), 3):
        m = sum(1 << i for i in I)
        X = [x for x in bits(6) if x & ~m == 0]
        Y = [x for x in bits(6) if x & m == 0]
        for a in combinations(X, 5):
            for b in combinations(Y, 5):
                assert len({bit(w, x ^ y) for x in a for y in b}) == 2
                tested += 1
    # Full rank on a tiny selector can defeat a one-pass image bound.
    images = {tuple(bit(x, i) ^ bit(x, i+1) for i in range(6)) for x in bits(7)}
    assert len(images) == 64
    # Repeatedly retaining arbitrarily wired roots can require factorially
    # many order-dependent pairings. A single OR can erase them all.
    pairs = set()
    for p in permutations(range(6)):
        pairs.add(tuple((i, p[i]) for i in range(6)))
    assert len(pairs) == factorial(6)
    print("local", len(sets), hex(pack(ys)), "product tests", tested, "chains", len(pairs))


def recursive_tape():
    def flat(state, tape, pos, steps):
        for _ in range(steps):
            a = tape[pos]
            tape[pos] = a ^ state ^ 1
            pos += 1 if a else -1
            state ^= a
        return state, tape, pos

    def rec(state, w, m):
        assert len(w) == 2*m+1
        if m == 1:
            a, x, p = flat(state, w, 1, 1)
            return a, x, p-1
        d = 0
        for _ in range(2):
            left = m//2+d
            state, sub, t = rec(state, w[left:left+m+1], m//2)
            w[left:left+m+1] = sub
            d += t
        return state, w, d
    t = 0
    for m in (1, 2, 4, 8, 16, 32, 64):
        for _ in range(160):
            a = rng.randrange(2)
            xs = [rng.randrange(2) for _ in range(2*m+1)]
            b, y, p = flat(a, xs.copy(), m, m)
            assert rec(a, xs.copy(), m) == (b, y, p-m)
            t += 1
    # A two-level hole, with inner variables different from outer variables.
    # Explicitly check a varying inner yes/no bit at every prefix.
    holes = 0
    for oracle in bits(4):
        for seed in bits(4):
            def table(i):
                return pack(bit(oracle, (i+j) % 4) ^ bit(seed, j) ^ bit(i, j % 3)
                            for j in range(4))
            def sat(k, pred):
                return any(pred(x) for x in bits(k))
            image = {table(i) for i in bits(3)}
            y = 0
            for j in range(3, -1, -1):
                ans = sat(4, lambda x: x >> j == y >> j and
                          not sat(3, lambda i: table(i) == x))
                if not ans:
                    y |= 1 << j
            assert y == min(set(bits(4))-image)
            holes += 1
    print("unroll", t, "nested SAT", holes)



def extra_nets():
    for n in range(4, 9):
        for price in range(3*n, 4*n+1):
            c = Net(n)
            p = list(range(n))
            for _ in range(price-n+1):
                a, b = rng.sample(p, 2)
                p.remove(a)
                p.append(c.gate([a, b], rng.choice([6, 8, 9, 14])))
            while len(p) > 1:
                a = p.pop()
                p.append(c.gate([a, p.pop()], 6))
            assert not c.calls and c.cost == price
            yield c.ready()
        c = Net(n)
        a = [c.gate([(i+j) % n for j in (0, 1, 3)]) for i in range(n)]
        c.gate(a)
        assert all(len(v) == 3 for v in c.ready().dst[:n])
        yield c
        # Taps to the same large destination, including a fork of depth two.
        c = Net(n)
        a = c.gate(list(range(n)))
        b = c.gate([a, 1], 6)
        d = c.gate([a, 3], 8)
        c.gate([b, d, b, d] + list(range(n)))
        yield c.ready()


def production(c, H, limit, stats):
    V = c.nodes-H
    live = {u: [v for v in c.dst[u] if v in V] for u in V}
    for _ in range(4):
        W = sum(max(0, len(live[u])-1) for u in V)
        sinks = {u for u in V if not live[u]}
        gates = {u for u in V if u >= c.n}
        paid = sum(1 if c.kind[u] == 'b' else len(c.pin[u]) for u in gates)
        assert paid >= W + len(V)-len(gates)-len(sinks)
        if not sinks:
            break
        stats["peels"] += 1
        V = V-sinks
        live = {u: [v for v in live[u] if v in V] for u in V}

    D = set(H)
    for u in sorted(c.nodes-H, reverse=True):
        if len(c.dst[u]) == 1 and c.dst[u][0] in D:
            D.add(u)
    V = c.nodes-D
    live = {u: [v for v in c.dst[u] if v in V] for u in V}
    J = {u for u in V if any(v in D for v in c.dst[u])}
    W = sum(max(0, len(live[u])-1) for u in V)
    assert W+len(J) <= c.w
    root = {}
    for u in sorted(V, reverse=True):
        root[u] = root[live[u][0]] if len(live[u]) == 1 else u
    B = {root[i] for i in V if i < c.n and len(live[root[i]]) >= 2}
    S = {u for u in B if len(live[u]) == 2}
    T = {u for u in V if len(live[u]) >= 2}-B
    sinks = {u for u in V if not live[u]}
    comp = {u: frozenset([u]) for u in V}

    def merge(nodes):
        w = frozenset().union(*(comp[u] for u in nodes))
        for v in w:
            comp[v] = w

    links, stars = [], {}
    for u in V:
        d = len(live[u])
        num = 2 if u in S else int(d == 1 or u in B)
        for v in live[u][:num]:
            links.append((u, v))
            merge([u, v])
        if d > num:
            stars[u] = [u]+live[u][num:]
    excess0 = sum(len(e)-3 for e in stars.values())
    gap = len(T)-len(S)
    assert W == 2*len(B)+gap+excess0 and len(stars) == len(B)+gap
    pos = set().union(*(w for w in set(comp.values())
                        if sum(u in w for u, v in links) > len(w)))
    heads = {root[v] for u in pos & S for v in live[u]} & T
    assert sum(u in pos for u, v in links)-len(pos) <= len(pos & S)-len(heads)
    # Unit component weights. Tiny test cutoffs force large and small sides.
    def small(u):
        return len(comp[u]) <= limit
    tree = []
    seen = {u: {u} for u in V}
    for a, b in links:
        if seen[a] != seen[b]:
            tree.append((a, b))
            w = seen[a] | seen[b]
            for v in w:
                seen[v] = w
    pieces = chop(V, tree, limit, dict.fromkeys(V, 1))
    ids = {u: i for i, w in enumerate(pieces) for u in w}
    cuts = sum(ids[u] != ids[v] for u, v in tree)
    omitted = sum(ids[u] != ids[v] for u, v in links)
    over = sum(u in pos for u, v in links)-len(pos)
    assert omitted <= 2*cuts+over and cuts*limit <= len(V)
    stats["split"] += int(omitted > cuts)
    shorten = full = 0
    debit = Counter()
    for u, e in stars.items():
        while len(e) > 3 and any(small(v) for v in e):
            i = next(i for i, v in enumerate(e) if small(v))
            w = e.pop(i)
            k = next((j for j, v in enumerate(e) if not small(v)), 0)
            debit[w] += 1
            merge([w, e[k]])
            shorten += 1
    for u, e in list(stars.items()):
        if len(e) == 3 and sum(not small(v) for v in e) <= 1:
            debit[e[0]] += 2
            merge(e)
            del stars[u]
            full += 1
    smalls = {w for w in set(comp.values()) if len(w) <= limit}
    big = set(comp.values())-smalls
    assert all(sum(small(v) for v in e) <= (len(e) == 3) for e in stars.values())
    credit = 0
    for w in set(comp.values()):
        d = len(T & w)+len(sinks & w)-len(S & w)-sum(debit[v] for v in w)
        assert d <= 1
        if w in big or w & sinks:
            continue
        inc = [u for u, e in stars.items() if any(v in w for v in e)]
        if d > 0 and len(inc) <= 1:
            assert len(inc) == len(T & w) == 1 and not (w & B)
            assert not any(i < c.n for i in w)
        if len(inc) == 1 and not (w & sinks) and not any(i < c.n for i in w):
            credit += 1
            assert inc[0] in w and all(i in w or i in H or i < 0 for v in w for i in c.pin[v])
            stats["fixed"] += 1
        stats["flex"] += int(len(inc) >= 2)
        credit += int(len(inc) >= 2)
    assert credit >= gap-shorten-2*full-len(big)
    for y in (Q(1, 4), Q(3, 8), Q(1, 2), Q(5, 8), Q(3, 4)):
        A = 1-y*y
        g = min(A/2, 2*y*(1-y))
        charged = sum(1-y**(len(e)-1) for e in stars.values())-credit*g
        assert charged <= len(B)*A+(gap+excess0)*(A-g)+len(big)*g
    assert gap + len(sinks) - 2*full-shorten <= len(smalls)+len(big)
    stats["full"] += full
    stats["short"] += shorten
    stats["triple"] += sum(len(e) == 3 for e in stars.values())
    stats["big"] += len(big)
    return D, list(set(comp.values())), stars


def directed(c, rows, L, stats):
    R = c.nodes-L
    outgoing = [{u for u in side if any(v not in side for v in c.dst[u])}
                | (side & {c.out}) for side in (L, R)]
    mask = sum(1 << i for i in L if i < c.n)
    joint = defaultdict(set)
    side_sizes = []
    for j, side in enumerate((mask, (1 << c.n)-1-mask)):
        groups = defaultdict(list)
        for x, y in enumerate(rows):
            groups[x & ~side, tuple(y[i] for i in sorted(outgoing[j]))].append(x)
        assert len(groups) <= 1 << (c.n-side.bit_count()+len(outgoing[j]))
        size = {}
        for group in groups.values():
            assert len({tuple(rows[x][i] for i in sorted(outgoing[1-j])) for x in group}) == 1
            for x in group:
                size[x] = len(group)
        side_sizes.append(size)
    for x, y in enumerate(rows):
        joint[tuple(y[i] for i in sorted(set.union(*outgoing)))].add(x)
    for g in joint.values():
        a, b = {x & mask for x in g}, {x & ~mask for x in g}
        assert {x ^ y for x in a for y in b} == g
        assert all((side_sizes[0][x], side_sizes[1][x]) == (len(a), len(b)) for x in g)
        assert len({rows[x][-1] for x in g}) == 1
        stats["two"] += min(len(a), len(b)) >= 2
    stats["cuts"] += 1


def binary_and_reach(c, rows, stats):
    free = set(sorted(range(c.n), key=lambda i: len(c.dst[i]))[:2])
    active, kept, supply, charge = set(free), [], sum(len(c.dst[i]) for i in free), 0
    for u in range(c.n, c.out+1):
        a = sum(i in active for i in c.pin[u])
        if a:
            active.add(u)
            supply += max(0, len(c.dst[u])-1)
            if a >= 2:
                kept.append(u)
                charge += a
    assert charge <= 2*supply
    # Compare the truth table of each restricted gate to a constant, unary
    # literal or a surviving gate with the original background restored.
    x0 = rng.randrange(len(rows))
    mask = sum(1 << i for i in free)
    for x in bits(c.n):
        if (x ^ x0) & ~mask:
            continue
        y = rows[x0].copy()
        for i in free:
            y[i] = bit(x, i)
        for u in sorted(active-free):
            if u not in kept:
                (v,) = [i for i in c.pin[u] if i in active]
                w = rows[x0].copy()
                w[v] = 1-y[v]
                a = c.value(u, w, 0)
                w[v] ^= 1
                b = c.value(u, w, 0)
                y[u] = b
                stats["unary"] += (a != b)
            else:
                y[u] = c.value(u, y, x)
        assert y == rows[x]


def all_nets():
    stats = Counter()
    for c in list(nets()) + list(extra_nets()):
        rows = [c.row(x) for x in bits(c.n)]
        stats["nets"] += 1
        binary_and_reach(c, rows, stats)
        for k in (2, 4, 7, 11):
            H = {u for u in c.nodes if len(c.dst[u])+len(c.pin[u]) > k} | {c.out}
            local(c, H, 2, rows, stats, 1)
            local(c, {u for u in c.nodes if len(c.dst[u]) > k}, 2, rows, stats, 2)
            for t in (1, 2, 4):
                D, parts, stars = production(c, H, t, stats)
                L = D.copy()
                for w in parts:
                    if len(w) > t and rng.randrange(2):
                        L.update(w)
                for w in parts:
                    if len(w) <= t:
                        wishes = []
                        for e in stars.values():
                            if any(i in w for i in e):
                                v = [i in L for i in e if i not in w]
                                if all(v) or not any(v):
                                    wishes.append(v[0])
                        if sum(wishes)*2+rng.randrange(2) > len(wishes):
                            L.update(w)
                directed(c, rows, L, stats)
    assert min(stats.values()) > 0 and stats["flex"] > 0
    print("mixed", dict(stats))
    linear, canal = [], []
    for f in range(16):
        if all(any(bit(f, i) != bit(f, i ^ j) for i in range(4)) for j in (1, 2)):
            if all(bit(f, i) == (bit(f, 0) ^ (i.bit_count() % 2)) for i in range(4)):
                linear.append(f)
            else:
                assert any(len({bit(f, i) for i in range(4) if i & 1 == a}) == 1 for a in (0, 1))
                canal.append(f)
    assert linear == [6, 9] and len(canal) == 8
    # Parity of four pins survives every single pin fixing with three essential inputs.
    for i, j, b in product(range(4), range(4), range(2)):
        if i != j:
            assert all((x.bit_count() ^ (x ^ (1 << j)).bit_count()) & 1
                       for x in bits(4) if bit(x, i) == b)


def bernstein(coef, a, b):
    # Lower bounds throughout an interval, not only at a mesh.
    n = len(coef)-1
    z = [sum(coef[j]*comb(j, i)*a**(j-i)*(b-a)**i for j in range(i, n+1))
         for i in range(n+1)]
    return [sum(z[j]*Q(comb(i, j), comb(n, j)) for j in range(i+1)) for i in range(n+1)]


def price_proofs():
    q, s, h = Q(1, 4), Q(1, 3), Q(1, 2)
    for a, b, num in [(q, s, [0, 1, -2, 0, 1]), (s, h, [0, 1, -4, 10, -13, 6])]:
        den = [0, 0, 4, -8, 4, 0]
        assert min(bernstein(num, a, b)) > 0
        assert min(bernstein([x-y for x, y in zip(den, num)], a, b)) > 0
    # 2(1-x)^4 + (1+(1-x)^2)x^2 - (31/25)(1-x)^2
    coeff = [Q(19, 25), Q(-138, 25), Q(319, 25), -10, 3]
    assert min(bernstein(coeff, q, s)) > 0
    tests = 0
    for j in range(30, 61):
        x = Q(j, 120)
        r = 1-x
        p = max(0, 3*x-1)
        lam = (x-2*x*x+x**4+2*x*x*r*r*p)/(4*x*x*r*r)
        scores = {}
        ll, rr = Q(0), Q(0)
        for a in bits(4):
            m = x**a.bit_count()*r**(4-a.bit_count())
            wishes = [a & 3, a >> 2]
            l, z = wishes.count(3), wishes.count(0)
            w = (1-p if z else 1) if l else (0 if z else lam)
            scores[a] = w
            ll += m*l*w
            rr += m*z*(1-w)
        assert sum(x**a.bit_count()*r**(4-a.bit_count())*v for a, v in scores.items()) == x
        assert all(0 <= scores[a] <= scores[a | (1 << i)] <= 1
                   for i in range(4) for a in bits(4))
        for y, actual in [(x, ll), (r, rr)]:
            g = min((1-y*y)/2, 2*y*(1-y))
            assert actual/y-2*y*y >= g
            assert 2*y-2*y*y >= g and 1-y*y >= 2*g
            for a in range(1, 41):
                assert y*y*(1-y**a) <= a*(1-y*y-g)
                tests += 1
    # Golden root isolated, and minimum tested in Q[sqrt(5)] via t^2=1-t.
    def mul(u, v):
        a, b = u
        c, d = v
        return (a*c+b*d, a*d+b*c-b*d)
    assert mul((2, 1), (1, -1)) == (1, 0)
    assert mul((2, 1), mul((1, -1), (1, -1))) == (1, -1)
    assert all((a*a+a-1)*sign > 0 for a, sign in
               [(Q(618033, 10**6), -1), (Q(618034, 10**6), 1)])
    # Scalar LP, directed independent and post-contraction balances.
    for i in range(1, 40):
        x = Q(i, 40)
        for j in range(2, 20):
            assert 1-x**(j-1) <= 1-x*x+(j-3)*x*(1-x)
            assert 1-x**j-(1-x)**j <= j*x*(1-x)
        for u in [Q(0), Q(1, 5), Q(1, 2)]:
            assert u*(1-x)+(1-x*x) == (1+u)*(1-x*x)-u*x*(1-x)
    assert (3+h)**2/12 == Q(49, 48)
    # Every possible directed cut on complete triples, compare 3-way refinement.
    families = 0
    for n in range(4, 10):
        es = [(a, b, c) for a, b, c in permutations(range(n), 3) if b < c]
        for a in range(n+1):
            for b in range(n-a+1):
                colors = [0]*a+[1]*b+[2]*(n-a-b)
                cnt = Counter(colors[i] for i, j, k in es if not colors[i] == colors[j] == colors[k])
                for t, m in enumerate((a, b, n-a-b)):
                    assert cnt[t] == m*(comb(n-1, 2)-comb(max(0, m-1), 2))
                families += 1
    print("prices", tests, "tail bounds", families, "directed partitions, Bernstein OK")


def history(h, f):
    # Leaves in pairs encode 0 through 2^h inclusive. Pad to a full tree.
    height = h+2
    leaf = 1 << height
    def label(i):
        v = (i-leaf)//2
        return v % (1 << h) if i & 1 else v >> h
    def value(v, w):
        return v*(1 << h)+w
    done = {}
    def visit(i):
        if i >= leaf:
            done[i] = label(i)
            return None
        t = visit(2*i) or visit(2*i+1)
        if t:
            return t
        y = value(done[2*i], done[2*i+1])
        if y not in f:
            return i
        done[i] = f.index(y)
        return None
    stop = visit(1)
    assert stop
    def frontier(i):
        res = [i*2, i*2+1]
        while i > 1:
            if i & 1:
                res.append(i-1)
            i //= 2
        return res
    def verify(i, roots):
        pieces = frontier(i)
        assert len(roots) == len(pieces)
        def descend(p, v):
            if p >= leaf:
                return label(p) == v
            k = f[v]
            return (not any(f[j] == k for j in range(v)) and
                    descend(2*p, k >> h) and descend(2*p+1, k % (1 << h)))
        return (value(*roots[:2]) not in f and
                all(descend(p, v) for p, v in zip(pieces, roots)))
    assert set(frontier(stop)) <= done.keys()
    cert = tuple(done[i] for i in frontier(stop))
    assert verify(stop, cert)
    assert value(*cert[:2]) not in f
    if h <= 2:
        # Exhaust all claimed stopping nodes and all frontier assignments.
        winners = [(i, z) for i in range(1, leaf)
                   for z in product(bits(h), repeat=len(frontier(i))) if verify(i, z)]
        assert winners == [(stop, cert)]
    return len(done), stop


def rates_and_histories():
    examples = [history(1, f) for f in product(bits(2), repeat=2)]
    examples += [history(2, f) for f in [(0, 1, 2, 3), (0, 0, 1, 4), (0, 4, 2, 1)]]
    for _ in range(160):
        f = list(range(16))
        rng.shuffle(f)
        examples.append(history(4, f))
    level = [i for j in range(8) for i in (0, j)]
    deep = []
    while len(level) > 1:
        pairs = [16*a+b for a, b in zip(level[::2], level[1::2])]
        deep.extend(v for v in pairs if v not in deep)
        level = [deep.index(v) for v in pairs]
    examples.append(history(4, deep+[255]*(16-len(deep))))
    assert max(n for n, _ in examples) > 20
    # Independent existential bit tests splice holes into a present word.
    f = [0, 3]
    holes = set(bits(2))-set(f)
    assert pack(int(any(bit(t, j) for t in holes)) for j in range(2)) in f
    ok = bad = 0
    for d, R in product((1, 2, 3), (1, 2, 3, 4)):
        for K in range(1, 40):
            # Joint inequalities on the same tuple. No separate maximization of B1, B2.
            tuples = [(a, b, K) for a in range(4*R+1, 4*R+7)
                      for b in range(d*a-2, d*a+5)]
            succ = [(a, b, k) for a, b, k in tuples if d*a < b and d*b < 4*k]
            ok += len(succ)
            bad += len(tuples)-len(succ)
            assert bool(succ) == (d*(d*(4*R+1)+1) < 4*K)
            if K > d*d*R:
                a = Q(R)+Q(1, 32)
                b = d*a+Q(1, 32)
                assert R < a and d*a < b and d*b < K
                n = 1024
                T1, T2 = 1 << int(a*n), 1 << int(b*n)
                assert (1 << (R*n))*n**2 < T1 and T1**d*n**2 < T2 and T2**d*n**2 < 1 << (K*n)
                assert R*n*lg(n)+1 <= lg(T1)*lg(lg(T1))
            if K > d*R:
                assert d*(Q(R)+Q(1, 8)) < K
        k = R
        assert d*(k+1)-k == (d-1)*k+d
        assert max(k+2, d*d*(k-1))-k == max(2, (d*d-1)*k-d*d)
    assert min(ok, bad) > 100
    print("histories", len(examples), "largest visited", max(x for x, _ in examples),
          "joint scales pass/fail", ok, bad)

def storage():
    # Exhaustive search on a tiny slice. A fixed suffix can touch *all*
    # literal prefixes. XOR-translated prefix banks repair every target.
    n, j = 2, 4
    def addr(p, t, x):
        return (p << n) | (x ^ t)
    tests = blocked = 0
    for bad in combinations(range(16), 4):
        bad = set(bad)
        if all(any(addr(p, 0, x) in bad for x in bits(n)) for p in bits(2)):
            blocked += 1
        opts = [(p, t) for p in bits(2) for t in bits(n)]
        a, b = next((a, b) for a, b in combinations(opts, 2) if a[0] != b[0] and
                    all(addr(*a, x) not in bad or addr(*b, x) not in bad for x in bits(n)))
        for target in bits(4):
            tab = {i: bit(0x96cd, i) for i in bad}
            for x in bits(n):
                i, l = addr(*a, x), addr(*b, x)
                if i in tab:
                    i, l = l, i
                assert i not in tab
                tab[i] = bit(target, x) ^ tab.setdefault(l, 0)
            out = pack(tab[addr(*a, x)] ^ tab[addr(*b, x)] for x in bits(n))
            assert out == target and all(tab[i] == bit(0x96cd, i) for i in bad)
            tests += 1
    assert blocked == 256
    # Every arbitrary two-cube storage option can be blocked by five cells.
    cubes = []
    for i, l in combinations(range(4), 2):
        for base in bits(4):
            if bit(base, i) == bit(base, l) == 0:
                cubes.append({base, base+(1 << i), base+(1 << l), base+(1 << i)+(1 << l)})
    hit = next(k for k in range(1, 7) if any(all(set(b) & c for c in cubes)
                                            for b in combinations(range(16), k)))
    assert hit == 5
    print("repairs", tests, "prefix hits", blocked, "cube threshold", hit)


def barriers():
    # A disjoint block adversary for literal prefixes. Each candidate loses
    # on just its assigned block or on additional blocks.
    trials = 0
    for _ in range(150):
        n, j, l = 6, 12, 3
        rows = [rng.getrandbits(1 << n) for _ in bits(j-n)]
        answer = 0
        m = 1 << (n-l)
        for i in range(m):
            projections = {(r >> (i << l)) & 255 for r in rows[i::m]}
            v = min(set(bits(8))-projections)
            answer |= v << (i << l)
        assert answer not in rows
        trials += 1
    # A toy all-completions obstruction. Freeze every short slice and
    # hit the only surviving large query in at least one row per circuit.
    # This one uses the projection subclass for an exhaustive completion check.
    hit = [0, 3, 5, 9, 14]
    possible = set()
    for w in bits(11):
        tab = dict.fromkeys(hit, 0)
        tab.update(zip(sorted(set(range(16))-set(hit)), (bit(w, i) for i in range(11))))
        for i, j in permutations(range(4), 2):
            for x in bits(4):
                if bit(x, i) or bit(x, j):
                    continue
                possible.add(pack(tab[x | bit(y, 0) << i | bit(y, 1) << j] for y in bits(2)))
    assert 15 not in possible
    print("literal diagonals", trials, "projection words", len(possible))



def parity(x):
    return x.bit_count() & 1


def combine(rows, x):
    a = 0
    for i, row in enumerate(rows):
        if bit(x, i):
            a ^= row
    return a


def basis(rows, first=True):
    piv = {}
    for u in rows:
        while u:
            p = (u & -u) if first else 1 << (u.bit_length()-1)
            if p not in piv:
                piv[p] = u
                break
            u ^= piv[p]
    return list(piv.values())


def span(rows):
    s = {0}
    for a in rows:
        s |= {v ^ a for v in s}
    return s


def group(n):
    # F4 on pairs, nonzero 1, w, w^2 are binary 01, 10, 11.
    for t in bits(n-1):
        for r in product(range(3), repeat=n):
            yield tuple((1, 2, 3)[(r[0]+sum(bit(i, j)*r[j+1] for j in range(n-1))+k) % 3]
                        << (2*(i ^ t)) for i in bits(n-1) for k in (0, 1))


def group_tests():
    gs = list(group(2))
    assert len(set(gs)) == 18
    assert all(tuple(combine(a, r) for r in b) in gs for a in gs for b in gs)
    spaces = {frozenset(span(v)) for k in range(5) for v in combinations(range(1, 16), k)}
    assert len(spaces) == 67
    count = eq = 0
    for U in spaces:
        orbit = [frozenset(combine(g, x) for x in U) for g in gs]
        if len(U) not in (1, 16):
            assert len(set(orbit)) > 1
        for V in spaces:
            tot = sum(lg(len(L & V)) for L in orbit)
            assert 4*tot <= len(gs)*lg(len(U))*lg(len(V))
            count += 1
            eq += int(4*tot == len(gs)*lg(len(U))*lg(len(V)) and
                      1 < len(U) < 16 and 1 < len(V) < 16)
    print("group", len(gs), "subspace pairs", count, "interior equalities", eq)


class System:
    def __init__(self):
        self.piv = {}
        self.all = []

    def add(self, row, y):
        self.all.append((row, y))
        while row:
            p = row & -row
            if p not in self.piv:
                self.piv[p] = row, y
                return
            w, z = self.piv[p]
            row, y = row ^ w, y ^ z
        assert not y

    def solve(self, seed=0):
        x = seed
        for p in sorted(self.piv, reverse=True):
            row, y = self.piv[p]
            if parity(x & row) != y:
                x ^= p
        assert all(parity(x & w) == v for w, v in self.all)
        return x


def repair(system, n, offsets, forms, bias, stats):
    m = 1 << n
    full = (1 << m)-1
    old = [r for r, b in system.all]
    masks = [full << i for i in offsets]
    def extract(z):
        return sum(((z >> i) & full) << (j*m) for j, i in enumerate(offsets))
    echelon = basis(map(extract, old))
    assert len(echelon) <= len(system.piv)
    candidates = set(bits(m))
    coding = [0]*m
    remaining = []
    dims = []
    for j, off in enumerate(offsets):
        block = [((v >> (j*m)) & full) for v in echelon if v & ((1 << (j*m))-1) == 0]
        block = basis(block)
        dims.append(len(block))
        if len(block) <= m//2 and len(remaining) < 3*n:
            remaining.append((off, len(block)))
    assert sum(dims) == len(echelon)
    assert len(remaining) == 3*n
    # Discarding bad banks could change the filtration. The pivot counts on
    # retained banks could increase. Process *all* positions, skip coding on
    # bad banks and still impose their zero-code equality.
    chosen = {off for off, _ in remaining}
    stats["bad"] += sum(d > m//2 for d in dims)
    prefix = 0
    for j, off in enumerate(offsets):
        if len(candidates) == 1:
            break
        prefix |= masks[j]
        checks = sorted(basis([v & prefix for v in old]), key=lambda a: a & -a)
        def survive(code):
            def feasible(x):
                v = combine(forms, x) ^ combine(coding, x) ^ (combine(code, x) << off)
                v &= prefix
                for w in checks:
                    if v & (w & -w):
                        v ^= w
                return not v
            return {x for x in candidates if feasible(x)}
        zero = (0,)*m
        a = survive(zero)
        if off not in chosen:
            candidates = a
            continue
        W = span(basis([(v >> (m*j)) & full for v in echelon if v & ((1 << (m*j))-1) == 0]))
        r = lg(len(candidates))
        g = min(group(n), key=lambda f: sum(combine(f, x) in W for x in candidates))
        b = survive(g)
        assert all(combine(g, x) in W for x in a & b)
        assert m*lg(len(a & b)) <= r*dims[j]
        stats["partial"] += int(1 < min(len(a), len(b)) < len(candidates))
        stats["interference"] += int(bool(dims[j]))
        if len(a) < len(b):
            candidates = a
            stats["omit"] += 1
        else:
            candidates = b
            coding = [v ^ (z << off) for v, z in zip(coding, g)]
            stats["include"] += 1
        assert 4*lg(len(candidates)) <= 3*r
    assert candidates == {0}
    before = len(system.piv)
    for j in range(m):
        system.add(forms[j] ^ coding[j], bit(bias, j))
    assert len(system.piv)-before == m
    for _ in range(3):
        z = system.solve(rng.getrandbits(offsets[-1]+m))
        assert pack(parity(v & z) for v in coding) == bias ^ pack(parity(v & z) for v in forms)
    stats["repairs"] += 1
    return coding


def trials():
    stats = Counter()
    for n in (2, 3):
        m = 1 << n
        for trial in range(30):
            sys0 = System()
            offs = [m*i for i in range(3*n+5)]
            size = m*len(offs)
            seed = rng.getrandbits(size)
            for i in range(m):
                w = 1 << i
                sys0.add(w, parity(seed & w))
            for i in range(m//2):
                w = (1 << (m+i)) | (1 << (2*m+i))
                sys0.add(w, parity(seed & w))
            forms = [(1 << (m+i) if i % 2 else 0) ^ (rng.getrandbits(size-3*m) << (3*m))
                     for i in range(m)]
            repair(sys0, n, offs, forms, rng.randrange(1 << m), stats)
    assert stats["partial"] and stats["omit"] and stats["interference"]
    # Full adaptive replay. Use integer 2^j+x for a cell of length j.
    eqs = System()
    def cell(j, x):
        assert 0 <= x < 1 << j
        return 1 << ((1 << j) + x)
    prior = []
    all_reads = []
    short = choices = 0
    for i, (n, t, j) in enumerate([(3, 6, 10), (2, 7, 8), (3, 8, 11), (2, 9, 9)]):
        if prior:
            short += j < prior[-1][1]
        m = 1 << n
        def program(x, read, i=i, n=n, j=j, t=t):
            left = read(cell(t, x) ^ cell(j, x+8))
            if i:
                w = prior[i-1][2][(x+left) % len(prior[i-1][2])]
                assert w
                # Read the actual addresses of the preceding decoder, adaptively.
                last = 0
                while w:
                    last ^= read(w & -w)
                    w ^= w & -w
                left ^= last
            second = read(cell(j, 16+x+(left << n)) ^ cell(j+1, 7+x))
            form = cell(j, x) ^ cell(j, 32+x+(second << n)) ^ cell(12, 2*x+left)
            if x == 0:
                return 0, 1
            return form, left ^ second ^ bit(x, 0)
        witness = eqs.solve(rng.getrandbits(1 << 13))
        record = []
        def read(w):
            ans = parity(w & witness)
            eqs.add(w, ans)
            record.append((w, ans))
            return ans
        answer = [program(x, read) for x in bits(n)]
        choices += len(set(b for _, b in answer)) > 1
        forms, bias = zip(*answer)
        offsets = list(range(1 << j, 2 << j, m))
        coding = repair(eqs, n, offsets, forms, pack(bias), stats)
        assert any(coding)
        prior.append((program, j, coding, record))
        # Seal exactly the lengths below the stage after choosing a solution.
        choice = eqs.solve()
        for q in range(2 if not i else 1 << (t-1), 1 << t):
            eqs.add(1 << q, bit(choice, q))
        witness = eqs.solve(rng.getrandbits(1 << 13))
        for p, k, code, log in prior:
            reads = []
            def replay(w):
                reads.append((w, parity(w & witness)))
                return reads[-1][1]
            for x, mask in enumerate(code):
                f, b = p(x, replay)
                assert parity(f & witness) ^ b == parity(mask & witness)
            assert reads == log
            all_reads.append(len(reads))
    assert choices >= 2 and short == 2 and len(all_reads) == 10
    assert sum(len(log) for p, j, c, log in prior) > 2*sum(len(c) for p, j, c, log in prior)
    print("affine", dict(stats), "replays", len(all_reads), "reads", sum(all_reads), "decreases", short)



def correlated_triples():
    # Two flexible groups may depend on the same large pieces. Sum over
    # all large-piece assignments, all tie outcomes and all producer choices.
    def law(e, colors, x):
        a, b, c, d = e
        if a == b or c == d:
            return Q(colors[a if a == b else c])
        common = set(e[:2]) & set(e[2:])
        if common:
            return Q(colors[min(common)])
        u, v = colors[a]+colors[b], colors[c]+colors[d]
        r = 1-x
        p = max(0, 3*x-1)
        if u+v == 2:
            if u != 1:
                return 1-p
            return (x-2*x*x+x**4+2*x*x*r*r*p)/(4*x*x*r*r)
        return Q(int(u+v > 2))
    count = 0
    families = list(product([(0, 0, 2, 3), (0, 1, 1, 2), (0, 1, 2, 3)],
                            [(0, 1, 3, 2), (0, 2, 1, 3), (0, 1, 1, 0)]))
    for x in [Q(1, 4), Q(3, 10), Q(1, 3), Q(19, 50), Q(1, 2)]:
        for a, b in families:
            dist = {}
            for colors in product([0, 1], repeat=4):
                p, q = (law(e, colors, x) for e in (a, b))
                base = x**sum(colors)*(1-x)**(4-sum(colors))
                for i, j in product([0, 1], repeat=2):
                    dist[colors+(i, j)] = base*(p if i else 1-p)*(q if j else 1-q)
            assert sum(dist.values()) == 1 and min(dist.values()) >= 0
            for side, y in [(1, x), (0, 1-x)]:
                assert all(sum(p for z, p in dist.items() if z[i] == side) == y for i in range(6))
                for e, endpoint in [(a, 4), (b, 5)]:
                    for i, j in product(range(3), repeat=2):
                        es = [(endpoint,)+e[:2], (endpoint,)+e[2:]]
                        sends = sum(p*sum(z[t[k]] == side and any(z[l] != side for l in t)
                                          for t, k in zip(es, (i, j))) for z, p in dist.items())
                        assert sends/y <= 2*(1-y*y)-min((1-y*y)/2, 2*y*(1-y))
                        count += 1
                # Additional overlapping all-on-side requirements.
                for l in range(2, 7):
                    assert sum(p for z, p in dist.items() if all(v == side for v in z[-l:])) >= y**l
    print("biased send tests", count)


def scale_audit():
    # Compare actual asymptotic schedules at several large finite scales.
    count = 0
    for p in (16, 32, 64, 256, 1024):
        n = 1 << p
        for k in (1, 2, 3, 7):
            t = (k+1)*n-p+2*lg(lg(p))
            j = t+n-lg(p)
            # Relative to 2^t, no need to construct a doubly exponential integer.
            occ = Q((1 << ((k+1)*n-t))*lg(p), t)
            cover = Q(lg(n+2), 1 << (t+n+2-j))
            assert occ < cover and t-n > lg(6*n) and j >= t
            for rho, a in ((0, 3), (k-1, 0), (Q(2*k-1, 2), 1)):
                tr = int((1+rho)*n)+(a+1)*p+6
                assert tr-n >= lg(64*n)
                assert Q(lg(p)*n**a, 1 << ((a+1)*p+6)) < Q(1, 8)
                count += 1
    # Peeling and reachability power estimates at finite integer exponents.
    for p in (40, 80, 120):
        n = 1 << p
        leaves = 1 << (3*p//2)
        # A binary tree of read-many raw leaves with oracle gates of arity two.
        assert leaves*p*p <= n*n and leaves > n*p
        assert ((p+5)*leaves+n-1)//n < n//p
        for layers in (1, 3, 9, 23):
            assert Q(3, 5)+Q(layers+2, 40*(layers+2)) < Q(9, 10)
            # Exact number of reached nodes in a full branching cone.
            b = 5
            active = 1
            total = 0
            for i in range(layers+1):
                total += active
                active *= b
            assert (b-1)*total == b**(layers+1)-1
    # Exact union-bound and netlist counts for the robust storage obstruction.
    for n in [16, 24, 40, 64]:
        N = 1 << n
        h = 4*n*lg(n)
        assert 32*h < N
        # (1-p/2)^a <= 2^-floor(ap/2), from 1-z <= 2^-z
        assert ((N-2*h)*16*h)//N > 3*h+1
        assert 2*h < N
    print("schedule tests", count)


def nondeterministic_freezing():
    # Oracle SAT questions with repeated and negated occurrences. Force one
    # accepting witness when possible, including after an earlier no answer.
    paths = [((0, 1), (1, 0)), ((1, 1), (2, 1)), ((3, 0), (4, 0)), ((0, 1), (0, 0))]
    queries = [tuple(paths[i] for i in range(4) if bit(k, i)) for k in range(1, 16)]
    yes = no = mixed = 0
    def accepts(path, word):
        return all(bit(word, i) == b for i, b in path)
    for triple in product(queries, repeat=3):
        allowed = set(bits(5))
        forced = []
        for q in triple:
            choices = [p for p in q if any(accepts(p, w) for w in allowed)]
            forced.append(bool(choices))
            if choices:
                allowed = {w for w in allowed if accepts(choices[0], w)}
                yes += 1
            else:
                no += 1
        assert allowed
        assert all([any(accepts(p, w) for p in q) for q in triple] == forced for w in allowed)
        mixed += len(set(forced)) > 1
    assert yes and no and mixed
    # Never trust an advice bit without checking the actual witness.
    checked = 0
    for table in bits(8):
        for correct in range(4):
            found = False
            for guess in range(4):
                y = 0
                for j in (2, 1, 0):
                    ans = (any(bit(table, z) for z in bits(3) if (z >> j) == (y >> j))
                           if guess == correct else bool(bit(guess, j % 2)))
                    if not ans:
                        y |= 1 << j
                found |= bool(bit(table, y))
            assert found == bool(table)
            checked += 1
    print("nondeterministic commitments", yes, no, mixed, "advice", checked)


if __name__ == "__main__":
    graph_checks()
    all_nets()
    local_menu()
    price_proofs()
    correlated_triples()
    recursive_tape()
    rates_and_histories()
    storage()
    barriers()
    group_tests()
    trials()
    scale_audit()
    nondeterministic_freezing()
