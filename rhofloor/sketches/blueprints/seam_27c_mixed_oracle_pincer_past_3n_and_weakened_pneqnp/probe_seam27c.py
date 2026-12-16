"""Exact finite checks for Seam 27C. Run as in SEAM_REPORT.md."""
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
rng = random.Random(2703)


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
        self.fun = [None] * n
        self.oracle = {}
        self.cost = self.calls = 0

    def gate(self, p, code=None):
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


def join_tree(V, live, preferred):
    # Actual f=1 edges, then both occurrences of each preferred source,
    # then extend. First pass preserves all requested endpoint connections.
    parent = {u: u for u in V}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    es = []
    order = sorted(V, key=lambda v: (len(live[v]) != 1, v not in preferred, v))
    for u in order:
        for v in live[u]:
            a, b = find(u), find(v)
            if a != b:
                parent[b] = a
                es.append((u, v))
    assert len(es) == len(V)-len({find(u) for u in V})
    return es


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


def order_checks(c, H, rows, k, count):
    # Absorb only original fan-out-one cones. The induced graph can contain sinks.
    D = H.copy()
    for u in sorted(c.nodes-H, reverse=True):
        if len(c.dst[u]) == 1 and c.dst[u][0] in D:
            D.add(u)
    V = c.nodes-D
    live = {u: [v for v in c.dst[u] if v in V] for u in V}
    border = {u for u in V if any(v in D for v in c.dst[u])}
    assert all(len(c.dst[u]) >= 2 for u in border)
    W = sum(max(0, len(live[u])-1) for u in V)
    assert W+len(border) <= c.w
    head = {}
    for u in sorted(V, reverse=True):
        head[u] = head[live[u][0]] if len(live[u]) == 1 else u
    B = {head[i] for i in V if i < c.n and len(live[head[i]]) >= 2}
    S = {u for u in B if len(live[u]) == 2}
    T = {u for u in V if len(live[u]) >= 2 and u not in B}
    # The witness to a possible cyclic excess is a set of S sharing these T heads.
    endset = {u: {head[v] for v in live[u]} & T for u in S}
    maxgap = max(len(U) - len(set().union(*(endset[u] for u in U)))
                 for j in range(len(S)+1) for U in combinations(S, j))
    assert maxgap >= len(S)-len(T)
    assert W >= 2*len(B)-maxgap
    pref = [(u, v) for u in V if len(live[u]) == 1 or u in S for v in live[u]]
    adj = {u: set() for u in V}
    for u, v in pref:
        adj[u].add(v)
        adj[v].add(u)
    seen = set()
    over = 0
    for u in V:
        if u not in seen:
            todo = [u]
            seen.add(u)
            for v in todo:
                for w in adj[v]-seen:
                    todo.append(w)
                    seen.add(w)
            over += max(0, sum(a in todo for a, _ in pref)-len(todo))
    assert over <= maxgap
    forest = join_tree(V, live, S)
    weights = {u: 1+len(c.pin[u])+len(c.dst[u]) for u in V}
    cutoff = 3*k
    parts = chop(V, forest, cutoff, weights)
    for vs in parts:
        assert sum(weights[u] for u in vs) <= (k+1)*(cutoff+1)
    gid = {u: i for i, vs in enumerate(parts) for u in vs}
    cuts = sum(gid[u] != gid[v] for u, v in forest)
    assert cuts*cutoff <= sum(weights.values())
    rank = {u: len({gid[u]} | {gid[v] for v in live[u]}) for u in V}
    q = sum(r >= 2 for r in rank.values())
    disrupted = sum(rank[u] >= 2 for u in V if len(live[u]) == 1 or u in S)
    assert disrupted <= 2*cuts+over
    assert q <= W-len(B)+2*cuts+over
    assert sum(r-1 for r in rank.values()) <= W+cuts
    count["cutcycles"] += int(disrupted > cuts)
    count["absorbed"] += len(D-H)
    # For each separator pin the values on it AND the output. Check the
    # full product identity by projecting onto the two raw-coordinate sets.
    rng.shuffle(parts)
    A = set()
    old = set()
    for section in [D]+parts:
        new = A | section
        sep = {u for u in c.nodes if any((v in new) != (u in new) for v in c.dst[u])}
        if D <= new:
            inside = {u for u in V if any((u in new) != (v in new) for v in live[u])}
            assert sep <= H | (border-new) | inside
        keys = sorted(sep | {c.out})
        mask = sum(1 << i for i in new if i < c.n)
        bins = defaultdict(list)
        for x, y in enumerate(rows):
            bins[tuple(y[i] for i in keys)].append(x)
        for X in bins.values():
            p = {x & mask for x in X}
            r = {x & ~mask for x in X}
            assert len(X) == len(p)*len(r)
            if min(len(p), len(r)) >= 2:
                count["rectangles"] += 1
                z = X[0]
                assert all(rows[a ^ b][-1] == rows[z][-1] for a in p for b in r)
        # With both cut transcripts frozen a transition cannot have more
        # than the number of new raw bits plus the two outside log sizes.
        both = sorted(sep | old | {c.out})
        changes = sum(1 << i for i in section if i < c.n)
        groups = defaultdict(list)
        for x, y in enumerate(rows):
            groups[tuple(y[i] for i in both)].append(x)
        for X in groups.values():
            left = len({x & (mask ^ changes) for x in X})
            right = len({x & ~mask for x in X})
            assert len(X) <= left*right*(1 << changes.bit_count())
        A, old = new, sep
        count["separators"] += 1


def run_nets():
    count = Counter()
    for c in nets():
        rows = [c.row(x) for x in bits(c.n)]
        count["nets"] += 1
        count["shared"] += int(c.calls > len(c.oracle))
        for k in (2, 3, 5, 9):
            H = {u for u in c.nodes if len(c.dst[u])+len(c.pin[u]) > k}
            order_checks(c, H, rows, k, count)
            H.add(c.out)
            local(c, H, 2, rows, count)
            local(c, H, 2, rows, count, 1)
            local(c, {u for u in c.nodes if len(c.dst[u]) > k}, 2, rows, count, 2)
    assert min(count.values()) > 0
    print("mixed", dict(count))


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


def pricing():
    # Exact cross probabilities and envelope, plus complete ternary examples.
    checked = 0
    for a in range(41):
        x = Q(a, 40)
        for j in range(2, 33):
            p = 1-x**j-(1-x)**j
            assert p <= j*x*(1-x)
            if j <= 3:
                assert p == j*x*(1-x)
            checked += 1
    for n in range(5, 38):
        for i in range(n+1):
            mixed = sum(0 < len(set(t) & set(range(i))) < 3
                        for t in combinations(range(n), 3)) if n < 10 else (
                            comb(n, 3)-comb(i, 3)-comb(n-i, 3))
            assert Q(mixed, comb(n, 3)) == Q(3*i*(n-i), n*(n-1))
    # Max on the two pieces. With delta=1/2 the boundary term matters.
    assert (3+Q(4641, 10000))**2 < 12 < (3+Q(4642, 10000))**2
    assert (3+Q(1, 2))**2 / 12 == Q(49, 48)
    for d in [Q(i, 80) for i in range(41)]:
        for b in [d*i/9 for i in range(10)]:
            for j in range(121):
                x = Q(j, 120)
                p = (3+2*d-2*b)*x*(1-x)+b*(1-x)
                assert p <= (3+d)**2/12
                if b == 0:
                    assert p <= (3+2*d)/4
    # Incidence of a single wide gate versus attainable arity at small depth.
    for t in (12, 24, 64, 128):
        n = 1 << t
        assert (n-1) > n//2
        assert (2**3-1)*(1 << (t//3)) < n
    print("cross", checked, "3.4641 yes, 3.4642 no, excess at 3.5", Q(1, 48))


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


def encoding_tests():
    # Pointer saving in a discovery order. Every test is an actual pruned DAG.
    t = 0
    for c in nets():
        seen = set()
        todo = [c.out]
        refs = []
        while todo:
            v = todo.pop()
            if v < 0:
                continue
            if v in seen:
                refs.append(v)
                continue
            seen.add(v)
            todo.extend(c.pin[v])
        assert c.nodes <= seen
        # Constant pins have a flag and need no name.
        assert len([v for v in refs if v >= 0]) <= c.cost-c.calls-c.n+1
        t += 1
    # All masks of two packets and any subset of their columns, via XOR.
    for word in bits(12):
        lo = [1 << i for i in range(4)]
        banks = [[0] for _ in range(2)]
        for j in range(2):
            for m in lo[2*j:2*j+2]:
                banks[j] += [a ^ m for a in banks[j]]
        out = 0
        for i in range(3):
            row = banks[0][(word >> (4*i)) & 3] ^ banks[1][(word >> (4*i+2)) & 3]
            out |= row << (4*i)
        assert out == word
    # Integer bounds for h/b_T, including fixed padding, and for the
    # polynomial-gate failure. Here n is a power of two and C is integral.
    trials = 0
    for L in (16384, 32768, 65536):
        n = 1 << L
        for C in (4, 5, 12, 50):
            h = ((C-1)*n+1)*lg((C+2)*n)+12*C*n
            for d in range(1, 6):
                Bn = ((C-1)*10+1)*(n//10+1)
                assert h+1 <= Bn*lg(Bn)
                assert n*n > Bn*lg(Bn)
                thresh = max(C, (C-1)*d*d)
                assert (10*thresh+1)*n > 10*max(C*n, (C-1)*d*d*n)
                assert d*d*(C-1) <= thresh
                trials += 1
    # For every tested k the two constructible schedules stay on the
    # noncontradictory side. The sublinear schedule eventually crosses.
    for d in range(1, 33):
        k = (d*d+10)**3
        assert k > max(isqrt(k), d*d*(isqrt(k)-1))
        for j in (1, 2, 3, 11, 128, k):
            C = j+2
            assert max(C, d*d*(C-1)) > j
            assert (j+1)*d*d > j
    print("discovery", t, "lookups", 1 << 12, "clocks", trials)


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
    # Explicit sequential forcing at coincident stages and at a later
    # shorter storage length, with self-negation and adaptive prior queries.
    A = {}
    stored = []
    def read(j, x):
        return A.setdefault((j, x), (x ^ j) & 1)
    def machine(n, j, x):
        a = read(j, x)
        return (1 ^ a) ^ read(j+1, x + (a << n))
    for n, k in [(4, 1), (2, 3), (3, 2), (2, 4), (5, 1), (4, 2)]:
        j = (k+2)*n
        y = [machine(n, j, x) for x in bits(n)]
        p = next(p for p in bits(j-n) if all((j, p << n | x) not in A for x in bits(n)))
        for x in bits(n):
            A[j, p << n | x] = y[x]
        stored.append((n, j, p, y))
        for u, r, a, word in stored:
            for x in bits(u):
                assert machine(u, r, x) == A[r, a << u | x] == word[x]
    # Exact density estimates for balanced random prefix banks. The finite
    # constants here are deliberately worse than asymptotic requirements.
    for e in (64, 128, 256, 512):
        t = 1 << e
        for k in (1, 2, 3, 10):
            n = t//(k+1)
            q = (4*n+e-1)//e
            assert q < (1 << 20) * n
            assert e*q//2 > n
            assert 16*e*e < isqrt(t)
            # One coordinate-cube hitting estimate after the savings.
            assert 16*e < e*lg(e)**2
    print("storage", tests, "prefix hits", blocked, "cube threshold", hit,
          "stage replays", len(stored))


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


def stress():
    # Hypergraph expansion union bound, computed with integers only.
    n = 4096
    r = n//2
    ub = sum((Q(comb(n, t)*comb(r, t))*Q(comb(t, 3), comb(r, 3))**t
              for t in range(3, 64)), Q(0))
    assert 0 < ub < Q(1, 100000)
    # Enumerate crossing indicators for all cut colors, including two
    # occurrences of a signal hidden inside one contracted piece.
    incidences = [(0, 1, 1), (1, 2, 3), (0, 1, 2, 3), (2,), (1, 3)]
    trials = 0
    for i in range(11):
        x = Q(i, 10)
        total = 0
        for mask in bits(4):
            w = x**mask.bit_count() * (1-x)**(4-mask.bit_count())
            total += w*(sum(len({bit(mask, u) for u in edge}) > 1 for edge in incidences)
                        + 1-bit(mask, 2))
        assert total == 1-x+sum(1-x**len(set(z))-(1-x)**len(set(z)) for z in incidences)
        trials += 1
    # The opposite-side change proof requires joint, not just separate, fibers.
    # A toy monotone collection of raw positions and the first index where the
    # projected left side is big, conditional on a fixed output/transcript.
    n = 7
    for _ in range(128):
        X = {z for z in bits(n) if rng.randrange(3)}
        order = rng.sample(range(n), n)
        left = 0
        for j in order:
            new = left | (1 << j)
            if len({z & new for z in X}) >= 4:
                assert len({z & left for z in X}) <= 3
                assert len(X) <= 3*2*len({z & ~new for z in X})
                break
            left = new
        else:
            raise AssertionError("missing switch")
    # Check the lookup lower example with an outside control and parity.
    for n in (2, 3):
        for m in bits(1 << n):
            parity = pack(i.bit_count() % 2 for i in bits(n))
            branch = parity if m != parity ^ ((1 << (1 << n))-1) else parity ^ ((1 << (1 << n))-1)
            ys = [bit(branch if bit(i, n) else m, i % (1 << n))
                  ^ bit(i, n) ^ bit(i, n+1) for i in bits(n+2)]
            assert pack(ys[:1 << n]) == m
            assert all(any(ys[i] != ys[i ^ (1 << j)] for i in bits(n+2)) for j in range(n+2))
            trials += 1
    # Wall for arbitrary commitments: raw constants in the binomial moment
    # and the two exponential gaps, with exact half-unit arithmetic.
    for k in range(1, 9):
        for C in [Q(i, 4) for i in range(4, 4*(k+2))]:
            assert C/2 < k+1 and C-1 < k+1
            trials += 1
        for d in range(1, 5):
            eps = Q(1, 100)
            C = k+2
            threshold = max(C, d*d*(C-1))
            B1 = C-1+eps
            B2 = d*B1+eps
            assert d*B2 < threshold+Q(1, 4)
            assert B2/B1 < d+eps
            assert threshold-k == (2 if d == 1 else (d*d-1)*k+d*d)
            assert (k+1)*d*d-k == (d*d-1)*k+d*d
            trials += 1
    for v in (16, 32, 64):
        # (1-p/2)^m with p=32J/U, m >= U/2
        U = 64*v
        assert (1 << (3*v))*Q(3, 4)**(U//2) < Q(1, 2)
    print("stress", trials, "transition tests", 128, "expansion union < 1/100000")


def near_shannon():
    # Discover ordinary mixed circuits, with explicit back-reference IDs.
    # Rebuild slots in completion order. On a shared use the decoding order
    # generally differs from discovery order and original topological order.
    tests = reused = 0
    for c in nets():
        seen = {}
        seq = []

        def write(v):
            if v < c.n:
                seq.append(("raw", v))
            elif v in seen:
                seq.append(("back", seen[v]))
            else:
                seen[v] = len(seen)
                seq.append(("gate", (len(c.pin[v]), c.fun[v])))
                for w in c.pin[v]:
                    write(w)
        write(c.out)
        refs = sum(t != "gate" for t, _ in seq)
        assert refs == c.cost-c.calls+1
        reused += int(any(t == "back" for t, _ in seq))
        it = iter(seq)
        slots, numbers = [], []

        def read():
            op, arg = next(it)
            if op == "raw":
                return arg
            if op == "back":
                assert numbers[arg] is not None
                return numbers[arg]
            j = len(numbers)
            numbers.append(None)
            ps = [read() for _ in range(arg[0])]
            numbers[j] = len(slots)+c.n
            slots.append((ps, arg[1]))
            return numbers[j]
        y = read()
        assert next(it, None) is None
        for x in bits(c.n):
            vals = [bit(x, i) for i in range(c.n)]
            for ps, f in slots:
                vals.append(bit(f, pack(vals[w] if w >= 0 else -w-1 for w in ps)))
            assert vals[y] == c.row(x)[-1]
        tests += 1
    # A rational ledger for the gates, searches, full-length allowance and
    # lookup universality. Deliberately demand enough n to see the log factors.
    prices = 0
    for i in (12, 13, 14, 15):
        n = 1 << i
        U = 1 << n
        s = (9*U)//(10*n)
        assert (s+1)*n+32*(s+n) < U-1
        B = n**4
        w = n-8*i
        assert w > 0 and U % B == 0
        upper = 4*(U//B+B+n)+B*(1 << w)+(U//B)*((B+w-1)//w+2)
        assert 10*n*upper < 11*U
        prices += 1
    for v in [Q(0), Q(1, 4), Q(1, 2), Q(7, 8), Q(1)]:
        for R in [Q(1, 4), Q(1), Q(5)]:
            for d in (1, 2, 5):
                m = max(R+2*v, 3*v)
                cost = d*d*m+v
                B1 = m+Q(1, 256)
                B2 = d*B1+Q(1, 256)
                assert cost < d*B2+v < cost+Q(1, 8)
                if v == 0:
                    assert cost == d*d*R
                if v == 1:
                    assert cost == d*d*max(R+2, 3)+1
                prices += 1
    print("full length", tests, "shared references", reused, "rate checks", prices)


if __name__ == "__main__":
    graph_checks()
    run_nets()
    local_menu()
    pricing()
    recursive_tape()
    encoding_tests()
    storage()
    barriers()

    stress()
    near_shannon()
