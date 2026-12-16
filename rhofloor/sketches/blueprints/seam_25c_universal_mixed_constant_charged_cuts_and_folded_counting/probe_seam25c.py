#!/usr/bin/env python3
"""Exact finite stress tests for Seam 25C. Run with the wrapper in the report."""

import os
import random
import resource
import sys
import warnings
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

if not __debug__:
    raise RuntimeError("assertions required")
assert sys.flags.optimize == 0 and sys.dont_write_bytecode
assert "error" in sys.warnoptions and warnings.filters[0][0] == "error"
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
assert len(os.sched_getaffinity(0)) == 1
assert os.nice(0) >= 10
RNG = random.Random(2503)


def ceildiv(x, y):
    return (x + y - 1) // y


def lg(x):
    assert x > 0
    return (x - 1).bit_length()


def bit(x, j):
    return (x >> j) & 1


def pack(seq):
    return sum(b << j for j, b in enumerate(seq))


def image(code, args):
    return bit(code, pack(args))


def table(g, n):
    return pack(g(i) for i in range(1 << n))


def columns(n):
    return [table(lambda x: bit(x, j), n) for j in range(n)]


def truth(code, x, y, mask):
    return ((x & y if bit(code, 3) else 0)
            | ((mask ^ x) & y if bit(code, 2) else 0)
            | (x & (mask ^ y) if bit(code, 1) else 0)
            | ((mask ^ x) & (mask ^ y) if bit(code, 0) else 0))


def degrees(edges):
    return Counter(x for e in edges for x in e)


def excess(edges):
    return len(edges) - len(degrees(edges))


def bicycle(edges):
    """Two non-tree edges in a ball, retaining edge IDs even at equal ends."""
    adj = defaultdict(list)
    for i, (x, y) in enumerate(edges):
        adj[x].append((y, i))
        adj[y].append((x, i))
    for root in adj:
        reached = {root: ()}
        queue = deque([root])
        extras = set()
        tree = set()
        while queue:
            x = queue.popleft()
            for y, i in adj[x]:
                if y not in reached:
                    reached[y] = reached[x] + (i,)
                    tree.add(i)
                    queue.append(y)
                elif i not in tree:
                    extras.add(i)
                    if len(extras) == 2:
                        ids = extras.union(*(reached[v] for j in extras for v in edges[j]))
                        sub = [edges[j] for j in ids]
                        while min(degrees(sub).values()) == 1:
                            deg = degrees(sub)
                            sub = [(a, b) for a, b in sub if min(deg[a], deg[b]) >= 2]
                        assert excess(sub) == 1 and max(degrees(sub).values()) <= 4
                        assert min(degrees(sub).values()) >= 2
                        return sub
    return []


def walks(edges, r):
    oriented = [pair for a, b in edges for pair in ((a, b), (b, a))]
    deg = degrees(edges)
    assert min(deg.values()) >= 2
    m = len(oriented)
    ways = [1] * m
    law = [F(1, m)] * m
    for _ in range(1, r):
        nxt = [0] * m
        prob = [F(0)] * m
        for i, (_, b) in enumerate(oriented):
            for j, (x, _) in enumerate(oriented):
                if j != (i ^ 1) and x == b:
                    nxt[j] += ways[i]
                    prob[j] += law[i] / (deg[b] - 1)
        assert prob == law
        ways = nxt
    # Exact exponentiated entropy and Jensen bounds.
    a = 1
    for d in deg.values():
        a *= (d - 1) ** d
    assert F(a) >= (F(m, len(deg)) - 1) ** m
    assert sum(ways) ** m >= m ** m * a ** (r - 1)
    if not bicycle(edges):
        assert sum(ways) <= 3 * len(deg) ** 2


def shorten(edges):
    """Suppress paths in the core. Ignore components that are pure cycles."""
    adjacency = defaultdict(list)
    for i, (x, y) in enumerate(edges):
        adjacency[x].append(i)
        adjacency[y].append(i)
    deg = degrees(edges)
    keep = set(range(len(edges)))
    queue = deque(x for x, d in deg.items() if d <= 1)
    while queue:
        x = queue.popleft()
        for i in adjacency[x]:
            if i in keep:
                keep.remove(i)
                for y in edges[i]:
                    deg[y] -= 1
                    if deg[y] == 1:
                        queue.append(y)
    original = excess([edges[i] for i in keep])
    assert original >= excess(edges)
    paths = []
    for x in deg:
        if deg[x] < 3:
            continue
        for i in adjacency[x]:
            if i not in keep:
                continue
            y, path = x, []
            while True:
                keep.remove(i)
                path.append(i)
                a, b = edges[i]
                assert y in (a, b)
                y = b if a == y else a
                if deg[y] != 2:
                    break
                i = next(k for k in adjacency[y] if k in keep)
            paths.append(((x, y), path))
    assert excess([e for e, _ in paths]) == original
    assert all(deg[x] == 2 for i in keep for x in edges[i])
    assert len({x for edge, _ in paths for x in edge}) <= 2*original
    return paths


def accumulate(edges, target):
    ids = set()
    used = set()
    folds = long = 0
    initial = excess(edges)
    assert initial >= target
    while excess([edges[i] for i in ids]) < target:
        residual = [i for i in range(len(edges)) if i not in ids]
        graph = [tuple(-1 if x in used else x for x in edges[i]) for i in residual]
        old = len(ids)-len(used)
        assert excess(graph) >= initial-old-int(bool(ids))
        # If total excess barely reaches target the identified vertex may
        # cost the very last unit. Large-slack runs avoid this.
        assert excess(graph) > 0
        paths = shorten(graph)
        e = excess([pair for pair, _ in paths])
        by_ends = defaultdict(list)
        small = []
        for pair, path in paths:
            if len(path)*e <= 4*len(edges):
                small.append(pair)
                by_ends[pair].append(path)
            else:
                long += 1
        assert 4*excess(small) >= 3*e
        assert 8*len(small) >= 11*len(degrees(small))
        got = bicycle(small)
        assert got
        new = {i for pair in got for i in by_ends[pair].pop()}
        assert excess([graph[i] for i in new]) == 1
        for i in new:
            ids.add(residual[i])
            used.update(edges[residual[i]])
        assert len(ids)-len(used) > old
        folds += 1
    assert folds <= target
    return folds, long


def test_graph():
    examples = hits = 0
    pairs = list(combinations_with_replacement(range(3), 2))
    for m in range(1, 7):
        for e in combinations_with_replacement(pairs, m):
            deg = degrees(e)
            b = bicycle(e)
            assert b or excess(e) <= 0
            hits += bool(b)
            if min(deg.values()) >= 2:
                walks(e, 5)
            shorten(e)
            if excess(e) >= 2:
                accumulate(e, excess(e)-1)
            examples += 1
    folded = dropped = 0
    for _ in range(180):
        n = RNG.randrange(5, 18)
        pairs = [(i, i) for i in range(n)] + [(RNG.randrange(n), RNG.randrange(n)) for _ in range(3*n)]
        edges, fresh = [], n
        for i, (x, y) in enumerate(pairs):
            length = RNG.randint(1, 6) if i else 250
            for _ in range(length-1):
                edges.append((x, fresh))
                x, fresh = fresh, fresh+1
            edges.append((x, y))
        # An isolated cycle and a dangling tree should be immaterial.
        edges.extend([(fresh, fresh), (0, fresh+1), (fresh+1, fresh+2)])
        t, r = accumulate(edges, n)
        folded += t
        dropped += r
    assert dropped and folded
    for L in (64, 128, 512, 1024, 4096, 131072, 1048576):
        J, E = lg(L+2), L*L*lg(L+2)
        assert E+2 <= 1 << (4*J)
        assert E - 2*(L+4) - 3 >= F(3*E, 4)
        assert F(3*E, 4)-3*L-1 >= F(E, 2)
        for e in (E//2, E, 2*E+1, 32*E):
            h = lg(e+2)
            assert 504*h*L*L <= 8064*e
            assert (1 << ((10*h-1)//2)) > 3*(2*e)**2
        assert 3*8064 <= 25000 and 3*25000 <= 100000
        if L > 100000:
            assert 100000*(1 << L)//L < 1 << L
    print("graphs", examples, "bicycles", hits, "contractions", folded, "long drops", dropped)


def branch_trial(n, gate_data, total, stats):
    # Constants -2, -1. Prune, then follow each raw read to its first root.
    output = n + len(gate_data) - 1
    live = {output}
    out = defaultdict(list)
    for i in range(output, n - 1, -1):
        if i in live:
            for x in gate_data[i][0]:
                live.add(x)
                out[x].append(i)
    if not set(range(n)) <= live:
        return
    roots = {x for x in live if x >= 0 and (x == output or len(out[x]) >= 2)}
    gates = sorted(x for x in live if x >= n)
    r = sum(len(out[x])-1 for x in roots if x != output) + len(out[-1])+len(out[-2])
    calls = sum(gate_data[x][2] for x in gates)
    cost = sum(len(gate_data[x][0]) if gate_data[x][2] else 1 for x in gates)
    assert r == cost - calls - n + 1

    def destination(x):
        while x not in roots:
            assert len(out[x]) == 1
            x = out[x][0]
        return x

    # At a merger all marks die, even when that gate later feeds a single stop.
    marked = {i: [i] for i in range(n)}
    private = {}
    for x in list(range(n)) + gates:
        marks = marked[x] if x < n else [v for y in gate_data[x][0] for v in marked.get(y, ())]
        marked[x] = []
        if len(marks) == 1:
            if x in roots:
                if x != output:
                    private[x] = marks[0]
                    assert destination(marks[0]) == x
            else:
                marked[x] = marks
    edge = {x: [destination(y) for y in out[x]] for x in roots}
    S = sorted(x for x in private if len(out[x]) == 2)
    high = len(private) - len(S)
    v = len(roots - private.keys())
    assert r >= len(private) + high + v - 1
    missing = n - len(private)
    assert len(S)-v >= 3*n-cost+calls-2*missing-2
    edges = [tuple(-1 if x in private else x for x in edge[u]) for u in S]
    assert excess(edges) >= len(S)-v-1

    def run(free, row, pinned, forced=None):
        vals = {-2: 0, -1: 1, **{i: bit(pinned, i) for i in range(n)}}
        vals.update({i: bit(row, j) for j, i in enumerate(free)})
        honest = {}
        for x in list(range(n)) + gates:
            if x >= n:
                args, code, _ = gate_data[x]
                vals[x] = image(code, (vals[y] for y in args))
            if forced and x in forced:
                honest[x] = vals[x]
                vals[x] = forced[x]
        return vals, honest

    for size in range(1, min(4, len(S)) + 1):
        for U in combinations(S, size):
            heads = {x for u in U for x in edge[u]}
            internal = set(U).intersection(heads)
            J = sorted(heads.difference(U))
            Y = [x for x in J if x in private]
            projection = [edges[S.index(u)] for u in U]
            assert len(U)-len(set(J)-set(Y)) >= excess(projection)
            free = [private[x] for x in list(U)+Y]
            pinned = RNG.getrandbits(n)
            fibers = defaultdict(dict)
            for row in range(1 << len(free)):
                vals, _ = run(free, row, pinned)
                history = tuple(vals[x] for x in J)
                fibers[history][row] = vals[output]
            assert all(len(set(rows.values())) == 1 for rows in fibers.values())
            hist = max(fibers, key=lambda h: len(fibers[h]))
            assert len(fibers[hist]) * (1 << len(J)) >= 1 << len(free)
            forced = dict(zip(J, hist))
            fixed = {}
            # The root formula for each selected vertex or tested head stops at
            # every other root. Only selected vertex names and free raw reads vary.
            keep = set(U).union(J)
            basevals, _ = run(free, 0, pinned, forced)
            reads = Counter()
            def compile_leaf(x, root):
                if x != root and x in roots:
                    if x in U:
                        reads["names"] += 1
                        return lambda row, earlier: earlier[x]
                    return lambda row, earlier: basevals[x]
                if x < n:
                    if x in free:
                        reads["raw"] += 1
                        return lambda row, earlier: bit(row, free.index(x))
                    return lambda row, earlier: basevals[x]
                pins, code, _ = gate_data[x]
                reads["nodes"] += 1
                children = [compile_leaf(y, root) for y in pins]
                return lambda row, earlier: image(code, (child(row, earlier) for child in children))

            forest = [(x, compile_leaf(x, x)) for x in sorted(keep)]
            assert reads["names"] == 2*len(U)
            assert reads["raw"] == len(free)
            assert reads["nodes"] <= len(gates)
            for row in range(1 << len(free)):
                vals, tests = run(free, row, pinned, forced)
                assert (tests == forced) == (row in fibers[hist])
                replay = {}
                for x, formula in forest:
                    replay[x] = formula(row, replay)
                    assert replay[x] == (tests[x] if x in J else vals[x])
                assert all(replay[x] == forced[x] for x in J) == (row in fibers[hist])
                for x in roots.difference(J, U):
                    assert fixed.setdefault(x, vals[x]) == vals[x]
            stats["sets"] += 1
            stats["with_y"] += bool(Y)
            stats["high_y"] += any(len(out[x]) > 2 for x in Y)
            stats["internal"] += bool(internal)
            stats["gain"] += len(free) > len(J)
    stats["live"] += 1
    assert cost <= total


def test_branch():
    stats = Counter()
    for _ in range(400):
        n = RNG.randint(4, 7)
        oracle = {j: RNG.getrandbits(1 << j) for j in range(1, 6)}
        data, total = {}, 0

        def put(args, call):
            nonlocal total
            code = oracle[len(args)] if call else RNG.randrange(16)
            total += len(args) if call else 1
            x = n + len(data)
            data[x] = (args, code, call)
            return x

        pool = list(range(n)) + [x for x in range(n) if RNG.randrange(3)]
        RNG.shuffle(pool)
        # Binary and oracle updates may reuse the current subtotal in later paths.
        v = pool.pop()
        while pool:
            call = RNG.randrange(3) == 0
            extras = [RNG.randrange(-2, n+len(data)) for _ in range(RNG.randrange(4))] if call else []
            v = put([v, pool.pop()] + extras, call)
            if RNG.randrange(5) == 0:
                v = put([v], True)
        branch_trial(n, data, total, stats)
    # Repeated head references and a separate high branch example.
    data = {3: ([0, 1], 6, False), 4: ([3, 2], 8, False),
            5: ([4, 0, 1, 3, 3], 0x12345678, True)}
    branch_trial(3, data, 7, stats)
    data = {3: ([0, 1], 6, False), 4: ([0, 2], 8, False),
            5: ([3, 3, 3, 4, 4], 0x12345678, True)}
    branch_trial(3, data, 7, stats)
    assert stats["live"] == 402 and min(stats[k] for k in ("gain", "internal", "high_y")) > 0
    print("mixed", dict(stats))


def avoid(events, length):
    # Events are exact partial assignments (mask, target). Keep multiplicity.
    def mass(w, fixed):
        return sum((F(1, 1 << (mask & ~fixed).bit_count())
                    for mask, t in events if not (mask & fixed & (t ^ w))), F())
    word = fixed = 0
    assert mass(0, 0) < 1
    for i in range(length):
        old = mass(word, fixed)
        fixed |= 1 << i
        a, b = mass(word, fixed), mass(word | (1 << i), fixed)
        assert a + b == 2*old
        if b < a:
            word |= 1 << i
    assert mass(word, fixed) == 0
    return word


def test_protocol():
    # Force step one into a heavy cell and enumerate the remaining adaptive tree.
    n = 6
    c = columns(n)
    mask = (1 << (1 << n)) - 1
    local = [truth(code, c[0], c[1], mask) for code in range(16)]
    last = [truth(code, c[2], c[3], mask) for code in range(16)]
    cells = {x for x in local if x.bit_count() >= 32}
    events = [(x, x & y) for x in cells for y in last]
    w = avoid(events, 1 << n)
    for prefix, zero, one in product(local, last, last):
        assert ((zero & ~prefix) | (one & prefix)) != w
    # Simultaneous and overlapping root constraints on the six-bit cube.
    forests = {a & b for a, b in product(local, last) if (a & b).bit_count() >= 16}
    w2 = avoid([(m, t) for m in forests for t in (0, m)], 1 << n)
    assert all(0 < (w2 & m).bit_count() < m.bit_count() for m in forests)
    # The second formula may read a named earlier answer.
    sharing = {truth(code, a, c[2], mask) & b
               for code, a, b in product((6, 8, 14), local, last)}
    sharing = {m for m in sharing if m.bit_count() >= 16}
    w3 = avoid([(m, t) for m in sharing for t in (0, m)], 1 << n)
    assert all(0 < (w3 & m).bit_count() < m.bit_count() for m in sharing)
    print("protocols", len(local)*len(last)**2, "cells", len(cells), len(forests), len(sharing), hex(w), hex(w2), hex(w3))


def test_storage():
    n, j = 2, 4
    k = j - n
    cubes = []
    for coords in combinations(range(j), k):
        for val in range(1 << k):
            cubes.append(sum(1 << i for i in range(1 << j)
                             if pack(bit(i, x) for x in coords) == val))
    hits = [x for x in range(1 << (1 << j)) if all(c & x for c in cubes)]
    assert min(x.bit_count() for x in hits) >= (1 << (k-2))*lg(n+2)
    blocked = sum(1 << (p << n) for p in range(1 << k))
    # Literal prefixes are all hit, with a coordinate cube still available.
    assert all(any(bit(blocked, (p << n)+x) for x in range(1 << n)) for p in range(1 << k))
    cube = next(c for c in cubes if not c & blocked)
    free = [i for i in range(1 << j) if bit(cube, i)]
    for table_bits in range(1 << (1 << n)):
        cells = {v: bit(table_bits, i) for i, v in enumerate(free)}
        assert pack(cells[v] for v in free) == table_bits
    for u in (8, 16, 32, 64):
        # n=2^(2^u). Compare (3) to 2^((1+c)n)/n after canceling exponents.
        # With u a power of two this ratio is u^2/4.
        log_n = 1 << u
        saving = log_n + u - 2*lg(u)
        assert saving > log_n
        assert 1 << (log_n + u - saving - 2) == u*u//4
    print("storage", len(cubes), len(hits), min(x.bit_count() for x in hits))


def packet(word, v, low, width):
    """Grouped depth-four lookup. Empty pairs can be skipped."""
    B, A = 1 << low, 1 << (v-low)
    J = ceildiv(B, width)
    high = [((1 << B)-1) << (i*B) for i in range(A)]
    stripe = sum(1 << (B*i) for i in range(A))
    lows = [stripe << i for i in range(B)]
    pins = (v-low)*A + low*B
    pairs, result = 0, 0
    for j in range(J):
        start = j*width
        l = min(width, B-start)
        group = defaultdict(list)
        for i in range(A):
            group[(word >> (B*i+start)) & ((1 << l)-1)].append(i)
        assert sum(map(len, group.values())) == A
        for subset, rows in group.items():
            if not subset:
                continue
            left = sum(high[i] for i in rows)
            right = sum(lows[start+i] for i in range(l) if bit(subset, i))
            pins += len(rows)+subset.bit_count()+3
            result ^= left & right
            pairs += 1
    assert result == word
    assert pins <= v*A+low*B+A*J+J*(width+3)*(1 << width)
    return pins, pairs


def wire_cones(words, v, low, width):
    """Bit-parallel netlist and independent minimal-cone replay."""
    p = len(words)
    assert p == 1 << lg(p)
    Q = 1 << v
    d = v+lg(p)
    mask = (1 << (Q*p))-1
    val, gates = columns(d), {}
    static = 0

    def put(op, pins):
        nonlocal static
        pins = list(pins)
        assert pins
        x = mask if op == "&" else 0
        for i in pins:
            t = val[abs(i)-1] ^ (mask if i < 0 else 0)
            x = x & t if op == "&" else x ^ t
        val.append(x)
        gates[len(val)] = pins
        static += len(pins)
        return len(val)

    def minterm(x, start, end):
        return put("&", ((j+1)*(1 if bit(x, j-start) else -1) for j in range(start, end)))

    links = []
    bill = 0
    B, A = 1 << low, 1 << (v-low)
    for j, word in enumerate(words):
        bill += packet(word, v, low, width)[0] + A*lg(p)
        high = [minterm(j*A+i, low, d) for i in range(A)]
        lows = [minterm(i, 0, low) for i in range(B)]
        for start in range(0, B, width):
            size = min(width, B-start)
            group = defaultdict(list)
            for i in range(A):
                group[(word >> (B*i+start)) & ((1 << size)-1)].append(high[i])
            for subset, rows in group.items():
                if subset:
                    a = put("^", rows)
                    b = put("^", (lows[start+i] for i in range(size) if bit(subset, i)))
                    links.append(put("&", [a, b]))
    if not links:
        assert not any(words)
        return 0
    root = put("^", links)
    assert val[root-1] == sum(x << (j*Q) for j, x in enumerate(words))
    assert static == bill
    uses = defaultdict(set)
    for j in range(p):
        m = ((1 << Q)-1) << (j*Q)
        seen = set()

        def visit(g):
            if g in seen or g not in gates or (val[g-1] & m) in (0, m):
                return
            seen.add(g)
            for i, src in enumerate(gates[g]):
                if (val[abs(src)-1] & m) not in (0, m):
                    uses[g, i].add(j)
                    visit(abs(src))

        visit(root)
    assert sum(max(js)-min(js) for js in uses.values()) == 0
    assert sum(map(len, uses.values())) <= static
    return static


def local_walk():
    # Toy block cost is the minimum on two raw bits with constants and arbitrary
    # binary truth tables. Count independent products under two different orders.
    costs = {x: int(x not in (0, 15, 10, 12)) for x in range(16)}
    orders = [list(range(16)), [4*(i % 4)+i//4 for i in range(16)]]
    images = Counter()
    for order in orders:
        for blocks in product(range(16), repeat=4):
            if sum(costs[x] for x in blocks) <= 1:
                w = sum(bit(blocks[j//4], j%4) << k for j, k in enumerate(order))
                images[w] += 1

    def mass(word, fixed):
        ans = 0
        for order in orders:
            dp = [1, 0]
            for j in range(4):
                counts = [0, 0]
                for x, price in costs.items():
                    if all(k >= fixed or bit(word, k) == bit(x, i)
                           for i, k in enumerate(order[4*j:4*j+4])):
                        counts[price] += 1
                a, b = counts
                dp = [dp[0]*a, dp[1]*a + dp[0]*b]
            ans += sum(dp)
        assert ans == sum(v for x, v in images.items() if not ((word ^ x) & ((1 << fixed)-1)))
        return ans

    word = 0
    old = mass(0, 0)
    assert old < 1 << 16
    for i in range(16):
        a = mass(word, i+1)
        b = mass(word | (1 << i), i+1)
        assert a + b == old
        word |= (b < a) << i
        old = min(a, b)
    assert old == 0 and word not in images
    return len(images), hex(word)


def peak_pointer_cost(W, d):
    # For each bit width, take the smallest g with that many pointer bits.
    candidates = [1] + [(1 << j) - d - 1 for j in range(lg(W+d+2))]
    return max((W-g+1)*lg(g+d+2) for g in candidates if 1 <= g <= W)


def packet_bill(v):
    l = v-lg(v**8)
    B = 1 << lg(v**4)
    A = (1 << v)//B
    J = ceildiv(B, l)
    wires = A*v+B*lg(B)+A*J+J*(l+3)*(1 << l)
    binary = 2*(A+B)+v+J*l*(1 << l)+A*(J+1)
    return wires, binary, A, B


def test_bills():
    peak = max(packet(x, 4, 2, 3)[0] for x in range(1 << 16))
    checks = 0
    for p in (2, 4, 8):
        for j in range(90):
            words = [RNG.randrange(65536) for _ in range(p)]
            if not j:
                words = [0, 65535] * (p//2)
            checks += bool(wire_cones(words, 4, 2, j%4+1))
    for W in range(1, 101):
        for d in (1, 5, 20, 61):
            assert peak_pointer_cost(W, d) == max((W-g+1)*lg(g+d+2) for g in range(1, W+1))
    print("lookup", peak, "pin replays", checks, "local walk", local_walk())
    rows = []
    for q in (510, 1020, 2040, 4090):
        N = 1 << q
        for s in (5*N, 1 << (11*q//10)):
            a = lg(s+N+2)
            b = (2*s+1)*a+4*s
            d = lg(2*b)
            M, Q = 1 << d, 1 << q
            P = M//Q
            assert M >= 2*b and M < 4*b and 4*a*s < M
            assert 3*s*q*8 < 7*M
            assert 64*(d-6)*s > 8*M
            for c in (1, 2):
                t = ((q**(2*c-1)).bit_length()-1)//2
                assert 1 << (2*t) <= q**(2*c-1) < 1 << (2*t+2)
                assert M//(q-t) > M//q and M//(q-t) >= 3*s
            # Individual ceilings may hide a logarithm at small lengths.
            U = (2*Q)//q
            assert (U+1)*lg(U+d+2) <= U*(q-lg(q)+5)
            assert peak_pointer_cost(U, d) <= U*(q-2*lg(q)+8)
            # Explicit DFS cost with slack for type, arity and header fields.
            assert peak_pointer_cost(s, d) + 16*s + 8*d < M
            assert (s+1)*lg(s+d+2) + 16*s + 8*d < M
            w, g, _, B = packet_bill(d)
            wq, gq, A, _ = packet_bill(q)
            wg = g+(3*P-2)*2*B+2*P+d
            private = P*(wq+A*(d-q))
            binary = P*(gq+1)+P*P+2*P+d
            assert max(w, wg)*(d-10*lg(d)) <= M
            assert max(binary, private)*(q-10*lg(q)) <= M
            assert (P//2)*(gq+1)+P*P+2*P+d <= (7*M)//(8*q)
            assert 2*peak_pointer_cost(s, d) < M
            rows.append((d, 1000*w*d//M, 1000*private*q//M, 1000*3*s*q//M))
    print("scaled prices", rows)


def fold(i, m, modular):
    return i % m if modular else (i if i < m else 0)


def weights(m, D, modular):
    assert 1 <= m <= D
    w = Counter(fold(x, m, modular) for x in range(D))
    assert sum(w.values()) == D
    if modular:
        assert all(w[i] == D//m + (i < D%m) for i in range(m))
        assert all(sum(w[j] for j in range(i)) * m >= i*D for i in range(m+1))
    else:
        assert w[0] == D-m+1 and all(w[j] == 1 for j in range(1, m))
    return w


def exhaustive_two(d, a, modular):
    D = 1 << a
    mask = (1 << (1 << d)) - 1
    initial = [0, mask] + columns(d)
    m = len(initial)
    out = weights(m+2, D, modular)
    cnt = Counter()
    # Explicitly sum the final disconnected records for a direct output or slot 0.
    for i in range(m):
        cnt[0, initial[i]] += out[i]*(16*D*D)**2
    for i, j, c in product(range(D), range(D), range(16)):
        x, y = initial[fold(i, m, modular)], initial[fold(j, m, modular)]
        first = truth(c, x, y, mask)
        cnt[1, first] += out[m]*(16*D*D)
        vals = initial+[first]
        for p, q in product(range(D), repeat=2):
            r, t = fold(p, m+1, modular), fold(q, m+1, modular)
            use = 1+int(m in (r, t))
            for code in range(16):
                cnt[use, truth(code, vals[r], vals[t], mask)] += out[m+1]
    assert sum(cnt.values()) == D*(16*D*D)**2
    return cnt


def truncated(d, a, s, modular, H):
    """Expose pointers and records on demand. Weight unexamined fields exactly."""
    D = 1 << a
    mask = (1 << (1 << d)) - 1
    initial = [0, mask]+columns(d)
    m = d+2
    result = Counter()

    def search(need, fields, ways, output):
        pending = need.difference(fields)
        if not pending:
            values = dict(enumerate(initial))
            for i in sorted(fields):
                x, y, c = fields[i]
                values[i] = truth(c, values[x], values[y], mask)
            result[len(fields), values[output]] += ways*(D*D*16)**(s-len(fields))
        elif len(fields) < H:
            i = max(pending)
            w = weights(i, D, modular)
            for x, y in product(w, repeat=2):
                req = need.union(v for v in (x, y) if v >= m)
                if len(req) > H:
                    continue
                for c in range(16):
                    fields[i] = (x, y, c)
                    search(req, fields, ways*w[x]*w[y], output)
                    del fields[i]

    for i, f in weights(m+s, D, modular).items():
        search(set() if i < m else {i}, {}, f, i)
    return result


def hist_counts(d, s, a, l):
    D = 1 << a
    mask = (1 << l)-1
    start = [x & mask for x in [0, mask]+columns(d)]
    dp = Counter({tuple(sorted(start)): 1})
    for i in range(s+1):
        nxt = Counter()
        for key, count in dp.items():
            bins = Counter(key)
            bins[0] += D-len(key)
            if i == s:
                for x, a0 in bins.items():
                    nxt[x] += count*a0
            else:
                for x, y, c in product(bins, bins, range(16)):
                    z = truth(c, x, y, mask)
                    nxt[tuple(sorted(key+(z,)))] += count*bins[x]*bins[y]
        dp = nxt
    assert sum(dp.values()) == D*(16*D*D)**s
    return dp


def test_counts():
    results = []
    for d in (1, 2):
        a, s = 3, 2
        for modular in (False, True):
            cnt = exhaustive_two(d, a, modular)
            universe = 1 << ((2*a+4)*s+a)
            for H in (0, 1, 2):
                got = truncated(d, a, s, modular, H)
                assert got == Counter({k: v for k, v in cnt.items() if k[0] <= H})
                dropped = universe - sum(got.values())
                for l in range((1 << d)+1):
                    mask = (1 << l)-1
                    exact, lo = Counter(), Counter()
                    for (_, x), v in cnt.items():
                        exact[x & mask] += v
                    for (_, x), v in got.items():
                        lo[x & mask] += v
                    assert lo[0]*(1 << a) >= universe
                    assert all(lo[x] <= exact[x] <= lo[x]+dropped for x in range(1 << l))
                    if l:
                        for x, y in exact.items():
                            other = x ^ (1 << (l-1))
                            den = exact[x]+exact[other]
                            lowden = lo[x]+lo[other]
                            if lowden:
                                assert F(lo[x], lowden+dropped) <= F(y, den) <= F(lo[x]+dropped, lowden)
                    if H == s and not modular:
                        assert hist_counts(d, s, a, l) == exact
                if H == 1:
                    results.append((d, modular, exact[0], lo[0], dropped))
    # D=16, m=6 modular terminal-weight collision. Same histogram, distinct output mass.
    for D, m, should in ((8, 5, 0), (8, 6, 0), (16, 6, 1)):
        w = weights(m, D, True)
        assert w[3]-w[4] == should
    N, s = 16, 80
    a = lg(N+s+2)
    d = lg(2*((2*s+1)*a+4*s))
    assert (a, d, d+2+s) == (7, 12, 94)
    w = weights(94, 1 << a, True)
    assert 33 >= d+2 and w[33] == w[34]+1
    # Every final multiset over a small dictionary is achievable by OR of half masks.
    checks = 0
    for l in range(1, 5):
        half = l//2
        dictionary = {i | (j << half) for i in range(1 << half) for j in range(1 << (l-half))}
        assert dictionary == set(range(1 << l))
        for t in (1, 2, 3, 4):
            states = {tuple(sorted(seq)) for seq in product(dictionary, repeat=t)}
            assert len(states) == comb(t+len(dictionary)-1, t)
            checks += len(states)
    print("folded counts (d, modular, exact zero, kept zero, discarded)", results, "histograms", checks)


def cone_sizes(d, a, s, modular):
    """Integrate truth codes out. A descending scan charges each visited ID once."""
    m, D = d+2, 1 << a
    dp = Counter()
    for i, w in weights(m+s, D, modular).items():
        dp[(0 if i < m else 1 << (i-m)), 0] += F(w, D)
    for i in reversed(range(s)):
        pair = Counter()
        for x, u in weights(m+i, D, modular).items():
            for y, v in weights(m+i, D, modular).items():
                parents = {j for j in (x, y) if j >= m}
                pair[sum(1 << (j-m) for j in parents)] += F(u*v, D*D)
        nxt = Counter()
        for (pending, seen), prob in dp.items():
            if bit(pending, i):
                for added, p in pair.items():
                    nxt[(pending ^ (1 << i)) | added, seen+1] += prob*p
            else:
                nxt[pending, seen] += prob
        assert sum(nxt.values()) == 1
        dp = nxt
    assert all(key[0] == 0 for key in dp)
    return {i: dp[0, i] for i in range(s+1)}


def test_tails():
    comparisons = 0
    for s in (2, 5, 8, 11):
        d, a = 2, lg(s+4)
        D = 1 << a
        for modular in (False, True):
            law = cone_sizes(d, a, s, modular)
            if not modular:
                z = F(257, 256)
                y = F(0)
                for i in range(s):
                    f = z*(1+y)**2
                    nxt = y+(f-1)/D
                    assert nxt <= (1+F(4, D))*y + (z-1)/D < 1 and f < 5
                    y = nxt
                assert sum(p*z**i for i, p in law.items()) <= f
            for H in range(2, s+1):
                h = H//2
                tail = sum(law[i] for i in range(H+1, s+1))
                if modular:
                    p = F(h, s+d+2)
                    # Y1+Y2-1 exceeds H-h. Compute the exact two-geometric tail too.
                    prob = 1-sum(j*p*p*(1-p)**(j-1) for j in range(1, H-h+1))
                    assert tail <= prob <= 2*(1-p)**((H-h)//2)
                else:
                    assert tail <= 5*F(256, 257)**H
                comparisons += 1
    # Check the birth equations symbolically at rational p, with dp/dt=-p.
    for p in (F(1, 13), F(3, 4), F(1, 2)):
        for j in range(2, 20):
            prev = p*(1-p)**(j-2)
            here = prev*(1-p)
            assert -here+(j-1)*p*prev == (j-1)*prev-j*here
    H, D1 = 2048, 32768
    h = H//2
    assert 2*(1-F(h, D1))**((H-h)//2) < F(1, 1 << 20)
    assert 5*F(256, 257)**H < F(1, 1 << 8)
    print("tails", comparisons, "finite inequalities")


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def anf_degree(t):
    values = list(t)
    n = lg(len(values))
    assert len(values) == 1 << n
    for j in range(n):
        for i in range(1 << n):
            if bit(i, j):
                values[i] ^= values[i ^ (1 << j)]
    return max((i.bit_count() for i, v in enumerate(values) if v), default=-1)


def folded_word(d, a, records, output, modular):
    mask = (1 << (1 << d)) - 1
    values = [0, mask]+columns(d)
    for x, y, code in records:
        assert 0 <= x < 1 << a and 0 <= y < 1 << a
        u, v = (values[fold(j, len(values), modular)] for j in (x, y))
        values.append(truth(code, u, v, mask))
    return values[fold(output, len(values), modular)]


def test_conditional():
    # Two-bit aligned bank, two tail slots, both pins independently translated.
    bank, size = 4, 4
    directions = 0
    for shift in range(1, 1 << 8):
        j = next(i for i in range(4) if (shift >> (2*i)) & 3)
        code = 10 if j % 2 == 0 else 12
        records = [(0, 0, 15)] + [(0, 0, 0)]*3 + [(4, 4, code)]*2
        moved = records[:size]
        for t in (0, 1):
            moved.append((bank ^ ((shift >> (4*t)) & 3), bank ^ ((shift >> (4*t+2)) & 3), code))
        for modular in (False, True):
            assert folded_word(2, 4, records, 8+j//2, modular) == 15
            assert folded_word(2, 4, moved, 8+j//2, modular) == 0
        directions += 1
    # Parent is the initial 000. Patch its next row (raw x AND raw y) with the chain.
    degrees_seen = []
    for count in range(1, 6):
        cmp = []
        for x in range(1 << (2*count)):
            gates = [(0, 0, 15)]*3 + [(0, 0, 0)]
            last = 1
            for j in range(count):
                gates.append((last, 4+((x >> (2*j)) & 3), 8))
                last = 3+len(gates)
            gates.extend([(2, 3, 8), (last, last+1, 8)])
            w = folded_word(2, 4, gates, last+2, True)
            assert w == folded_word(2, 4, gates, last+2, False)
            assert w & 7 == 0 and w in (0, 8)
            cmp.append(int(w == 0))
        degrees_seen.append(anf_degree(cmp))
        assert degrees_seen[-1] == 2*count
    # Tiny parent. Enumerate its full affine span and all translation symmetries.
    spans = []
    for modular in (False, True):
        support = set()
        for x, y, c, out in product(range(4), range(4), range(16), range(4)):
            if not folded_word(1, 2, [(x, y, c)], out, modular) & 1:
                support.add(x | (y << 2) | (c << 4) | (out << 8))
        base = min(support)
        span = rank(x ^ base for x in support)
        stabilizer = [x ^ base for x in support if all(y ^ x ^ base in support for y in support)]
        assert span >= 8 and len(stabilizer) == 1 << rank(stabilizer)
        spans.append((len(support), span, rank(stabilizer)))
    # Test (10)'s abstract inequalities on random triangular affine-product maps.
    for _ in range(160):
        n, width, products = 6, 9, RNG.randrange(7)
        ops = [(RNG.randrange(1 << (n+j+1)), RNG.randrange(1 << (n+j+1)))
               for j in range(products)]
        read = [RNG.randrange(1 << (n+products+1)) for _ in range(width)]
        raw = [v & ((1 << n)-1) for op in ops for v in op]
        u = rank(raw)

        def evaluate(x):
            v = x | (1 << n)
            for j, (a, b) in enumerate(ops):
                z = (a & v).bit_count() & (b & v).bit_count() & 1
                v |= z << (n+1+j)
            return pack((a & v).bit_count() & 1 for a in read)

        outputs = [evaluate(i) for i in range(1 << n)]
        support = set(outputs)
        dim = rank(x ^ outputs[0] for x in outputs)
        assert len(support) << products >= 1 << dim
        kernel = [i for i in range(1 << n) if not any((i & a).bit_count() & 1 for a in raw)]
        assert len(kernel) == 1 << (n-u)
        translations = {outputs[i] ^ outputs[0] for i in kernel}
        assert all(y ^ h in support for h in translations for y in support)
        assert len(support) <= len(translations) << u
    print("conditional", directions, "degrees", degrees_seen, "fiber/span/stabilizer", spans)


if __name__ == "__main__":
    print("wrapper", len(os.sched_getaffinity(0)), os.nice(0),
          resource.getrlimit(resource.RLIMIT_AS)[0], __debug__, sys.warnoptions, sys.dont_write_bytecode)
    test_graph()
    test_branch()
    test_protocol()
    test_storage()
    test_bills()
    test_counts()
    test_tails()
    test_conditional()
