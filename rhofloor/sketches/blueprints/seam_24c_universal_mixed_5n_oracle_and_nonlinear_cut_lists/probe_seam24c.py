#!/usr/bin/env python3
"""Finite stress tests for Seam 24C. Use the pinned command in the report."""

import os
import random
import resource
import sys
from collections import Counter
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")
assert len(os.sched_getaffinity(0)) == 1
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
assert os.nice(0) >= 10 and sys.dont_write_bytecode
assert "error" in sys.warnoptions
rng = random.Random(2403)


def lg(x):
    """Ceiling binary log."""
    assert x > 0
    return (x - 1).bit_length()


def ceildiv(x, y):
    return (x + y - 1) // y


def bit(word, i):
    return (word >> i) & 1


def pack(bits):
    return sum(b << j for j, b in enumerate(bits))


def truth(d, f):
    return pack(f(x) for x in range(1 << d))


def apply_gate(code, args, mask):
    """Vectorized truth-code application. First pin is least significant."""
    out = 0
    for i in range(1 << len(args)):
        if bit(code, i):
            term = mask
            for j, x in enumerate(args):
                term &= x if bit(i, j) else mask ^ x
            out |= term
    return out


def uniform_sources(n, free, fixed):
    mask = (1 << (1 << len(free))) - 1
    cols = [mask * bit(fixed, j) for j in range(n)]
    for j, v in enumerate(free):
        cols[v] = truth(len(free), lambda x: bit(x, j))
    return cols, mask


def test_mixed():
    # Vertices 0 through n-1 are raw. Constants use -1 and -2.
    # No independent random function per oracle vertex.
    metrics = Counter()
    for trial in range(2800):
        n = rng.randrange(5, 14)
        oracle = {r: rng.getrandbits(1 << r) for r in range(1, 7)}
        dag = {}

        def put(args, ordinary):
            v = n + len(dag)
            code = rng.randrange(16) if ordinary else oracle[len(args)]
            dag[v] = (tuple(args), ordinary, code)
            return v

        def pick():
            return rng.randrange(-2, n + len(dag))

        # Deliberate reconvergence, competing mergers, repeated and dead pins.
        for _ in range(rng.randrange(1, 2 * n)):
            ordinary = rng.randrange(2)
            size = 2 if ordinary else rng.randrange(1, 7)
            put([pick() for _ in range(size)], ordinary)
        layer = list(range(n)) + [n + len(dag) - 1]
        if trial % 3 == 0:
            layer += list(range(n))
        rng.shuffle(layer)
        while len(layer) > 1:
            count = rng.randrange(2, min(len(layer), 5) + 1)
            args = [layer.pop() for _ in range(count)]
            if rng.randrange(4) == 0:
                args.append(pick())
            layer.insert(0, put(args, len(args) == 2 and rng.randrange(2)))
        output = layer[0]
        used = {output}
        fan = Counter()
        for v in reversed(dag):
            if v in used:
                args = dag[v][0]
                fan.update(args)
                used.update(u for u in args if u >= 0)
        assert set(range(n)) <= used
        gates = [v for v in dag if v in used]
        cost = sum(1 if dag[v][1] else len(dag[v][0]) for v in gates)
        g = sum(not dag[v][1] for v in gates)
        excess = sum(fan[v] - 1 for v in used if v != output) + fan[-1] + fan[-2]
        assert excess == cost - g - n + 1
        live, stops, mergers, loss = {}, [], [], []
        for v in sorted(used):
            arriving = [v] if v < n else [live[u] for u in dag[v][0] if u in live]
            if len(arriving) >= 2:
                mergers.append((v, arriving))
            elif len(arriving) == 1:
                if fan[v] == 1:
                    live[v] = arriving[0]
                elif fan[v] > 1:
                    stops.append((v, arriving[0]))
                else:
                    loss.append(arriving[0])
        all_marks = loss + [x for v, x in stops] + [x for v, xs in mergers for x in xs]
        assert sorted(all_marks) == list(range(n)) and len(loss) <= 1
        fixed = rng.getrandbits(n)

        def evaluate(free):
            cols, mask = uniform_sources(n, free, fixed)
            val = dict(enumerate(cols))
            val.update({-1: 0, -2: mask})
            for v in gates:
                args, _, code = dag[v]
                val[v] = apply_gate(code, [val[u] for u in args], mask)
            return val, mask

        if len(mergers) >= 2:
            x, y = mergers[0][1][:2]
            z = mergers[1][1][0]
            val, _ = evaluate([x, y, z])
            f = val[output]
            assert len({(bit(f, j), bit(f, j + 4)) for j in range(4)}) <= 2
            assert f != truth(3, lambda a: bit(a, bit(a, 2)))
            metrics["two_mergers"] += 1
        if len(stops) < 2:
            continue
        k = min(len(stops), rng.randrange(2, 6))
        free = [x for v, x in stops[-k:]]
        first = stops[-k][0]
        R = sum(fan[v] - 1 for v in used if v >= first and v != output)
        assert R <= excess - len(stops) + k
        val, mask = evaluate(free)
        # Each reachable signal is a unary map of a source or retained gate.
        # Eliminate unary chains without passing any full truth column as advice.
        nodes = {x: (x, 2) for x in free}
        values = {x: val[x] for x in free}
        kept = named = 0

        def substitute(base, unary):
            return apply_gate(unary, [values[base]], mask)

        for v in gates:
            args, _, code = dag[v]
            positions = [i for i, u in enumerate(args) if u in nodes]
            if not positions:
                assert val[v] in (0, mask)
                continue
            if fan[v] > 1:
                assert v >= first
            if len(positions) == 1:
                parent = args[positions[0]]
                base, fn = nodes[parent]
                unary = pack(bit(code, pack(bit(fn, a) if u == parent else bit(val[u], 0)
                                            for u in args)) for a in range(2))
                nodes[v] = (base, unary)
            else:
                kept += 1
                named += len(positions)
                pins = [substitute(*nodes[u]) if u in nodes else val[u] for u in args]
                values[v] = apply_gate(code, pins, mask)
                nodes[v] = (v, 2)
                if any(v == w for w, x in stops[-k:]):
                    metrics["side_at_stop"] += 1
            assert substitute(*nodes[v]) == val[v]
        assert substitute(*nodes[output]) == val[output]
        assert named - kept <= k - 1 + R
        assert kept <= k - 1 + R and named <= 2 * (k - 1 + R)
        metrics["replays"] += 1
    assert min(metrics[name] for name in ("two_mergers", "side_at_stop", "replays")) > 10
    print("Mixed DAGs", 2800, dict(sorted(metrics.items())))


def test_extension():
    # Tiny one-free-call model. Each row is constant or a unary map of a cell.
    rows, cells = 10, 12
    programs = [[(rng.randrange(cells), rng.randrange(1, 3)) for _ in range(rows)]
                for _ in range(18)]
    programs.append([(j, 2) for j in range(rows)])
    frozen = next(set(t) for r in range(cells + 1) for t in combinations(range(cells), r)
                  if all(len({a for a, _ in prog} - set(t)) <= rows - 6 for prog in programs))
    union = set()
    for prog in programs:
        names = sorted({a for a, _ in prog} - frozen)
        tables = set()
        for z in range(1 << len(names)):
            assignment = dict(zip(names, (bit(z, j) for j in range(len(names)))))
            tables.add(pack(bit(fn, assignment.get(a, 0)) for a, fn in prog))
        assert len(tables) == 1 << len(names)
        union.update(tables)
    assert len(union) <= len(programs) * (1 << (rows - 6)) < 1 << rows
    # Actual literal repair at the matching finite combinatorial boundary.
    for f in combinations(range(16), 3):
        p = next(i for i in range(4) if not any(4 * i + j in f for j in range(4)))
        for target in range(16):
            table = {x: 0 for x in f}
            table.update({4 * p + j: bit(target, j) for j in range(4)})
            assert pack(table[4 * p + j] for j in range(4)) == target
    print("Extension", len(frozen), "frozen,", len(union), "of 1024 reachable, 8960 repairs")


def test_child():
    # A single tagged table stores descriptions and every applicable A value.
    trials = 300
    for _ in range(trials):
        m = rng.randrange(1, 5)
        c = rng.randrange(1, 4)
        w = c * m
        p = rng.randrange(1, 5)
        oracle = [rng.getrandbits(1 << j) for j in range(w + 1)]
        child = {1 << (w + 16) | 1 << j | y: bit(oracle[j], y)
                 for j in range(w + 1) for y in range(1 << j)}
        menus = {}
        width = lg(m + 2)
        for _ in range(40):
            j = rng.randrange(1, w + 1)
            pins = [rng.randrange(m + 2) for _ in range(j)]
            desc = j + (sum(v << (b * width) for b, v in enumerate(pins)) << lg(w + 1))
            col = truth(m, lambda x: bit(oracle[j], pack(
                bit(x, v) if v < m else v - m for v in pins)))
            menus[col] = min(desc, menus.get(col, desc))
        tables = rng.choices(list(menus), k=1 << p)
        desc_len = lg(w + 1) + w * width
        for i, table in enumerate(tables):
            child.update({(i << 7) | z: bit(menus[table], z) for z in range(desc_len)})
        for i, table in enumerate(tables):
            desc = pack(child[(i << 7) | z] for z in range(desc_len))
            j = desc % (1 << lg(w + 1))
            desc >>= lg(w + 1)
            pins = [(desc >> (z * width)) % (1 << width) for z in range(j)]
            recovered = 0
            for x in range(1 << m):
                addr = pack(bit(x, v) if v < m else v - m for v in pins)
                recovered |= child[1 << (w + 16) | 1 << j | addr] << x
            assert recovered == table
    checks = 0
    for c, power in product((1, 2, 5, 13), (32, 64, 128)):
        v = 1 << power
        for step in range(1, 13):
            m = v // (c + 1)
            u = c * m + lg((m + 2)**5) + 32
            assert 2 * (c + 1) * u <= (2*c + 1) * v
            v = u
            checks += 1
    print("Shared child", trials, "reconstructions,", checks, "contractions")


def test_menu_budget():
    count = 0
    for D, exp in product((1, 5, 32, 1000), (20, 32, 128, 512)):
        n = 1 << exp
        k = lg((50 + 5 * D) * n)
        h = ceildiv(D * n, exp) + 3 * k + 2
        desc = 30 * n + 8 * h + (2*h + 1) * (2 + lg(k + h + 2))
        merger = 2 + lg(3*n + 1) + 3*n + (k + 1) * lg(1 + 12*n*k)
        assert max(desc, merger) + 1 < 1 << k
        assert k * exp + 2*k + 3 < n
        count += 1
    print("Menu finite bounds", count)



class Binary:
    """Small DAG with exact truth columns and the 22B cone convention."""

    def __init__(self, d, q):
        self.d, self.q = d, q
        self.Q = 1 << q
        self.P = 1 << (d - q)
        cols, self.mask = uniform_sources(d, range(d), 0)
        self.cols = [0, self.mask] + cols
        self.gates = {}

    def gate(self, a, b, code):
        idx = len(self.cols)
        self.cols.append(apply_gate(code, [self.cols[a], self.cols[b]], self.mask))
        self.gates[idx] = (a, b, code)
        return idx

    def crossings(self, output):
        first, last = {}, {}
        low = (1 << self.Q) - 1
        activity = []
        for j in range(self.P):
            keep, stack = set(), [output]
            while stack:
                v = stack.pop()
                if v not in self.gates or v in keep:
                    continue
                if ((self.cols[v] >> (j*self.Q)) & low) in (0, low):
                    continue
                keep.add(v)
                first.setdefault(v, j)
                last[v] = j
                stack.extend(self.gates[v][:2])
            activity.append(sum(self.gates[v][2].bit_count() % 2 for v in keep))
        ct = [sum(first[v] <= j < last[v] and self.gates[v][2].bit_count() % 2
                  for v in first) for j in range(self.P - 1)]
        assert sum(activity) <= sum(c.bit_count() % 2 for _, _, c in self.gates.values()) + sum(ct)
        return max(ct, default=0)

    def localize(self, output, keep):
        b = Binary(self.d, self.q)
        indicators = [1]
        for x in reversed(range(self.q + 2, self.d + 2)):
            indicators = [b.gate(old, x, 8 if value else 2)
                          for old in indicators for value in range(2)]
        for j, v in enumerate(indicators):
            assert b.cols[v] == ((1 << self.Q) - 1) << (j*self.Q)
        ids = list(range(self.d + 2))
        duplicated = 0
        for v, (x, y, code) in self.gates.items():
            if code.bit_count() % 2 and v not in keep:
                duplicated += 1
                masked = [b.gate(b.gate(ids[x], ids[y], code), z, 8) for z in indicators]
                cur = masked[0]
                for w in masked[1:]:
                    cur = b.gate(cur, w, 6)
            else:
                cur = b.gate(ids[x], ids[y], code)
            assert self.cols[v] == b.cols[cur]
            ids.append(cur)
        assert b.crossings(ids[output]) <= len(keep)
        assert len(b.gates) == len(self.gates) + (3*self.P-2)*duplicated + 2*self.P - 2


def test_relay():
    trials, changed = 0, 0
    for d, q in ((4, 2), (6, 3), (7, 5), (8, 4)):
        relay = Binary(d, q)
        xy = relay.gate(2, 3, 8)
        assert relay.crossings(relay.gate(xy, 0, 6)) == 1
        if q >= 3:
            assert relay.crossings(relay.gate(xy, 4, 6)) == 1
        # The constant cancellation can stop the traversal.
        assert relay.crossings(relay.gate(xy, xy, 6)) == 0
        for _ in range(85):
            net = Binary(d, q)
            out = net.gate(2, 3, 8)
            for _ in range(rng.randrange(3, 22)):
                other = rng.randrange(len(net.cols))
                out = net.gate(out, other, rng.choice((6, 6, 8, 14, rng.randrange(16))))
            changed += bool(net.crossings(out))
            nonlinear = [v for v, (_, _, code) in net.gates.items() if code.bit_count() % 2]
            net.localize(out, set())
            net.localize(out, set(nonlinear[::2]))
            trials += 2
    assert changed > 50
    print("Relay", trials, "simulations,", changed, "originals with nonlinear crossings")


def root10(x):
    lo, hi = 0, (1 << ceildiv(x.bit_length(), 10))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**10 < x:
            lo = mid
        else:
            hi = mid
    assert (hi-1)**10 < x <= hi**10
    return hi


def test_large_sizes():
    samples = []
    for exp in (512, 1024, 2048):
        N = 1 << exp
        for s in (5*N, root10(N**11)):
            a = lg(s + N + 2)
            b = (2*s + 1)*a + 4*s
            d = lg(2*b)
            M = 1 << d
            P = M // N
            assert 4*a*s < M <= 16*d*s
            assert (s+1)*a + 6*s + 2*a + 8 + 6*N < b
            h = 1 << (48 + lg(d*d))
            k, v = h // 4096, d - lg(h)
            A, B = 1 << ceildiv(v, 2), 1 << (v//2)
            L = v // 4
            J = ceildiv(B, L)
            extra = 2*h+d+(v+k)*h+v+3*k+1
            total = 2*(2*(A+B)+v+J*L*(1 << L)+k*A*(J+1))+extra
            mc = 2*(2*(A+B)+k*A)+extra
            routed = total + (3*P-2)*mc + 2*P + d
            assert h > 8*(1 << 40)*(v+2) and 22*(h >> 20) < k
            assert routed < s and (M >> 42) >= (N >> 48)
            assert (1 << (exp//2))*P < s and 2*(1 << ceildiv(d, 2))+1 < s
            for shift in (0, 6, 10):
                u = d - shift
                B = 1 << lg(u**4)
                A = (1 << u)//B
                L = u - lg(u**8)
                J = ceildiv(B, L)
                price = 2*(A+B)+u+J*L*(1 << L)+A*(J+1)
                wires = B*lg(B)+J*(L+3)*(1 << L)+A*(J+u)
                if shift == 0:
                    full = price + (3*P-2)*2*B + 2*P + d
                    assert full*d < 2*M
                else:
                    assert price < s and wires < s
            bank = 1 << ((s // lg(s)).bit_length()-1)
            assert bank > d+2 and (s-2*bank)*lg(bank)*3 > b
            samples.append((d, routed * 10000 // s, full * d * 1000 // M))
    print("Scale (d, routed/s x 10000, full*d/M x 1000)", samples)


def test_depth3():
    lo = [truth(4, lambda x: int((x & 3) != i)) for i in range(4)]
    hi = [truth(4, lambda x: int((x >> 2) == i)) for i in range(4)]
    for word in range(1 << 16):
        computed = 0
        for i in range(4):
            row = hi[i]
            for j in range(4):
                if not bit(word, 4*i+j):
                    row &= lo[j]
            computed |= row
        assert computed == word
    print("Depth three", 1 << 16, "tables")


def affine_fiber(rows, cols):
    pivots = {}
    for a, z in rows:
        while a:
            pos = a.bit_length() - 1
            if pos not in pivots:
                pivots[pos] = (a, z)
                break
            b, t = pivots[pos]
            a, z = a ^ b, z ^ t
        if not a and z:
            return 0
    return 1 << (cols - len(pivots))


def test_rm():
    # Stronger tiny parameters than the asymptotic sufficient inequality.
    Q, P, radius = 16, 3, 1
    rows = [1 | (x << 1) for x in range(Q)]
    cols = 5
    polynomials = [pack((a & z).bit_count() % 2 for a in rows) for z in range(1 << cols)]
    errors = [0] + [1 << i for i in range(Q)]
    words = Counter(p ^ e for p in polynomials for e in errors)
    assert sum(words.values()) == (1 << cols)*(1+Q)
    tests = 0

    def local(mask, target):
        nonlocal tests
        where = [i for i in range(Q) if bit(mask, i)]
        first = sum(affine_fiber([(rows[i], bit(target ^ e, i)) for i in where], cols)
                    for e in errors)
        free = Q - len(where)
        second = sum(sum(comb(free, j) for j in range(radius + 1 -
                                                       ((p ^ target) & mask).bit_count()))
                     for p in polynomials)
        actual = sum(m for w, m in words.items() if not ((w ^ target) & mask))
        assert first == second == actual
        tests += 1
        return first

    # Include arbitrary nonconsecutive prescriptions with contradictions.
    for _ in range(300):
        local(rng.getrandbits(Q), rng.getrandbits(Q))
    orders = [list(range(P*Q))]
    for _ in range(4):
        perm = orders[0].copy()
        rng.shuffle(perm)
        orders.append(perm)

    def mass(prefix, length):
        out = 0
        for order in orders:
            counts, exceptions = [], []
            for j in range(P):
                block = order[j*Q:(j+1)*Q]
                mask = pack(int(x < length) for x in block)
                target = pack(bit(prefix, x) for x in block)
                counts.append(local(mask, target))
                exceptions.append(1 << (Q - mask.bit_count()))
            a, b, c = counts
            x, y, z = exceptions
            out += a*b*c + x*b*c + a*y*c + a*b*z
        return out

    parent = mass(0, 0)
    assert parent < 1 << (P*Q)
    prefix = 0
    for j in range(P*Q):
        left = mass(prefix, j+1)
        right = mass(prefix | (1 << j), j+1)
        assert left + right == parent
        if right < left:
            prefix |= 1 << j
        parent = min(left, right)
    assert parent == 0
    for order in orders:
        blocks = [pack(bit(prefix, i) for i in order[j*Q:(j+1)*Q]) for j in range(P)]
        assert sum(b in words for b in blocks) < 2
    # For every nonzero input exactly 1/2^t of the independent masks all vanish.
    rs_cases = 0
    for dim, t in ((2, 3), (3, 3), (4, 2)):
        for x in range(1 << dim):
            failures = 0
            for masks in product(range(1 << dim), repeat=t):
                y = 1
                for a in masks:
                    y *= 1 ^ ((a & x).bit_count() % 2)
                failures += (1 ^ y) != bool(x)
                rs_cases += 1
            assert failures == (1 << ((dim - 1)*t) if x else 0)
    print("RM", tests, "local counts, hole", hex(prefix), "OR mask tests", rs_cases)



def degree(values):
    coeff = bytearray(values)
    assert len(coeff) == 1 << lg(len(coeff))
    step = 1
    while step < len(coeff):
        for start in range(0, len(coeff), 2 * step):
            for j in range(start, start + step):
                coeff[j+step] ^= coeff[j]
        step *= 2
    return max((j.bit_count() for j, b in enumerate(coeff) if b), default=-1)


def pointer(u, length, mod):
    return u % length if mod else (u if u < length else 0)


def source_words(d):
    cols, mask = uniform_sources(d, range(d), 0)
    return [0, mask] + cols


def histogram(d, a, s, length):
    mask = (1 << length) - 1
    base = Counter(v & mask for v in source_words(d))
    start = tuple(base[i] for i in range(1 << length))
    states = Counter({start: 1})
    for j in range(s):
        nxt = Counter()
        for hist, weight in states.items():
            bins = list(hist)
            bins[0] += (1 << a) - d - 2 - j
            assert sum(bins) == 1 << a
            for x, cx in enumerate(bins):
                if not cx:
                    continue
                for y, cy in enumerate(bins):
                    if not cy:
                        continue
                    for code in range(16):
                        result = list(hist)
                        result[apply_gate(code, [x, y], mask)] += 1
                        nxt[tuple(result)] += weight * cx * cy
        states = nxt
    totals = Counter()
    for hist, weight in states.items():
        for j, count in enumerate(hist):
            totals[j] += weight * (count + int(j == 0) * ((1 << a) - d - 2 - s))
    assert sum(totals.values()) == 1 << ((2*s+1)*a + 4*s)
    return totals


def direct_fold(d, a, s, mod):
    # Aggregate only identical ordered records of truth columns.
    base = tuple(source_words(d))
    states = Counter({base: 1})
    for _ in range(s):
        nxt = Counter()
        for sources, weight in states.items():
            pool = [sources[pointer(j, len(sources), mod)] for j in range(1 << a)]
            for x, y, code in product(pool, pool, range(16)):
                out = apply_gate(code, [x, y], sources[1])
                nxt[sources+(out,)] += weight
        states = nxt
    totals = Counter()
    for sources, weight in states.items():
        for j in range(1 << a):
            totals[sources[pointer(j, len(sources), mod)]] += weight
    return totals


def test_folding():
    d, a = 5, 4
    sources = source_words(d)
    degrees = []
    for mod in (False, True):
        # N=6, s=1, a=4, d=5. All 16-bit strings, without validity rejection.
        tables = []
        for x, y, code in product(range(16), repeat=3):
            z = apply_gate(code, [sources[pointer(i, 7, mod)] for i in (x, y)], sources[1])
            pool = sources+[z]
            tables.extend(pool[pointer(i, 8, mod)] for i in range(16))
        assert len(tables) == 65536 and len(set(tables)) == 112
        weighted = Counter(tables)
        assert weighted == direct_fold(d, a, 1, mod)
        for l in (1, 2, 4, 8):
            mask = (1 << l)-1
            counts = Counter(t & mask for t in tables)
            if not mod:
                assert counts == histogram(d, a, 1, l)
            degrees.append(degree(int(t & mask == 0) for t in tables))
            assert degrees[-1] >= 16 - lg(counts[0])
        # Verify (14) for the complete fiber of smallest mass.
        p = min(weighted, key=weighted.get)
        deg = degree(int(t == p) for t in tables)
        assert weighted[p] * (1 << deg) >= len(tables)
        assert 1 << deg >= len(weighted)
        degrees.append(deg)
        # Surjective first-one retagging, scaled by one core for each table.
        # Every fallback has size at most d. Use a toy image closed under them.
        toy = set(tables) | {1 << i for i in range(32)}
        tagged = []
        for core, tag in product(sorted(toy), range(64)):
            fallback = 1 << tag if tag < 32 else 0
            tagged.append(core if core & -core == fallback else fallback)
        assert set(tagged) == toy
        for l in range(33):
            assert sum(not (w & ((1 << l)-1)) for w in tagged) == (64-l)*len(toy)
    folded = []
    for mod in (False, True):
        d, a, s = 2, 3, 2
        b = (2*s+1)*a + 4*s
        totals = direct_fold(d, a, s, mod)
        assert sum(totals.values()) == 1 << b
        if not mod:
            for l in range(1, 5):
                shortened = Counter()
                for table, count in totals.items():
                    shortened[table % (1 << l)] += count
                assert shortened == histogram(d, a, s, l)
        w = Counter(pointer(i, d+2+s, mod) for i in range(1 << a))
        for x in range(1 << d):
            formula = (1 << (b-a-1)) * (
                2*w[1] + 2*sum(w[2+j]*bit(x, j) for j in range(d))
                + sum(w[d+2+i] for i in range(s)))
            assert formula == sum(num for table, num in totals.items() if bit(table, x))
        folded.append(totals[0])
    assert folded[0] != folded[1]
    print("Total evaluators degrees [zeros 1,2,4,8, rare]", degrees,
          "two-gate zero fibers", folded)


def test_chain():
    # Actual b-bit parameters, with small banks and only the free bits enumerated.
    cases = []
    for N, s, u in ((8, 34, 4), (16, 35, 4), (32, 36, 4)):
        a = lg(s + N + 2)
        b = (2*s+1)*a + 4*s
        d = lg(2*b)
        B = 1 << u
        assert B > d+2
        t = s-2*B
        assert t > 0
        vals = []
        base = source_words(d)
        for z in range(1 << (u*t)):
            pool = base.copy()
            for _ in range(2*B):
                pool.append(0 if len(pool) == 2*B-1 else pool[1])
            previous = 1
            for i in range(t):
                idx = B + ((z >> (i*u)) & (B-1))
                assert idx < len(pool) and previous < len(pool) <= 1 << a
                assert idx % len(pool) == idx
                pool.append(pool[idx] & pool[previous])
                previous = len(pool) - 1
            assert pool[-1] in (0, pool[1])
            vals.append(int(pool[-1] == 0))
        assert degree(vals) == u*t and vals.count(0) == (B-1)**t
        cases.append((u, t, u*t))
    assert cases
    print("Legal-pointer degree (u, chain length, degree)", cases)


def test_switched():
    # All truth functions on two witness bits as 4-bit verifier codes.
    # Group the switch by its exact two multiplicities.
    N, m, h, L = 4, 2, 16, 8
    r = N + 1
    unit = ((1 << h)-1) << (L-N-m)
    counts = Counter()
    for core in range(1 << L):
        code = core % (1 << N)
        z = (core >> N) % (1 << m)
        counts[rng.randrange(1 << r)] += 1
        counts[(1 | (code << 1)) if bit(code, z) else 0] += (1 << h)-1
    assert sum(counts.values()) == 1 << (L+h)
    for code in range(1 << N):
        value = counts[1 | (code << 1)]
        assert value // unit == code.bit_count()
        threshold = 1 << (L + ceildiv(r, 2))
        # Exact comparisons at both ends of the 2^(0.49 r) tolerance.
        if code:
            assert value**100 > (threshold**100 << (49*r))
        else:
            assert value**100 << (49*r) < threshold**100
    print("Switched counts", len(range(1 << N)), "verifiers")


def test_walk():
    # A full 6-bit projection, with heavily skewed positive multiplicities.
    # Error factors are rational and deliberately include overestimates.
    costs, checks = [], 0
    for _ in range(120):
        image = list(range(64)) + [rng.randrange(64) for _ in range(320)]
        image.extend([rng.randrange(64)] * (1024 - len(image)))
        rng.shuffle(image)
        p, l, count = 0, 0, len(image)
        for q in rng.choice(((1, 2, 3), (2, 2, 2), (3, 1, 2), (1, 3, 1, 1))):
            l += q
            true = Counter(x % (1 << l) for x in image)
            options = [p | (z << (l-q)) for z in range(1 << q)]
            assert sum(true[x] for x in options) == count
            num = (0, 5, 6, 8)[q]
            assert num**100 <= 4**100 << (49*q)
            estimates = {x: rng.randint(true[x], num*true[x]//4) for x in options}
            p = min(options, key=estimates.get)
            count = true[p]
            est = estimates[p]
            assert count > 0 and count**100 << (51*l) <= len(image)**100
            assert est**100 << (51*l - 49*q) <= len(image)**100
            # Synthetic predicate with exactly this mass, inputs in fixed order.
            degree_est = degree(int(x < est) for x in range(len(image)))
            assert 100*degree_est >= 51*l - 49*q
            checks += 1
        costs.append(degree(int(x == p) for x in image))
    print("Shrinking walks", checks, "boundaries, final degree range", min(costs), max(costs))


def test_local_masks():
    # All one-product masks on four local bits, including padding and duplications.
    d = 4
    inputs = source_words(d)[1:]
    bank = [0]
    for v in inputs:
        bank += [z ^ v for z in bank]
    assert len(set(bank)) == 32
    words = Counter(c ^ ((a & b) if enabled else 0)
                    for a, b, c, enabled in product(bank, bank, bank, range(2)))
    expected = 1 + 2*(d+1) + d+1
    assert sum(words.values()) == 1 << expected
    assert set(bank) <= set(words)
    for code in range(16):
        for a, b in product(bank, repeat=2):
            assert apply_gate(code, [a, b], inputs[0]) in words
    for _ in range(100):
        mask = rng.randrange(1 << 16)
        prefix = rng.choice(list(words)) & mask
        if mask == 65535:
            continue
        first = (mask+1) & ~mask
        mass = sum(z for x, z in words.items() if (x & mask) == prefix)
        kids = [sum(z for x, z in words.items() if x & (mask | first) == (prefix | value))
                for value in (0, first)]
        assert sum(kids) == mass
    print("Affine masks", 1 << expected, "descriptions,", len(words), "tables")


def test_grouped():
    runs = 0
    for high, low, limit in ((1, 3, 3), (3, 2, 1), (4, 4, 5), (4, 5, 4)):
        A, B = 1 << high, 1 << low
        J = ceildiv(B, limit)
        highs = [truth(high+low, lambda x: int((x >> low) == i)) for i in range(A)]
        lows = [truth(high+low, lambda x: int((x % B) == j)) for j in range(B)]
        for _ in range(150):
            word = rng.getrandbits(A*B)
            out, cost = 0, A*high + B*low
            for start in range(0, B, limit):
                width = min(limit, B-start)
                groups = {}
                for i in range(A):
                    pattern = (word >> (B*i+start)) % (1 << width)
                    groups.setdefault(pattern, []).append(i)
                for pattern, rows in groups.items():
                    if not pattern:
                        continue
                    x = y = 0
                    for i in rows:
                        x ^= highs[i]
                    for j in range(width):
                        if bit(pattern, j):
                            y ^= lows[start+j]
                    out ^= x & y
                    cost += len(rows) + pattern.bit_count() + 3
            assert out == word
            assert cost <= A*(high+low+J) + B*low + J*(limit+3)*(1 << limit)
            runs += 1
    print("Grouped row tests", runs)


def main():
    test_mixed()
    test_extension()
    test_child()
    test_menu_budget()
    test_relay()
    test_large_sizes()
    test_depth3()
    test_rm()
    test_folding()
    test_chain()
    test_switched()
    test_walk()
    test_local_masks()
    test_grouped()
    print("All checks passed.")


if __name__ == "__main__":
    main()
