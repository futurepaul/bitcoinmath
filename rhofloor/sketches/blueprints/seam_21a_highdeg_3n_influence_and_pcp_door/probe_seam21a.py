"""Finite checks for Seam 21A. No external inputs. Run with the report's wrapper."""
import itertools as it
import math
import os
import random
import resource
import sys
from collections import Counter
from functools import reduce
from operator import xor

assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert os.sched_getaffinity(0) == {4} and os.nice(0) == 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1048576 * 1024
R = random.Random(210428)


def parity(x):
    return x.bit_count() & 1


def total(items):
    return reduce(xor, items, 0)


def rank(rows):
    piv = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in piv:
                piv[p] = x
                break
            x ^= piv[p]
    return len(piv)


def unit(i):
    # Affine masks have a constant in bit 0.
    return 2 << i


def val(a, x):
    return parity(a & (1 | x << 1))


def restrict(k, eq, forms):
    # Solve affine zeros and parameterize the indicated forms, free bits first.
    piv = {}
    for a in eq:
        while a > 1:
            p = a.bit_length() - 2
            if p not in piv:
                piv[p] = a ^ unit(p)
                break
            a ^= unit(p) | piv[p]
        else:
            if a:
                return None
    repl = [1]

    def sub(a):
        b = 0
        while a:
            bit = a & -a
            b ^= repl[bit.bit_length() - 1]
            a ^= bit
        return b

    j = 0
    for i in range(k):
        if i in piv:
            repl.append(sub(piv[i]))
        else:
            repl.append(unit(j))
            j += 1
    return j, [sub(a) for a in forms]


def gauss(k, eq, lin, pairs):
    flat = restrict(k, eq, [lin] + [a for pair in pairs for a in pair])
    if flat is None:
        return 0
    d, forms = flat
    # q(0), polar rows and values on units suffice.
    def q(x):
        quadratic = sum(val(a, x) * val(b, x) for a, b in zip(forms[1::2], forms[2::2]))
        return val(forms[0], x) ^ (quadratic % 2)
    c = q(0)
    adj = [0] * d
    l = 0
    for i in range(d):
        e = 1 << i
        l |= (q(e) ^ c) << i
        for j in range(i):
            f = 1 << j
            if q(e | f) ^ q(e) ^ q(f) ^ c:
                adj[i] ^= f
                adj[j] ^= e
    live = (1 << d) - 1
    fact = 1
    while True:
        i = next((i for i in range(d) if adj[i]), None)
        if i is None:
            return 0 if l else (-1)**c * fact * (1 << live.bit_count())
        j = adj[i].bit_length() - 1
        live ^= (1 << i) | (1 << j)
        a, b = adj[i] & live, adj[j] & live
        ca, cb = l >> i & 1, l >> j & 1
        c ^= ca * cb
        l = (l & live) ^ (a & b) ^ (ca * b) ^ (cb * a)
        for h in range(d):
            adj[h] = ((adj[h] & live) ^ ((a >> h & 1) * b)
                      ^ ((b >> h & 1) * a)) if live >> h & 1 else 0
        fact *= 2


def cats(k, bits, lin, pairs, stats):
    # Weighted Gauss sum with one factor 2^(1-b) per bit.
    if not bits:
        return gauss(k, [], lin, pairs)
    length = max(1, (len(bits) + 2) // 4)
    pad = 4 * length + 1 - len(bits)
    assert 0 <= pad <= 4
    answer = 0
    for last in range(2):
        ports = iter(bits + [last] + [0] * pad)
        blocks = []
        for j in range(length):
            block = [unit(k+j-1) ^ 1] if j else []
            if j < length - 1:
                block.append(unit(k+j))
            block.extend(next(ports) for _ in range(6 - len(block)))
            blocks.append(block)
        part = 0
        for kinds in it.product(range(4), repeat=length):
            eq = []
            extra = []
            coeff = 1
            for q, block in zip(kinds, blocks):
                coeff *= [10, -6, 60, -15][q]
                if q < 2:
                    eq.append(total(block))
                    if q:
                        extra.extend(it.combinations(block, 2))
                else:
                    eq.extend(a ^ (q - 2) for a in block)
            stats['Gauss calls'] += 1
            part += coeff * gauss(k+length-1, eq, lin, pairs + extra)
        den = 1 << (length-1 + pad + 1-last)
        assert part % den == 0
        answer += part // den
    return answer


def evaluate(x, gates, out):
    for i, (a, b) in gates:
        x |= (val(a, x) * val(b, x)) << i
    return val(out, x)


def dag(n, s):
    return ([(i, (R.getrandbits(i+1), R.getrandbits(i+1)))
             for i in range(n, n+s)], R.getrandbits(n+s+1))


def spectrum(n, gates, out, stats):
    s = len(gates)
    # Rows in each local triple are (z, A, B), with constants stripped.
    cols = [a for i, (u, v) in gates for a in (unit(i), u, v)]
    eq = [(out >> (i+1) & 1) ^ total(unit(j) for j, a in enumerate(cols)
                                      if a & unit(i)) for i in range(n+s)]
    lin = (out & 1) ^ total(unit(j) for j, a in enumerate(cols) if a & 1)
    start = restrict(3*s, eq, [lin] + [unit(j) for j in range(3*s)])
    if start is None:
        stats['inconsistent root'] += 1
        return 0
    raw = rank((a >> 1) & ((1 << n) - 1) for a in cols)
    assert start[0] == 2*s - raw

    def walk(k, f):
        triples = list(zip(f[1::3], f[2::3], f[3::3]))
        todo = []
        forced = []
        bits = []
        for l, a, b in triples:
            if l == 0:
                forced.extend(c for c in (a, b) if c)
            elif l != 1:
                r = rank([l >> 1, a >> 1, b >> 1])
                if r == 1:
                    if a not in (0, l) or b not in (0, l):
                        forced.append(l ^ 1)
                else:
                    todo.append((r, l, a, b))
                bits.append(l)
        if forced:
            stats['forced'] += 1
            step = restrict(k, forced, f)
            return 0 if step is None else walk(*step)
        if todo:
            r, l, a, b = max(todo)
            stats[f'rank {r}'] += 1
            t = 0
            for bit, equations in enumerate(([l, a, b], [l ^ 1])):
                step = restrict(k, equations, f)
                if step is not None:
                    assert step[0] == k - (1 if bit else r)
                    t += walk(*step)
            return t
        stats['terminals'] += 1
        zero = sum(l == 0 for l, a, b in triples)
        pairs = [(a, b) for l, a, b in triples]
        qsum = cats(k, bits, f[0], pairs, stats)
        if bits:
            stats['weighted terminals'] += 1
        return qsum << zero

    scaled = walk(*start) << n
    assert scaled % (1 << s) == 0
    return scaled >> s


def check_counts():
    stats = Counter()
    for m in range(1, 15):
        for k in range(1, 6):
            bits = [R.getrandbits(k+1) for _ in range(m)]
            lin = R.getrandbits(k+1)
            pairs = [(R.getrandbits(k+1), R.getrandbits(k+1)) for _ in range(6)]
            direct = sum((-1)**(val(lin, x) + sum(val(a, x)*val(b, x) for a, b in pairs))
                         << sum(1-val(b, x) for b in bits) for x in range(1 << k))
            assert cats(k, bits, lin, pairs, stats) == direct
    # Exact integer inequalities for the potential via rational brackets.
    num, den = 69545, 100000
    assert num**250 * 2**131 >= den**250
    assert (num * (den+num))**500 <= 2**119 * den**1000
    print("chain stress", stats)
    stats.clear()
    print("n, s, direct counts, pinning cap, dual terminals, raw rank fallback calls")
    for n, s in ((5, 3), (6, 6), (7, 8), (7, 10), (6, 12), (5, 15)):
        visited = fallbacks = 0
        for _ in range(24):
            gates, out = dag(n, s)
            brute = sum((-1)**evaluate(x, gates, out) for x in range(1 << n))
            start = stats['terminals']
            assert spectrum(n, gates, out, stats) == brute
            visited += stats['terminals']-start
            raw = rank((a >> 1) & ((1 << n)-1) for _, pair in gates for a in pair)
            if 762 * raw <= 643 * s:
                fallbacks += 1
            # Also check a translated pair, sharing the entire input-only prefix.
            d = R.randrange(1 << n)
            prefix = next((j for j, (_, pair) in enumerate(gates)
                           if any(a >> (n+1) for a in pair)), s)
            prim = gates[:]
            g = [1] + [unit(i) ^ (d >> i & 1) for i in range(n)]
            for i, (a, b) in gates:
                def sub(mask):
                    return total(h for j, h in enumerate(g) if mask >> j & 1)
                u, v = sub(a), sub(b)
                if i < n+prefix:
                    h, j = a ^ u, b ^ v
                    assert max(h, j) < 2
                    g.append(unit(i) ^ h*b ^ j*a ^ h*j)
                else:
                    g.append(unit(n+len(prim)))
                    prim.append((n+len(prim), (u, v)))
            paired = out ^ total(h for j, h in enumerate(g) if out >> j & 1)
            assert len(prim) == 2*s-prefix
            for x in range(1 << n):
                assert evaluate(x, prim, paired) == (evaluate(x, gates, out) ^
                                                     evaluate(x ^ d, gates, out))
            if len(prim) <= 13:
                check = sum((-1)**evaluate(x, prim, paired) for x in range(1 << n))
                assert spectrum(n, prim, paired, stats) == check
                stats['paired counts'] += 1
        print(n, s, 24, 24*(1 << min(n, s)), visited, fallbacks)
    assert stats['rank 3'] and stats['rank 2'] and stats['weighted terminals']
    print("dual walk", stats)


def table(n, pred):
    return sum(int(pred(x)) << x for x in range(1 << n))


def anf(n, word):
    for i in range(n):
        jump = 1 << i
        word ^= (word << jump) & table(n, lambda x: x >> i & 1)
    return word


def degree(n, word):
    a = anf(n, word)
    return max([i.bit_count() for i in range(1 << n) if a >> i & 1] + [0])


def layers(n, balanced):
    active = [unit(i) for i in range(n)]
    gates = []
    depth = 0
    while len(active) > 1:
        cut = len(active)//2 if balanced else 1
        start = n+len(gates)
        for j in range(cut):
            gates.append((start+j, (active[2*j], active[2*j+1])))
        active = [unit(start+j) for j in range(cut)] + active[cut*2:]
        depth += 1
    return gates, active[0], depth


def mod3(n, residue):
    active = [unit(i) for i in range(n)]
    gates = []
    depth = 0
    while len(active) >= 3:
        new = []
        for i in range(len(active)//3):
            a, b, c = active[3*i:3*i+3]
            k = n + len(gates)
            gates.append((k, (a ^ c, b ^ c)))
            new.extend([a ^ b ^ c, 1 ^ c ^ unit(k)])
            residue = (residue + 1) % 3
        active = new + active[(len(active)//3)*3:]
        depth += 1
    a, b = active
    if residue == 1:
        return gates, a ^ b, depth
    k = n+len(gates)
    gates.append((k, (a ^ int(not residue), b ^ int(not residue))))
    return gates, unit(k), depth+1


def bases(n, h):
    for piv in it.combinations(range(n), h):
        free = [(i, j) for i, p in enumerate(piv) for j in range(p+1, n) if j not in piv]
        for z in range(1 << len(free)):
            rows = [1 << i for i in piv]
            for k, (i, j) in enumerate(free):
                rows[i] |= (z >> k & 1) << j
            yield rows


def affine_flats(n, h):
    for basis in bases(n, h):
        piv = sum(a & -a for a in basis)
        space = [0]
        for row in basis:
            space += [x ^ row for x in space]
        for anchor in range(1 << n):
            if not anchor & piv:
                yield [anchor ^ x for x in space]


def check_mod():
    for n in range(2, 12):
        for balanced in range(2):
            gs, out, depth = layers(n, balanced)
            assert depth == ((n-1).bit_length() if balanced else n-1)
            assert len(gs) == n-1
            assert all(evaluate(x, gs, out) == (x+1 == 1 << n) for x in range(1 << n))
        for b in range(3):
            gs, out, depth = mod3(n, b)
            assert len(gs) <= n-1 and depth <= 2*math.ceil(math.log2(n))
            t = table(n, lambda x: x.bit_count() % 3 == b)
            assert table(n, lambda x: evaluate(x, gs, out)) == t
            if (b+n) % 3:
                assert degree(n, t) == n and len(gs) == n-1
    # Recover the full trit phase on arbitrary embedded information sets.
    recovered = 0
    n = 6
    h = 3
    mask = (1 << n)-1
    for basis in bases(n, h):
        info = sum(v & -v for v in basis)
        for x in range(1 << n):
            def oracle(t, y):
                noise = parity((y & (y >> 2)) ^ (y >> 1))
                return noise ^ (t * int(y.bit_count() % 3 == 0))

            def trit(y):
                m0 = oracle(0, y) ^ oracle(1, y)
                m1 = oracle(0, y | (1 << n)) ^ oracle(1, y | (1 << n))
                return 0 if m0 else 2 if m1 else 1
            y = x ^ (mask ^ info)
            assert 2*(trit(x)+trit(y)-(n-h)) % 3 == (x & info).bit_count() % 3
            recovered += 1
    # F4 row reduction in polynomial basis with w^2=w+1.
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    for h in (1, 3, 5, 7):
        pivots = {}
        for trig in (0, 1):
            for support in range(1 << h):
                if support.bit_count() > h//2:
                    continue
                row = [(1, 2, 3)[x.bit_count()*trig % 3] * int(x & support == support)
                       for x in range(1 << h)]
                for j in range(1 << h):
                    if not row[j]:
                        continue
                    if j not in pivots:
                        inv = (0, 1, 3, 2)[row[j]]
                        pivots[j] = [mul[inv][v] for v in row]
                        break
                    row = [a ^ mul[row[j]][b] for a, b in zip(row, pivots[j])]
        assert len(pivots) == 1 << h
    n = 7
    for d in (0, 1, 2):
        # Random F4 predictors, including polynomials of degree two.
        bound = sum(math.comb(n, j) for j in range(n//2+d+1, n+1))
        mons = [i for i in range(1 << n) if i.bit_count() <= d]
        def errors(cs):
            return sum(total(c for i, c in zip(mons, cs) if i & x == i)
                       != (1, 2, 3)[x.bit_count() % 3] for x in range(1 << n))
        samples = ([R.randrange(4) for _ in mons] for _ in range(400))
        best = min(errors(c) for c in samples)
        assert best >= bound
        print("F4 degree, distance tested, universal bound", d, best, bound)
    print("trit recoveries", recovered)


def quad(n):
    a = R.getrandbits(n+1)
    b = R.getrandbits(n+1)
    return table(n, lambda x: val(a, x) * val(b, x))


def combine(pool):
    return total(p for p in pool if R.getrandbits(1))


def expand(n, v, eq=()):
    a = anf(n, v)
    assert degree(n, v) <= 2
    lin = (a & 1) ^ total(unit(i) for i in range(n) if a >> (1 << i) & 1)
    pairs = [(unit(i), unit(j)) for i in range(n) for j in range(i)
             if a >> ((1 << i) | (1 << j)) & 1]
    return gauss(n, eq, lin, pairs)


def adaptive():
    n, h, q = 7, 6, 2
    flats = list(affine_flats(n, h))
    direction_checks = 0
    for attempt in range(40):
        p = [quad(n) for _ in range(12)]
        z = [combine(p) for _ in range(q)]
        qs = [combine(p) ^ quad(n) ^ quad(n) for _ in range(1 << q)]
        def label(x):
            return sum((a >> x & 1) << i for i, a in enumerate(z))
        word = table(n, lambda x: qs[label(x)] >> x & 1)
        scaled = sum((-1)**parity(b & t) * expand(n, qs[b] ^ total(
            a for i, a in enumerate(z) if t >> i & 1))
                     for b in range(1 << q) for t in range(1 << q))
        assert scaled == ((1 << n)-2*word.bit_count()) * (1 << q)
        fail = False
        for v in range(1, 1 << n):
            drv = table(n, lambda x: ((word >> x) ^ (word >> (x ^ v))) & 1)
            for points in flats:
                c = drv >> points[0] & 1
                slopes = sum((((drv >> points[1 << i]) & 1) ^ c) << i for i in range(h))
                direction_checks += 1
                if all((drv >> x & 1) == c ^ parity(slopes & j)
                       for j, x in enumerate(points)):
                    fail = True
                    break
            if fail:
                break
        if not fail:
            break
    assert not fail
    print("adaptive toy", hex(word), len(flats), direction_checks, "attempt", attempt+1)
    # Count every translated pair by a separate character sum on these prefixes.
    for d in range(1 << n):
        def shift(a):
            return table(n, lambda x: a >> (x ^ d) & 1)
        both = z + [shift(a) for a in z]
        kernels = [total(a for i, a in enumerate(both) if t >> i & 1)
                   for t in range(1 << (2*q))]
        ans = 0
        for code in range(1 << (2*q)):
            sign = qs[code % (1 << q)] ^ shift(qs[code >> q])
            ans += sum((-1)**parity(code & t) * expand(n, sign ^ chi)
                       for t, chi in enumerate(kernels))
        assert ans == ((1 << n) - 2*(word ^ shift(word)).bit_count()) << (2*q)
    print("paired adaptive counts", 1 << n)
    # A genuinely adaptive switch has a nonlinear path collision set.
    assert sum(x & 3 != 3 for x in range(8)) == 6


def growth():
    # Truth tables on every affine 5-flat in seven variables.
    n, h = 7, 5
    p = [quad(n) for _ in range(12)]
    all_terms = p[:]
    stops = [len(p)]
    for _ in range(4):
        fresh = [combine(all_terms) & combine(p) for _ in range(5)]
        all_terms.extend(fresh)
        stops.append(len(all_terms))
    dist = Counter()
    word = total(combine(all_terms) & combine(p) & combine(p) for _ in range(10))
    for pts in affine_flats(n, h):
        def local(t):
            return anf(h, sum((t >> x & 1) << j for j, x in enumerate(pts)))
        xs = list(map(local, all_terms))
        filt = [sum(1 << x for x in range(1 << h) if x.bit_count() >= d)
                for d in range(7)]
        ranks = [max(d for d in range(7) if rank(a & filt[d] for a in xs[:j]) >= 2)
                 for j in stops]
        assert ranks == sorted(ranks)
        dist[(ranks[-1], max(d for d in range(7) if local(word) & filt[d]))] += 1
    print("batch local ranks and readout degree", sum(dist.values()), sorted(dist.items()))
    # Exhaustive small rank-growth test in the quotient by lower degrees.
    n = 6
    mons = [i for i in range(1 << n) if i.bit_count() == 2]
    src = [table(n, lambda x: x & a == a) for a in mons]
    high = sum(1 << i for i in range(1 << n) if i.bit_count() >= 4)
    trials = 0
    for _ in range(60):
        a, b, c = [combine(src) for _ in range(3)]
        if rank([a, b, c]) < 3:
            continue
        for m in range(1, 8):
            x = total(d for i, d in enumerate((a, b, c)) if m >> i & 1)
            assert rank(anf(n, x & y) & high for y in src) >= math.comb(n-2, 2)
            trials += 1
    # Bilinear bias and the coset-square step, with literal uniform averages.
    n = 3
    u = [table(n, lambda x: x >> i & 1) for i in range(3)]
    span = [total(v for i, v in enumerate(u) if m >> i & 1) for m in range(8)]
    for dual in range(256):
        biases = []
        for x in span:
            mat = [sum(parity(x & y & z & dual) << i for i, z in enumerate(u)) for y in u]
            bias = sum((-1)**parity(x & y & z & dual) for y in span for z in span)
            assert bias == (64 >> rank(mat))
            biases.append(bias)
        assert sum(biases[:4]) * 4 * 64 >= (sum(biases)//2)**2
    print("rank extensions", trials, "dual triple biases", 8*256)


def certificates():
    # Three tagged false bits. The common subfunction is arbitrary on three bits.
    checked = 0
    for g in range(256):
        for y in range(8):
            for z in range(2):
                p = g >> y & 1
                assert p*(z)*(p ^ z) == 0
                checked += 1
    # All literal triples and all selectors on two seeds.
    for u, v, w in it.product(range(4), repeat=3):
        for choices in it.product(range(3), repeat=2):
            cost = sum((u, v, w)[choices[x]] >> x & 1 for x in range(2))
            assert (u & v & w).bit_count() <= cost
    # Prefix interpolation across a small MC threshold.
    n = 3
    aff = [table(n, lambda x: val(a, x)) for a in range(16)]
    cheap = {a ^ (b & c) for a, b, c in it.product(aff, repeat=3)}
    assert len(cheap) == 128
    for w in set(range(256)) - cheap:
        j = next(j for j in range(1, 9) if w & ((1 << j)-1) not in cheap)
        assert w & ((1 << (j-1))-1) in cheap and w >> (j-1) & 1
        assert degree(n, w & ((1 << j)-1)) == 3
    print("witness assignments", checked, "selectors", 64*9, "prefix crossings", 256-len(cheap))


def pinning():
    # Exact optimization over adaptive parity tests with degree-bounded leaves.
    n = 6
    gs, out = dag(n-2, 9)
    def f(x):
        y, t, u = x >> 2, x & 1, x >> 1 & 1
        return evaluate(y, gs, out) ^ (t*u * int(y.bit_count() % 3 == 0)) ^ (u*parity(y))
    fg = table(n, f)
    assert degree(n, fg) == n
    words = (fg, 1 << 63, 0xb0b99b7c487fb699)
    memo = {}
    for d in range(n+1):
        for pts in affine_flats(n, d):
            key = sum(1 << x for x in pts)
            degs = [degree(d, sum((word >> x & 1) << i for i, x in enumerate(pts)))
                    for word in words]
            best = [1 if g <= cap else 1000 for g in degs for cap in (1, 2, 3)]
            if max(best) > 1:
                for a in range(1, 1 << d):
                    child = sum(1 << x for j, x in enumerate(pts) if parity(j & a))
                    best = [min(w, l+r) for w, l, r in zip(best, memo[child], memo[key ^ child])]
            memo[key] = best
    cost = memo[(1 << (1 << n))-1]
    assert cost[3:6] == [6, 5, 4] and len(memo) == 26387
    print("affine DP, leaf caps 1/2/3", len(memo), cost)


def tensors():
    # Slice-bias induction. Exhaust all tensors on three copies of two bits.
    high = 0
    for t in range(256):
        low_slices = []
        s = 0
        for i in range(4):
            mat = ((t & 15) if i & 1 else 0) ^ ((t >> 4) if i & 2 else 0)
            r = rank([mat & 3, mat >> 2])
            direct = sum((-1)**parity((total((mat >> (2*j) & 3)
                            for j in range(2) if u >> j & 1)) & v)
                         for u in range(4) for v in range(4))
            assert direct == 16 >> r
            s += direct
            if r < 2:
                low_slices.append(i)
        if s > 32:
            high += 1
            assert len(low_slices) > 1 and rank(low_slices) >= 1
    # The degree-48 image on a matching of 24 pairs and a disjoint selector.
    supports = [3 << (2*j) for j in range(24)]
    selector = 7 << 48
    full = selector | total(supports)
    assert full.bit_count() == 51
    for _ in range(200):
        R.shuffle(supports)
        assert reduce(int.__or__, supports, selector) == full
        assert reduce(int.__or__, supports[:-1] + [supports[0]], selector) != full
    print("high-bias 2x2x2 tensors", high, "of 256, 24-factor checks", 200)


def rational():
    # Exhaust ternary affine numerator/denominator pairs on three bits, poles included.
    vals = [[(cs[0]+sum(cs[i+1] for i in range(3) if x >> i & 1)) % 3
             for x in range(8)] for cs in it.product(range(3), repeat=4)]
    best = 8
    for num in vals:
        for den in vals:
            errors = sum(not b or a != (b*(-1)**parity(x)) % 3
                         for x, (a, b) in enumerate(zip(num, den)))
            best = min(best, errors)
    assert best >= 1
    print("F3 ratios", len(vals)**2, "minimum errors", best)


def scales():
    # Large n represented by its log. Only parameter inequalities, no sampled DAG.
    tested = 0
    for L in (1024, 2048, 4096):
        n = 1 << L
        C, K = 1 << 96, 1024
        inv_b, inv_delta, inv_kappa = 512, 1 << 46, 1 << 30
        last = (math.isqrt(n) // (C*L)).bit_length() - 1
        charge = 0
        for j in range(last+1):
            r = (C*L) << j
            H = min(1+j, 1+last-j)**2
            assert H*r*r <= n
            charge += n//H
            D, t = r//(inv_delta*H), K*H*r*inv_b
            w = n//(2*D*H*inv_b)
            assert D and w >= 4*t and 16*inv_kappa*t <= r*r
            assert 8*inv_kappa*(4*D+60) <= r and t*w*D//2 - 2*D > 4*n*r
            if 20*(96+j+L.bit_length()-1) <= L:
                u = 96+j
                J = (36*L+100*u-1)//(100*u)
                tp = t*J
                assert 16*inv_kappa*tp <= r*r
                assert 4*inv_kappa*(4*D+2+4*J) <= r
            tested += 1
        assert charge < 4*n and 4*r*r > n
    print("scale budgets", tested)


if __name__ == "__main__":
    check_counts()
    check_mod()
    adaptive()
    growth()
    certificates()
    pinning()
    tensors()
    rational()
    scales()
    print("OK", resource.getrusage(resource.RUSAGE_SELF))
