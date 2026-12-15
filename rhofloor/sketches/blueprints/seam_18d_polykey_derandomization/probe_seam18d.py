"""Exact, deterministic small checks for Seam 18D. Run with assertions on."""

from collections import Counter
from functools import cache, reduce
from hashlib import shake_256
from itertools import combinations, product
from math import comb
from operator import xor


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def dot(a, b):
    return (a & b).bit_count() & 1


def mul(a, b, mod):
    top = 1 << (mod.bit_length() - 1)
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= mod
    return c


def power(a, k, mod):
    v = 1
    while k:
        if k & 1:
            v = mul(v, a, mod)
        a = mul(a, a, mod)
        k >>= 1
    return v


def linear(cols, x):
    return reduce(xor, (v for i, v in enumerate(cols) if x >> i & 1), 0)


def complete(equations, bits, known=None, free=None):
    """Write or read free input bits. Independent rows are mandatory."""
    pivots = {}
    for m, value in equations:
        while m:
            j = m.bit_length() - 1
            if j not in pivots:
                pivots[j] = (m, value)
                break
            row, bit = pivots[j]
            m ^= row
            value ^= bit
        else:
            raise AssertionError('dependent linear conditions')
    if known is not None:
        assert all(dot(m, known) == v for m, v in equations)
        return tuple(known >> i & 1 for i in range(bits) if i not in pivots)
    assert len(free) == bits - len(pivots)
    stream = iter(free)
    answer = 0
    for i in range(bits):
        if i in pivots:
            m, v = pivots[i]
            bit = dot(m, answer) ^ v
        else:
            bit = next(stream)
        answer |= bit << i
    assert all(dot(m, answer) == v for m, v in equations)
    return answer


# Polynomials of degree < 8 over GF(32), projected to 4 or 5 bits.
KEY_BITS = 40
MOD = 0b100101


@cache
def forms(x, width):
    p, rows = 1, [0]*width
    for j in range(8):
        for i in range(5):
            y = mul(1 << i, p, MOD)
            for t in range(width):
                rows[t] |= ((y >> t) & 1) << (5*j+i)
        p = mul(p, x, MOD)
    return tuple(rows)


def value(key, x, width):
    return sum(dot(m, key) << i for i, m in enumerate(forms(x, width)))


def constraints(points, width):
    return [(m, (y >> i) & 1) for x, y in points
            for i, m in enumerate(forms(x, width))]


def walk(x, prefix, b, backwards=False):
    a, c = x >> b, x & ((1 << b)-1)
    order = list(enumerate(prefix))
    for j, key in (reversed(order) if backwards else order):
        if j % 2 == 0:
            a ^= value(key, c, 4)
        else:
            c ^= value(key, a, b)
    return (a << b) | c


def events(points, keys, b):
    """Greedy transcript, with a fresh start at the first perfect layer."""
    full = list(range(len(points)))
    active, found = full, False
    records = []
    for j, key in enumerate(keys[:-1]):
        new = [walk(x, keys[:j+1], b) for x in points]
        values = [(x >> b if j % 2 == 0 else x & ((1 << b)-1)) for x in new]
        seen = {}
        was_found = found
        if j == len(keys)-2:
            if not found:
                return records, None
            start = active
        for i in active:
            group = values[i] >> int(j == len(keys)-2)
            if group in seen:
                peer = seen[group]
                records.append((j, i, peer, values[i] ^ values[peer]))
                if not found:
                    break
            else:
                seen[group] = i
        if was_found or len(seen) == len(full):
            found = True
            active = list(seen.values())
    r = values
    a = [walk(x, keys[:-2], b) >> b for x in points]
    u = {i: a[i] ^ value(keys[-1], r[i], 4) ^ value(keys[-1], r[i] ^ 1, 4)
         for i in active}
    tab = {a[i]: (0, i) for i in start}
    keep = []
    for i in active:
        if u[i] in tab:
            flag, peer = tab[u[i]]
            records.append((len(keys)-1, i, peer, flag))
        else:
            tab[u[i]] = (1, i)
            keep.append(i)
    return records, (start, active, keep)


def collision_roundtrip(points, keys, b, records):
    """Transmit only free bits and the collision records, rebuild in order."""
    result = []
    saved = 0
    for j, key in enumerate(keys):
        eq = []
        current = [walk(x, result, b) for x in points]
        for layer, i, p, flag in records:
            if layer != j:
                continue
            if j == len(keys)-1:
                a = [x >> b for x in current]
                r = [x & ((1 << b)-1) for x in current]
                args = [r[i], r[i] ^ 1] + ([r[p], r[p] ^ 1] if flag else [])
                width, rhs = 4, a[i] ^ a[p]
            else:
                diff = current[i] ^ current[p]
                if j % 2 == 0:
                    args = [current[k] & ((1 << b)-1) for k in (i, p)]
                    width, rhs = 4, (diff >> b) ^ flag
                else:
                    args = [current[k] >> b for k in (i, p)]
                    width, rhs = b, (diff & ((1 << b)-1)) ^ flag
            for t in range(width):
                eq.append((reduce(xor, (forms(x, width)[t] for x in args)),
                           (rhs >> t) & 1))
        free = complete(eq, KEY_BITS, known=key)
        saved += KEY_BITS-len(free)
        result.append(complete(eq, KEY_BITS, free=free))
    assert result == keys and saved >= 4*len(records)


def pair_rank(x, y):
    lo, hi = sorted([x, y])
    assert lo < hi
    return hi*(hi-1)//2 + lo


def pair_unrank(code):
    lo, hi = 1, 2
    while hi*(hi-1)//2 <= code:
        hi *= 2
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid*(mid-1)//2 <= code:
            lo = mid
        else:
            hi = mid
    return code-lo*(lo-1)//2, lo


def coordinates(points, prefix, b):
    data = [walk(x, prefix, b) for x in points]
    return [x >> b for x in data], [x & ((1 << b)-1) for x in data]


def label_roundtrip(points, keys, b, sets, mask, direct):
    """Encode, then recover without reading either of the last two keys."""
    start, active, keep = sets
    prefix, g, f = keys[:-2], keys[-2], keys[-1]
    a, t = coordinates(points, prefix, b)
    rg = {i: t[i] ^ value(g, a[i], b) for i in start}
    fr = {i: value(f, rg[i], 4) for i in active}
    u = {i: a[i] ^ fr[i] ^ value(f, rg[i] ^ 1, 4) for i in keep}
    v = {i: rg[i] ^ 1 ^ value(g, u[i], b) for i in keep}
    images = {i: (u[i] << b) | v[i] for i in keep}
    for i in keep:
        assert walk(images[i], prefix, b, True) == walk(walk(points[i], keys, b) ^ 1,
                                                       keys, b, True)
    g0 = [(a[i], t[i] ^ rg[i]) for i in start]
    f0 = [(rg[i], fr[i]) for i in active]
    gs = g0 + [(u[i], rg[i] ^ 1 ^ v[i]) for i in keep]
    fs = f0 + [(rg[i] ^ 1, a[i] ^ fr[i] ^ u[i]) for i in keep]
    gf = complete(constraints(gs, b), KEY_BITS, known=g)
    ff = complete(constraints(fs, 4), KEY_BITS, known=f)
    # In the pointwise trial the predictor is the low bit of the input.
    # On paired trials the program is the indicated parity of the image.
    actual = {i: dot(mask, walk(images[i], prefix, b, True)) for i in keep}
    if direct:
        raw = {i: images[i] for i in keep if actual[i] != (points[i] & 1)}
        payload = {i: (z & ((mask & -mask)-1), z >> (mask & -mask).bit_length())
                   for i, z in ((i, walk(images[i], prefix, b, True)) for i in keep)
                   if i not in raw}
        cost = len(payload)*(4+b-1) + len(raw)*(4+b)
        decoded = raw.copy()
        for i, (low, high) in payload.items():
            x = low | (high << (mask & -mask).bit_length())
            x |= ((points[i] & 1) ^ dot(x, mask)) * (mask & -mask)
            decoded[i] = walk(x, prefix, b)
        saving = len(payload)
    else:
        pairs = [(i, i+2) for i in range(2) if i in keep and i+2 in keep
                 and actual[i] == 0 and actual[i+2] == 1]
        raw = {i: z for i, z in images.items() if all(i not in pair for pair in pairs)}
        coded = [(i, j, pair_rank(images[i], images[j])) for i, j in pairs]
        cost = len(coded)*(2*(4+b)-1) + len(raw)*(4+b)
        decoded = raw.copy()
        for i, j, code in coded:
            x, y = pair_unrank(code)
            if dot(mask, walk(x, prefix, b, True)):
                x, y = y, x
            decoded[i], decoded[j] = x, y
        saving = len(coded)
    assert len(gf)+len(ff)+cost+b*len(g0)+4*len(f0) == 2*KEY_BITS-saving
    # Recompute I using only the literal prefix. Two placeholder functions
    # cannot influence I. Then derive J from the transmitted first values.
    _, replay = events(points, prefix + [0, 0], b)
    assert replay[0] == start
    representatives = {}
    for i, (left, val) in zip(start, g0, strict=True):
        assert left == a[i]
        representatives.setdefault((t[i] ^ val) >> 1, i)
    assert list(representatives.values()) == active
    assert decoded == images
    recover_g, recover_f = g0.copy(), f0.copy()
    for i in keep:
        ui, vi = divmod(decoded[i], 1 << b)
        recover_g.append((ui, rg[i] ^ 1 ^ vi))
        recover_f.append((rg[i] ^ 1, a[i] ^ fr[i] ^ ui))
    assert complete(constraints(recover_g, b), KEY_BITS, free=gf) == g
    assert complete(constraints(recover_f, 4), KEY_BITS, free=ff) == f
    return saving


def codec():
    seen = Counter()
    for n in range(2, 10):
        for x, y in combinations(range(1 << n), 2):
            code = pair_rank(x, y)
            assert code < 1 << (2*n-1) and pair_unrank(code) == (x, y)
    for b, trial in product((4, 5), range(700)):
        points = [0, 1, 1 << b, (1 << b) | 1]
        raw = shake_256(f'{b}/{trial}'.encode()).digest(25)
        keys = [int.from_bytes(raw[start:start+5], 'big') for start in range(0, 25, 5)]
        records, sets = events(points, keys, b)
        seen.update(r[0] for r in records)
        seen.update(('u vs u' if flag else 'u vs L') for j, _, _, flag in records if j == 4)
        for cut in range(len(records)+1):
            collision_roundtrip(points, keys, b, records[:cut])
        if sets:
            mask = 1 + trial % ((1 << (b+4))-1)
            for direct in (True, False):
                saved = label_roundtrip(points, keys, b, sets, mask, direct)
                seen['direct' if direct else 'pairs'] += saved
        else:
            seen['no perfect'] += 1
        if trial < 5:
            perm = [walk(walk(x, keys, b) ^ 1, keys, b, True) for x in range(1 << (4+b))]
            assert all(x != y and perm[y] == x for x, y in enumerate(perm))
    assert all(seen[i] > 0 for i in [*range(5), 'u vs u', 'u vs L', 'direct', 'pairs',
                                      'no perfect'])
    print('codec, 1400 keys', dict(seen))


def finite_budgets():
    def desc(n, s):
        return s*(2*n+s+1)+n+s+1

    count = 0
    for n, e in product((2**i for i in range(12, 25)), range(1, 6)):
        s = n**e
        a = desc(n, s)+desc(n, n)+1
        d = (32*a-1).bit_length()
        cap = (16*a+n-1)//n
        header = desc(n, s)+2*n*(d+1)+n+2
        record = (2*a+3).bit_length()+2*(16*a).bit_length()+1
        assert cap < a//4 and header < 2*a
        assert cap*(n//2-record) > header + a
        assert header + cap.bit_length() + cap*(16*a).bit_length() + 2*a < 7*a-a
        assert (a//4)*(16*3*4).bit_length() <= 2*a
        assert 2*a+3 < 10*a*6 and 32*a <= 128*a
        count += 1
    print('asymptotic budget spot checks', count)


def matchings(words):
    if not words:
        yield {}
        return
    first = words[0]
    for i in range(1, len(words)):
        for rest in matchings(words[1:i]+words[i+1:]):
            yield {first: words[i], words[i]: first, **rest}


def screens():
    # Small analogue of the NP screen. Test all involutions with no fixed points.
    aff = [[dot(a, x) ^ c for x in range(8)] for a, c in product(range(1, 8), range(2))]
    count = Counter()
    for p in matchings(list(range(8))):
        for h in aff:
            marked = [i for c in (0, 1) for i in [x for x in range(8) if h[x] == c][:2]]
            for g in aff:
                exact = all(h[p[x]] == g[x] for x in range(8))
                both = all(h[p[x]] == g[x] for x in marked)
                opposite = all(g[p[x]] == h[x] for x in marked)
                assert not exact or (both and opposite)
                count[exact, both, opposite] += 1
    assert sum(count.values()) == 105*14**2
    assert count[True, True, True] and count[False, True, False]
    print('screen (exact, forward samples, inverse samples)', dict(count))


def doubling():
    # All 2-to-3-bit generators. The newest suffix bit precedes the older
    # suffix. A longest chain from a missing word ends at a missing prefix.
    hist = Counter()
    for table in product(range(8), repeat=4):
        doubled = {(table[t >> 1] << 1) | (t & 1) for t in table}
        for y in set(range(16))-doubled:
            level, length = {y}, 0
            while length < 2:
                shift = 1-length
                children = {(i << shift) | (z & ((1 << shift)-1))
                            for z in level for i, t in enumerate(table) if t == z >> shift}
                if not children:
                    break
                level, length = children, length+1
            assert length < 2 and all(z >> (1-length) not in table for z in level)
            hist[length] += 1
    assert hist[0] and hist[1]
    print('backwards chains for 4096 generators', dict(hist))


def chart_tables():
    # Six binary coordinates. All listed maps fix zero.
    mod = 0b1000011
    assert len({power(2, i, mod) for i in range(63)}) == 63
    base = tuple(1 << i for i in range(6))
    families = {}
    families['rotations'] = [base[i:]+base[:i] for i in range(6)]
    families['Frobenius'] = [tuple(power(x, 1 << i, mod) for x in base)
                             for i in range(6)]
    lfsr = [tuple(mul(power(2, i, mod), x, mod) for x in base) for i in range(63)]
    families['LFSR-6'] = lfsr[:6]
    families['LFSR-36'] = lfsr[:36]
    families['LFSR-full'] = lfsr
    families['power bases'] = [tuple(power(a, i, mod) for i in range(6))
                               for a in range(1, 64)
                               if rank(power(a, i, mod) for i in range(6)) == 6]
    # Binary zeta transform on a down-set, with rotations of the input.
    zeta = tuple(sum(1 << j for j in range(6) if j & i == i) for i in range(6))
    families['zeta'] = [zeta[i:]+zeta[:i] for i in range(6)]
    # Trace columns from two BCH exponents over GF(8). Puncture one position.
    bch = []
    for i in range(7):
        v = power(2, i, 11)
        bch.append(v | (power(v, 3, 11) << 3))
    families['BCH'] = [tuple(bch[:i]+bch[i+1:]) for i in range(7)]
    # Cauchy matrices on two GF(8) symbols, expanded in a polynomial basis.
    cauchy = []
    for a, b in combinations(range(2, 8), 2):
        cols = []
        for t in (a, b):
            for e in (1, 2, 4):
                cols.append(mul(e, power(t, 6, 11), 11) |
                            (mul(e, power(t ^ 1, 6, 11), 11) << 3))
        cauchy.append(tuple(cols))
    families['Cauchy'] = cauchy
    for cols_list in families.values():
        assert all(rank(cols) == 6 for cols in cols_list)
    return {name: [[linear(cols, x) for x in range(64)] for cols in items]
            for name, items in families.items()}


def planes(n):
    # Enumerate every affine 2-flat once by its first three points.
    for x, y, z in combinations(range(1 << n), 3):
        if (t := x ^ y ^ z) > z:
            yield (x, y, z, t)


def chart_checks():
    fs = list(planes(6))
    assert len(fs) == 10416
    for name, tables in chart_tables().items():
        best = [min(t[x].bit_count() for t in tables) for x in range(64)]
        hist = Counter(min(best[x] for x in f) for f in fs)
        bad = sum(v for k, v in hist.items() if k > 2)
        assert hist.total() == len(fs)
        if name == 'rotations':
            assert bad and hist[4] > 0
        if name == 'LFSR-full':
            assert not bad and max(hist) == 1
        print('charts', name, len(tables), 'miss at w=2', bad, 'required', max(hist))
    # Two labels, the second label swaps in a second basis. Search all
    # affine planes in the graph y=0 for a wrong-label miss. Each chart
    # individually touches the plane. Both labels occur equally often.
    charts = chart_tables()['Cauchy']
    example = None
    for t1 in charts:
        for t2 in charts:
            for plane in fs:
                color = [power(x, 3, 67) & 1 for x in plane]
                if sum(color) != 2:
                    continue
                good = [[t[x].bit_count() <= 2 for x in plane] for t in (t1, t2)]
                if all(map(any, good)) and not any(good[c][j] for j, c in enumerate(color)):
                    example = (charts.index(t1), charts.index(t2), plane, color, good)
                    break
            if example:
                break
        if example:
            break
    assert example
    print('wrong-label witness', example)


def repaired_charts():
    # GF(16). The raw images are pairwise independent off zero. Correct
    # the singular maps by changing at most one output coordinate.
    raw = []
    ranks = Counter()
    for a, b in product(range(16), repeat=2):
        row = [mul(a, x, 19) ^ mul(b, mul(x, x, 19), 19) for x in range(16)]
        raw.append(row)
        dim = rank(row)
        ranks[dim] += 1
        if a == b == 0:
            continue
        assert dim >= 3
        if dim == 3:
            k = row.index(0, 1)
            j = next(1 << i for i in range(4) if 1 << i not in row)
            fixed = [y ^ (j if x & (k & -k) else 0) for x, y in enumerate(row)]
            assert sorted(fixed) == list(range(16))
            assert all((x ^ y).bit_count() <= 1 for x, y in zip(row, fixed, strict=True))
    for x, y in combinations(range(1, 16), 2):
        assert len({(row[x], row[y]) for row in raw}) == 256
    assert ranks == {0: 1, 3: 225, 4: 30}
    print('two-coefficient charts, GF(16) raw ranks', dict(ranks))


def elementary(xs, ds, t, mod):
    out = [1] + [0]*t
    for x, d in zip(xs, ds, strict=True):
        a = power(x, (1 << d)-1, mod)
        for k in range(t, 0, -1):
            out[k] ^= mul(out[k-1], a, mod)
    return out[t]


def mixed_checks():
    # Weighted capacity isolation independent of field arithmetic.
    tests = 0
    for r in range(2, 10):
        for t in range(1, r):
            choices = list(combinations(range(r), t))
            for i, j in product(choices, repeat=2):
                enough = all(sum(r-k for k in j if k >= a) >= sum(r-k for k in i if k >= a)
                             for a in range(r))
                assert enough == (i == j)
                tests += 1
    # Tiny triangular affine sources in 3 blocks of 4 bits. Check the
    # field-valued mixed derivative before taking output bits or traces.
    mod, ds = 19, [3, 2, 1]
    shifts = [0, 7, 11]
    cases = 0
    for i, j in combinations(range(3), 2):
        for a, b, c in product(range(1, 5), repeat=3):
            dirs = {i: [mul(a, 1 << s, mod) for s in range(ds[i])],
                    j: [mul(b, 1 << s, mod) for s in range(ds[j])]}
            direct, single = 0, 1
            for k in (i, j):
                vals = [linear(dirs[k], m) for m in range(1 << ds[k])]
                det = reduce(xor, (power(z, (1 << ds[k])-1, mod) for z in vals))
                assert det
                single = mul(single, det, mod)
            for u, v in product(range(1 << ds[i]), range(1 << ds[j])):
                y = [0, 0, 0]
                y[i], y[j] = linear(dirs[i], u), linear(dirs[j], v)
                x = [y[0] ^ shifts[0], y[1] ^ shifts[1] ^ mul(c, y[0], mod),
                     y[2] ^ shifts[2] ^ y[0] ^ power(y[1], 2, mod)]
                direct ^= elementary(x, ds, 2, mod) ^ y[0] ^ y[1] ^ y[2]
            assert direct == single
            cases += 1
    print('suffix capacity inequalities', tests, 'mixed derivatives', cases)


def evaluation_rank(n, points, degree):
    masks = [x for x in range(1 << n) if x.bit_count() <= degree]
    return rank(sum(1 << i for i, m in enumerate(masks) if x & m == m)
                for x in points)


def interpolation():
    # Toy graph labels of degree two and 2-bit label, with four charts.
    tables = chart_tables()['Cauchy'][:4]
    points = [x | ((lab ^ (power(x, 3, 67) & 3)) << 6)
              for lab, t in enumerate(tables) for x in range(64) if t[x].bit_count() <= 2]
    assert len(set(points)) == 4*22 == evaluation_rank(8, points, 2+2*2)
    r0, r1 = 227092195219, 227092195220
    # Test binomial thresholds and entropy bounds with exact integer powers.
    for n in (64, 128, 512, 2048):
        b = (64*n*n-1).bit_length()
        total = 0
        for w in range(n-b+1):
            total += comb(n-b, w)
            if total >= 1 << (n-w):
                break
        assert (total-comb(n-b, w)) < 1 << (n-w+1)
        assert r0*n//10**12 <= w <= r1*n//10**12+2*b
        assert total*(1 << (n-b-w)) <= 3**(n-b)
    # Fixed rational bracket for the entropy crossing. x^x(1-x)^(1-x)
    # is above 2^(x-1) on the low side.
    for p in (22709, 22710):
        q = 100000
        assert ((p**p*(q-p)**(q-p) << (q-p)) > q**q) == (p == 22709)
    print('graph interpolation rank', len(points), 'entropy crossing in (.22709,.22710)')


def degree(table):
    a = list(table)
    bit = 1
    while bit < len(a):
        for i in range(len(a)):
            if i & bit:
                a[i] ^= a[i ^ bit]
        bit *= 2
    return max((i.bit_count() for i, v in enumerate(a) if v), default=-1)


def parity(p):
    done = set()
    value = 0
    for x in range(len(p)):
        if x in done:
            continue
        value ^= 1
        while x not in done:
            value ^= 1
            done.add(x)
            x = p[x]
    return value


def algebraic():
    # Inversion with a parity repair outside the invariant subfield.
    for n, mod in ((6, 67), (8, 283), (10, 1033)):
        q, m = 1 << n, n//2
        inv = [power(x, q-2, mod) for x in range(q)]
        assert all(mul(x, inv[x], mod) == 1 for x in range(1, q))
        sub = [int(power(x, 1 << m, mod) == x) for x in range(q)]
        assert sum(sub) == 1 << m and rank(x for x in range(q) if sub[x]) == m
        assert parity(inv) == 1
        a = next(x for x in range(q) if not sub[x])
        b = inv[a]
        assert not sub[b] and a != b
        inv[a], inv[b] = a, b
        assert not parity(inv) and all(inv[inv[x]] == x for x in range(q))
        assert degree(sub) == m and all(sub[x] == sub[inv[x]] for x in range(q))
        for mask in range(q):
            if mask.bit_count() < m:
                assert not dot(sum(sub[inv[x]] << x for x in range(q)),
                               sum(1 << x for x in range(q) if x & mask == mask))
        print('even repaired inversion', n, 'invariant indicator degree', m)

    # Nonlinear Feistel toggle fixing the zero half. Conjugate a guard
    # by inversion and by this shear. Use all 16 Boolean functions of 2
    # controls as toy guard predicates. The protected subfield survives.
    q, mod = 256, 283
    subspace = [x for x in range(q) if power(x, 16, mod) == x]
    basis = []
    for x in subspace + list(range(q)):
        if rank(basis+[x]) > len(basis):
            basis.append(x)
    table = [linear(basis, x) for x in range(q)]
    reverse = {x: i for i, x in enumerate(table)}
    chart = [reverse[power(table[x], q-2, mod)] for x in range(q)]
    for pred in range(16):
        def guard(z):
            return z ^ int(z >> 4 == 3 and (pred >> ((z >> 1) & 3)) & 1)

        def shear(z):
            return z ^ power(z >> 4, 3, 19)

        p = [chart[shear(guard(shear(chart[x])))] for x in range(q)]
        assert not parity(p) and all(p[p[x]] == x for x in range(q))
        assert all(p[x] == x for x in range(16))
        assert degree([int(y < 16) for y in p]) == 4
    print('conjugate inversion / cubic shear / guard, all 16 predicates')


def line_obstruction():
    # GF(2^9), using the Gold permutation x^3 and inversion. Every
    # codimension-two direction space contains a complete GF(8) line.
    n, mod = 9, 0b1000010001
    q = 1 << n
    assert all(power(x, q-1, mod) == 1 for x in range(1, q))
    sub = [x for x in range(q) if power(x, 8, mod) == x]
    lines = {tuple(sorted(mul(a, x, mod) for x in sub)) for a in range(1, q)}
    assert len(sub) == 8 and len(lines) == 73
    for exponent in (3, q-2):
        mapping = [power(x, exponent, mod) for x in range(q)]
        assert len(set(mapping)) == q
        assert all(tuple(sorted(mapping[x] for x in line)) in lines for line in lines)
    # Index all admissible lines by each vanishing linear form.
    zero = [sum(1 << j for j, line in enumerate(sorted(lines)) if
                all(dot(v, x) == 0 for x in line)) for v in range(q)]
    histogram = Counter((zero[v] & zero[w]).bit_count()
                        for v, w in combinations(range(1, q), 2) if w < (v ^ w))
    assert histogram.total() == 43435 and min(histogram) == 1
    print('Gold/inversion lines per codim-two 9-bit space', dict(histogram))


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    finite_budgets()
    screens()
    doubling()
    codec()
    mixed_checks()
    chart_checks()
    repaired_charts()
    interpolation()
    algebraic()
    line_obstruction()


if __name__ == '__main__':
    main()
