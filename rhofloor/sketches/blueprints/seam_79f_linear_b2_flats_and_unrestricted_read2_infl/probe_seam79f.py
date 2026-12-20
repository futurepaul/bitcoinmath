"""Exact finite checks for Seam 79F. Bit i of a truth table is its value at i."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def check(value, expected):
    if not (value == expected):
        raise RuntimeError((value, expected))


def bits(n):
    return [sum((x >> i & 1) << x for x in range(1 << n)) for i in range(n)]


def edge_masks(n):
    return [((1 << (1 << n)) - 1) ^ x for x in bits(n)]


def edges(f, masks):
    return tuple((m & (f ^ (f >> (1 << j)))).bit_count() for j, m in enumerate(masks))


def affine_histogram(tables, n):
    # Last bit is a hole. Check the vanishing of every retained mixed difference.
    masks, low = edge_masks(n), edge_masks(n-1)
    count = Counter()
    half = 1 << (n-1)
    for f in tables:
        keep = []
        for j, m in enumerate(low):
            d = f ^ (f >> (1 << j))
            if 3*((d | d >> half) & m).bit_count() > half:
                keep.append(j)
        count[len(keep)] += 1
        for i, j in combinations(keep, 2):
            d = f ^ (f >> (1 << i))
            check((d ^ (d >> (1 << j))) & masks[i] & masks[j], 0)
    return tuple(count[i] for i in range(n))


def pieces():
    # Exhaust every essential read-once B2 table on up to five inputs.
    full = (1 << 32)-1
    levels = {1 << i: {b, b ^ full} for i, b in enumerate(bits(5))}
    for w in range(2, 6):
        for group in combinations(range(5), w):
            u = sum(1 << j for j in group)
            out = set()
            for a in range(1, u):
                if a & u == a and a < u-a:
                    for f, g in product(levels[a], levels[u ^ a]):
                        out.update((f ^ g, f & g, f | g))
            levels[u] = out
    all_five = levels[31]
    # Identify positions 0 and 1, then fix them together.
    restricted = {sum((f >> (4*x + 3*v) & 1) << x for x in range(8))
                  for v in (0,1) for f in all_five}
    # Repeats within an actual 1-hole formula collapse after singleton thinning.
    x, y, z, h = bits(4)
    g = (x & h) ^ ((x ^ y) & z)
    one = sum(((g ^ (g >> (1 << j)) | ((g ^ (g >> (1 << j))) >> 8))
               & m).bit_count() for j, m in enumerate(edge_masks(3)))
    return affine_histogram(all_five, 5) + affine_histogram(restricted, 3) + (one,)


def field_power(n, modulus, x, exponent):
    y = 1
    for _ in range(exponent):
        z, t = 0, y
        for j in range(n):
            if x >> j & 1:
                z ^= t
            t <<= 1
            if t >> n:
                t ^= modulus
        y = z
    return y


def trace7(n, modulus):
    values = []
    for x in range(1 << n):
        u = field_power(n, modulus, x, 7)
        v = 0
        for _ in range(n):
            v ^= u
            u = field_power(n, modulus, u, 2)
        check(v in (0, 1), True)
        values.append(v)
    return values


def dense():
    tr = trace7(4, 19)
    f = sum(v << j for j, v in enumerate(tr))
    a, b, c, d = bits(4)
    mask = 65535
    check(f, ((mask ^ c) & ((mask ^ d) | b)) ^ (b ^ ((mask ^ d) | (mask ^ a))))
    known = {0, mask}
    front = [set(), set(bits(4)) | set(edge_masks(4))]
    known.update(front[1])
    for size in range(2, 7):
        out = set()
        for j in range(1, size // 2 + 1):
            for x, y in product(front[j], front[size-j]):
                out.update((x & y, x | y, x ^ y))
        out |= {u ^ mask for u in out}
        out -= known
        check(f in out, size == 6)
        known.update(out)
        front.append(out)
    # Leading-index grouping on the complete cubic with an additional sparse layer.
    n, w = 11, 3
    rows = [(i, j, k) for i, j, k in combinations(range(n), 3) if (i*j+k) % 5]
    data = set(rows)
    groups = {}
    for start in range(0, n, w):
        for j, k in combinations(range(start, n), 2):
            block = tuple(i for i in range(start, min(j, start+w)) if (i,j,k) in data)
            if block:
                groups.setdefault(block, []).append((j,k))
    expanded = [(i,j,k) for block, pairs in groups.items() for i in block for j,k in pairs]
    check(sorted(expanded), rows)
    cost = sum(len(block) + 2*len(pairs) for block, pairs in groups.items())
    return (f, *map(len, front[1:]), len(rows), len(groups), cost)


def collisions():
    n, r = 12, 2
    ball = [sum(1 << j for j in c) for c in combinations(range(n), r)]
    check(len(ball), comb(n, r))
    points = range(1 << n)
    # Two cubic tags, one parity, and the top bit.
    def tag(x):
        return ((x & 7 == 7) + 2*(x & 56 == 56) + 4*((x & 448).bit_count() % 2)
                + 8*(x >> 11))

    def core(x):
        return int((x & 15 == 15) or (x & 240 == 240))

    labels, table = list(map(tag, points)), list(map(core, points))
    shell = [sum(table[x] ^ table[x ^ j] for j in ball) for x in points]
    boundary = sum(table[x] ^ table[x ^ (1 << i)] for x in points for i in range(n))
    for energy, flux in ((sum(shell), boundary),
                         (sum(v & 1 for v in ball)*len(table), len(table))):
        check(n*energy <= r*len(ball)*flux, True)
    for x in points:
        check((labels[x] >> 2) & 1, ((x >> 6) ^ (x >> 7) ^ (x >> 8)) % 2)
    good = [v for v in ball if table[v] == table[0]]
    bins = Counter(labels[x] for x in good)
    check(len(good) > len(bins), True)
    return len(ball), len(bins), max(bins.values()), boundary, sum(shell)


def dm_tables(n):
    # Base-three usage vectors and truth tables at exact leaf counts.
    h = (1 << (1 << n)) - 1
    vars_by_use = list(product(range(3), repeat=n))
    layers = [{}, {3**j: {x, h ^ x} for j, x in enumerate(bits(n))}]
    for s in range(2, 2*n+1):
        layer = {}
        for i in range(1, s//2+1):
            for u, left in layers[i].items():
                for v, right in layers[s-i].items():
                    if max(a+b for a, b in zip(vars_by_use[u], vars_by_use[v])) <= 2:
                        out = layer.setdefault(u+v, set())
                        for f, g in product(left, right):
                            out.update((f & g, f | g))
        layers.append(layer)
    return [set().union(*layer.values()) for layer in layers[1:]]


def small():
    res = []
    for n in range(1, 5):
        layers = dm_tables(n)
        m = edge_masks(n)
        res.extend(max(sum(edges(f, m)) for f in layer) for layer in layers)
        if n == 3:
            tables = set.union(*layers)
            counts = tuple(map(len, layers))
    return tuple(res) + counts + (len(tables),), tables


def bernstein(tables):
    # Coefficients on four intervals per coordinate, common denominator 32.
    # Each pair gives the coefficients of p and p(1-p) in degree two.
    grid = [(4*(2*i+j), 4*(2*i+j)-2*(i+j//2)*(i+(j+1)//2))
            for i in range(4) for j in range(3)]
    masks = edge_masks(3)
    special = set()
    for x, y, z in permutations(bits(3)):
        for a, b, c in product((0, 255), repeat=3):
            special.add((x ^ a) ^ ((y ^ b) & (z ^ c)))
    check(special <= tables, True)
    patterns = set()
    for f in tables - special:
        active = tuple((i, x) for i, m in enumerate(masks) for x in range(m.bit_length())
                       if (m & (f ^ (f >> (1 << i)))) >> x & 1)
        check(len(active), sum(edges(f, masks)))
        patterns.add(active)
    peak = 0
    for xyz in product(grid, repeat=3):
        weights = {}
        for i, (_, v) in enumerate(xyz):
            j, k = (i+1)%3, (i+2)%3
            u, w = xyz[j][0], xyz[k][0]
            for a, b in product(range(2), repeat=2):
                weights[i, (a << j) + (b << k)] = v * (u if a else 32-u) * (w if b else 32-w)
        peak = max(peak, max(sum(weights[e] for e in p) for p in patterns))
    best = F(1, 4) + F(2, 3)**2 * F(2, 3)
    check(F(peak, 32**3) < best, True)
    return len(special), len(patterns), F(peak, 32**3), best


def trees(n):
    if n == 1:
        yield 1
    else:
        for j in range(1, n):
            for a, b in product(trees(j), trees(n-j)):
                yield (a, b)


def leaves(t):
    if isinstance(t, int):
        return [t]
    return leaves(t[0]) + leaves(t[1])


def punch(t, j):
    if t == 1:
        return 0
    a, b = t
    size = len(leaves(a))
    if j < size:
        return (punch(a, j), b)
    return (a, punch(b, j-size))


def split(t):
    # 0 denotes a hole. Ignore empty pieces and bare joining gates.
    n = sum(leaves(t))
    u, spine = t, []
    for _ in range(len(leaves(t))):
        if 3*sum(leaves(u)) <= 2*n:
            break
        a, b = u
        if sum(leaves(a)) < sum(leaves(b)):
            a, b = b, a
        spine.append(b)
        u = a
    parts = [u]
    rest = 0
    for b in reversed(spine):
        if 0 in leaves(b):
            parts.extend((rest, b))
            rest = 0
        else:
            rest = (rest, b)
    parts.append(rest)
    return [a for a in parts if sum(leaves(a))]


def cuts():
    hist = Counter()
    for n in range(2, 8):
        with_hole = [punch(v, i) for v in trees(n+1) for i in range(n+1)]
        for u in list(trees(n)) + with_hole:
            parts = split(u)
            counts = [leaves(a) for a in parts]
            check(sum(map(sum, counts)), n)
            check(3*max(map(sum, counts)) <= 2*n, True)
            check(all(x.count(0) <= 1 for x in counts), True)
            hist[len(parts)] += 1
    check(set(hist) <= {2, 3, 4}, True)
    return tuple(hist[i] for i in range(2, 5))


def expander():
    # K4. Private bits at 0..7, incident bits at 8..13.
    n = 14
    links = list(combinations(range(4), 2))
    incident = [sum(1 << (8+j) for j, e in enumerate(links) if i in e) for i in range(4)]
    vals = []
    for x in range(1 << n):
        bs = []
        for i, touch in enumerate(incident):
            z = x >> (2*i) & 3
            bs.append(int(z == 3 or (z != 0 and x & touch != 0)))
        u, v, w, z = bs
        vals.append((u & v) | (w & z))
    t = sum(v << j for j, v in enumerate(vals))
    boundary = edges(t, edge_masks(n))
    W = walsh(vals)
    levels = Counter()
    for j, a in enumerate(W):
        levels[j.bit_count()] += a*a
    check(sum(levels.values()), 1 << (2*n))
    # Sign coefficients are twice the bit coefficients at positive levels.
    check(sum(i * a for i, a in levels.items()), sum(boundary) << (n+1))
    return sum(vals), *boundary, F(sum(boundary), 1 << (n+1)), F(
        sum(v for j, v in levels.items() if j > 3), 4 << (2*n))


def transfer():
    # Integer checks of the variance identities and RO moment recursion.
    tally = 0
    for a, b, p in product(range(9), repeat=3):
        if a <= b:
            t = 8*a + (b-a)*p
            check(t*(64-t), 8*((8-p)*a*(8-a)+p*b*(8-b))+(b-a)**2*p*(8-p))
            check(t*(64-t) >= 8*(b-a)*p*(8-p), True)
            tally += 1
    # Nonuniform 4-bit Bernoulli law, denominator 5 per variable.
    p = (1, 2, 3, 4)
    def data(i, x):
        return (x >> i & 1)
    def vals(x):
        a, b, c, d = [data(i, x) for i in range(4)]
        return a | b, c | (1-d), (a | b) & (c | (1-d))
    weights, W = [], []
    for x in range(16):
        w = 1
        qs = [0]*3
        for i, u in enumerate(p):
            v = u if data(i,x) else 5-u
            w *= v
            for j, (a, b) in enumerate(zip(vals(x), vals(x ^ (1 << i)))):
                qs[j] += (a ^ b)*(5-v)
        weights.append(w)
        W.append(qs)
    def moment(i, r, on):
        return F(sum(w * a[i]**r * (vals(x)[i] if on else 1)
                     for x, (w, a) in enumerate(zip(weights, W))), 625 * 5**r)
    out = []
    for r in range(1, 5):
        mixed = sum(comb(r,j)*moment(0,j,True)*moment(1,r-j,True) for j in range(1,r))
        pure = sum(moment(i,r,False)*moment(1-i,0,True) for i in (0,1))
        check(mixed+pure, moment(2,r,False))
        out.append(mixed+pure)
    return tally, *out


def walsh(vals):
    a = [1-2*v for v in vals]
    n = len(a)
    for j in range(n.bit_length()-1):
        s = 1 << j
        for k in range(0, n, 2*s):
            for i in range(k, k+s):
                a[i], a[i+s] = a[i]+a[i+s], a[i]-a[i+s]
    return a


def support(f):
    return {i for i, a in enumerate(walsh(f)) if a % 3}


def spectrum(f):
    s = support(f)
    diff = [support([a ^ f[x ^ h] for x, a in enumerate(f)]) for h in range(len(f))]
    both = {a ^ b for a in s for b in s}
    check(set.union(*diff), both)
    hist = Counter(map(len, diff))
    check(set(hist) <= {1, 4, 16, 64}, True)
    check(len(s) % 3, 1)
    return len(s), len(both), hist[1], hist[4], hist[16], hist[64]


def fourier():
    xs = range(64)
    mux = [x >> (2+(x & 3)) & 1 for x in xs]
    ip = [(x & x >> 1 & 21).bit_count() % 2 for x in xs]
    mm = [v ^ int(x & 21 == 21) for x, v in enumerate(ip)]
    two = [int(x & 7 == 7) ^ int(x & 56 == 56) for x in xs]
    out = []
    for f in (mux, ip, mm, two, trace7(7, 131)):
        out.extend(spectrum(f))
    for r in range(1, 4):
        n = 1 << (2*r+1)
        f = [(x & 1)*((x >> 1 & x >> 2 & 85).bit_count()%2) for x in range(n)]
        check(len(support(f)), n-1)
        out.extend(spectrum(f))
    return tuple(out)


def trace_flats():
    out = []
    for n, poly in ((4, 19), (7, 131), (8, 285), (11, 2053)):
        # Check irreducibility by cycling through all nonzero powers.
        cycle = [1]
        for _ in range((1 << n)-1):
            u = cycle[-1] << 1
            cycle.append(u ^ poly if u >> n else u)
        check(set(cycle[:-1]), set(range(1, 1 << n)))
        check(cycle[-1], 1)
        table = trace7(n, poly)
        d = (n+5)//7
        count = 0
        for j in range((1 << n)-1):
            if all(table[cycle[(j+cycle.index(v)) % ((1 << n)-1)]] == 0
                   for v in range(1, 1 << d)):
                count += 1
        check(count > 0, True)
        out.extend((d, count))
    return tuple(out)


def coefficient_bound():
    # Golden-exponent inequalities. Pairs represent a + b*phi.
    def mul(x, y):
        a, b = x
        u, v = y
        return a*u+b*v, a*v+b*u+b*v
    p = (-1, 1)
    pp = mul(p, p)
    check(mul(p, (0, 1)), (1, 0))
    check(mul((1-pp[0], -pp[1]), (1-pp[0], -pp[1])), pp)
    a = (1, 0)
    for _ in range(7):
        a = mul(a, (0, 1))
    check(a[0]*3 + a[1]*5 < 3*2**5, True)
    # Rational check of the binary inequality at q=3/2, eta=2/3.
    peak, zeros = 0, 0
    for j, k in product(range(17), repeat=2):
        x, y = j*j, k*k
        z = 256**2 - x*y - 16*(k*(256-x)+j*(256-y))
        if z == 0:
            zeros += 1
        check(z >= 0, True)
        peak = max(peak, z)
    return *a, *pp, zeros, peak


EXPECTED = {
    "split": (3360, 1428, 112),
    "affine": (17528, 27584, 11040, 672, 122, 52, 72, 28, 8),
    "dense": (38204, 8, 60, 456, 2474, 10624, 24184, 128, 13, 157),
    "trace": (1, 7, 1, 63, 1, 127, 2, 255),
    "shell": (66, 4, 31, 3840, 35968),
    "golden": (8, 13, 2, -1, 33, 65536),
    "moment": (405, F(2056,3125), F(8884,15625), F(42172,78125), F(218452,390625)),
    "read2": (1, 1,2,2,2, 4,4,4,5,8,7, 8,8,8,10,16,14,16,16,18,
              6,32,96,126,200,238,238),
    "tilt": (24, 107, F(261,512), F(59,108)),
    "K4": (11808, 1456,1456,1456,1456,1456,1456,1456,1456, 824,696,696,696,696,824,
           F(1005,2048), F(94497,2097152)),
    "F3": (16,28,8,56,0,0, 64,64,64,0,0,0, 64,64,8,56,0,0, 49,64,1,14,49,0,
           85,128,1,0,63,64, 7,8,1,7,0,0, 31,32,1,15,16,0, 127,128,1,63,0,64),
}


def witness():
    sizes, tables = small()
    return dict(split=cuts(), affine=pieces(), dense=dense(), trace=trace_flats(),
                shell=collisions(), golden=coefficient_bound(), moment=transfer(),
                read2=sizes, tilt=bernstein(tables), K4=expander(), F3=fourier())


def data_checks():
    original = witness()
    obligations = {}
    mutations = {}
    for name, row in EXPECTED.items():
        obligations[name] = lambda record, k=name: record[k] == EXPECTED[k]
        for i, value in enumerate(row):
            changed = dict(original)
            changed[name] = row[:i] + (value+1,) + row[i+1:]
            mutations[f"{name}.{i}"] = (name, changed)
    return original, obligations, mutations


if __name__ == "__main__":
    records = witness()
    check(records, EXPECTED)
    for key, values in records.items():
        print(key, *values)
