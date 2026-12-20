"""Seam 79X. Independent finite witnesses, bit 0 first."""
from itertools import combinations, product
from math import comb
from fractions import Fraction


def require(ok, where):
    if not (ok):
        raise RuntimeError(where)


def sign(b):
    return 1 - 2 * (b & 1)


def rank(rows):
    basis = {}
    for x in rows:
        for i in sorted(basis, reverse=True):
            if x >> i & 1:
                x ^= basis[i]
        if x:
            basis[x.bit_length() - 1] = x
    return len(basis)


def walsh(v):
    a = list(v)
    for j in range(len(a).bit_length() - 1):
        d = 1 << j
        for i in range(0, len(a), d + d):
            for x in range(i, i + d):
                a[x], a[x+d] = a[x] + a[x+d], a[x] - a[x+d]
    return a


def support(v):
    return sum(z % 3 != 0 for z in walsh(v))


def latin():
    sets = ((0, 1, 2, 6, 9), (4, 5, 10, 11), (3, 7, 8, 12))
    r = range(13)
    col = {t: j for j, group in enumerate(sets) for t in group}
    require(set(col) == set(r), 'partition')
    counts = []
    for group in sets:
        counts.append(sum((t + 4*(u-t)) % 13 in group
                          for t in group for u in group))
    terms = [0, 0, 0]
    for x, y, z in product(r, repeat=3):
        a = col[(x + 4*y) % 13]
        b = col[(x - 4*(x+z)) % 13]
        c = col[(3*y - z) % 13]
        require((a == b == c) == ((x+y+z) % 13 == 0), 'pair reconstruction')
        terms[a] += int(a == b == c)

    def good(group):
        return all(7*(i+j) % 13 not in group for i, j in combinations(group, 2))

    parts = ((0, 1, 3, 4), (2, 5, 6, 9), (7, 8, 10), (11, 12))
    require(sorted(sum(parts, ())) == list(r), 'progression partition')
    free = [sum(good(u) for u in combinations(r, k)) for k in (3, 4, 5)]
    return (*counts, *terms, *free, sum(map(good, parts)))


def records(p):
    vectors = list(product(range(p), repeat=3))
    classes = {}
    for a, b in product(vectors, repeat=2):
        joint = [i for i in range(3) if a[i]*b[i]]
        if joint:
            j = joint[0]
            key = tuple('A' if not x else 'B' if not y else
                        (x*pow(a[j], -1, p) % p, y*pow(b[j], -1, p) % p)
                        for x, y in zip(a, b))
            classes.setdefault(key, []).append((a, b))
    total = 0
    for group in classes.values():
        directions = set()
        for (a, _), (_, b) in product(group, repeat=2):
            w = [x*y % p for x, y in zip(a, b)]
            unit = next(t for t in w if t)
            directions.add(tuple(t*pow(unit, -1, p) % p for t in w))
            total += 1
        require(len(directions) == 1, 'mixed directions')
    require(len(classes)*(p-1)**2 == (2+(p-1)**2)**3 - 8, 'record count')
    return len(classes), sum(map(len, classes.values())), total


def spectra():
    hist = [0]*9
    for mask in range(256):
        v = [sign(mask >> j) for j in range(8)]
        s = support(v)
        hist[s] += 1
        if mask.bit_count() & 1:
            require(s == 7, 'odd triple')
        else:
            require(s in (1, 4), 'even triple')
    # All nonzero ternary multipliers on a triple.
    best, ties = 64, 0
    for w in product(range(3), repeat=8):
        if any(w):
            s = support(w) * support([v*sign((i & 3) == 3) for i, v in enumerate(w)])
            if s < best:
                best, ties = s, 0
            ties += int(s == best)
    # Normalized opposite-parity ratios. One mismatch is attainable per word.
    odd = [m for m in range(128) if m.bit_count() & 1]
    sep = min(sum((m ^ v).bit_count() for m in odd)
              for v in range(128) if v.bit_count() % 2 == 0)
    require(7**9 > 4*6**9, 'contraction constant')
    return (*hist, best, ties, sep)


def completion():
    # Five triples. The first two host a maximal one-by-one minor.
    out = []
    for model in range(2):
        if model:
            edges = {(0, 3), (3, 6), (0, 7)}
        else:
            edges = {(x, y) for x, y in combinations(range(15), 2)
                     if x//3 != y//3}
        b = [sum(1 << j for j in range(15) if (min(i, j), max(i, j)) in edges)
             for i in range(15)]
        def entry(i, j):
            return b[i] >> j & 1
        for i, j, u, v in product(range(15), repeat=4):
            if len({i//3, j//3, u//3, v//3}) == 4:
                require(entry(i, u)*entry(j, v) == entry(i, v)*entry(j, u),
                        'larger disjoint minor')
        rem = range(6, 15)
        def cell(i, j):
            return entry(i, 3)*entry(0, j)
        require(all(cell(i, j) == entry(i, j) for i in rem for j in rem
                    if i//3 != j//3), 'completion off blocks')
        out.extend((rank(b), rank([sum(cell(i, j) << j for j in rem) for i in rem]),
                    rank([sum((cell(i, j) ^ cell(j, i)) << j for j in rem) for i in rem])))
    # P is all ones, Q' is the complete graph. Work in F_3[i].
    powers = ((1, 0), (0, 1), (-1, 0), (0, -1))
    values = [powers[(2*comb(x.bit_count(), 2) + x.bit_count()) % 4]
              for x in range(512)]
    re, im = (walsh(t) for t in zip(*values))
    freq = [x for x in range(512) if re[x] % 3 or im[x] % 3]
    return (*out, len(freq), *freq)


def determinants(point):
    def f(x):
        if point:
            return int(x == 63)
        return sign(int((x & 7) == 7) + int((x >> 3) == 7))

    def q(x):
        return sign((x & (x >> 3) & 7).bit_count())

    def r(x):
        return sign((x & 9) == 9)

    p2 = [r(z)*(f(z)-q(z)) for z in range(64)]

    def row(x, y):
        z = x ^ y
        a, b = q(z)*q(x), p2[z]*r(z)*r(x)
        require(a*q(x) + b*r(x) == f(z), 'translated system')
        return a, b, f(z)*f(x)

    a, b = [], []
    shifts = (0, 63 if point else 7)
    for x in range(64):
        i, j, k = row(x, shifts[0])
        u, v, w = row(x, shifts[1])
        det = (i*v-u*j) % 3
        cof = (k*v-w*j) % 3
        require(cof == det*q(x)*f(x) % 3, 'replacement column')
        if point and det:
            require((x ^ 63) in shifts, 'point determinant support')
        a.append(det)
        b.append(cof)
    require(a[0] != 0, 'nonsingular sample')
    return sum(map(bool, a)), support(a), support(b), support(map(q, range(64)))


def mod_six():
    # Interpolate signs in the ternary residue and the parity sign.
    outputs = set()
    for mask in range(64):
        values = []
        for bits in product(range(2), repeat=4):
            w = 5 + sum(c*x for c, x in zip((1, 2, 3, 4), bits))
            s = (5 + sum(c*(sign(x)-1) for c, x in zip((1, 2, 3, 4), bits))) % 3
            parity = -sign(bits[0])*sign(bits[2])
            a = sum(sign(mask >> j)*(1-(s-j % 3)**2)*2*(1+parity*sign(j))
                    for j in range(6)) % 3
            require(a == sign(mask >> (w % 6)) % 3, 'mod six interpolation')
            values.append(a)
        outputs.add(tuple(values))
    return len(outputs), len(values), 2*(1+4+comb(4, 2))


def readers(p):
    # Exact character cancellation by counting residue multiplicities.
    points = list(product(range(p), repeat=2))
    zero, uniform = 0, 0
    for x, y in points:
        hist = [0]*p
        for u, v in points:
            hist[(u*x + v*y) % p] += 1
        if x or y:
            require(hist == [p]*p, 'nonzero orbit')
            uniform += 1
        else:
            require(hist == [p*p] + [0]*(p-1), 'zero orbit')
            zero += 1
    # Every nonzero projection of (x^2+2y^2,2xy) vs all affine tests.
    # The cyclic differences compute squared magnitudes in Z[zeta_p].
    def vote(x, y):
        return (x*x + 2*y*y) % p, (2*x*y) % p
    norms = set()
    for a, b in points[1:]:
        for u, v in points:
            freq = [0]*p
            for x, y in points:
                i, j = vote(x, y)
                freq[(a*i + b*j + u*x + v*y) % p] += 1
            dif = [sum(freq[t]*freq[(t+k) % p] for t in range(p)) for k in range(p)]
            require(len(set(dif[1:])) == 1, 'rational Gauss norm')
            norms.add(dif[0]-dif[1])
    require(norms == {p*p}, 'nonzero projections')
    # The best two guesses conditional on the linear coordinate x.
    hits = 0
    for x in range(p):
        labels = [vote(x, y) for y in range(p)]
        hits += sum(sorted((labels.count(z) for z in points), reverse=True)[:2])
    require((hits-2)**2 <= 2*p*max(norms), 'list bound')
    # Finite differences certify consecutive-window interpolation past p.
    checks = 0
    for start in range(p+1):
        size = p + 3
        rows = [[comb(start+i, j) % p for j in range(size)] for i in range(size)]
        for j in range(size):
            require(rows[j][j] == 1, 'unit pivot')
            for i in range(size-1, j, -1):
                rows[i] = [(a-b) % p for a, b in zip(rows[i], rows[i-1])]
                require(rows[i][j] == 0, 'binomial difference')
                checks += 1
    # Recover every coefficient on the seven-bit parity weight window.
    values = [k % 2 for k in range(8)]
    for j in range(7):
        values = [(b-a) % p for a, b in zip(values, values[1:])]
        require(values[0] == pow(-2, j, p), 'parity coefficient')
    top, = values
    return zero, uniform, hits, max(norms), checks, top


def budget():
    r, g, u, a, m = 36, 36, 36, 6, 216
    beta = (Fraction(1), Fraction(3, 2), Fraction(2))
    ratios = [Fraction(b, 3*b-1) for b in beta]
    return (Fraction(r*g, m), Fraction(u*g, m), m*m-r*g*g, u-a*a, *ratios)


def times(a, b):
    z = 0
    for j in range(7):
        if b >> j & 1:
            z ^= a
        a = (a << 1) ^ (131 if a & 64 else 0)
    return z


def trace7(x):
    w = 1
    for _ in range(7):
        w = times(w, x)
    t = 0
    for _ in range(7):
        t ^= w
        w = times(w, w)
    require(t in (0, 1), 'binary trace')
    return t


def subspaces(n, d, span=(0,), pivots=0):
    if not d:
        yield span
        return
    for j in range(pivots.bit_length(), n-d+1):
        for w in range(1 << j):
            if not (w & pivots):
                v = (1 << j) + w
                yield from subspaces(n, d-1, span + tuple(x ^ v for x in span),
                                     pivots + (1 << j))


def trace_flats():
    f = [trace7(x) for x in range(128)]
    der = [b ^ f[x ^ 1] for x, b in enumerate(f)]
    units = [1 << i for i in range(7)]
    pol = [sum((der[0] ^ der[u] ^ der[v] ^ der[u ^ v]) << j
               for j, v in enumerate(units)) for u in units]
    spaces, flats, mono, affine = 0, 0, 0, 0
    linear_masks = {sum(((x & m).bit_count() % 2) << x for x in range(16))
                    for m in range(16)}
    for v in subspaces(7, 4):
        spaces += 1
        used = 0
        for _ in range(8):
            base = (used ^ (used+1)).bit_length()-1
            code = 0
            for j, x in enumerate(v):
                y = base ^ x
                used |= 1 << y
                code += (f[y] ^ f[base]) << j
            mono += code == 0
            affine += code in linear_masks
            flats += 1
        require(used.bit_count() == 128, 'cosets partition')
    return sum(f), sum(der), rank(pol), spaces, flats, mono, affine


def flattening():
    # Every quadratic on five bits through zero, using the 2-flat test.
    vv = [sum(1 << x for x in s) for s in subspaces(5, 2)]
    monos = [1 << i for i in range(5)]
    masks = monos + [x+y for x, y in combinations(monos, 2)]
    columns = [sum(1 << x for x in range(32) if x & m == m) for m in masks]
    tables = [0]
    for col in columns:
        tables += [z ^ col for z in tables]
    missed = sum(not any(t & v == 0 for v in vv) for t in tables)
    # For N=4, S=2 count how often the only common zero is zero.
    tiny = sorted({t % (1 << 16) for t in tables})
    isolated = sum(a | b == 65534 for a, b in combinations(tiny, 2))
    i = 100
    s = 10
    return (len(vv), len(tables), missed, len(tiny), isolated,
            (i+s)//(s+1)-s, (i-s)//(s+1))


def collisions():
    out = []
    for n in range(36, 39):
        b = (n-1)*(1+n+comb(n, 2))
        target = n*(n+1)+2
        d = min(k for k in range(n+1) if 2**(2*k) >= target**3)
        pairs = 2**(2*n//3) // 24
        require(pairs > 8*(b+2), 'pair packing')
        require((n+2)*(1+n+3+comb(n+3, 2))+2 < 2*(b+2), 'growth')
        out.extend((b, pairs, d, 2**((2*d+2)//3)-1-n*(d+1)))
    # All pairs of triples differing in at least one party.
    inputs = list(product(range(2), repeat=3))
    def entries(x):
        return tuple((i, x[a], x[b]) for i, (a, b) in enumerate(combinations(range(3), 2)))
    probs = set()
    for x, y in combinations(inputs, 2):
        a, b = entries(x), entries(y)
        labels = sorted(set(a+b))
        counts = [0, 0]
        for z in product(range(2), repeat=len(labels)):
            bits = dict(zip(labels, z))
            u, v = [sum(bits[i] for i in e) for e in (a, b)]
            counts[0] += (u-v) % 2 == 0
            counts[1] += (u == 3) == (v == 3)
        probs.add(tuple(Fraction(c, 1 << len(labels)) for c in counts))
    require(2*7**8 < 8**8, 'collision contraction')
    return (*out, *sum(sorted(probs), ()))


def measure():
    return dict(
        latin=latin(),
        rec2=records(2),
        rec3=records(3),
        walsh=spectra(),
        minor=completion(),
        gip=determinants(False),
        point=determinants(True),
        mod6=mod_six(),
        p3=readers(3),
        p5=readers(5),
        lock=budget(),
        trace=trace_flats(),
        flats=flattening(),
        pairs=collisions(),
    )


EXPECTED = dict(
    latin=(5, 4, 4, 65, 52, 52, 208, 169, 0, 4),
    rec2=(19, 37, 91),
    rec3=(52, 604, 10864),
    walsh=(0, 16, 0, 0, 112, 0, 0, 128, 0, 4, 80, 224),
    minor=(4, 1, 0, 4, 1, 2, 2, 0, 511),
    gip=(32, 38, 32, 64),
    point=(2, 32, 64, 64),
    mod6=(64, 16, 22),
    p3=(1, 8, 7, 9, 60, 1),
    p5=(1, 24, 12, 25, 168, 4),
    lock=(6, 6, 0, 0, Fraction(1, 2), Fraction(3, 7), Fraction(2, 5)),
    trace=(64, 72, 6, 11811, 94488, 0, 119),
    flats=(155, 32768, 0, 1024, 6888, 0, 8),
    pairs=(23345, 699050, 16, 1435, 25344, 699050, 16, 1418, 27454, 1398101, 16, 1401,
           Fraction(1, 2), Fraction(25, 32), Fraction(1, 2), Fraction(13, 16)))


def data_checks():
    witness = measure()
    obligations = {}
    mutations = {}
    for name, expected in EXPECTED.items():
        obligations[name] = lambda w, key=name: w[key] == EXPECTED[key]
        row = witness[name]
        require(len(row) == len(expected), name)
        for i, value in enumerate(row):
            damaged = witness.copy()
            damaged[name] = row[:i] + (value+1,) + row[i+1:]
            mutations[f"{name}.{i}"] = name, damaged
    return witness, obligations, mutations


def main():
    measured = measure()
    require(measured.keys() == EXPECTED.keys(), 'record names')
    for name, truth in EXPECTED.items():
        require(measured[name] == truth, name)
        print(name, *measured[name])


if __name__ == '__main__':
    main()

