"""Finite checks for Seam 80W. All quantities are integers or rationals."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, isqrt, lcm, prod


def equal(x, y):
    if x != y:
        raise RuntimeError((x, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cheb(x, k):
    a, b = 1, x
    for _ in range(k):
        a, b = b, 2*x*b-a
    return a


def convolution(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


def smoother(k, r):
    a, b = [1], [0, 1]
    for _ in range(k):
        c = [0]+[2*v for v in b]
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    equal(a[0], 0)
    p = [1]
    for _ in range(2*r):
        p = convolution(p, a[1:])
    t = [0]+[F(v, i+1) for i, v in enumerate(p)]
    norm = sum(t)
    if 4*r*norm**2 < k**(4*r-2):
        raise RuntimeError("integral")
    return [x/norm for x in t]


def ev(poly, x):
    z = 0
    for c in reversed(poly):
        z = c+x*z
    return z


def cosine(j, n, scale):
    # Enclose cos(2 pi j/n) on a dyadic grid by signed half angles.
    j %= n
    if n == 2:
        v = (-1)**j * scale
        return v, v
    a, b = cosine(j, n//2, scale)
    lo = isqrt((scale+a)*scale//2)
    hi = min(scale, 1+isqrt((scale+b)*scale//2))
    if n < 4*j < 3*n:
        return -hi, -lo
    return lo, hi


def periodic():
    poly = smoother(17, 3)
    scale = 4096
    levels = (128, 64, 32, 16, 8, 4)
    grid = {}
    for j in range(128):
        a, b = cosine(32-j, 128, scale)
        if b-a > 80:
            raise RuntimeError("angle")
        grid[j] = tuple(ev(poly, (F(x, scale)-F(1, 4))/2) for x in (a, b))
    counts = [0]*len(levels)
    wins = []
    for s in range(1, 33):
        value = 0
        for i, n in enumerate(levels):
            j = s*(128//n)
            f = (grid[j % 128][0]-grid[-j % 128][1])/2
            if 4*s <= n < 8*s:
                counts[i] += 1
                if f < F(15, 16):
                    raise RuntimeError("decisive scale")
            value += f*F(1, 4**(i+1))
        wins.append(value)
    if min(wins)*2*4**len(levels) < 1:
        raise RuntimeError("margin")
    return tuple(counts)+(len(poly), int(min(wins)*10**8))


def prefix():
    n, b = 9, 5
    den = cheb(F(n+1, n), b)
    q = [cheb(F(n+1-2*i, n), b)/den for i in range(n+1)]
    diffs = []
    row = q
    for _ in q:
        diffs.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    equal(diffs[b+1:], [0]*(n-b))
    x = [F(i, 11) for i in range(n)]
    expanded = sum(diffs[j]*sum(prod(c) for c in combinations(x, j)) for j in range(b+1))
    direct = sum(q[sum(bits)]*prod(u if t else 1-u for t, u in zip(bits, x))
                 for bits in product(range(2), repeat=n))
    equal(expanded, direct)
    if abs(expanded-prod(1-u for u in x)) > 1/den:
        raise RuntimeError("prefix")
    return expanded.numerator, expanded.denominator, den.numerator, den.denominator


def carry():
    m, radix = 6, 32
    gram = []
    for x in range(2**m):
        row = 0
        for y in range(2**m):
            d = (x & y).bit_count()
            block = radix*d//2+radix//2-1
            a = (block-m-2)//radix
            outputs = []
            for previous in (m+2, radix):
                equal((previous-m-2)//radix, 0)
                outputs.append((block+previous//radix)//radix-a)
            p = outputs[1]-outputs[0]
            equal(p, d % 2)
            row |= p << y
        gram.append(row)
    dots = [64-2*(x ^ y).bit_count() for x in gram for y in gram]
    equal(dots, [64*int(x == y) for x in range(64) for y in range(64)])
    clips = ties = neg = 0
    for a, b, d in product(range(-16, 17), range(-16, 17), range(-3, 4)):
        score = a+b+3*d
        z = a//3+b//3
        bounded = min(6, max(-6, z))
        u = 2*(bounded+int(a % 3+b % 3 >= 3)+d)+1
        equal(score >= 0, u > 0)
        clips += int(z != bounded)
        ties += int(score == 0)
        neg += int(u < 0)
    return sum(x.bit_count() for x in gram), dots.count(0), clips, ties, neg


def joint():
    steps = [(2**i, (-1)**i*2**i) for i in range(10)]
    exact = [(0, 0)]
    data = {(0, 0): 1}
    merged = 0
    for i, (a, b) in enumerate(steps, 1):
        exact += [(x+a, y+b) for x, y in exact]
        doubled = {}
        for (x, y), count in data.items():
            for pt in ((x, y), (x+a, y+b)):
                doubled[pt] = doubled.get(pt, 0)+count
        maps = []
        for j in range(2):
            mass = {}
            for pt, count in doubled.items():
                v = pt[j]
                mass[v] = mass.get(v, 0)+count
            indices = {}
            size = 0
            for v in sorted(mass):
                if not size or 40*(size+mass[v]) > 2**i:
                    low = v
                    size = 0
                indices[v] = low
                size += mass[v]
            maps.append(indices)
        data = {}
        for (x, y), count in doubled.items():
            pt = maps[0][x], maps[1][y]
            data[pt] = data.get(pt, 0)+count
        equal(sum(data.values()), 2**i)
        merged += len(doubled)-len(data)
    errors = []
    for a, b in product(range(0, 1024, 53), range(-700, 350, 47)):
        u = sum(1 for x, y in exact if x >= a and y >= b)
        v = sum(c for (x, y), c in data.items() if x >= a and y >= b)
        errors.append(u-v)
    if min(errors) < 0 or max(errors) > 512:
        raise RuntimeError("orthants")
    return merged, len(data), max(errors), sum(errors)


def fw():
    points = list(product(range(16), repeat=2))
    gates = [[(-1)**i*int((2*i+1)*x-(i+2)*y >= i*i-15) for x, y in points]
             for i in range(8)]
    m = 5
    exact = [sum((i+1)*g[j] for i, g in enumerate(gates)) for j in range(256)]
    nodes = [(i+1, [i]*m) for i in range(8)]
    norm = []
    for height in range(3):
        new = []
        for (a, left), (b, right) in zip(nodes[::2], nodes[1::2]):
            atoms = left+right
            gram = [[dot(gates[i], gates[j])//3*3 for j in atoms] for i in atoms]
            weights = [a]*m+[b]*m
            chosen = []
            for t in range(1, m+1):
                obj = [m*(a+b)*(row[i]+2*sum(row[j] for j in chosen))-2*t*dot(row, weights)
                       for i, row in enumerate(gram)]
                chosen.append(obj.index(min(obj)))
            z = [sum(((a+b)*chosen.count(i)-weights[i])*gates[u][j]
                     for i, u in enumerate(atoms)) for j in range(256)]
            if dot(z, z) > 2*m*256*(a+b)**2:
                raise RuntimeError("merge")
            norm.append(dot(z, z))
            new.append((a+b, [atoms[i] for i in chosen]))
        nodes = new
    residual = [36*sum(gates[u][j] for u in nodes[0][1])-m*exact[j] for j in range(256)]
    return tuple(norm)+(dot(residual, residual),)+tuple(nodes[0][1])


def moments():
    coeff = [2, -1, 5, -3, 6]
    points = [(x, y) for x in range(7) for y in range(8)]
    rows = [[int(x*(i+1)+y*(2-i) >= 7+i) for i in range(5)] for x, y in points]
    raw = [dot(coeff, row)-4 for row in rows]
    direct = [sum(v**r for v in raw) for r in range(8)]
    recovered = [0]*8
    for j in range(6):
        for sub in combinations(range(5), j):
            deriv = [(-4)**r for r in range(8)]
            for i in sub:
                deriv = [sum(comb(r, h)*coeff[i]**h*deriv[r-h] for h in range(1, r+1))
                         for r in range(8)]
            count = sum(all(row[i] for i in sub) for row in rows)
            for r in range(8):
                recovered[r] += count*deriv[r]
    equal(recovered, direct)
    # Small grid proxy and exact one-sided residuals
    poly = smoother(9, 2)
    low = sum(ev(poly, F(v-5, 48)) for v in raw)
    high = sum(ev(poly, F(v+5, 48)) for v in raw)
    true = sum(1 if v >= 0 else -1 for v in raw)
    if not low <= true <= high:
        raise RuntimeError("bracket")
    return tuple(recovered)+(true, int(1000*low), int(1000*high))


def barrier():
    nodes = [1, 2, 10, 20, 30, 40]
    den = [x*prod(y*y-x*x for y in nodes if x != y) for x in nodes]
    scale = lcm(*den)
    left = {x if d > 0 else -x: abs(scale//d) for x, d in zip(nodes, den)}
    right = {-x: y for x, y in left.items()}
    mass = sum(left.values())
    target = 2**(mass-1).bit_length()
    for law in left, right:
        law[1] = law.get(1, 0)+target-mass
    diffs = [sum(c*x**k for x, c in left.items())-sum(c*x**k for x, c in right.items())
             for k in range(12)]
    equal(diffs[:11], [0]*11)
    delta = sum(c for x, c in left.items() if x > 0)-sum(c for x, c in right.items() if x > 0)
    if 8*delta <= target:
        raise RuntimeError("moments")
    return mass, target, delta, diffs[-1]


def levels(values, biases):
    n = len(biases)
    tables = [tuple((i >> j) & 1 for j in range(n)) for i in range(2**n)]
    mu = [prod(p if b else 1-p for b, p in zip(bits, biases)) for bits in tables]
    basis = [[prod(bits[j]-biases[j] for j in range(n) if mask >> j & 1) for bits in tables]
             for mask in range(2**n)]
    pieces = []
    energies = []
    weighted = [a*b for a, b in zip(mu, values)]
    for row in basis:
        num = dot(weighted, row)
        c = num/dot(mu, [v*v for v in row])
        pieces.append([c*v for v in row])
        energies.append(c*num)
    equal([sum(col) for col in zip(*pieces)], values)
    return mu, pieces, energies


def formula():
    bias = [F(1, 3), F(3, 5), F(2, 7), F(3, 4)]
    g = []
    h = []
    for i in range(16):
        x, y, z, w = [(i >> j) & 1 for j in range(4)]
        g.append((x & y) | ((1-x) & (z | w)))
        h.append((x & (1-y)) | ((x | z) & w & ((1-x) | y)))
    results = []
    for vals in (g, h):
        mu, pieces, energies = levels(vals, bias)
        costs = [sum((1-p if i >> j & 1 else p)*abs(u-vals[i ^ (1 << j)])
                     for j, p in enumerate(bias)) for i, u in enumerate(vals)]
        flip = [dot(mu, [v**j for v in costs]) for j in range(1, 5)]
        influence = sum(i.bit_count()*e for i, e in enumerate(energies))
        equal(dot([u*c for u, c in zip(vals, costs)], mu), influence)
        equal(flip[0], 2*influence)
        high = sum(e for i, e in enumerate(energies) if i.bit_count() > 1)
        if 2*high > influence:
            raise RuntimeError("tail")
        results.extend(int(x*10**6) for x in flip+[high])
    return tuple(results)


def commute():
    bias = [F(1, 3), F(2, 5), F(1, 2)]
    score = [F(v, 9) for v in (1, -4, 3, -4, 2, 1, -1, 3)]
    vals = [F(x, 7) for x in (-3, 7, -7, 6, -7, -7, 5, 2)]

    def filt(f, kind):
        mu, pieces, _ = levels(f, bias)
        factors = [[j, F(3, 4)**j, int(j <= 1)][kind] for j in range(4)]
        return [dot(col, [factors[i.bit_count()] for i in range(8)]) for col in zip(*pieces)]

    mu, _, _ = levels(score, bias)
    mult = [x*y for x, y in zip(score, vals)]
    results = []
    for mode in range(2):
        delta = [x-g*y for x, g, y in zip(filt(mult, mode), score, filt(vals, mode))]
        output = []
        for i, g in enumerate(score):
            z = 0
            for j, p in enumerate(bias):
                u = i ^ (1 << j)
                z += (1-p if i >> j & 1 else p)*abs(score[u]-g)
            output.append(z)
        l2 = dot(mu, [x*x for x in delta])
        bound = dot(mu, [x*x for x in output])
        if mode == 0 and any(abs(x) > y for x, y in zip(delta, output)):
            raise RuntimeError("generator")
        if mode == 1 and 9*l2 > bound:
            raise RuntimeError("noise")
        results += [l2.numerator, l2.denominator]
    u, v = filt(vals, 2), filt(score, 2)
    a = filt([g*x for g, x in zip(score, u)], 2)
    b = filt([g*x for g, x in zip(score, v)], 2)
    equal(dot(mu, [x*y for x, y in zip(a, v)]), dot(mu, [x*y for x, y in zip(b, u)]))
    return tuple(results)+(sum(a).numerator, sum(a).denominator)


def span():
    # (x AND (y OR z)) OR w, five edges including terminal shortcut.
    resistance = [1, F(1, 3), F(2, 3), F(2, 3), 1]
    cycles = [[1, -1, -1, 0, 0], [1, -1, 0, -1, 0], [1, 0, 0, 0, -1]]
    orthogonal = []

    def inner(x, y):
        return dot([a*b for a, b in zip(x, resistance)], y)

    for row in cycles:
        for v in orthogonal:
            t = F(inner(row, v), inner(v, v))
            row = [a-t*b for a, b in zip(row, v)]
        orthogonal.append(row)

    def reflect(row):
        s = [F(inner(row, v), inner(v, v)) for v in orthogonal]
        return [2*dot(col, s)-u for col, u in zip(zip(*orthogonal), row)]

    values = [[], []]
    for x, y, z, w in product(range(2), repeat=4):
        start = [1, 0, 0, 0, 0]
        r = start
        total = [0]*5
        for _ in range(36):
            total = [i+j for i, j in zip(total, r)]
            r = [a*(2*b-1) for a, b in zip(reflect(r), [1, x, y, z, w])]
            equal(inner(r, r), 1)
        truth = (x & (y | z)) | w
        v = F(inner(total, total), 1296)
        if (truth and 2*v < 1) or (not truth and 256*v > 1):
            raise RuntimeError("path or cut")
        values[truth].append(v)
    return tuple(int(v*10**7) for group in values for v in (min(group), max(group), sum(group)))


def projected():
    # Uniform Walsh matrix for a small signed mixture of formula bits.
    table = []
    for x in range(16):
        a, b, c, d = [(x >> j) & 1 for j in range(4)]
        table.append(4*((a & b) | (c & d))-3*((a | c) & (b | d))+2*(a ^ d)-1)
    walsh = [[(-1)**((x & y).bit_count()) for y in range(16)] for x in range(16)]
    coeff = [dot(row, table) for row in walsh]
    equal([dot(row, coeff) for row in walsh], [16*v for v in table])
    result = []
    powers = [sum(x**k for x in table) for k in range(13)]
    for deg in range(5):
        idx = [i for i in range(16) if i.bit_count() <= deg]
        matrix = [[coeff[i ^ j] for j in idx] for i in idx]
        v = [1]+[0]*(len(idx)-1)
        series = [F(0), F(0)]
        for k in range(13):
            if k <= 1 or deg == 4:
                equal(16*v[0], powers[k]*16**k)
            series[k % 2] += F((-1)**(k//2)*v[0], 128**k*factorial(k))
            v = [dot(row, v) for row in matrix]
        if dot(series, series) > 1+F(1, 10**8):
            raise RuntimeError("unitary")
        result.extend(int(u*10**7) for u in series)
    return tuple(result)


def mesh():
    # Rational mesh, including a cut crossing zero and outer constant bins.
    cuts = [F(4*i+1, 8) for i in range(-4, 5)]
    poly = smoother(9, 2)
    count = maxloss = switches = 0
    for t in [F(i, 9) for i in range(-4, 5)]:
        answers = [-1]+[ev(poly, (t+a)/4) for a in cuts[:-1]]+[1]
        for i in range(-22, 23):
            x = F(i, 8)
            idx = sum(j <= x for j in cuts)
            offsets = [j-x for j in cuts]
            exact = answers[0]+sum((b-a)*int(u <= 0) for a, b, u in
                                   zip(answers, answers[1:], offsets))
            equal(exact, answers[idx])
            target = 1 if x+t >= 0 else -1
            if x in cuts:
                switches += 1
                blended = answers[0]+sum((b-a)*(F(1, 2) if u == 0 else int(u < 0))
                                         for a, b, u in zip(answers, answers[1:], offsets))
                equal(2*blended, answers[idx]+answers[idx-1])
            if abs(x+t) >= 1:
                if target*exact <= 0:
                    raise RuntimeError("bins")
                maxloss = max(maxloss, abs(target-exact))
                count += 1
    return count, switches, int(maxloss*10**8)


EXPECTED = {
    "periodic": (16, 8, 4, 2, 1, 1, 98, 1143949),
    "prefix": (1571689759, 24805880275, 308050, 59049),
    "carry": (2016, 4032, 1316, 195, 3714),
    "mesh": (262, 81, 8095316),
    "joint": (326, 122, 44, 5085),
    "fw": (742, 717, 5751, 14150, 439, 5903, 10200, 45798, 7, 6, 5, 6, 7),
    "moments": (56, 46, 790, 1666, 15358, 47506, 338590, 1270546, 4, -28868, 37880),
    "barrier": (547475858520, 549755813888, 172911023610, -122105576142950400000000),
    "formula": (600249, 540011, 583910, 689651, 102936, 673049, 557477, 498999, 475014, 73469),
    "commute": (5747353, 53581500, 2342603, 457228800, -6134, 14175),
    "span": (2960, 31326, 95202, 5000870, 7142857, 61510756),
    "projected": (9999694, 78124, 9988714, 78066, 9750217, 91893, 9749058, 91724, 9735124, 97149),
}


def collect():
    return {f.__name__: f() for f in
            (periodic, prefix, carry, mesh, joint, fw, moments, barrier, formula, commute, span, projected)}


def data_checks():
    witness = collect()
    obligations = {}
    mutations = {}
    for name, values in EXPECTED.items():
        obligations[name] = lambda data, k=name: data[k] == EXPECTED[k]
        for i, x in enumerate(values):
            damaged = witness.copy()
            damaged[name] = values[:i]+(x ^ 1,)+values[i+1:]
            mutations[f"{name}.{i}"] = (name, damaged)
    return witness, obligations, mutations


if __name__ == "__main__":
    observed = collect()
    equal(observed, EXPECTED)
    for name, values in observed.items():
        if any(type(v) is not int for v in values):
            raise RuntimeError(name)
        print(name, *values)

