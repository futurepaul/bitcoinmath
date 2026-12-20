"""Finite exact controls for Seam 79W."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check(ok, label):
    if not (ok):
        raise RuntimeError(label)


def cheb(d, z):
    a, b = 1, z
    for _ in range(d):
        a, b = b, 2*z*b-a
    return a


def smooth(x):
    # Integral of (4t^2-3)^4.
    def primitive(z):
        return sum(F(comb(4, i)*4**i*(-3)**(4-i), 2*i+1)*z**(2*i+1)
                   for i in range(5))
    return primitive(x)/primitive(1)


def prefix():
    t, b = 4, 12
    den = cheb(b, F(5, 4))

    def q(s):
        return cheb(b, F(5, 4)-F(s, 2))/den

    check(den == F(2**24+1, 2**13), "cosh")
    line = [smooth(F(i, 8)) for i in range(-8, 9)]
    check(line == sorted(line) and line[0] == -1 and line[-1] == 1, "monotone")
    peak, count = 0, 0
    for a in product((-1, 0, 1), repeat=t):
        actual = next((i for i in a if i), 1)
        out = sum(i*q(sum(map(abs, a[:j]))) for j, i in enumerate(a))
        out += q(sum(map(abs, a)))
        peak = max(peak, abs(actual-out))
        count += 1
    check(peak <= t/den, "prefix error")
    return count, peak, line[12]


def soft():
    # The moving prefix uses smoothed half-integer comparisons.
    qden = cheb(12, F(5, 4))
    table = {}
    for d in range(-2, 3):
        u, v = smooth(F(2*d+1, 8)), smooth(F(2*d-1, 8))
        f, a = (u+v)/2, 1-(u-v)/2
        check(abs(f) <= a <= 1, "local contraction")
        table[d] = f, a
    peak = 0
    for word in product(table, repeat=4):
        s, out = F(0), F(0)
        for d in word:
            f, a = table[d]
            out += f*cheb(12, F(5, 4)-s/2)/qden
            s += a
        out += cheb(12, F(5, 4)-s/2)/qden
        peak = max(peak, abs(out))
    check(peak <= F(3, 2)+5/qden, "soft prefix")
    return len(table), (peak*10**6)//1


def offsets():
    digits = list(product(range(-2, 3), repeat=3))
    vals = [sum(x*y for x, y in zip(a, (101, 15, 2))) for a in digits]
    check(vals == sorted(set(vals)), "nonintegral ratios")
    cases, ties = 0, 0
    for s in vals:
        for z in (2*s, 2*s+1):
            i = sum(2*v < z for v in vals)
            for a, v in zip(digits, vals):
                check((i < len(vals) and a >= digits[i]) == (2*v >= z), "cut")
                cases += 1
                ties += 2*v == z
    x = [(1, g, 1-g, u, v) for g, u, v in product(range(2), repeat=3)]
    gram = [[sum(r[i]*r[j] for r in x) for j in range(5)] for i in range(5)]
    check(all(-r[0]+r[1]+r[2] == 0 for r in gram), "null vector")
    residual = [sum(a*b for a, b in zip(r, (-11, 10, 10, 1, 1))) for r in x]
    return cases, ties, residual.count(-1), residual.count(0)


def carry():
    # Least significant first. Independent test of each two-block transfer.
    base, h = 8, 2
    vals = range(-14, 15)
    maps = {}
    counts = [0]*3
    for lower, upper in product(vals, repeat=2):
        a = (lower-h)//base
        c = (upper-h)//base
        u, v = [(upper+a+i)//base-c for i in range(2)]
        check((u, v) in ((0, 0), (0, 1), (1, 1)), "monotone map")
        maps[lower, upper] = u, v-u
        counts[u+v] += 1
    pos = 0
    for l, m, r in product(vals, repeat=3):
        bit = l//base-(l-h)//base
        g, p = maps[l, m]
        f, q = maps[m, r]
        last = f+q*g+q*p*bit
        raw = l+base*m+base**2*r
        check((r-h)//base+last == raw//base**3, "carry floor")
        pos += raw >= 0
    return tuple(counts), pos


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def trans(a):
    return list(zip(*a))


def mm(a, b):
    return [[dot(u, v) for v in trans(b)] for u in a]


def strassen(a, b, mod):
    if len(a) == 1:
        return [[a[0][0]*b[0][0] % mod]]

    def add(x, y, s=1):
        return [[(l+s*r) % mod for l, r in zip(u, v)] for u, v in zip(x, y)]

    def split(x):
        h = len(x)//2
        return [[r[j:j+h] for r in x[i:i+h]] for i in (0, h) for j in (0, h)]

    def rec(x, y):
        return strassen(x, y, mod)

    x, y, z, w = split(a)
    e, f, g, h = split(b)
    p = rec(add(x, w), add(e, h))
    q = rec(add(z, w), e)
    r = rec(x, add(f, h, -1))
    s = rec(w, add(g, e, -1))
    t = rec(add(x, y), h)
    u = rec(add(z, x, -1), add(e, f))
    v = rec(add(y, w, -1), add(g, h))
    aa = add(add(add(p, s), t, -1), v)
    bb, cc = add(r, t), add(q, s)
    dd = add(add(add(p, q, -1), r), u)
    return [l+r for l, r in zip(aa+cc, bb+dd)]


def gram_test():
    a = [[(i*j+2*j+i*i) % 7-3 for j in range(8)] for i in range(8)]
    g = mm(trans(a), a)
    for p in (3, 5, 7, 11):
        check(strassen(trans(a), a, p) == [[x % p for x in r] for r in g], "seven")
    return sum(map(sum, g)), sum(g[i][i] for i in range(8))


def merge():
    rows = list(product(range(2), repeat=4))
    cols = [tuple((-1)**i*int(dot(row, a) >= 1) for row in rows)
            for i, a in enumerate(rows)]
    leaves = [(i+1, cols[i]) for i in range(16)]
    m = 9
    errors = []

    def mean(group):
        return [F(sum(w*v[i] for w, v in group), sum(w for w, v in group))
                for i in range(len(rows))]

    def reduce_group(group):
        target = mean(group)
        residual = [0]*len(rows)
        out = []
        for t in range(1, m+1):
            def option(v):
                return [x+y-z for x, y, z in zip(residual, v, target)]
            def loss(v):
                e = option(v)
                return dot(e, e)
            v = min((v for w, v in group), key=loss)
            residual = option(v)
            out.append((F(sum(w for w, v in group), m), v))
            check(dot(residual, residual) <= len(rows)*t, "greedy")
        errors.append(dot(residual, residual)/(len(rows)*m*m))
        return out

    merged = reduce_group(reduce_group(leaves[:8])+reduce_group(leaves[8:]))
    e = [x-y for x, y in zip(mean(merged), mean(leaves))]
    return tuple(errors), dot(e, e)/len(rows)


def multiply(a, b):
    return [sum(comb(k, i)*a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))]


def lift():
    n, d, r = 5, 2, 10
    w = (-3, 2, 1, -1, 4)
    xrows, yrows = range(8), range(7)

    def left(x, i, a):
        return int((x+i*i) % 3 == a)

    def right(y, i, a):
        return int((y*y+y*i+i) % 3 == a)

    def value(x, y):
        return -2+sum(w[i]*sum(left(x, i, a)*right(y, i, a) for a in range(d))
                      for i in range(n))

    direct = [sum(value(x, y)**k for x in xrows for y in yrows) for k in range(r+1)]
    total = [0]*(r+1)
    groups = {}
    jsize = (1+d)**n
    for j in range(n+1):
        for ids in combinations(range(n), j):
            k = next((s for s, i in enumerate(ids, 1)
                      if (comb(i+1, s)*d**s)**2 > jsize), None)
            coeff = [(-2)**a for a in range(r+1)]
            for i in ids:
                coeff = [sum(comb(a, b)*w[i]**b*coeff[a-b] for b in range(1, a+1))
                         for a in range(r+1)]
            for colors in product(range(d), repeat=j):
                key = tuple(zip(ids, colors))
                if k is None:
                    g, l, u = (j, None), key, ()
                else:
                    check(isinstance(k, int), "pivot index")
                    g, l, u = (j, k, key[k-1]), key[:k-1], key[k:]
                groups.setdefault(g, {})[l, u] = coeff
    largest = 0
    for group, items in groups.items():
        ls, us = [sorted({z[i] for z in items}) for i in range(2)]
        check(len(ls)*len(us) == len(items), "cartesian")
        largest = max(largest, len(ls), len(us))
        pivot = group[2:] if len(group) == 3 else ()

        def trace(side, rows):
            a = [[prod(side(x, i, c) for i, c in l+pivot) for l in ls] for x in rows]
            b = [[prod(side(x, i, c) for i, c in u) for u in us] for x in rows]
            return mm(trans(a), b)
        xl, yl = trace(left, xrows), trace(right, yrows)
        def weight(key, intercept):
            vec = [intercept**t for t in range(r+1)]
            for i, color in key:
                vec = multiply(vec, [0]+[w[i]**t for t in range(1, r+1)])
            return vec

        lc = [weight(l+pivot, -2) for l in ls]
        rc = [weight(u, 0) for u in us]
        for i, l in enumerate(ls):
            for j, u in enumerate(us):
                split = multiply(lc[i], rc[j])
                check(split == items[l, u], "pivot derivative split")
                for t, c in enumerate(split):
                    total[t] += c*xl[i][j]*yl[i][j]
    check(total == direct, "all moments")
    check(largest**2 <= jsize, "balanced dimensions")
    pprod = 1
    residues = [0]*len(total)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        residues = [a+pprod*((b-a)*pow(pprod, -1, p) % p) for a, b in zip(residues, total)]
        pprod *= p
    check(pprod > 2*56*13**r, "strict CRT")
    def center(v, modulus):
        return v-modulus if 2*v > modulus else v
    check([center(v, 4) for v in range(4)] == [0, 1, 2, -1], "positive midpoint")
    check([center(v, pprod) for v in residues] == total, "signed CRT")
    return len(groups), largest, total[1], total[-1]


def grid(k):
    rows = list(product(range(1, k+1), range(1, 2*k*k+1)))
    cols = list(product(range(1, k+1), range(1, k*k+1)))
    a = [[int(y-m*x-b >= 0)-int(y-m*x-b >= 1) for m, b in cols] for x, y in rows]
    g = mm(trans(a), a)
    check(all(g[i][i] == k for i in range(len(cols))), "line degree")
    check(all(g[i][j] <= 1 for i, j in combinations(range(len(cols)), 2)), "intersection")
    return sum(map(sum, a)), sum(dot(r, r) for r in g)


def cones():
    ans = []
    for r in range(3, 6):
        basis = [[int(i == j) for j in range(r)] for i in range(r)]
        rows = basis+[[1]*r, [-1]*r]
        cols = basis+[[1]*r, [-1]*r, [1, -1]+[0]*(r-2)]
        a = mm(rows, trans(cols))
        sub = [v[:r+1] for v in a[:r+1]]
        check(sub == mm(rows[:r+1], trans(cols[:r+1])), "cone factors")
        check(all(min(v) >= 0 for v in sub), "closed cone")
        ans.append((r, sum(v.count(0) for v in sub), sum(min(v) < 0 for v in a)))
    return tuple(ans)


def witness():
    return dict(prefix=prefix(), soft=soft(), offsets=offsets(), carry=carry(), gram=gram_test(),
                merge=merge(), lift=lift(), grid=(grid(2), grid(4)), cones=cones())


def data_checks():
    data = witness()
    tests = {
        "prefix": lambda d: d["prefix"] == (81, F(28252, 16777217), F(776, 817)),
        "soft": lambda d: d["soft"] == (5, 916561),
        "offsets": lambda d: d["offsets"] == (31250, 125, 2, 4),
        "carry": lambda d: d["carry"] == ((632, 92, 117), 12199),
        "gram": lambda d: d["gram"] == (93, 233),
        "merge": lambda d: d["merge"] == ((F(71, 5184), F(1963, 144000), F(3041, 499392)),
                                           F(122003, 11985408)),
        "lift": lambda d: d["lift"] == (22, 12, -76, 788407766),
        "grid": lambda d: d["grid"] == ((16, 42), (256, 1592)),
        "cones": lambda d: d["cones"] == ((3, 6, 5), (4, 12, 6), (5, 20, 7)),
    }
    changes = {}
    for name, record in data.items():
        for j, val in enumerate(record):
            changed = val[:-1]+(val[-1]+1,) if isinstance(val, tuple) else val+1
            w = dict(data)
            w[name] = record[:j]+(changed,)+record[j+1:]
            changes[name+str(j)] = name, w
    return data, tests, changes


if __name__ == "__main__":
    result, predicates, changes = data_checks()
    for key, predicate in predicates.items():
        check(predicate(result), key)
        print(key, result[key])

