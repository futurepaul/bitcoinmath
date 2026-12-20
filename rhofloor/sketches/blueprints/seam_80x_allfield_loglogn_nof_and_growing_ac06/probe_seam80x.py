"""Finite witnesses for Seam 80X. All arithmetic is exact."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def rank(rows, p):
    a = [list(row) for row in rows]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        inv = pow(a[k][j], -1, p)
        for i in range(k + 1, len(a)):
            c = inv * a[i][j]
            a[i] = [(x - c*y) % p for x, y in zip(a[i], a[k])]
        k += 1
    return k


def latin():
    # Witnessing minor may depend on the column. Each type appears twice.
    labels = list(permutations(range(4), 3)) * 2
    rows = []
    for a in labels:
        row = []
        for b in labels:
            matrix = [[int(i == u == v) for u, v in zip(a, b)] for i in b]
            row.append(rank(matrix, 3) // 3)
        rows.append(row)
    check(all(rows[i][i] for i in range(len(rows))), "lost matched pivot")
    support = sum(map(sum, rows))
    cost = sum(F(1, sum(row)) for row in rows)
    check(cost * support == len(rows)**2, "support equality")
    return len(rows), support, cost, rank(rows, 2), rank(rows, 5)


def selection():
    # Directed, nonsymmetric supports. Test all nonzero-diagonal orders 3.
    slots = list(permutations(range(3), 2))
    tight = [0, 0]
    for bits in product(range(2), repeat=len(slots)):
        a = [[int(i == j) for j in range(3)] for i in range(3)]
        for (i, j), v in zip(slots, bits):
            a[i][j] = v
        total = 0
        for order in permutations(range(3)):
            take = [i for k, i in enumerate(order)
                    if all(a[i][j] == 0 for j in order[:k])]
            total += len(take)
            for p in (2, 3):
                check(len(take) <= rank(a, p), "triangular selection")
        check(F(total, 6) == sum(F(1, sum(row)) for row in a), "row law")
        for k, p in enumerate((2, 3)):
            tight[k] += int(total == 6 * rank(a, p))
    d = F(1)
    falling = 1
    for t in range(1, 5):
        falling *= 5 - t
        d = d*d / (2 * falling)
        check(d * (1 << (5 * (1 << t))) >= 1, "density recursion")
    return len(slots), *tight, d.denominator


def corner():
    g = tuple(product(range(3), repeat=2))

    def add(x, y):
        return tuple((a+b) % 3 for a, b in zip(x, y))

    pairs = list(product(g, repeat=2))
    line = {(x, (0, 0)) for x in g}
    total = 0
    degenerate = 0
    for x, y in pairs:
        for d in g:
            u, v = add(x, d), add(y, d)
            check(add(u, y) == add(x, v), "shared index")
            if {(x, y), (u, y), (x, v)} <= line:
                degenerate += 1
                check(d == (0, 0), "corner in line")
            total += 1
    # Full normalized record enumeration including cancellation slots.
    records = set()
    for a, b, c, d in product(range(3), repeat=4):
        aa, bb = (a, b), (c, d)
        both = [i for i in range(2) if aa[i]*bb[i]]
        if both:
            k = both[0]
            records.add(tuple((aa[i]*aa[k] % 3, bb[i]*bb[k] % 3)
                              if i in both else (int(aa[i] != 0), 0)
                              for i in range(2)))
    return len(pairs), total, degenerate, len(records)


def parity(v):
    return v.bit_count() % 2


def forms(h, d):
    # Dense symmetric matrices with zero diagonal, fixed integer generator.
    state = 80
    result = []
    for _ in range(d):
        a = [0] * (3*h)
        for i, j in combinations(range(3*h), 2):
            state = (1664525*state + 1013904223) % (1 << 32)
            if state >> 31:
                a[i] |= 1 << j
                a[j] |= 1 << i
        result.append(a)
    return result


def apply(a, x):
    return sum(parity(row & x) << i for i, row in enumerate(a))


def lift(h, d):
    matrices = forms(h, d)
    fresh = list(range(h))
    centers, aux, columns, equations = [], [], [], []

    def profile(j):
        return sum(((eq >> j) & 1) << i for i, eq in enumerate(equations))

    def reduce_column(j):
        v, w = profile(j), 1 << j
        for pivot in sorted(basis, reverse=True):
            if (v >> pivot) & 1:
                u, mask = basis[pivot]
                v ^= u
                w ^= mask
        return v, w

    basis = {}
    while fresh:
        center = fresh.pop(0)
        centers.append(center)
        new = []
        for j in range(3*center, 3*center+3):
            rem, w = reduce_column(j)
            check(rem == 0, "reservoir did not span")
            new.append(w)
        columns.extend(new)
        equations.extend(apply(a, w) for a in matrices for w in new)
        basis = {}
        for j in aux:
            rem, w = reduce_column(j)
            if rem:
                basis[rem.bit_length()-1] = rem, w
        count = 0
        for block in fresh.copy():
            for j in range(3*block, 3*block+3):
                rem, w = reduce_column(j)
                if rem:
                    basis[rem.bit_length()-1] = rem, w
                    fresh.remove(block)
                    aux.append(j)
                    count += 1
                    break
        check(count <= 3*d, "too many auxiliary triples")
    same = 0
    for a in matrices:
        for i, j in combinations(range(len(columns)), 2):
            value = parity(columns[i] & apply(a, columns[j]))
            if i//3 != j//3:
                check(value == 0, "remaining cross term")
            same += value
    check(len(centers)*(3*d+1) >= h, "center count")
    check(rank([[(v >> i) & 1 for i in range(3*h)] for v in columns], 2)
          == len(columns), "noninjective lift")
    weight = 0
    for x in range(1 << len(columns)):
        y = 0
        for i, col in enumerate(columns):
            if x >> i & 1:
                y ^= col
        gx = sum((x >> (3*i) & 7) == 7 for i in range(len(centers))) % 2
        gy = sum((y >> (3*i) & 7) == 7 for i in range(h)) % 2
        check(gx == gy, "GIP restriction")
        check((y == 0) == (x == 0), "AND restriction")
        weight += gy
    return len(centers), len(aux), same, sum(w.bit_count() for w in columns), weight


def local():
    odd = 1 << 7
    counts = []
    for mask in range(256):
        if parity(mask):
            continue
        # Independently recover the coefficients by binary subset inversion.
        table = [(mask >> i) & 1 for i in range(8)]
        for j in (1, 2, 4):
            for i in range(8):
                if i & j:
                    table[i] ^= table[i ^ j]
        check(table[7] == 0, "cubic coefficient")
        delta = mask ^ odd
        killed = sum(((delta >> i) ^ (delta >> j)) & 1
                     for i, j in combinations(range(8), 2))
        a = delta.bit_count()
        check(killed == a*(8-a), "pair ratio")
        counts.append(killed)
    support = []
    for a in forms(2, 3):
        values = []
        for x in range(64):
            bit = sum(parity(row & x & ((1 << i)-1)) * (x >> i & 1)
                      for i, row in enumerate(a)) % 2
            values.append(1 - 2*bit)
        size = sum(sum(t * (-1)**parity(x & w) for x, t in enumerate(values))
                   % 3 != 0 for w in range(64))
        polar = [[(v >> i) & 1 for i in range(6)] for v in a]
        check(size == 1 << rank(polar, 2), "polar support")
        support.append(size)
    return len(counts), min(counts), counts.count(7), counts.count(15), *support


def circuit():
    weights = (1, 2, -1, 3, 4)
    n = len(weights)
    total = 0
    for mask in range(64):
        def value(u, s):
            w = next(v for v in range(6) if v % 3 == u and (-1)**v == s)
            return 1-2*((mask >> w) & 1)

        for bits in product(range(2), repeat=n):
            w = 2 + sum(x*c for x, c in zip(bits, weights))
            signs = [1-2*x for x in bits]
            twist = prod(t for t, c in zip(signs, weights) if c % 2)
            residue = 2 + sum(c*(t-1) for c, t in zip(weights, signs))
            pull = sum((1-(residue-u)**2) *
                       ((1+twist)*value(u, 1)+(1-twist)*value(u, -1))
                       for u in range(3)) * 2
            sign = 1-2*((mask >> (w % 6)) & 1)
            check((pull-sign) % 3 == 0, "ternary interpolation")
            total += pull % 3
    return n, 2*(1+n+comb(n, 2)), total


def sparse():
    # Exact law on five disjoint edges. Bernoulli parameter 1/3.
    law = [0]*6
    for mask in range(1 << 10):
        edges = sum((mask >> j & 3) == 3 for j in range(0, 10, 2))
        law[edges] += 2**(10-mask.bit_count())
    check(sum(law) == 3**10, "sampling mass")
    mean = sum(F(2*i*m, 3**10) for i, m in enumerate(law))
    var = sum(F(m, 3**10)*(2*i-mean)**2 for i, m in enumerate(law))
    L = 3*12 + 1
    rho = F(1, 8192*L)
    h = 256*L*11*rho.denominator
    check(3*h*rho*rho/11 == F(3, 32), "matching tail")
    check(4**5 > 4*3**5, "local exponent")
    check(128*2*10 > 5*(26*11+3), "sampling exponent")
    return *law, mean, var, h


def cyclic():
    results = []
    for n in (2, 5, 8):
        count = 0
        neg = 0
        for x, y, z in product(range(1, n+1), range(n), range(n)):
            exponent = []
            for s in (n, 2*n):
                u = (x-s)**2 + 2*x*y
                v = y*y - 2*s*y + 2*y*z
                w = z*z - 2*s*z + 2*z*x
                neg += int(min(u, v, w) < 0)
                check(u+v+w == (x+y+z-s)**2, "Laurent splitting")
                exponent.append(u+v+w)
            check(exponent.count(0) == int((x+y+z) % n == 0), "cyclic support")
            count += exponent.count(0)
        results.extend((count, neg))
    return tuple(results)


def grid(q):
    # Repeated variable block in coordinates 0,2. Nonzero fixed offsets.
    g = range(q)

    def point(a, b):
        return a, b, a

    def atom(x, y, z):
        def pair(u, v):
            return 1 + sum((i+1)*(a+1)*(b+2) for i, (a, b) in enumerate(zip(u, v)))
        return pair(x, y)*pair(y, z)*pair(z, x)

    fiber = [1]*q
    support = 0
    for a, b, c in product(g, repeat=3):
        x, y, z = point(a, 1), point(b, 0), point(c, q-1)
        value = atom(x, y, z)
        d = (a+b+c) % q
        fiber[d] *= value
        check(all((u+v+w) % q == 0 for u, v, w in zip(x, y, z)) == (d == 0),
              "grid coset")
        o = point(0, 1)
        p = point(0, 0)
        s = point(0, q-1)
        num = atom(x, y, s)*atom(x, p, z)*atom(o, y, z)*atom(o, p, s)
        den = atom(x, p, s)*atom(o, y, s)*atom(o, p, z)
        check(num == den*value, "pair recovery")
        support += int(d == 0)
    check(len(set(fiber)) == 1, "fiber products")
    return q, support, fiber[0] % 1000003


def boundary():
    # F_2^2. Three limits of nonnegative products vanish on the Latin support.
    # Project integer exponent data away from its coordinates on the support
    # of each limit. The ambient vectors are sums of three pair functions.
    g = range(4)
    cube = list(product(g, repeat=3))
    tables = []
    for s in (1, 3, 5):
        # Distinct coordinate permutations preserve XOR.
        transform = (0, 1, 2, 3) if s == 1 else (0, 2, 3, 1)
        data = []
        for x, y, z in cube:
            i, j, k = transform[x], transform[y], transform[z]
            m = (i+j+k-s)**2 if s != 5 else ((x & 1)+(y & 1)+(z & 1)-1)**2
            check(m or x ^ y ^ z, "limit must be absent on positives")
            data.append(m)
        tables.append(data)
    masks = []
    for data in tables:
        # Add a bounded pair perturbation then remove it using a basis lift.
        rows = []
        for x, y, z in cube:
            rows.append([int(t == j) for t in (4*x+y, 4*y+z, 4*z+x) for j in range(16)])
        target = [1024*m+x+y*z for m, (x, y, z) in zip(data, cube)]
        basis = {}
        for row, cost, original in zip(rows, target, data):
            if original:
                continue
            v = list(map(F, row + [cost]))
            for j, u in sorted(basis.items()):
                if v[j]:
                    v = [a-v[j]*b for a, b in zip(v, u)]
            pivot = next((i for i in range(48) if v[i]), None)
            if pivot is not None:
                basis[pivot] = [a/v[pivot] for a in v]
            else:
                check(v[-1] == 0, "inconsistent restriction")
        sol = [F(0)]*48
        for j, row in sorted(basis.items(), reverse=True):
            sol[j] = row[-1] - sum(a*b for a, b in zip(row, sol))
        mask = [c-sum(a*b for a, b in zip(row, sol)) for c, row in zip(target, rows)]
        check(all((b > 0 if v else b == 0) for b, v in zip(mask, data)), "support lift")
        masks.append(mask)
    mass = 0
    for i, (x, y, z) in enumerate(cube):
        scale = prod(v[i] for v in masks)
        check(scale * sum(v[i] == 0 for v in tables) == 0, "annihilation")
        if x ^ y ^ z == 0:
            check(scale > 0, "lost positive")
            mass += scale
    return *(v.count(0) for v in tables), sum(prod(v) == 0 for v in zip(*masks)), mass


def psd():
    ratios = []
    for n in (3, 5, 10):
        eps = F(1, n*(n-2))
        for shift in (eps, eps/2):
            trace = n*(1+shift)/(1+n*shift)
            check((trace > n-1) == (shift < eps), "slice threshold")
            ratios.append(trace)
    blowup = []
    for t in (2, 5, 31):
        vectors = ((t, 1-t), (1, 1), (1, 1))
        terms = [prod(v[i]*v[j] for v in vectors) for i, j in product(range(2), repeat=2)]
        check(sum(terms) == 1, "PSD square")
        blowup.append(terms[0] + terms[-1])
    return *ratios, *blowup


def jets():
    # Nonnegative pair sums, constant on the positive fiber, with
    # arbitrarily large canceling shifts on individual factors.
    result = []
    for q in (2, 3):
        k = 2
        totals = [0]*q
        outputs = []
        orders = []
        for x, y, z in product(range(q), repeat=3):
            a = 1 + ((-x-y) % q) % 2
            b = z % 2
            exps = (100 + k - a, -70 + b, -30 + 1)
            if q == 2:
                # Concentrate the whole odd-fiber mass on (0,0,1).
                exps = (102-2*x-2*y+4*x*y, -70+6*z-4*x*z, -30-4*y*z)
            w = sum(exps)
            totals[(x+y+z) % q] += w
            orders.append(w)
            check(0 <= w <= q*q*k, "order range")
            if (x+y+z) % q == 0:
                check(w == k, "positive order")
            units = ((1, x+1, 2), (2, y+1, 0), (3, 1, z+1))
            coeff = [0]*7
            direct = 0
            for i, j, l in product(range(3), repeat=3):
                t = units[0][i]*units[1][j]*units[2][l]
                coeff[i+j+l] += t
                if i+exps[0]+j+exps[1]+l+exps[2] == k:
                    direct += t
            value = sum(coeff[k-j] * prod(F(w-i, j-i) for i in range(q*q*k+1)
                                          if i != j) for j in range(k+1))
            check(value == direct, "order interpolation")
            outputs.append(direct)
        check(totals == [q*q*k]*q, "order conservation")
        result.extend((min(orders), max(orders), sum(outputs)))
    return tuple(result)


def measure():
    return {"minor": latin(), "order": selection(), "corner": corner(),
            "lift2": lift(19, 2), "lift3": lift(25, 3), "local": local(),
            "top": circuit(), "tail": sparse(), "cyclic": cyclic(),
            "grid2": grid(2), "grid3": grid(3), "faces": boundary(), "psd": psd(),
            "jets": jets()}


EXPECTED = {
    "minor": (48, 96, 24, 24, 24),
    "order": (6, 5, 5, 615585774066204672),
    "corner": (81, 729, 9, 8),
    "lift2": (3, 16, 7, 32, 148),
    "lift3": (3, 22, 13, 52, 148),
    "local": (128, 7, 16, 112, 16, 64, 16),
    "top": (5, 32, 3072),
    "tail": (32768, 20480, 5120, 640, 40, 1, F(10, 9), F(160, 81), 31581011968),
    "cyclic": (4, 11, 25, 221, 64, 943),
    "grid2": (2, 4, 547843),
    "grid3": (3, 9, 518778),
    "faces": (3, 10, 24, 34, 1808344717638),
    "psd": (2, F(7, 3), 4, F(31, 7), 9, F(161, 17), 5, 41, 1861),
    "jets": (0, 8, 107, 1, 3, 210),
}


def data_checks():
    data = measure()
    obligations = {}
    edits = {}
    for key, expected in EXPECTED.items():
        for j, value in enumerate(expected):
            name = f"{key}.{j}"
            obligations[name] = lambda w, k=key, i=j, v=value: w[k][i] == v
            row = list(data[key])
            row[j] += 1
            edits[name] = name, dict(data, **{key: tuple(row)})
    return data, obligations, edits


if __name__ == "__main__":
    record, tests, _ = data_checks()
    for label, predicate in tests.items():
        check(predicate(record), label)
    for label, values in record.items():
        print(label, *values)
    print("checks", len(tests))

