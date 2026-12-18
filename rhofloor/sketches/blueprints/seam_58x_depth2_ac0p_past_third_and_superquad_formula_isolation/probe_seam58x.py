"""Exact finite checks for Seam 58X. No imports from the project."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, prod

digest = sha256()
counts = Counter()


def check(label, got, expected):
    if got != expected:
        raise ArithmeticError((label, got, expected))
    digest.update(repr((label, got)).encode("ascii") + b"\n")
    counts[label] += 1


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() % 2


def xor(xs):
    v = 0
    for x in xs:
        v ^= x
    return v


def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b, strict=True)) % p


def lagrange(nodes, point):
    return tuple(prod(Q(point-b, a-b) for b in nodes if b != a) for a in nodes)


def counts_and_moments():
    # Expand powers as ordered tuples. Repetitions must not be thrown away.
    for spec in ((1,), (2, 4), (1, 3, 4)):
        c = [1]
        for a in spec*2:
            c = [x-Q(y, a) for x, y in zip(c+[0], [0]+c)]
        for mask in range(16):
            k = mask.bit_count()
            terms = [sum(all(bit(mask, i) for i in indices)
                         for indices in product(range(4), repeat=h)) for h in range(len(c))]
            check("ordered", terms, [k**h for h in range(len(c))])
            val = 1-sum(x*y for x, y in zip(c, terms))
            check("minorant", val, 1-prod(1-Q(k, a) for a in spec)**2)
            check("one-sided", (val <= int(k > 0), val == int(k > 0)),
                  (True, not k or k in spec))
        check("price", sum(abs(x)*4**h for h, x in enumerate(c)),
              prod(1+Q(4, a) for a in spec)**2)
    check("unsquared overshoot", 1-(1-Q(3, 2)), Q(3, 2))
    for d in range(1, 10):
        nodes = (0,) + tuple(2*i*i for i in range(1, d+1))
        w = lagrange(nodes, 1)
        check("origin", w[0], prod(1-Q(1, x) for x in nodes[1:]))
        for i in range(d+1):
            check("lagrange", sum(v*x**i for v, x in zip(w, nodes)), 1)
        measure = dict(zip(nodes, w))
        measure[1] = -1
        mass = sum(max(0, v) for v in measure.values())
        check("gap", measure[0]/mass > Q(1, 50), True)
        if d == 3:
            check("LP", tuple(abs(measure[x])/mass for x in sorted(measure)),
                  (Q(85, 213), Q(480, 497), Q(85, 142), Q(17, 497), Q(1, 426)))
        K = nodes[-1]
        for r in range(d+1):
            for ones in range(r+1):
                # Exact specified pattern, including specified zeros.
                value = 0
                for k, v in measure.items():
                    possible = 0 <= k-ones <= K-r
                    check("support-boundary", possible, k >= ones and K-k >= r-ones)
                    prob = Q(comb(K-r, k-ones), comb(K, k)) if possible else Q()
                    check("individual-pattern", prob,
                          Q(comb(k, ones)*comb(K-k, r-ones), comb(K, r)*comb(r, ones)))
                    value += v*prob
                check("pattern", value, 0)
        check("next moment", sum(v*x**(d+1) for x, v in measure.items()) != 0, True)


def extend(rows, bases, row, p):
    """Use disjoint pivots, or return a short residual for one old basis."""
    used = set().union(*bases)
    nxt = []
    for b in bases:
        coeff = next(c for c in product(range(p), repeat=len(rows))
                     if all(dot(c, [a[i] for a in rows], p) == row[i] for i in b))
        rem = tuple((x-dot(coeff, [a[i] for a in rows], p)) % p
                    for i, x in enumerate(row))
        supp = [i for i, x in enumerate(rem) if x and i not in used]
        if len(supp) < len(bases):
            return None, (coeff, rem)
        nxt.append(next(i for i in supp if i not in nxt))
    return [b+(i,) for b, i in zip(bases, nxt)], None


def rank(rows, p):
    piv = {}
    for row in rows:
        v = list(row)
        for i in sorted(piv):
            v = [(x-v[i]*y) % p for x, y in zip(v, piv[i])]
        lead = next((i for i, x in enumerate(v) if x), None)
        if lead is not None:
            piv[lead] = [(x*pow(v[lead], -1, p)) % p for x in v]
    return len(piv)


def affine_and_signed():
    # Every coefficient of a returned residual, and every committed basis.
    for p, b, n in ((2, 1, 5), (3, 3, 9)):
        rows, bases = [], [()]*b
        for row in [(1,)*n, tuple(i % 2 for i in range(n))]:
            new, rem = extend(rows, bases, row, p)
            check("commit", rem, None)
            rows.append(row)
            bases = new
            check("union", len(set().union(*bases)), len(rows)*b)
            check("common-rank", rank(rows, p), len(rows))
            for cols in bases:
                check("minor", rank([[v[i] for i in cols] for v in rows], p), len(rows))
        for v in product(range(p), repeat=n):
            updated, cert = extend(rows, bases, v, p)
            if cert is None:
                check("growth", len(set().union(*updated)), b*(len(rows)+1))
                for cols in updated:
                    check("growth-rank", rank([[w[i] for i in cols] for w in rows+[v]], p),
                          len(rows)+1)
            else:
                c, rem = cert
                private = set(i for i, a in enumerate(rem) if a)-set().union(*bases)
                check("width", len(private) < b, True)
                for i in range(n):
                    check("unit", (rem[i]+sum(a*w[i] for a, w in zip(c, rows))) % p, v[i])
    check("pivot trap", extend([], [(), (), ()], (1, 1, 1), 3)[0], [(0,), (1,), (2,)])
    # Two formal inputs, mixed top gates, prefix signs over the reals.
    def roots(a, b, z):
        return int((a+b+z) % 3 != 1)*int(not (a and z))
    for p in (2, 3, 5):
        for x in product(range(2), repeat=4):
            y = (x[0]+x[1]+x[2], x[0]*x[3]-x[2], x[1]+x[3]-1)
            u, v, z = (int(a % p == 0) for a in y)
            total = 0
            for s in range(4):
                sub = sum((-1)**((s ^ a).bit_count())*roots(bit(a, 0), bit(a, 1), z)
                          for a in range(4) if a & s == a)
                total += sub*prod((u, v)[i] for i in range(2) if bit(s, i))
            check("signed", total, int(sum((u, v, z)) in (0, 2, 3) and u*z == 0))
            for indices in ((0,), (0, 2), (0, 1, 2)):
                vals = [y[i] for i in indices]
                hits = sum(dot(r, vals, p) != 0 for r in product(range(p), repeat=len(vals)))
                check("compress", 1-Q(p*hits, (p-1)*p**len(vals)),
                      prod(int(j % p == 0) for j in vals))
    # Six bundles, two triples. Bad groups can be frozen, not counted as live.
    for stars in range(64):
        groups = [i for i in (0, 3) if (stars >> i) & 7 == 7]
        if not groups:
            continue
        fills = Counter()
        for x in range(64):
            a = x & stars
            value = int((a & 7).bit_count() >= 2) ^ int((a >> 3).bit_count() >= 2)
            fills[value] += 1
        check("balance", (fills[0], fills[1]), (32, 32))


def mul(a, b, mod=7):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a.bit_length() == mod.bit_length():
            a ^= mod
        b >>= 1
    return v


def fp(xs, mod):
    a = 1
    for b in xs:
        a = mul(a, b, mod)
    return a


def formula_and_orders():
    # All four-point tables over F4 from cubic polynomials, and all signs.
    def table(c):
        return tuple(c[0] ^ mul(x, c[1] ^ mul(x, c[2] ^ mul(x, c[3])))
                     for x in range(4))
    values = [table(c) for c in product(range(4), repeat=4)]
    check("interpolation", len(set(values)), 256)
    signs = Counter(tuple((-1)**bit(x, 0) for x in row) for row in values)
    check("uniform", (len(signs), set(signs.values()) == {16}), (16, True))
    # Restrictions can be chosen after the table. Check fiber averaging
    # against direct evaluation even on unbalanced formula outputs.
    cols = (1, 2, 3, 1, 2, 3)
    for live in range(64):
        xs = [x for x in range(64) if x & live == x]
        groups = [[x for x in xs if xor(c for j, c in enumerate(cols) if bit(x, j)) == y]
                  for y in range(4)]
        full = all(groups)
        check("surjective", full, rank([[bit(c, i) for i in range(2)]
                                        for j, c in enumerate(cols) if bit(live, j)], 2) == 2)
        if not full:
            continue
        check("fibers", [len(g) for g in groups], [len(xs)//4]*4)
        f = lambda x: 1-2*((bit(x, 0) ^ bit(x, 3)) | (bit(x, 2) & bit(x, 4)))
        w = [sum(map(f, g)) for g in groups]
        fourth = 0
        for v, mass in signs.items():
            corr = sum(a*b for a, b in zip(v, w))
            direct = sum(f(x)*v[xor(cols[i] for i in range(6) if bit(x, i))] for x in xs)
            check("pullback", corr, direct)
            fourth += mass*corr**4
        expected = 256*(3*sum(x*x for x in w)**2-2*sum(x**4 for x in w))
        check("moment", fourth, expected)
    # All changes of the direction fraction on heavy and batch removals.
    for size in range(2, 13):
        for good in range(size+1):
            for kept in range(1, size):
                mean = Q()
                for j in range(max(0, kept+good-size), min(kept, good)+1):
                    drift = Q(j, kept)-Q(good, size)
                    drop = size-kept
                    check("drift", drift, Q(good*drop-size*(good-j), size*kept))
                    mean += drift*comb(good, j)*comb(size-good, kept-j)
                check("mean", mean, 0)
    # A spectral obstruction. Also verify signed Walsh inversion at all points.
    for mask in (1, 2, 4, 8, 5, 15):
        f = [(-1)**parity(x & mask) for x in range(16)]
        w = [sum(a*(-1)**parity(i & x) for x, a in enumerate(f)) for i in range(16)]
        check("Walsh", w, [16*int(i == mask) for i in range(16)])
        for x in range(16):
            check("inverse", sum(a*(-1)**parity(i & x) for i, a in enumerate(w)), 16*f[x])
        for size in range(5):
            kept = [s for s in range(16) if s.bit_count() == size]
            pairs = [3, 12]
            check("pairs", sum((s & a) == a for s in kept for a in pairs),
                  2*comb(2, size-2) if size >= 2 else 0)
    # Two private orders on 16 vertices, both orientations can occur.
    orders = [tuple(range(16)), tuple(range(15, -1, -1)),
              tuple((5*i+3) % 16 for i in range(16)), tuple(i ^ 10 for i in range(16))]
    # Independent inverse to the affine permutation, including its offset.
    check("inverse-order", tuple(orders[2].index(y) for y in range(16)),
          tuple((13*y+9) % 16 for y in range(16)))
    for seq in permutations(orders, 2):
        a, b = set(range(8)), set(range(8, 16))
        for order in seq:
            m = len(a)
            half = set([v for v in order if v in a | b][:m])
            if len(a & half) >= m//2:
                a, b = a & half, b-half
            else:
                a, b = a-half, b & half
            a, b = set(sorted(a)[:m//2]), set(sorted(b)[:m//2])
        check("sides", (len(a), len(b), len(a & b)), (2, 2, 0))
        for order in seq:
            u, v = [sorted(order.index(j) for j in side) for side in (a, b)]
            check("separate", u[-1] < v[0] or v[-1] < u[0], True)
    # Every small binary cut, including rank deficient ones.
    for mat in product(range(4), repeat=2):
        h = rank([[bit(x, j) for j in range(2)] for x in mat], 2)
        signs = [[(-1)**(bit(x, 0)*parity(mat[0] & y)+bit(x, 1)*parity(mat[1] & y))
                  for y in range(4)] for x in range(4)]
        for s, t in product(range(16), repeat=2):
            val = sum(signs[x][y]*bit(s, x)*bit(t, y) for x, y in product(range(4), repeat=2))
            check("rectangle", val**2 * 2**h <= 256, True)


def fft(c, offset, inverse=False):
    """Newton basis using the flag of low binary coordinates in F16."""
    if len(c) == 1:
        return c
    h = len(c)//2
    a, b = (fp((p ^ i for i in range(h)), 19) for p in (offset, offset ^ h))
    if inverse:
        lo = fft(c[:h], offset, True)
        hi = fft(c[h:], offset ^ h, True)
        div = next(x for x in range(16) if mul(x, a ^ b, 19) == 1)
        right = tuple(mul(x ^ y, div, 19) for x, y in zip(lo, hi))
        return tuple(x ^ mul(a, y, 19) for x, y in zip(lo, right))+right
    def branch(d):
        return tuple(x ^ mul(d, y, 19) for x, y in zip(c[:h], c[h:]))
    return fft(branch(a), offset)+fft(branch(b), offset ^ h)


def field_transforms():
    for h in (2, 4, 8, 16):
        for j in range(h+1):
            values = tuple(int(i == j) if j != h else (5*i+3) % 16 for i in range(h))
            coeffs = fft(values, 0, True)
            code = sum((fft(coeffs, i) for i in range(0, 16, h)), ())
            check("systematic", code[:h], values)
            for x in range(16):
                terms = []
                for i, v in enumerate(values):
                    p = fp((x ^ z for z in range(h) if i != z), 19)
                    q = fp((i ^ z for z in range(h) if i != z), 19)
                    terms.append(mul(v, next(y for y in range(16) if mul(y, q, 19) == p), 19))
                check("evaluation", code[x], xor(terms))
    check("F4", [[mul(x, y) for y in range(4)] for x in range(4)],
          [[0]*4, [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])


def encode(x):
    return tuple(x[0] ^ mul(j, x[0] ^ x[1]) for j in range(4))


def adjoint(v):
    a = v[2] ^ v[3]
    b = mul(2, v[2]) ^ mul(3, v[3])
    return v[0] ^ a ^ b, v[1] ^ b


def pair(x, y):
    return xor(mul(a, b) for a, b in zip(x, y, strict=True))


sites = ((0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1))


def fold(z):
    return z[0], z[1], z[2] ^ z[3], z[4] ^ z[5]


def trace(tag, printed):
    word = encode(tag)
    sel = tuple(bit(word[j], l) for j, l in sites)
    products = tuple((z[0] if not s else 0, z[1] if s else 0)
                     for z, s in zip(printed, sel))
    visible = tuple(a ^ b for a, b in products)
    summed = fold(visible)
    return (tag, word, sel, products, visible, summed, adjoint(summed))


def privacy():
    field = range(4)
    tags = list(product(range(2), repeat=2))
    faces = list(product((-1, 0, 1), repeat=2))  # -1 means neither label is forbidden
    units = [(1, 0), (0, 1)]
    squares = [tuple(mul(i, j) for i, j in zip(encode(a), encode(b)))
               for a, b in product(units, repeat=2)]
    dual = []
    for v in product(field, repeat=4):
        for x in product(field, repeat=2):
            check("transpose", pair(encode(x), v), pair(x, adjoint(v)))
        if all(pair(s, v) == 0 for s in squares):
            dual.append(v)
    check("dual", dual, [(a,)*4 for a in field])
    sq = [v for v in product(field, repeat=4) if all(pair(v, a) == 0 for a in dual)]
    check("distance", min(sum(bool(i) for i in v) for v in sq if any(v)), 2)
    masks = [a for a in product(field, repeat=6) if adjoint(fold(a)) == (0, 0)]
    check("kernel", len(masks), 256)
    laws = Counter()
    for a, b in product(masks, dual):
        for face in faces:
            def print_face(f):
                return tuple((a[i] ^ int(j < 2 and f[j] == 0),
                              a[i] ^ mul(1 << l, b[j]) ^ int(j < 2 and f[j] == 1))
                             for i, (j, l) in enumerate(sites))
            z = print_face(face)
            for tag in tags:
                tr = trace(tag, z)
                syndrome = tuple(int(i == j) for i, j in zip(tag, face))
                check("syndrome", tr[-1], syndrome)
                if any(syndrome):
                    continue
                for k in range(2):
                    if face[k] != -1:
                        upgraded = face[:k]+(-1,)+face[k+1:]
                        check("upgrade", trace(tag, print_face(upgraded)), tr)
                vis = tr[4]
                check("visible-kernel", adjoint(fold(vis)), (0, 0))
                for j in range(4):
                    hidden = tuple(z[i][1-tr[2][i]] for i, (s, l) in enumerate(sites) if s == j)
                    guess = tuple(vis[i] ^ mul(1 << l, b[j] ^ int(j < 2 and face[j] != -1))
                                  for i, (s, l) in enumerate(sites) if s == j)
                    check("hidden", hidden, guess)
                    laws[tag, face, tr, j, hidden] += 1
    # For each tag, compare the entire trace and every single-site vector
    # across every compatible private face, without assuming trace uniformity.
    for tag in tags:
        law = {}
        for (t, f, tr, j, hidden), mass in laws.items():
            if t == tag:
                law.setdefault(f, Counter())[tr, j, hidden] += mass
        check("compatible", len(law), 4)
        for v in law.values():
            check("law", v == law[-1, -1], True)
            check("support", (len(v), sum(v.values())), (4096, 4096))
    # With tag 00 and visible vector zero, hiding both systematic records
    # fails. Also check a visible-product leak if both operands are exposed.
    for flag in range(2):
        check("two-sites", {v[0] ^ flag ^ v[1] for v in dual}, {flag})
    traces = [trace((1, 0), ((z, 0),)+((0, 0),)*5) for z in range(4)]
    check("guarded", len(set(traces)), 1)
    check("premature", len(set(enumerate(traces))), 4)


def distributed():
    # H=[101;011], terminated by two copies per coordinate.
    def decode(x):
        return (bit(x, 0) ^ bit(x, 2)) + 2*(bit(x, 1) ^ bit(x, 2))
    def splits(x):
        return [u for u in range(64) if ((u & 7) ^ (u >> 3)) == x]
    def chain(u, chosen):
        sums = []
        for i in range(3):
            a, b = bit(u, i)*chosen, bit(u, i+3)*chosen
            sums.append((a, b, a ^ b))
        return tuple(sums), decode(sum(v[2] << i for i, v in enumerate(sums)))
    fibers = [[] for _ in range(4)]
    for x in range(8):
        for u in splits(x):
            fibers[decode(x)].append(u)
            check("decode", chain(u, 1)[1], decode(x))
            check("zero-trace", chain(u, 0), (((0, 0, 0),)*3, 0))
            for i in range(3):
                check("chain", chain(u, 1)[0][i], (bit(u, i), bit(x, i) ^ bit(u, i), bit(x, i)))
    check("fiber-size", list(map(len, fibers)), [16]*4)
    for mask in range(64):
        laws = [Counter(x & mask for x in f) for f in fibers]
        uniform = all(v == laws[0] for v in laws)
        check("completion", uniform, ((mask & 7) & (mask >> 3)).bit_count() < 2)
    # Two systematic hidden coefficients, conditioned on fixed full visible
    # shares. Their sum is the flag. Total distance is 2*2*2 = 8 records.
    samples = [[x | (y << 6) for b in range(4) for x in fibers[b] for y in fibers[b ^ f]]
               for f in (0, 1)]
    # A binary marginal is determined by all characters on its subsets.
    def transform(words):
        h = [0]*4096
        for w in words:
            h[w] += 1
        for i in range(12):
            for x in range(4096):
                if not bit(x, i):
                    y = x ^ (1 << i)
                    h[x], h[y] = h[x]+h[y], h[x]-h[y]
        return h
    a, b = map(transform, samples)
    check("split-distance", min(i.bit_count() for i in range(4096) if a[i] != b[i]), 8)
    for i in range(4096):
        if i.bit_count() < 8:
            check("projection", a[i], b[i])
    for mask in (0, 1, 3, 45, 45+64*45, 4095):
        for j, w in enumerate((a, b)):
            check("signed", w[mask], sum((-1)**parity(x & mask) for x in samples[j]))
    def adaptive(x):
        history = []
        i = 0
        for j in range(7):
            val = bit(x, i)
            history.append((i, val))
            i = (i+1+val*5+j) % 12
        return tuple(history)
    check("adaptive", Counter(map(adaptive, samples[0])) == Counter(map(adaptive, samples[1])), True)
    for j, w in enumerate(samples):
        check("sharp", {parity(x & (45+64*45)) for x in w}, {j})


def matrix_lift():
    # Column-major binary 2x2 matrices. Nine nonzero outer products suffice.
    cols = tuple(product(range(1, 4), repeat=2))
    matrices = [sum(u << (2*l) for l in range(2) if bit(v, l)) for u, v in cols]
    def project(x):
        return sum(parity(x & v) << i for i, (u, v) in enumerate(cols))
    def collect(j):
        return xor(u for i, (u, v) in enumerate(cols) if bit(j, i))
    def action(mat, x):
        return (mat % 4)*bit(x, 0) ^ (mat >> 2)*bit(x, 1)
    def lift(b):
        return b + 4*mul(b, 2)
    fibers = [[] for _ in range(16)]
    for h in range(512):
        mat = xor(matrices[i] for i in range(9) if bit(h, i))
        fibers[mat].append(h)
        for x in range(4):
            check("outer", collect(project(x) & h), action(mat, x))
    check("onto", list(map(len, fibers)), [32]*16)
    check("matrix-distance", min(sum(parity(d & mat) for mat in matrices)
                                 for d in range(1, 16)), 4)
    for mask in range(512):
        if mask.bit_count() < 4:
            for fiber in fibers:
                hist = Counter(mask & h for h in fiber)
                check("local", (len(hist), max(hist.values())),
                      (2**mask.bit_count(), 32 >> mask.bit_count()))
    kap = next(k for k in fibers[9] if k & ~project(1))
    check("identity", lift(1), 9)
    check("constant-selector", collect(kap & ~project(1) & project(2)) != 0, True)
    for b in range(4):
        check("entire-coset", sorted(h ^ kap for h in fibers[lift(b)]), fibers[lift(b ^ 1)])
        for h in fibers[lift(b)]:
            for y in range(2):
                tau = project(y)
                for a in (0, 85, 511):
                    before = (a ^ (kap & tau), a ^ h ^ (kap & ~tau))
                    after = (a, a ^ h)
                    def evaluate(x, z):
                        sig = project(x)
                        return (z[0] & ~sig, z[1] & sig)
                    check("products", evaluate(y, before), evaluate(y, after))
                    check("opposite", xor(evaluate(1 ^ y, before)) ^ xor(evaluate(y, before)),
                          (h ^ kap) & project(1))
                    visible = xor(evaluate(y, before))
                    hidden = (before[0] & tau) ^ (before[1] & ~tau)
                    check("whole-hidden", hidden ^ visible, h ^ kap)
                    for x in range(4):
                        check("site", collect(xor(evaluate(x, after))),
                              collect(a) ^ mul(b, x))
                        check("toggle", collect(xor(evaluate(x, before))),
                              collect(a) ^ mul(b, x) ^ x ^ y)
    # Fourier marginals for both systematic sites. Average over the common
    # uniform slope, condition on visible zero. Each character hitting either
    # copy alone vanishes. A surviving index costs twice its support.
    spectra = []
    for b in range(4):
        spectra.append([sum((-1)**parity(h & d) for h in fibers[lift(b)]) for d in range(512)])
    nz = [d for d in range(512) if any(v[d] for v in spectra)]
    check("local-spectrum", len(nz), 16)
    costs = []
    for i, j in product(nz, repeat=2):
        sums = [sum(spectra[b ^ f][i]*spectra[b][j] for b in range(4)) for f in range(2)]
        check("translation", sums[1], sums[0]*(-1)**parity(i & kap))
        if sums[0] != sums[1]:
            costs.append(2*(i.bit_count()+j.bit_count()))
    check("matrix-sharp", min(costs), 16)
    # Adaptive queries on unsplit hidden bits. Two copies of each are
    # needed to extract a sum in the final description.
    def transcript(w):
        out = []
        i = 0
        for step in range(7):
            val = bit(w, i)
            out.append((i, val))
            i = (i+9+val+step) % 18
        return tuple(out)
    def law(f):
        return Counter(transcript(x | (y << 9)) for b in range(4)
                       for x in fibers[lift(b ^ f)] for y in fibers[lift(b)])
    check("matrix-adaptive", law(0) == law(1), True)


def puncture():
    # Two orientations of the paired signed law, not just their sum.
    for b in (2, 3, 4):
        n = 2**b
        for reverse in (False, True):
            good, error = Counter(), Counter()
            for u in range(n//2):
                for j in range(2):
                    x = 2*u+j
                    weight = (-1)**(u.bit_count()+j)
                    for y in range(n):
                        pair = (y, x) if reverse else (x, y)
                        paired = (n-1)*int(y == 2*u+1)
                        good[pair] += weight*paired
                        error[pair] += weight*(int(y != 0)-paired)
            for i, j in product(range(n), repeat=2):
                x, y = (j, i) if reverse else (i, j)
                check("oriented", good[i, j]+error[i, j], (-1)**parity(x)*int(y > 0))
            for x in range(n):
                row = [(y, x) if reverse else (x, y) for y in range(n)]
                col = [(j, i) for i, j in row]
                check("own", (sum(good[z] for z in row), sum(error[z] for z in row)),
                      ((n-1)*(-1)**parity(x), 0))
                check("opposite-marginal", (sum(good[z] for z in col), sum(error[z] for z in col)),
                      (0, 0))
                check("own-point", good[row[x | 1]], (n-1)*(-1)**parity(x))


def chebyshev():
    def evaluate(d, x):
        a, b = Q(1), x
        for _ in range(d):
            a, b = b, 2*x*b-a
        return a
    for n in (2, 4, 9, 16, 25):
        radius = Q(n+1, n-1)
        for d in (1, 2, 5, 10, 20):
            den = evaluate(d, radius)
            if n > 2:
                s = next(i for i in range(n) if i*i == n)
                ratio = Q(s+1, s-1)
                check("growth-Chebyshev", den, (ratio**d+ratio**(-d))/2)
            for y in range(n+1):
                x = radius-Q(2*y, n-1)
                value = evaluate(d, x)
                if d == 5:
                    check("coefficients", value, 16*x**5-20*x**3+5*x)
                if y == 0:
                    check("origin-Chebyshev", value/den, 1)
                else:
                    check("bounded-Chebyshev", abs(value) <= 1, True)
            check("outside", 1-(evaluate(d, -radius)/den)**2, 0)


def main():
    counts_and_moments()
    affine_and_signed()
    formula_and_orders()
    field_transforms()
    privacy()
    distributed()
    matrix_lift()
    puncture()
    chebyshev()
    print("58X exact replay", sum(counts.values()), "checks in", len(counts), "groups")
    print("basis units", counts["unit"], "projections", counts["projection"],
          "upgrades", counts["upgrade"], "hidden vectors", counts["hidden"])
    print("ordered digest", digest.hexdigest())


if __name__ == "__main__":
    main()
