"""Deterministic finite witnesses for 93F. All arithmetic exact."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from os import sched_getaffinity
from operator import xor
from functools import reduce


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def parity(seq):
    return reduce(xor, seq, 0)


def bit(x, i):
    return (x >> i) & 1


def table(n, fn):
    return sum(fn(x) << x for x in range(1 << n))


def phi(n, f):
    delta = 0
    for x in range(1 << n):
        for i in range(n):
            y = x ^ (1 << i)
            delta += abs(bit(f, x) - bit(f, y))
            for j in range(i):
                delta += abs(bit(f, x) - bit(f, y)
                             - bit(f, x ^ (1 << j)) + bit(f, y ^ (1 << j)))
    return Fraction(delta, 1 << n)


# Node = kind (-1 leaf, 0 sum, 1 product), children, sign,
# variable mask, leaves, products, truth table. Integers are constants.
ALL = 255


def literal(i, s):
    return (-1, i, None, s, 1 << i, 1, 0, table(3, lambda x: bit(x, i) ^ s))


def negate(f, s):
    if not s:
        return f
    if type(f) is int:
        return f ^ 1
    return f[:3] + (1 - f[3],) + f[4:7] + (ALL ^ f[7],)


def gate(k, a, b, s):
    if type(a) is int or type(b) is int:
        if type(b) is int:
            a, b = b, a
        if k and not a:
            return s
        return negate(b, s ^ (a if not k else 0))
    val = a[7] & b[7] if k else a[7] ^ b[7]
    return (k, a, b, s, a[4] | b[4], a[5] + b[5],
            k + a[6] + b[6], val ^ (ALL if s else 0))


def pin(f, i, v):
    if type(f) is int or not bit(f[4], i):
        return f
    k, a, b, s = f[:4]
    if k == -1:
        return v ^ s
    return gate(k, pin(a, i, v), pin(b, i, v), s)


def counts(f, i, parent=None):
    k, a, b, s = f[:4]
    if k == -1:
        hit = int(a == i)
        return hit, hit * int(parent == 1), hit * int(parent == 1 and not s)
    l = counts(a, i, k)
    r = counts(b, i, k)
    return l[0] + r[0], l[1] + r[1], l[2] + r[2]


def verify_tree(f):
    if f[0] == -1:
        return 0
    repeated = 0
    for i in range(3):
        m, a, absorb = counts(f, i)
        if not m:
            continue
        repeated |= int(m > 1)
        drops = []
        for v in range(2):
            g = pin(f, i, v)
            l, p, val = (0, 0, ALL * g) if type(g) is int else g[5:]
            check(val == table(3, lambda x: bit(f[7], (x & ~(1 << i)) | (v << i))),
                  'subcube agreement')
            b = f[5] - l
            killed = a - absorb if v else absorb
            check(b >= m + killed and f[6] - p <= b - m + a, 'loss counts')
            drop = 3 * b - f[6] + p
            check(drop >= 3 * m - a + 2 * killed, 'answer charge')
            drops.append(drop)
        check(sum(drops) >= 6 * m, 'conditional drift')
    return repeated


def trees():
    forms = [[], [literal(i, s) for i in range(3) for s in range(2)]]
    total = repeated = 0
    for n in range(2, 5):
        out = []
        for j in range(1, n // 2 + 1):
            for u, a in enumerate(forms[j]):
                for v, b in enumerate(forms[n-j]):
                    if 2*j == n and v < u:
                        continue
                    for k in range(2):
                        if k and ((j == 1 and a[4] & b[4]) or
                                  (n-j == 1 and a[4] & b[4])):
                            continue
                        if not k and n == 2 and a[4] == b[4]:
                            continue
                        for s in range(2):
                            f = gate(k, a, b, s)
                            repeated += verify_tree(f)
                            total += 1
                            out.append(f)
        forms.append(out)
    x, y, z = forms[1][::2]
    bad = gate(1, x, x, 0)
    check(3 * bad[5] - bad[6] < 3 * 2, 'unnormalized x*x fails drift')
    for a in forms[1]:
        for b in forms[3]:
            g = gate(1, a, b, 1)
            h = gate(1, a, pin(b, a[1], 1 ^ a[3]), 1)
            check(g[7] == (h[7] if type(h) is tuple else ALL*h), 'pass replacement')
    opp = gate(0, gate(1, x, y, 0), gate(1, negate(x, 1), z, 0), 0)
    check(counts(opp, 0) == (2, 2, 1), 'opposite signs')
    check(pin(opp, 0, 0)[7] == z[7] and pin(opp, 0, 1)[7] == y[7], 'hybrid')
    check(repeated > 100, 'repetition coverage')
    for n in range(1, 8):
        p = table(n, lambda x: x.bit_count() & 1)
        check(phi(n, p) == phi(n, p ^ ((1 << (1 << n))-1)) == n*n, 'face count')
    check(phi(2, 6) > phi(2, 10) + phi(2, 12), 'XOR breaks slack')
    print('normalized trees, repeated', total, repeated)


def rho(n, terms):
    return Fraction(rank(parity(1 << (v | u) for u in terms if not v & u)
                         for v in range(1 << n)), 1 << n)


def exterior():
    check(rho(6, (3, 12, 48)) == Fraction(7, 16), 'three pairs')
    check((1-2*Fraction(2, 5)**2)**5 < Fraction(1, 5), 'induction')
    check(1-Fraction(1, 12)-Fraction(9, 50)*(1+Fraction(10, 3)) > Fraction(13, 100),
          'exponent')
    check(Fraction(1, 288) > Fraction(3, 2000), 'tail margin')
    quads = [i for i in range(16) if i.bit_count() == 2]
    for mask in range(64):
        p = [u for j, u in enumerate(quads) if bit(mask, j)]
        r = rho(4, p)
        for j in range(4):
            check(rho(4, [u for u in p if not bit(u, j)]) <= r, 'projection')
        for a in range(16):
            w = sum(parity(int(x & u == u) for u in p) ^ ((x & a).bit_count() & 1)
                    for x in range(16))
            check(abs(16-2*w) <= 16*(1-2*r), 'bias')
        for q in ([], [3], [3, 12]):
            s = rho(4, q)
            check(1-2*rho(8, p+[u << 4 for u in q]) == (1-2*r)*(1-2*s), 'sum')
            check(rho(8, [v | (u << 4) for v in p for u in q]) == r*s, 'tensor')
    check(rho(2, [3, 3]) == 0 and rho(2, [3]) > 0, 'overlap cancels')
    # Miniature index geometry, without the asymptotic copies.
    R, g, D = 16, 100, 2801
    end = (R+5)*g
    rotations = (0, 30, 60)
    keep = {j+i for j in rotations for i in (0, 1, 3)}
    for j in range(end-D, end):
        if j < 4*g-3 and j not in rotations:
            check(sum(j+i in keep for i in (0, 1, 3)) <= 1, 'markers')
        if j >= 4*g-3:
            check(sum(end <= j+(5+b)*g <= D-g for b in range(R)) >= 2, 'class kill')
    check(len(set((0, 1, 2)) & set((1, 2, 3))) == 2, 'bad marker shift')
    print('exterior quadratics, linear shifts, rotations', 64, 1024, D)


# GF(32) modulo X^5 + X^2 + 1
def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a = (a << 1) ^ (37 if a & 16 else 0)
    return z


def field():
    for a in range(1, 32):
        check(len({mul(a, b) for b in range(32)}) == 32, 'field')
    # Trace of the marker monomial x*x^2*x^8 on the field.
    def marker(x):
        y = mul(x, x)
        z = mul(y, y)
        v = mul(mul(x, y), mul(z, z))
        t = 0
        for _ in range(5):
            t ^= v
            v = mul(v, v)
        check(t in (0, 1), 'binary trace')
        return t

    def anf(vals):
        c = vals[:]
        for j in range(5):
            for x in range(32):
                if bit(x, j):
                    c[x] ^= c[x ^ (1 << j)]
        return {x for x in range(32) if c[x]}

    trace = list(map(marker, range(32)))
    top = {x for x in anf(trace) if x.bit_count() >= 3}
    check(top and all(x.bit_count() == 3 for x in top), 'marker degree')
    for d in range(32):
        deriv = [trace[x] ^ trace[x ^ d] for x in range(32)]
        lead = {x for x in anf(deriv) if x.bit_count() >= 2}
        formal = set()
        for x in top:
            for j in range(5):
                if bit(x & d, j):
                    formal.symmetric_difference_update([x ^ (1 << j)])
        check(lead == formal, 'directional leading form')
        check(bool(lead) == bool(d), 'zero direction control')
        check(abs(32-2*sum(deriv)) <= 32*(1-2*rho(5, lead)), 'derivative bias')
    for u in range(1, 5):
        for c in product(range(32), repeat=2):
            if not any(c):
                continue
            roots = []
            for x in range(32):
                y = x
                for i in range(u):
                    y = mul(y, y)
                if mul(c[0], x) == mul(c[1], y):
                    roots.append(x)
            check(len(roots) <= 2, 'Moore step')
    check(sum(mul(1, x) == x for x in range(32)) > 2, 'zero step fails')
    for D, tmax in ((31, 4), (101, 7), (257, 11)):
        for j in range(D):
            check(any(min(t*j % D, -t*j % D)*(tmax+1) <= D
                      for t in range(1, tmax+1)), 'cover')
    print('field operators', 4*1023)


def det(rows):
    return int(rank(rows) == len(rows))


def storage():
    for m in (2, 3, 4):
        words = list(product(range(m), repeat=m))
        mat = [sum(int(all(row[i] == col[i] for i in range(m))) << j
                   for j, col in enumerate(words)) for row in words]
        check(rank(mat) == m**m, 'storage identity')
        short = [sum(int(row[0] == a) << a for a in range(m)) for row in words]
        check(rank(short) < m**m, 'short tuple')
    for v in range(1, 6):
        rows = [sum(int(x & a == a) << a for a in range(1, 1 << v))
                for x in range(1 << v)]
        check(rank(rows) == (1 << v)-1, 'monomials')
    # Four by four, B and C arbitrary. All threefold products of evaluations.
    cols = [0]*16
    minors = [0]*16
    for x in range(256):
        rows = [(x & 3) << 2, x & 12, (x >> 4) & 3, (x >> 6) & 3]
        vals = []
        for y in range(16):
            value = det([u ^ (y & (1 << i)) for i, u in enumerate(rows)])
            vals.append(value)
            cols[y] |= value << x
        for a in range(16):
            val = int(rank([u & a for i, u in enumerate(rows) if bit(a, i)]) == a.bit_count())
            check(val == parity(vals[y] for y in range(16) if not y & a), 'minor inversion')
            minors[a] |= val << x
    leaders = []
    for s in range(16):
        v = (1 << 256)-1
        for off in (-1, 0, 1):
            a = 0
            for i, j in product(range(2), repeat=2):
                if j-i == off and bit(s, i*2+j):
                    a |= (1 << i) | (4 << j)
            v &= minors[a]
        leaders.append(v)
    r3 = rank(a & b & c for a, b, c in product(cols, repeat=3))
    check(rank(leaders) == 16 <= r3 and rank(cols) < 16, 'determinant amplification')
    # Increasing matching is needed. Crossing two cells gives the same
    # minor as the parallel pair if one uses only their row/column sets.
    def unsplit(s):
        idx = 0
        for i, j in product(range(2), repeat=2):
            if bit(s, 2*i+j):
                idx |= (1 << i) | (4 << j)
        return minors[idx]
    check(unsplit(6) == unsplit(9) and leaders[6] != leaders[9], 'diagonal split')
    print('determinant ranks', rank(cols), r3, rank(leaders))


def assignment(neighbors, chosen):
    owner = {}

    def augment(i, seen):
        for j in neighbors[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in chosen:
        if not augment(i, set()):
            return None
    return owner


def router():
    # Exact optimum edges for 8 chunks selecting two, t slots.
    # At most one singleton per slot, all other degrees at least two.
    for t in range(2, 9):
        edges = [[i] if i < t else [i % t, (i+1) % t] for i in range(8)]
        E = sum(map(len, edges))
        check(E == 16-t and E*(t-1) > 6*t, 'edge lower bound')
        for chosen in combinations(range(8), 2):
            check(assignment(edges, chosen) is not None, 'universal assignment')
        if t < 8:
            edges[t] = [0]
            check(assignment(edges, (0, t)) is None, 'singleton collision')
    # A slot graph for 12 chunks, r=3, t=4. Each triple neighborhood
    # occurs three times, so all triples can be assigned.
    slots = [[j for j in range(4) if j != i % 4] for i in range(12)]
    for pick in combinations(range(12), 3):
        check(assignment(slots, pick) is not None, 'three chunks')
    for r in range(2, 65):
        for t in range(r+1, 4*r+1):
            d = (16*t + t-r) // (t-r+1)
            check((d-2)*(t-r) >= 7*t, 'union margin')
            check(3*r*t < 4*r*(t-r+1)*d, 'capacity')
    for p in range(4, 10):
        q = p-3
        for j in range(p):
            check(sum(j in a for a in combinations(range(p), q))*p == q*comb(p, q),
                  'subset price')
    check(28*8 + 32 == 32*8 and 27*8 + 32 < 32*8, 'exception arithmetic')
    # Toeplitz orientation and full row combinations
    for r, w in ((2, 4), (3, 6), (4, 8)):
        for mask in range(1, 1 << r):
            vals = [0]*(1 << w)
            for seed in range(1 << (w+r-1)):
                out = parity((seed >> i) & ((1 << w)-1)
                             for i in range(r) if bit(mask, i))
                vals[out] += 1
            check(set(vals) == {1 << (r-1)}, 'uniform nonzero row')
    check(rank([15, 15]) < 2, 'bad fixed seed')
    # All two-dimensional images from a common seed on pairs of
    # four-dimensional subspaces in five bits.
    spaces = [[v for v in range(32) if not ((v & a).bit_count() & 1)]
              for a in range(1, 32)]
    good = []
    for space in spaces:
        seeds = 0
        for seed in range(64):
            images = [((v & seed).bit_count() & 1) |
                      (((v & (seed >> 1)).bit_count() & 1) << 1) for v in space]
            if rank(images) == 2:
                seeds |= 1 << seed
        good.append(seeds)
    check(min((a & b).bit_count() for a in good for b in good) >= 40, 'common seed')
    # For each pair, compare every coefficient vector of both constructions
    # with direct convolution. Equality implies equality on all tables.
    edges = [[i] if i < 3 else [i % 3, (i+1) % 3] for i in range(8)]
    total = 0
    for pick in combinations(range(8), 2):
        owners = assignment(edges, pick)
        for seed in range(32):
            for c in range(4):
                i, j = divmod(c, 2)
                want = ((seed >> j) & 15) << (4*pick[i])
                for w in (3, 4):
                    pos = rows = exc = 0
                    for slot, chunk in owners.items():
                        chosen = pick[i] == chunk
                        for z in range(w):
                            coef = chosen * bit(seed, j+z)
                            pos ^= coef << (4*chunk+z)
                        if chosen:
                            rows ^= ((seed >> j) & ((1 << w)-1)) << (4*chunk)
                        for z in range(w, 4):
                            exc ^= (chosen * bit(seed, j+z)) << (4*chunk+z)
                    check(pos ^ exc == rows ^ exc == want, 'slot masks')
                    total += 1
    # Grid rank controls: diagonal is high rank, a single row-dependent
    # residual is rank one, but its product with the mask need not be.
    grid = [1 << i for i in range(16)]
    residual = [65535 if i % 2 else 0 for i in range(16)]
    check(rank(residual) == 1 and rank(x & y for x, y in zip(grid, residual)) == 8,
          'mask cannot be charged as residual')
    for rows in range(1, 12):
        # A width-one normalized two-color representation on an equality grid
        # has a forced mask everywhere, so the second residual is the identity.
        eq = [1 << i for i in range(rows)]
        off = [a ^ ((1 << rows)-1) for a in eq]
        check(rank(eq) == rows and all(a | b == (1 << rows)-1
                                        for a, b in zip(eq, off)), 'identity minor')
        check(rank([1]*rows) == 1, 'two masks can use constant residuals')
    # Nonlinear two-bucket rows evaluated at unit inputs on both sides.
    check(rank(sum((bit(1 << u, i) & bit(1 << v, j)) << (4*u+v)
                   for u, v in product(range(4), repeat=2))
               for i, j in product(range(4), repeat=2)) == 16, 'cross rank')
    print('router coefficient tests, worst simultaneous seeds', total,
          min((a & b).bit_count() for a in good for b in good))


def threshold():
    # Two free buckets, two chunks of two bits per bucket, r=2.
    # tabulate the shared map on all single-bucket inputs.
    def project(seed, value):
        return sum((((value >> (2*j)) & 3 & (seed >> i)).bit_count() & 1)
                   << (2*j+i) for j, i in product(range(2), repeat=2))
    maps = [[project(seed, x) for x in range(16)] for seed in range(8)]
    for v in range(1, 4):
        check([sum(f[v] == y for f in maps) for y in range(4)] == [2]*4,
              'fixed nonzero chunk')
    pairs = list(combinations(range(1, 16), 2))
    check(all(any(rank([f[a], f[b]]) == 2 for f in maps) for a, b in pairs),
          'common seed for two pivots')
    check(any(rank([maps[7][a], maps[7][b]]) < 2 for a, b in pairs),
          'bad seed cannot be prescribed')
    # Sample fibers with every choice of three pivot positions.
    # Two pivot bits must land in the same bucket.
    tested = 0
    for a, b, c in combinations(range(8), 3):
        for free in range(32):
            spare = [i for i in range(8) if i not in (a, b, c)]
            mask = sum(bit(free, j) << u for j, u in enumerate(spare))
            vectors = [(1 << j) | (mask & ~((1 << j)-1)) for j in (a, b, c)]
            check(rank(vectors) == 3, 'pivots')
            check(any(rank(f[(v >> shift) & 15] for v in vectors) >= 2
                      for shift in (0, 4) for f in maps), 'large fiber')
            tested += 1
    check(all(rank(f[(v >> shift) & 15] for v in (1, 16)) <= 1
              for shift in (0, 4) for f in maps), 'fiber endpoint')
    # Full recovery and independence of direct position signatures.
    sig = [tuple(bit(x, j) | (bit(x, j+4) << 1) for j in range(4))
           for x in range(256)]
    check(set(sig) == set(product(range(4), repeat=4)), 'Cartesian support')
    for v in range(4):
        check(len({s[1:] for s in sig if s[0] == v}) == 64, 'given B')
    # Three parity-linked signatures with all two-way supports full.
    # Their one-group fibers are singletons despite larger marginal supports.
    linked = {(i, j, i ^ j) for i, j in product(range(4), repeat=2)}
    check(len(linked) < 4**3 and all(len({(t[a], t[b]) for t in linked}) == 16
                                      for a, b in combinations(range(3), 2)),
          'pairwise independence insufficient')
    print('two-pivot tests, sampled fibers', len(pairs), tested)


def data_checks():
    w = dict(r=rho(2, [3]), d=det([1, 2]), p=phi(2, table(2, lambda x: bit(x, 0) ^ bit(x, 1))))
    obs = {
        "ext": lambda x: x["r"] == Fraction(1, 4),
        "det": lambda x: x["d"] == 1,
        "face": lambda x: x["p"] == 4,
    }
    dmg = {
        "bad_ext": ("ext", dict(w, r=Fraction(1, 2))),
        "bad_det": ("det", dict(w, d=0)),
        "bad_face": ("face", dict(w, p=2)),
    }
    return w, obs, dmg


if __name__ == '__main__':
    check(sched_getaffinity(0) == {6}, 'run on Core 6')
    trees()
    exterior()
    field()
    storage()
    router()
    threshold()
    print('PASS')
