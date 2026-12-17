if not __debug__: raise RuntimeError("checks require assertions")

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import comb
from operator import xor
import os
from random import Random
import resource
import sys

assert sys.dont_write_bytecode and 'error' in sys.warnoptions
assert os.sched_getaffinity(0) == {6} and os.nice(0) >= 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
rng = Random(330101)
stats = Counter()
Z = F(941, 1000)
RHO = F(1971, 2000)


def bit(i):
    assert i >= 0
    return 1 << i


def bits(a):
    while a:
        yield a & -a
        a &= a-1


def add(xs):
    return reduce(xor, xs, 0)


def sign(a):
    return 1-2*a


def par(a):
    return a.bit_count() & 1


def ev(a, x):
    return par(a & (2*x+1))


def sub(a, rows):
    return add(rows[b.bit_length()-1] for b in bits(a))


def basis(rows):
    piv = {}
    for i, a in enumerate(rows):
        while a:
            j = a.bit_length()-1
            if j not in piv:
                piv[j] = a
                yield i
                break
            a ^= piv[j]


def rank(rows):
    return len(list(basis(rows)))


def solve(n, eq):
    piv = {}
    for a in eq:
        assert a < bit(n+1)
        while a > 1:
            j = a.bit_length()-1
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
        else:
            if a:
                return None
    f = [1]
    k = 0
    for j in range(1, n+1):
        if j in piv:
            f.append(sub(piv[j] ^ bit(j), f))
        else:
            k += 1
            f.append(bit(k))
    return k, f


def points(flat):
    if flat is not None:
        k, f = flat
        for x in range(bit(k)):
            yield sum(ev(a, x) << i for i, a in enumerate(f[1:]))


def hadamard(a):
    a = list(a)
    d = 1
    while d < len(a):
        for j in range(0, len(a), 2*d):
            for k in range(j, j+d):
                a[k], a[k+d] = a[k]+a[k+d], a[k]-a[k+d]
        d *= 2
    assert d == len(a)
    return a


class Program:
    # Bit zero of a form is the constant. Every gate call charges one AND.
    def __init__(self, n):
        self.n, self.g, self.out = n, [], 0

    def gate(self, a, b):
        y = bit(1+self.n+len(self.g))
        assert 0 <= a < y and 0 <= b < y
        self.g.append((a, b))
        return y

    def check(self, exact=False):
        assert self.out < bit(1+self.n+len(self.g))
        assert 100*len(self.g) <= 101*self.n
        if exact:
            assert 100*len(self.g) == 101*self.n
        stats["checked programs"] += 1

    def run(self, x, fault=0, start=0):
        w = 2*x+1
        for i in range(start, len(self.g)):
            a, b = self.g[i]
            v = (par(a & w) & par(b & w)) ^ ((fault >> i) & 1)
            w |= v << (1+self.n+i)
        return par(self.out & w), w


def random_program(n, s):
    p = Program(n)
    for i in range(s):
        p.gate(rng.getrandbits(n+i+1), rng.getrandbits(n+i+1))
    p.out = rng.getrandbits(n+s+1) | bit(n+s)
    p.check()
    return p


# Direct signed Fourier reference for the cyclic kernel of 26A, avoiding
# its optimized recurrences on small spectra. A primal dispatch is separate.
def dual(n, triples, lin):
    rows = [a for trip in triples for a in trip]
    eq = [((lin >> i) & 1) ^ sum(bit(j+1) for j, a in enumerate(rows) if a & bit(i))
          for i in range(1, n+1)]
    flat = solve(len(rows), eq)
    if flat is None:
        stats["no match"] += 1
        return 0
    assert flat[0] == len(rows)-rank(a >> 1 for a in rows)
    const = sum((a & 1) << i for i, a in enumerate(rows))
    total = 0
    for m in points(flat):
        v = sign((lin & 1) ^ par(const & m))
        for j in range(len(triples)):
            v *= (2, 1, 0, 1, 0, 1, 0, -1)[(m >> (3*j)) & 7]
        total += v
        stats["negative terms"] += int(v < 0)
    result = F(total << n, bit(2*len(triples)))
    assert result.denominator == 1
    return result.numerator


def restrict(triples, f):
    return [tuple(sub(u, f) for u in row) for row in triples]


def cyclic(n, triples, lin, eq=()):
    flat = solve(n, eq)
    if flat is None:
        return 0
    k, f = flat
    tri, l = restrict(triples, f), sub(lin, f)
    if not tri:
        stats["orthogonality"] += 1
        return 0 if l > 1 else sign(l) << k
    d = rank(a >> 1 for row in tri for a in row)
    if 250*d >= 399*len(tri):
        stats["Fourier"] += 1
        return dual(k, tri, l)
    # Low-rank primal split. Simpler exhaustive endgame on planes.
    for i, (z, a, b) in enumerate(tri):
        if rank([z >> 1, a >> 1, b >> 1]) == 3:
            stats["primal"] += 1
            more = tri[:i]+tri[i+1:]
            return cyclic(k, more, l, [a, z])+cyclic(k, more, l, [a ^ 1, z ^ b])
    stats["planes"] += 1
    return sum(sign(ev(l, x)) for x in range(bit(k))
               if all(ev(z, x) == ev(a, x)*ev(b, x) for z, a, b in tri))


def original(p):
    return [(bit(p.n+1+i), a, b) for i, (a, b) in enumerate(p.g)]


def scalar(p):
    return cyclic(p.n+len(p.g), original(p), p.out)


def core_rows(p, k):
    # Section t=0 and toggle of the first raw bit. Remove t from the variables.
    def side(a):
        return (a & 1) | ((a >> 2) << 1)
    return [(side(a), side(b)) for a, b in p.g[:k]]


def changes(p, k):
    return [tuple(((a >> (p.n+1)) << 1) | ((a >> 1) & 1) for a in g)
            for g in p.g[:k]]


def words(rows):
    def rec(i, d, frozen):
        if i == len(rows):
            yield d, frozen
        else:
            a, b = rows[i]
            if ev(a, d) or ev(b, d):
                yield from rec(i+1, d, frozen)
                yield from rec(i+1, d | bit(i), frozen)
            else:
                yield from rec(i+1, d, frozen | bit(i))
    yield from rec(0, 0, 0)


def boundary(p, k):
    # Independent raw and core forms in the suffix. Ignore new trace columns.
    cut = bit(1+p.n+k)-1
    rows = [(r & cut) & ~3 for pair in p.g[k:] for r in pair]+[(p.out & cut) & ~3]
    return [rows[i] for i in basis(rows)]


def projection(p, k):
    old = boundary(p, k)
    # Right inverse of the boundary map, once per bin for the audit.
    offsets = []
    for u in range(bit(len(old))):
        eq = [a ^ ((u >> i) & 1) for i, a in enumerate(old)]
        offsets.append(next(points(solve(p.n+k, eq+[2]))))
    changed, rows = changes(p, k), core_rows(p, k)
    n = p.n-1
    total = F()
    for d, frozen in words(changed):
        eq, tri = [], []
        for i, ((a, b), (u, v)) in enumerate(zip(rows, changed)):
            z = bit(n+1+i)
            h, j, w = ev(u, d), ev(v, d), (d >> i) & 1
            if h or j:
                eq += [(a*j) ^ (b*h) ^ (h*j) ^ w, z ^ (w*(a if h else b))]
            else:
                assert not w and (frozen & bit(i))
                tri.append((z, a, b))
        if tri:
            stats["cyclic residues"] += 1
        # Both suffixes on the same projected value, translated at the second.
        f = [p.run(x, start=k)[0] for x in offsets]
        g = [p.run(x ^ 1 ^ (d << p.n), start=k)[0] for x in offsets]
        spec = hadamard(sign(i ^ j) for i, j in zip(f, g))
        if any(t < 0 for t in spec) and any(t > 0 for t in spec):
            stats["mixed spectra"] += 1
        for j, c in enumerate(spec):
            if c:
                phase = sub(j, old) >> 1
                total += F(c*cyclic(n+k, tri, phase, eq), len(spec))
    assert total.denominator == 1
    return total.numerator


def brute_pair(p):
    return sum(sign(p.run(x)[0] ^ p.run(x+1)[0]) for x in range(0, bit(p.n), 2))


def exact_tests():
    varied = 0
    for i in range(90):
        n = 4+i % 4
        p = random_program(n, n-i % 2)
        expected = sum(sign(p.run(x)[0]) for x in range(bit(n)))
        assert scalar(p) == expected
        truth = brute_pair(p)
        varied += int(0 < abs(truth) < bit(n-1))
        for k in (len(p.g), len(p.g)-1, (i % 3)+1):
            assert projection(p, k) == truth
    assert varied > 20 and stats["mixed spectra"] > 20 and stats["cyclic residues"] > 50
    # An AND of the toggle with a nonconstant bit, and an entirely shared bit.
    p = Program(3)
    p.out = p.gate(2, 4) ^ 8
    p.check()
    assert brute_pair(p) == 0 and scalar(p) == 0 and projection(p, 1) == 0
    p.out = p.g[0][1]
    p.check()
    assert projection(p, 0) == bit(2) and scalar(p) == 0
    for i in range(120):
        n = 3+i % 5
        m = 1+i % 4
        tri = [tuple(rng.getrandbits(n+1) for _ in range(3)) for _ in range(m)]
        lin = rng.getrandbits(n+1)
        direct = sum(sign(ev(lin, x)) for x in range(bit(n))
                     if all(ev(z, x) == ev(a, x)*ev(b, x) for z, a, b in tri))
        assert direct == cyclic(n, tri, lin) == dual(n, tri, lin)
    assert all(stats[key] for key in ["Fourier", "no match", "negative terms",
                                      "primal", "orthogonality", "planes"])
    print("single and projected signed sums", varied, "nonzero nonextreme pairs", dict(stats))


def moment(rows):
    return sum(F(1, bit(len(rows)-u.bit_count()))*Z**u.bit_count()
               for _, u in words(rows))


def audit_weights(rows):
    n = len(rows)
    masses = Counter()
    law = F()
    for _, u in words(rows):
        w = F(1, bit(n-u.bit_count()))
        law += w
        masses[u] += w
    assert law == 1
    z = [F(1)]
    probs = []
    latest = 0
    for i, (a, b) in enumerate(rows):
        hit = sum(w*Z**(u & (bit(i)-1)).bit_count() for u, w in masses.items() if u & bit(i))
        probs.append(hit/z[-1])
        z.append(z[-1]-(1-Z)*hit)
        if i >= 2 and rank([(a >> (i-1)) & 3, (b >> (i-1)) & 3]) == 2:
            latest += 1
            assert 4*probs[i]+2*probs[i-1]+probs[i-2] >= 1
    assert 7*sum(probs) >= latest
    assert z[-1] == moment(rows)
    # AM-GM with the actual n, valid for every density of independent pairs.
    assert z[-1] <= (1-(1-Z)*F(latest, 7*n))**n
    return latest, z[-1]


def blocks():
    for i in range(60):
        n = 6+i % 6
        rows = [tuple(rng.getrandbits(j+1) for _ in range(2)) for j in range(n)]
        audit_weights(rows)
    # All but two gates have an invertible last-two submatrix. Older
    # coefficients are arbitrary. Evaluate the actual signed counts too.
    worst = F()
    for i in range(10):
        p = Program(10)
        for j in range(10):
            a, b = (rng.getrandbits(11+max(j-2, 0)) for _ in range(2))
            if j > 1:
                a |= bit(11+j-2)
                b |= bit(11+j-1)
            p.gate(a, b)
        p.out = add(bit(11+i) for i in range(10))
        p.check()
        count, w = audit_weights(changes(p, 10))
        assert count == 8
        worst = max(worst, w)
        assert projection(p, 10) == brute_pair(p)
    # Block maximum over all offsets and a strictly suboptimal one.
    def window(k, a):
        return [((bit(i) if i else 0) | (a >> (2*i) & 1),
                 (bit(i-1) if i >= 2 else 0) | (a >> (2*i+1) & 1)) for i in range(k)]
    vals = [moment(window(4, a)) for a in range(bit(8))]
    assert min(vals) < max(vals) == F(7823, 8000)
    # A second exact all-offset test, 8 gates. Dynamic state is the last
    # two d values. The four offsets choose one inactive state.
    dist = {(F(1), F(0), F(0), F(0))}
    for _ in range(8):
        nxt = set()
        for row in dist:
            for target in range(4):
                m = [F()]*4
                for j, w in enumerate(row):
                    v = (j & 1)*2
                    if j == target:
                        m[v] += Z*w
                    else:
                        m[v] += w/2
                        m[v+1] += w/2
                nxt.add(tuple(m))
        dist = nxt
    m8 = max(map(sum, dist))
    assert m8 == F(60505253, 64000000) and m8**101*bit(8) < 1
    # A certified incoming subspace. Every other pair of slot changes
    # coincides on its second row and has previous coefficient one.
    w2 = [moment([(u, v), (2 | flip, 2 | flip)])
          for u, v, flip in product(range(2), repeat=3)]
    assert min(w2) < max(w2) == (1+Z)/2 < RHO**2
    p = Program(8)
    local = Random(33042)
    for i in range(0, 8, 2):
        previous = p.gate(local.getrandbits(9+i), local.getrandbits(9+i))
        shared = previous | (local.getrandbits(i) << 9) | 2
        p.gate(shared ^ bit(i+2), shared ^ bit(i+3))
    p.out = add(bit(9+i) for i in range(8))
    p.check()
    assert moment(changes(p, 8)) <= max(w2)**4
    result = projection(p, 8)
    assert result == brute_pair(p) and abs(result) < bit(7)
    print("local independence", worst, "worst 8-row window", m8, "two-row pair", result)


def replica():
    # Exhaust the k=2, b=3 law by two independent calculations.
    k = 2
    e = F()
    for a in range(64):
        rows = [(1, 0), ((a & 1) << 1, 1 | ((a >> 1 & 1) << 1)),
                (1 | ((a >> 2 & 3) << 1), (a >> 4 & 3) << 1)]
        e += moment(rows)**k / 64
    dist = {(0, 0): F(1)}
    for j, (u, v) in enumerate([(1, 0), (0, 1), (1, 0)]):
        nxt = Counter()
        for past, mass in dist.items():
            for a in range(bit(j)):
                for b in range(bit(j)):
                    active = [int(bool((par(a & d) ^ u) or (par(b & d) ^ v))) for d in past]
                    for y in product(*(range(1+c) for c in active)):
                        out = tuple(d | (c << j) for d, c in zip(past, y))
                        nxt[out] += mass*Z**(k-sum(active))/bit(2*j+sum(active))
        dist = nxt
    assert sum(dist.values()) == e and 0 < e < 1 and len(dist) > 10
    # Pointwise potential check for every rank, including repeated and
    # zero paths, with independent row coefficients and a fixed offset.
    k, h = 3, 3
    r = (3+Z)/4
    H = 100*bit(k)
    strict = equal = 0
    for past in product(range(bit(h)), repeat=k):
        d0 = rank(past)
        for u, v in product(range(2), repeat=2):
            val = F()
            for a, b in product(range(bit(h)), repeat=2):
                active = [int(bool((par(a & d) ^ u) or (par(b & d) ^ v))) for d in past]
                for y in product(*(range(1+c) for c in active)):
                    d1 = rank([d | (c << h) for d, c in zip(past, y)])
                    val += F(H**(k-d1), bit(2*h+sum(active))) * Z**(k-sum(active))
            bound = r**k*H**(k-d0)
            assert val <= bound
            strict += int(val < bound)
            equal += int(val == bound)
    assert strict and equal
    print("replica second moment", e, "rank potential", strict, equal)


def constants():
    # Cyclic and one-program clocks. Bounds on the three recurrence bases.
    for u, i, j in [(672427206, 11451, 20000), (748176212, 8371, 20000),
                    (618030525, 2777, 4000)]:
        assert (u-1)**j*bit(i) < (10**9)**j <= u**j*bit(i)
    a, x, v = (F(u, 10**9) for u in [672427206, 748176212, 618030525])
    assert (a+a*a)**20000 < bit(3388)
    assert (x*(1+x*a))**20000 < bit(3388) and 3**8549 < bit(13552)
    assert v+v*v < 1 and F(2777, 4000)*(1+2*F(1101, 5000)) <= 1
    assert (31581-8371*F(399, 250))/20000 < F(18221, 20000)
    assert 1-F(1101, 5000)*(2-F(399, 250)) < F(18221, 20000)
    assert Z**20000*bit(1779) > 1
    assert (1-(1-Z)/7)**1000*bit(12) < 1
    assert sum(F(7, 10)**i / d for i, d in enumerate((1, 1, 2, 6, 24))) > 2
    assert (1-Z)/7 > F(12, 1000)*F(7, 10)
    r = (3+Z)/4
    assert r-Z > F(1, 100) and Z > F(1, 2)
    assert 4*r**10000 < RHO**10000 and RHO**1000*bit(21) < 1
    for j in [2, 3]:
        for t in range(6):
            y = t & 1
            main = j**y*((j**3+j)+(j-j**3)*sign(comb(t+y, 2) & 1))//2
            corr = (j**4-1)*int(t in (0, 5))*sign(int(t == 5))*j**int(t == 0)
            assert main+corr == j**(5-t)
    assert F(23210, 28371)*F(101, 100) < F(827, 1000)
    assert F(101, 100)+F(3, 50000)-F(21, 1000)*F(50868, 100000) < F(9994, 10000)
    assert F(101, 100)*(1-F(12, 1000)) < F(998, 1000)
    assert F(101, 100)*(1-F(21, 1000)) < F(989, 1000)
    print("rational clocks and recurrence checks passed")


def hostile32(N, m, L, q, M, J, K, full):
    p = Program(N)
    for _ in range(256):
        raw1 = [rng.getrandbits(N+1) & ~2 for _ in range(2*m)]
        for i in range(m):
            raw1[2*i] |= 2
        if rank(a >> 1 for a in raw1) == 2*m:
            break
    assert rank(a >> 1 for a in raw1) == 2*m
    assert rank(a >> 2 for a in raw1[1::2]) == m
    z = [p.gate(a, b) for a, b in zip(raw1[::2], raw1[1::2])]
    g = p.gate(rng.getrandbits(N+1) | 2, (rng.getrandbits(N+1) & ~2) ^ add(z))
    ell = L-m-1
    assert 0 <= q <= ell
    for _ in range(256):
        raw2 = [rng.getrandbits(N+1) for _ in range(2*ell)]
        for i in range(q, ell):
            raw2[2*i] |= 2
        if rank(a >> 1 for a in raw2) == min(N, 2*ell):
            break
    if full:
        for bank in (raw1, raw2):
            assert rank(a >> 1 for a in bank) == N
            assert rank(a >> 2 for a in bank) == N-1
    for i in range(ell):
        prev = len(p.g)
        a, b = raw2[2*i:2*i+2]
        if i < q:
            a ^= rng.getrandbits(prev) << (N+1)
        b ^= (rng.getrandbits(prev) << (N+1)) | g
        p.gate(a, b)
    assert len(p.g) == L and all(b & g for a, b in p.g[m+1:])
    common = add(z) ^ p.gate(2, add(raw1[1::2]))

    def mask():
        return rng.getrandbits(1) | (rng.getrandbits(L) << (N+1))

    flags = [add(p.gate(mask(), p.gate(mask(), mask())) for _ in range(M))
             for _ in range(3)]
    main = p.gate(flags[0], p.gate(flags[1], flags[2]))
    sparse = 0
    for _ in range(J):
        a = mask()
        for _ in range(K):
            a = p.gate(a, mask())
        sparse ^= a
    p.out = common ^ main ^ p.gate(2, sparse)
    assert len(p.g) == L+6*M+4+J*K
    p.check(full)
    return p, common, main, sparse


def pin_compile(p, m, L, q, sample):
    # Check the actual A sharing operation on an entire selected section fiber.
    rows = [a for a, b in p.g[m+1+q:L]]
    assert rows and all(a & 2 and a >> (1+p.n) == 0 for a in rows)
    flat = solve(p.n, [2]+[a ^ ev(a, sample) for a in rows])
    k, f = flat
    assert k == p.n-1-rank(a >> 2 for a in rows)
    other = f[:]
    other[1] ^= 1
    c = Program(k)
    for i, (a, b) in enumerate(p.g):
        u, v, w, y = sub(a, f), sub(b, f), sub(a, other), sub(b, other)
        if i < m:
            assert w == u ^ 1 and y == v
            h = c.gate(u, v)
            f.append(h)
            other.append(h ^ v)
        elif m+1+q <= i < L:
            assert u <= 1 and w == 1-u
            f.append(u*v)
            other.append(w*y)
        else:
            f.append(c.gate(u, v))
            other.append(c.gate(w, y))
    c.out = sub(p.out, f) ^ sub(p.out, other)
    # This is an auxiliary program, billed at its actual size.
    assert len(c.g) == m+2*(len(p.g)-m-len(rows))
    if p.n > 100:
        assert p.n-1-k+F(17, 20)*len(c.g) < F(96, 100)*p.n
    for _ in range(100):
        x = rng.getrandbits(k)
        old = sum(ev(a, x) << j for j, a in enumerate(flat[1][1:p.n+1]))
        assert not old & 1
        assert c.run(x)[0] == p.run(old)[0] ^ p.run(old+1)[0]
    return len(c.g)


def family_tests():
    for full in (False, True):
        N, m, L, M, J, K = (1600, 800, 1603, 1, 1, 3) if full else (19, 2, 7, 1, 1, 2)
        for name, q in zip("AB", (35, 800) if full else (1, 3)):
            for _ in range(500):
                p, shared, main, noise = hostile32(N, m, L, q, M, J, K, full)
                hits = Counter()
                trials = 2048 if full else 256
                for _ in range(trials):
                    x = rng.getrandbits(N-1)*2
                    a, y = p.run(x)
                    b, z = p.run(x+1)
                    assert par(y & shared) == par(z & shared)
                    h, j, e = par(y & main), par(z & main), par(z & noise)
                    assert a ^ b == h ^ j ^ e
                    hits.update(dict(left=h, right=j, changed=h ^ j, extra=e, D=a ^ b))
                if all(1 < v < trials-1 for v in hits.values()):
                    break
            assert all(1 < hits[c] < trials-1 for c in ["left", "right", "changed", "extra", "D"])
            # Cancel the common phase. Its compensation is the first suffix gate.
            reduced = Program(p.n)
            def delete(a):
                y = bit(1+p.n+L)
                assert not a & y
                return (a & (y-1)) | ((a >> 1) & ~(y-1))
            for a, b in p.g[:L]+p.g[L+1:]:
                reduced.gate(delete(a), delete(b))
            reduced.out = delete(p.out ^ shared)
            reduced.check()
            d = len(boundary(reduced, L))
            assert 0 < d <= min(L, 9*M+J*(K+1))
            if full:
                assert d == 13 and q == (22*N//1000 if name == "A" else L-m-1-(N+999)//1000)
                if name == "B":
                    for a, b in p.g[m+1:m+1+q]:
                        assert rank([a >> (N+1), b >> (N+1)]) == 2
            else:
                truth = brute_pair(p)
                assert abs(truth) < bit(N-1) and projection(reduced, L) == truth
            aux = pin_compile(p, m, L, q, x) if name == "A" else None
            print("32"+name, N, len(p.g), q, d, aux, trials, dict(hits))
    N = 10**6
    K = 4*(N-1).bit_length()
    M, J = N//50000, N//(5000*K)
    L = 101*N//100-6*M-4-J*K
    ell = L-N//2-1
    q = ell-N//1000
    assert J >= 2 and M >= 2 and 2*ell >= N
    assert L+9*M+J*(K+1)-F(21, 1000)*q < F(9994, 10000)*N
    print("asymptotic wiring arithmetic", N, M, J, K, L, q)


def adversary(m):
    assert m >= 6 and m % 6 == 0
    n = 100*m
    p = Program(n)
    t, h, u, v, w = [bit(i) for i in range(1, 6)]
    x = [bit(6+i) for i in range(m)]
    a = [s ^ bit(6+m+i) for i, s in enumerate(x)]
    seq = a[:5]+x+[bit(i) for i in range(6+2*m, n+1)]
    half = 99*m//2
    assert len(seq) == 2*half
    paths = [seq[:half], seq[half:]]
    carries, ids = [], []
    for i, q in enumerate(paths):
        charges = [p.gate(j ^ t, k) for j, k in zip(q, q[1:])]
        ids.append(add(charges) >> (n+1))
        carry = add(charges) ^ p.gate(t, add(q[1:]))
        carries.append(carry ^ add(paths[1-i][5:] if i else paths[1]))
    common = carries[0] ^ p.gate(h, add(carries))
    y = [s ^ t for s in a]
    one, two = y[0] ^ y[1], p.gate(y[0], y[1])
    for r in y[2:-1]:
        one, two = one ^ p.gate(r, 1 ^ two), two ^ p.gate(r, one ^ two)
    residue = 1 ^ one ^ two ^ p.gate(y[-1], 1 ^ one)
    selector = p.gate(u ^ t, v ^ w ^ p.gate(v, w))
    main = p.gate(selector, residue)
    p.out = common ^ main
    p.check(True)
    assert all(i.bit_count() == half-1 for i in ids) and not ids[0] & ids[1]
    return p, paths, ids, common, main, a


def residue_count(m):
    a, b, c = 1, 0, 0
    for _ in range(m):
        a, b, c = a+c, a+b, b+c
    assert a+b+c == bit(m)
    return a


def barrier_tests():
    m = 6
    p, paths, ids, common, main, a = adversary(m)
    n, s = p.n, len(p.g)
    costs = [i+len(boundary(p, i)) for i in range(s+1)]
    assert min(costs) >= n-10
    # For every difference prefix, a raw t pivot guarantees activity.
    possible = [(j, pair) for j, pair in enumerate(changes(p, s)) if 1 not in pair]
    assert 1 <= len(possible) <= 4
    hits = Counter()
    sharp = set()
    for _ in range(3000):
        x = rng.getrandbits(n-1)*2
        y, row = p.run(x)
        z, row1 = p.run(x+1)
        h = (x >> 1) & 1
        weight = sum(ev(v, x) for v in a)
        align = int(weight % 3 == 0)
        allow = int(bool((x >> 3) & 3))
        mask = align*allow
        assert (y ^ z) == mask
        assert par(main & row) == mask*((x >> 2) & 1)
        assert par(main & row1) == mask*(1-((x >> 2) & 1))
        assert par(common & row) == par(common & row1)
        hits.update(dict(left=par(main & row), right=par(main & row1), D=mask))
        # Real gate faults on both evaluations. Probe the predicted active
        # and unselected Fourier directions even with every other fault set.
        f, g = rng.getrandbits(s), rng.getrandbits(s)
        delta = p.run(x, f)[0] ^ p.run(x+1, g)[0]
        i = rng.randrange(ids[h].bit_count())
        pos = (ids[h] & -ids[h]) << i
        assert p.run(x, f ^ pos)[0] ^ p.run(x+1, g)[0] == 1-delta
        skip = ids[1-h] & -ids[1-h]
        assert p.run(x, f)[0] ^ p.run(x+1, g ^ skip)[0] == delta
        # Required additive errors on the selected correction, h-selector
        # and final product. The two other residuals randomize the main operands.
        if len(sharp) < 2 and h not in sharp:
            idx = ids[h].bit_length()
            fixed = ids[h] | bit(idx) | bit(99*m) | bit(s-1)
            assert 2*fixed.bit_count() == 99*m+4
            for side, faults in [(x, f), (x+1, g)]:
                for j in bits(fixed & ~ids[h]):
                    assert p.run(side, faults)[0] ^ p.run(side, faults ^ j)[0] == 1
            for eta in range(2):
                p.out ^= 2*eta
                avg = 0
                for i, j, k, l in product(range(2), repeat=4):
                    left = f ^ i*bit(s-4) ^ j*bit(s-2)
                    right = g ^ k*bit(s-4) ^ l*bit(s-2)
                    avg += sign(p.run(x, left)[0] ^ p.run(x+1, right)[0] ^
                                par((left ^ right) & fixed))
                assert F(avg, 16) == F(sign(eta), 4)
                p.out ^= 2*eta
            sharp.add(h)
        # Flip a private coordinate of the unchosen path, holding A fixed.
        j = paths[1-h][-1] >> 1
        assert p.run(x ^ j)[0] == 1-y and p.run((x ^ j)+1)[0] == 1-z
    assert sharp == {0, 1}
    assert all(100 < hits[q] < 1500 for q in ("left", "right", "D"))
    # Exhaust every A and selector value, using a nonconstant private input.
    for k in (6, 12):
        program = p if k == m else adversary(k)[0]
        counts = [0, 0]
        for w in range(bit(k)):
            raw = rng.getrandbits(k)
            base = (raw << 5) ^ ((raw ^ w) << (k+5))
            # Parameter v,w controls only the common selector.
            for sel in range(4):
                x = base ^ (sel << 3) ^ (rng.randrange(4) << 1)
                y = program.run(x)[0]
                d = y ^ program.run(x+1)[0]
                counts[0] += d
                program.out ^= 2
                assert y == program.run(x)[0]
                counts[1] += y ^ program.run(x+1)[0]
                program.out ^= 2
        mu = F(3*residue_count(k), 4*bit(k))
        assert counts == [3*residue_count(k), 4*bit(k)-3*residue_count(k)]
        assert residue_count(k) == (bit(k)+2)//3 == sum(comb(k, i) for i in range(0, k+1, 3))
        assert 1-2*mu > F(1, 3)
        print("obstruction", 100*k, len(program.g), mu, 1-mu)
    print("boundary minimum", min(costs), "possible inactive", len(possible), dict(hits))
    # Lifted residual tests on a small but fully computed paired program.
    toy = Program(6)
    q = [toy.gate(bit(i) ^ 2, bit(i+1)) for i in range(2, 5)]
    toy.out = add(q) ^ toy.gate(2, 8 ^ 16 ^ 32) ^ toy.gate(2, 64)
    toy.check()
    spec = hadamard(sign(toy.run(42, i & 31)[0] ^ toy.run(43, i >> 5)[0])
                    for i in range(1024))
    assert [(i, v) for i, v in enumerate(spec) if v] == [(1023, -1024)]


def polynomial_tests():
    # GF(4), elements a+b*w encoded by a+2b. w^2=1+w.
    def mul(a, b):
        return (a if b & 1 else 0) ^ (((a >> 1) ^ ((a ^ (a >> 1)) << 1 & 2)) if b & 2 else 0)
    assert mul(2, 2) == 3 and mul(2, 3) == 1
    phase = (1, 2, 3)
    for j in range(12):
        r = (int(j % 3 == 0), int((j+1) % 3 == 0))
        # Tail residues 0,1,2 yield (1,0), (0,0), (0,1).
        assert 2 ^ mul(3, r[0]) ^ r[1] == phase[j % 3]
    for k in (5, 7):
        r = k//2
        for mask in range(bit(k)):
            if mask.bit_count() > r:
                for x in range(bit(k)):
                    left = phase[(x & mask).bit_count() % 3]
                    assert left == mul(phase[x.bit_count() % 3],
                                       phase[-(x & ~mask).bit_count() % 3])
    # Fourier norm of the real communication matrix for distance mod three.
    k = 12
    spec = hadamard(int(x.bit_count() % 3 == 0) for x in range(bit(k)))
    assert spec[0] == residue_count(k)
    assert max(abs(v) for v in spec[1:])**2 <= F(4, 9)*3**k
    # Tangible nontrivial finite barriers at growing width.
    k, d = 60000, 4
    tail = k-1
    b = 1
    without = 0
    for j in range(tail//2+d+1):
        without += b
        b = b*(tail-j)//(j+1)
    assert F(3, 8)*(1-F(without, bit(tail))) > F(1, 6)
    print("field lift, inversion, Walsh rank and finite degree bound passed")


def b2_count(n, gates, delta):
    # 4-bit truth tables, ordered inputs, two uses in one gate count twice.
    s = len(gates)
    assert 100*s <= 101*n and all(max(a, b) < n+i for i, (a, b, _) in enumerate(gates))
    root = n+s-1
    use = Counter(x for a, b, _ in gates for x in (a, b))
    assert all(use[i] for i in range(root))
    cut = [i for i in use if use[i] >= 2]
    assert len(cut) <= s-n+1
    def tab(j, a, b):
        return ((j >> (2*(a & 1)+(b & 1))) & 1) | (((j >> (2*(a >> 1)+(b >> 1))) & 1) << 1)
    answer = 0
    for guess in product(range(4), repeat=len(cut)):
        pin = dict(zip(cut, guess))
        def evaluate(i, expand=False):
            if not expand and i in pin:
                return Counter({pin[i]: 1})
            if i < n:
                return Counter([((delta >> i) & 1)*2 ^ b for b in (0, 3)])
            a, b, gate = gates[i-n]
            out = Counter()
            left, right = evaluate(a), evaluate(b)
            for u, w in left.items():
                for v, z in right.items():
                    out[tab(gate, u, v)] += w*z
            return out
        factor = 1
        for i, c in pin.items():
            factor *= evaluate(i, True)[c]
        d = evaluate(root)
        answer += factor*(d[1]+d[2])
    truth = 0
    for x in range(bit(n)):
        def evaluate_side(w):
            for j, (a, b, gate) in enumerate(gates):
                idx = 2*((w >> a) & 1)+((w >> b) & 1)
                w |= ((gate >> idx) & 1) << (n+j)
            return w >> root
        truth += evaluate_side(x) ^ evaluate_side(x ^ delta)
    assert answer == truth
    return truth


def b2_tests():
    values = set()
    for n in range(5, 12):
        for j in range(12):
            # A spanning tree, with either an input or internal wire reused.
            gates = [(0, 1, 8)]
            gates.extend((n+i-2, i, rng.choice([6, 7, 8, 9, 11, 14])) for i in range(2, n))
            gates.append((2*n-2, (n if j % 2 else 0), rng.choice([6, 7, 8, 11, 14])))
            v = b2_count(n, gates, rng.randrange(1, bit(n)))
            if 0 < v < bit(n):
                values.add(F(v, bit(n)))
    assert len(values) > 10
    print("total gate paired DP", len(values), "distinct nontrivial means")


def plus(a, b, c=1):
    return [[x+c*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def mm(a, b):
    n = len(a)
    if n == 1:
        stats["scalar products"] += 1
        return [[a[0][0]*b[0][0]]]
    k = n//2
    def chunks(x):
        return [[row[j:j+k] for row in x[i:i+k]] for i, j in product((0, k), repeat=2)]
    u, v, w, x = chunks(a)
    y, z, h, g = chunks(b)
    p = mm(plus(u, x), plus(y, g))
    q = mm(plus(w, x), y)
    r = mm(u, plus(z, g, -1))
    t = mm(x, plus(h, y, -1))
    f = mm(plus(u, v), g)
    j = mm(plus(w, u, -1), plus(y, z))
    l = mm(plus(v, x, -1), plus(h, g))
    def join(a, b):
        return [s+t for s, t in zip(a, b)]
    return join(plus(plus(p, t), plus(l, f, -1)), plus(r, f)) + \
        join(plus(q, t), plus(plus(p, q, -1), plus(r, j)))


def batch():
    stats["scalar products"] = 0
    # Rectangular trace by blocking the long axis. Two different pair
    # phases enter the nonlinear witness. The high z bit enters affinely.
    q = 4
    p = Program(3*q+1)
    xs, ys, zs = [[bit(1+j*q+i) for i in range(q)] for j in range(3)]
    a = add(p.gate(x, y) for x, y in zip(xs, ys))
    b = add(p.gate(y, z) for y, z in zip(ys, zs))
    c = add(p.gate(z, x) for z, x in zip(zs, xs))
    p.out = a ^ b ^ c ^ p.gate(a ^ b, c ^ xs[0] ^ zs[0] ^ bit(p.n))
    p.check()
    k = bit(q)
    total = F()
    nonzero = 0
    for zhi, witness, m in product(range(2), repeat=3):
        # [witness=a+b] pays one Walsh bit m.
        xy = [[sign((1 ^ m)*par(x & y) ^ witness*(x & 1)) for y in range(k)] for x in range(k)]
        yz = [[sign((1 ^ m)*par(y & z)) for z in range(k)] for y in range(k)]
        zx = [[sign((1 ^ witness)*par(z & x) ^ witness*(zhi ^ (z & 1))) for x in range(k)] for z in range(k)]
        mat = mm(xy, yz)
        v = sum(mat[x][z]*zx[z][x] for x, z in product(range(k), repeat=2))
        nonzero += int(bool(v))
        total += F(sign(m*witness)*v, 2)
    truth = sum(sign(p.run(x)[0]) for x in range(bit(p.n)))
    assert total == truth and 0 < abs(total) < bit(p.n) and nonzero >= 4
    assert stats["scalar products"] == 8*7**q
    assert 7**100 < bit(281)
    print("rectangular blocked trace", total, nonzero, "nonzero contractions")


def chebyshev():
    r, d = 11, 7
    def cheb(x):
        u, v = F(1), x
        for _ in range(d):
            u, v = v, 2*x*v-u
        return u
    t = cheb(F(r+1, r-1))
    assert t >= 1+F(2*d*d, r-1)
    values = [cheb(F(r+1-2*j, r-1))/t for j in range(r+1)]
    assert values[0] == 1 and max(map(abs, values[1:])) <= F(1, 9)
    fourier = hadamard(values[j.bit_count()] for j in range(bit(r)))
    assert all(not v for j, v in enumerate(fourier) if j.bit_count() > d)
    assert any(v < 0 for v in fourier) and any(v > 0 for v in fourier)
    def build(mask, final_or):
        circuit = Program(2+2*r)
        z = circuit.gate(2, 4)
        out = 0
        for i in range(r):
            if mask & bit(i):
                y = circuit.gate(z ^ bit(3+2*i), 2 ^ bit(4+2*i))
                out = (out ^ y ^ circuit.gate(out, y)) if final_or and out else out ^ y
        circuit.out = out
        circuit.check()
        return circuit
    whole = build(bit(r)-1, True)
    assert len(whole.g) == 2*r
    hits = 0
    for j in range(bit(r)):
        # Every pattern occurs. Choose independent witness bits for each pair.
        x = 3
        for i in range(r):
            x |= (1 ^ ((j >> i) & 1)) << (2+2*i)
        y, wires = whole.run(x)
        index = 0
        actual = 0
        for i in range(r):
            index += 1
            actual |= ((wires >> (whole.n+1+index)) & 1) << i
            index += int(i != 0)
        assert actual == j and y == int(bool(j))
        hits += y
    assert hits == bit(r)-1
    estimate = F(1)
    for j, v in enumerate(fourier):
        if v:
            h = build(j, False)
            assert len(h.g) == 1+j.bit_count() <= 1+d
            mean = F(scalar(h), bit(h.n))
            assert mean == F(1, 2)**j.bit_count()
            estimate -= v*mean/bit(r)
    target = 1-F(3, 4)**r
    assert 0 < abs(estimate-target) < F(1, 9)
    print("Chebyshev OR", estimate, target)


if __name__ == "__main__":
    constants()
    exact_tests()
    blocks()
    replica()
    family_tests()
    b2_tests()
    batch()
    chebyshev()
    polynomial_tests()
    barrier_tests()
    print("all exact checks passed")
