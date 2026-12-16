"""Finite audits for Seam 29A. Deterministic, exact, Python standard library."""
import itertools as it
import os
import random
import resource
import sys
from collections import Counter
from fractions import Fraction as F
from math import comb


def bit(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * bit(x)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def span(rows):
    a = [0]
    for v in rows:
        a += [x ^ v for x in a]
    return a


def walsh(a):
    a = list(a)
    d = 1
    while d < len(a):
        for j in range(0, len(a), 2*d):
            for i in range(j, j+d):
                x, y = a[i], a[i+d]
                a[i], a[i+d] = x+y, x-y
        d *= 2
    assert d == len(a)
    return a


def apply(rows, x):
    return sum(bit(r & x) << i for i, r in enumerate(rows))


def transpose(rows, n):
    return [apply(rows, 1 << i) for i in range(n)]


def plane_list(n):
    return sorted({tuple(sorted((a, b, a ^ b)))
                   for a, b in it.combinations(range(1, 1 << n), 2)})


def evaluate(n, gates, x):
    v = x | (1 << n)
    slots = []
    for i, (a, b) in enumerate(gates):
        p = bit(a & v) + 2*bit(b & v)
        slots.append(p)
        v |= (p == 3) << (n + 1 + i)
    return tuple(slots), v >> (n+1)


def corners(n, gates):
    X = list(range(1 << n))
    table = [evaluate(n, gates, x) for x in X]
    # Linear interpolation on the retained corners, including degenerate cases.
    affine = [x | (1 << n) for x in X]
    sizes = []
    for i, (a, b) in enumerate(gates):
        hist = Counter(table[x][0][i] for x in X)
        c = min(range(4), key=lambda u: (hist[u], u))
        p, q = 1-(c & 1), 1-(c >> 1)
        cut = []
        for x, v in enumerate(affine):
            l, r = bit(a & v), bit(b & v)
            cut.append((l ^ p) & (r ^ q))
            affine[x] |= ((q*l) ^ (p*r) ^ (p*q)) << (n+1+i)
        old = len(X)
        X = [x for x in X if not cut[x]]
        assert len(X)*4 >= 3*old
        assert all(affine[x] >> (n+1) == table[x][1] % (2 << i) for x in X)
        sizes.append(len(X))
    return sizes, table


def grid_bound():
    # Exhaust the determinant criterion, including rank-overlap between the sides.
    checks = 0
    for d in (2, 3, 4):
        vs = (plane_list(d) if d > 2 else [(1, 2, 3)])
        for a, b in it.product(vs, repeat=2):
            r = rank(a+b)
            good = 0
            for x, y in it.product(range(1 << d), repeat=2):
                u = {bit(x & v)+2*bit(y & v) for v in a} - {0}
                w = {bit(x & v)+2*bit(y & v) for v in b} - {0}
                ok = all(i == j for i in u for j in w)
                assert ok == (not u or not w or len(u | w) == 1)
                good += ok
            assert good*(1 << r) <= 5*(1 << (2*d))
            checks += 1
    print("grid determinant bound, ordered plane pairs", checks)


def grids(n, trace):
    # Any A,B of size >=5 contain four affinely independent points each.
    # Check all such anchored quadruples (same direction space is allowed).
    out = 0
    pairs = list(it.combinations(range(1, 1 << n), 2))
    for a in range(1 << n):
        compatible = [0]*(1 << n)
        for u in range(1, 1 << n):
            c = trace[a] ^ trace[a ^ u]
            for v in range(1, 1 << n):
                if trace[a ^ v] ^ trace[a ^ v ^ u] == c:
                    compatible[u] |= 1 << v
        for u, v in pairs:
            common = compatible[u] & compatible[v]
            if common.bit_count() < 3:
                continue
            for w in range(v+1, 1 << n):
                if w == u ^ v:
                    continue
                S = common & compatible[w]
                if S.bit_count() >= 3 and rank(i for i in range(1, 1 << n) if (S >> i) & 1) >= 3:
                    return 1
    return out


def layout(n, gates, tab):
    # Cut the affine code on all gate triples. Check every linear join on
    # actual points, including the decoded raw values.
    s = len(gates)
    rows = [(x & ~(1 << n), y & ~(1 << n), 1 << (n+i+1))
            for i, (x, y) in enumerate(gates)]
    total = (1 << s)-1
    dims = [rank(r for i in range(s) if j >> i & 1 for r in rows[i])
            for j in range(total+1)]
    assert dims[-1] == n+s
    best = [0]*(total+1)
    for j in range(1, total+1):
        width = dims[j]+dims[total ^ j]-dims[-1]
        best[j] = max(width, min(best[j ^ (1 << i)] for i in range(s) if j >> i & 1))
    assert best[-1] <= 2*s-n
    code = []
    for x, (u, z) in enumerate(tab):
        code.append(sum((a+4*((z >> i) & 1)) << (3*i) for i, a in enumerate(u)))
    assert len(set(code)) == len(code)
    # Find all nontrivial joins across all cuts via differences of actual words.
    count = 0
    for x, a in enumerate(code):
        for y, b in enumerate(code):
            if x == y:
                continue
            support = sum(1 << i for i in range(s) if (a ^ b) >> (3*i) & 7)
            for v, c in enumerate(code):
                if x == v or y == v:
                    continue
                diff = a ^ c
                if any((support >> i) & 1 and (diff >> (3*i)) & 7 for i in range(s)):
                    continue
                assert a ^ b ^ c == code[x ^ y ^ v]
                count += 1
    return best[-1], count


def density_check():
    # Exhaust 4 by 4 bipartite graphs with no 2 by 2 all-one submatrix.
    count = 0
    for rows in it.product(range(16), repeat=4):
        if any((x & y).bit_count() >= 2 for x, y in it.combinations(rows, 2)):
            continue
        e = sum(r.bit_count() for r in rows)
        if e == 0:
            continue
        assert sum(comb(r.bit_count(), 2) for r in rows) <= 6
        assert (e-4)**2 <= 16*4
        count += 1
    # The logarithmic comparison for the large fiber size exponent.
    assert 3**150 > 2**237
    print("nonempty grid-free incidence matrices", count)


def dense_models():
    n = 6
    rng = random.Random(29110)
    for count, bank in ((9, False), (10, False), (9, True), (11, True)):
        prefix = (6 if count == 9 else 7) if bank else count
        for attempt in range(100):
            gates = []
            for i in range(prefix):
                prev = 1 << (n+i) if i else 0
                gates.append(tuple(rng.getrandbits(n+1+i) | prev for _ in range(2)))
            if bank:
                enc = rng.getrandbits(n+1+prefix) | (1 << (n+prefix))
                for _ in range(count-prefix):
                    gates.append(tuple(rng.getrandbits(n+1) ^ enc for _ in range(2)))
            if rank(m & 63 for g in gates for m in g) < n:
                continue
            sizes, tab = corners(n, gates)
            traces = [v for _, v in tab]
            if any(len({(v >> i) & 1 for v in traces}) == 1 for i in range(count)):
                continue
            if grids(n, traces) == 0:
                break
        else:
            raise AssertionError("no dense witness")
        # Largest disjoint mother-child matching at this fixed prefix.
        t = 3
        base = n+1+t
        mothers = [i for i in range(t, count) if max(gates[i]) < 1 << base]
        kids = set()
        for i in range(t, count):
            raw = (gates[i][0] | gates[i][1]) >> base
            if raw.bit_count() == 1 and raw.bit_length()-1+t in mothers:
                kids.add(raw.bit_length()-1+t)
        assert 2 <= sizes[-1] < 1 << n
        width, joins = layout(n, gates, tab)
        print("dense (s, bank, trial, sizes, parents, pairs, grid witness, width, joins)",
              count, bank, attempt+1, sizes, len(mothers), len(kids), 0, width, joins)


def cost(u):
    p, q = u & 3, u >> 2
    # The first child input uses the parent's output.
    return int(q != 0) + int(bool(p or (q & 2)))


def pin_test():
    rng = random.Random(29021)
    checked, paid, saved = 0, 0, 0
    n, t = 8, 1
    for _ in range(40):
        rand = lambda: rng.getrandbits(n+t+1)
        pair = lambda: (rand(), rand())
        gates = [(1, 2), pair(), pair(), pair(), pair()]
        for i in (1, 3):
            gates[i+1] = (gates[i+1][0] ^ (1 << (n+1+i)), gates[i+1][1])
        gates.append((rng.getrandbits(n+6) | (1 << (n+3)),
                      rng.getrandbits(n+6) | (1 << (n+5))))
        X = range(1 << n)
        data = [evaluate(n, gates, x) for x in X]
        if any(len({v[i] for v, _ in data}) < 4 for i in range(6)):
            continue
        for x, y in it.combinations(X, 2):
            a, b = data[x][0], data[y][0]
            if a[-1] != b[-1]:
                continue
            diff = [p ^ q for p, q in zip(a, b)]
            price = sum(cost(diff[i]+4*diff[i+1]) for i in (1, 3))
            if not price:
                continue
            S = list(X)

            def pin(i):
                nonlocal S
                h = (0, 2, 1, 3)[diff[i]] or 1
                S = [v for v in S if not bit((data[v][0][i] ^ a[i]) & h)]

            pin(0)
            for i in (1, 3):
                if diff[i] or (diff[i+1] & 2):
                    pin(i)
                if diff[i+1]:
                    pin(i+1)
                paid += int(not diff[i] and bool(diff[i+1] & 2))
                saved += int(not diff[i] and diff[i+1] == 1)
            assert x in S and y in S and len(S) >= 1 << (n-t-price)
            assert 1 << rank(v ^ x for v in S) == len(S)
            d = data[x][1] ^ data[y][1]
            assert all(data[v][1] ^ data[v ^ x ^ y][1] == d for v in S)
            checked += 1
            if checked % 200 == 0:
                break
    assert min(checked, paid, saved) > 0
    # Parent AB, child (AB+D)C. Shift C. No hyperplane with constant derivative.
    f = [((x & 1) * ((x >> 1) & 1) ^ ((x >> 2) & 1)) * (x >> 3) for x in range(16)]
    for a in range(1, 8):
        for b in range(2):
            assert {f[x] ^ f[x ^ 8] for x in range(16) if bit(a & x) == b} == {0, 1}
    print("changed pairs, extra parent charges, saved charges", checked, paid, saved)


def spectral():
    for q, d, price, den, margin in (
            (4, 1, lambda u: int(bool(u)), 100, F(1, 10)),
            (16, 2, cost, 100, F(113, 1000))):
        k = walsh([d-price(u) for u in range(q)])
        assert min(k) >= 0
        off = [i for i in range(1, q) if k[i]]
        sq = sum(k[i]**2 for i in off)
        assert (len(off), k[0], sq) == ((3, 1, 3) if q == 4 else (9, 6, 92))
        rate = F(33, 50) if q == 4 else F(1507, 1000)
        assert 4*F(sq, q*q)*F(den-1, den**2) > (d-rate-F(k[0], q)-(F(1, 200) if q == 4 else 0))**2
        assert (den**den * len(off))**margin.denominator < (
            ((den-1)**(den-1))**margin.denominator << (den*margin.numerator))
        # Check layer masses and forward coefficients without square roots.
        for e in (2, 3):
            mass = Counter()
            edges = Counter()
            g = [0]*(q**e)
            for word in it.product([0]+off, repeat=e):
                a, h = 1, 0
                for v in word:
                    if v:
                        a *= k[v]
                        h += 1
                mass[h] += a*a
                edges[h] += (e-h)*a*a*sq
                if h <= 1:
                    g[sum(v*q**i for i, v in enumerate(word))] = a
            for i in range(e+1):
                assert mass[i] == comb(e, i)*sq**i
                if i < e:
                    assert edges[i] == (i+1)*mass[i+1]
            # Finite Delsarte certificate, unnormalized convolution.
            theta = e*k[0]
            ag = []
            dist = []
            for x in range(q**e):
                ag.append(sum(k[j]*g[x ^ (j*q**i)] for i in range(e) for j in range(q)))
                dist.append(sum(price(x // q**i % q) for i in range(e)))
            slack = [a-theta*b for a, b in zip(ag, g)]
            assert min(slack) >= 0 and sum(x*y for x, y in zip(g, slack)) > 0
            freq = [(q*(e*d-h)-theta)*a*a for h, a in zip(dist, walsh(g))]
            assert min(walsh(freq)) >= 0
        print("spectral q, nonzero moves, normalized squared length", q, len(off), F(sq, q*q))
    r = F(1, 80)
    assert 4*F(3, 16)*r*(1-r) > (1-F(13, 20)-F(1, 4)-r/2)**2
    assert (3*80**80)**5 < (1 << 48)*79**(79*5)
    for e, p, c in ((600, 25, F(133567, 80000)), (900, 40, F(87727, 50000))):
        l = e-2*p
        assert F(13, 20)*l + F(1507, 1000)*p < F(33, 50)*e
        assert F(3, 2)+F(e, 1000)*F(17, 50)-F(120*l+113*p, 2000000) == c
    assert F(23210, 28371)*(F(21, 20)+F(17, 100)) < 1
    assert F(23210, 28371)*F(21, 20) + F(14, 100) < 1
    assert F(23210, 28371)*F(21, 20) + F(1, 4) > 1
    assert 5**7 < 1 << 19  # d=12, epsilon=2/5
    gain = 2 - F(1507, 1000) - F(113, 2000)
    assert gain * F(36, 100) > F(3, 20) and gain * F(58, 100) > F(1, 4)
    assert F(58, 100)*F(1507, 1000) < 1


def nonanchor():
    for v in range(16):
        w = lambda x: (x & 1)*((x >> 1 & 1) ^ 1)
        assert w(v) ^ w(v ^ 1) == 1 ^ ((v >> 1) & 1)
        assert (v & 1) ^ ((v ^ 1) & 1) == 1
    # T on the suffix is a raw affine pair plus a linear bank readout.
    rng = random.Random(2917)
    good, away, dead = 0, 0, 0
    for _ in range(150):
        n = 6
        bank = [(1, 2), (4, 8), (16, 32)]
        raw = (rng.randrange(1, 64), rng.randrange(1, 64))
        m = (rng.randrange(1, 8), rng.randrange(1, 8))
        X = range(64)
        W = [apply(raw, x) ^ apply(m, evaluate(n, bank, x)[1]) for x in X]
        for v in range(1, 64):
            D = [W[x] ^ W[x ^ v] for x in X]
            rows = [sum(((D[1 << j] ^ D[0]) >> i & 1) << j for j in range(n))
                    for i in range(2)]
            if rank(rows) == 0:
                continue
            assert all(apply(rows, x) ^ D[0] == D[x] for x in X)
            S = [x for x in X if not D[x]]
            if not S:
                dead += 1
            else:
                assert len(S) == 1 << (n-rank(rows))
                assert all(x ^ v in S for x in S)
                good += 1
                away += int(bool(D[0]))
    assert min(away, dead) > 0
    print("nonconstant derivative systems: feasible, missing basepoint, infeasible", good, away, dead)


def syntax_cheat():
    # Shortened extended Hamming. Indices 0,...,11 as four-bit columns.
    parity = [(1 << 12)-1] + [sum(((i >> j) & 1) << i for i in range(12))
                              for j in range(4)]
    gen = []
    for w in range(1, 4096):
        if apply(parity, w) == 0 and rank(gen+[w]) > len(gen):
            gen.append(w)
    assert len(gen) == 7 and min(x.bit_count() for x in span(gen)[1:]) == 4
    N = 20
    t, one = 1 << 19, 1 << N

    def build(a):
        gates = []
        for i, row in enumerate(gen):
            gates.extend(((t ^ one, row), (t, row ^ (one if a >> i & 1 else 0))))
            gates.append((3 << (N+1+3*i), 1 << (12+i)))
        return gates

    honest, cheat = build(0), build(1)
    assert len(cheat) == 21 and honest != cheat
    assert all((x ^ y) in (0, one) for U, V in zip(honest, cheat) for x, y in zip(U, V))
    # All coordinate probes of weight at most three, y is available in full.
    checks = 0
    for k in range(1, 4):
        for J in it.combinations(range(12), k):
            axes = [1 << j for j in J]
            assert rank(gen+axes) == 7+k
            checks += 1
    # Representative x's for all 128 images suffice by the rank proof.
    reps = {apply(gen, x): x for x in range(4096)}
    assert len(reps) == 128
    mask = sum(4 << (3*i) for i in range(7))
    bad = 0
    for tag in (0, 1):
        left, right = Counter(), Counter()
        for z, y in it.product(range(128), repeat=2):
            v = reps[z] | (y << 12) | (tag << 19)
            A, B = (evaluate(N, gates, v)[1] for gates in (honest, cheat))
            assert bit(A & mask) == bit(z & y)
            assert bit(B & mask) == bit((z ^ tag) & y)
            left[A, y] += 1
            right[B, y] += 1
            if tag:
                bad += bit((A ^ B) & mask)
        assert left == right
    assert bad == 8192
    # Four coordinates suffice to expose the changed first bit.
    assert gen[0].bit_count() == 4
    print("syntax 21/20 coordinate subsets, cycle violation", checks, F(bad, 128**2))


def compile_pair(n, gates, u, x, y):
    """Simulate structural hashing of two copies on a common seed.
    x,y are offsets. Return AND list and XOR readout in the common input basis.
    The affine representation also normalizes constants and a shared input.
    """
    h = {}
    new = []
    out = 0
    for offset in (x, y):
        env = [(1 << j) | (((offset >> j) & 1) << n) for j in range(n)] + [1 << n]

        def read(mask):
            a = 0
            while mask:
                j = mask & -mask
                a ^= env[j.bit_length()-1]
                mask ^= j
            return a

        for a, b in gates:
            a, b = read(a), read(b)
            c, d = (a >> n) & 1, (b >> n) & 1
            a, b = a ^ (c << n), b ^ (d << n)
            base = (a*d) ^ (b*c) ^ ((c*d) << n)
            if not a or not b or a == b:
                v = a & b
            else:
                # Canonical basis for the binary plane.
                p, q, _ = sorted((a, b, a ^ b))
                if (p, q) not in h:
                    h[p, q] = 1 << (n+1+len(new))
                    new.append((p, q))
                v = h[p, q]
                # If the third vector replaces one basis member, add the retained one.
                if a ^ b != p ^ q:
                    v ^= p if p in (a, b) else q
            env.append(v ^ base)
        out ^= read(u)
    return new, out


def compiler():
    rng = random.Random(2954)
    reductions = 0
    checked = 0
    for _ in range(600):
        n = 5
        gates = [tuple(rng.getrandbits(n+1+i) for _ in range(2)) for i in range(6)]
        u = (rng.getrandbits(11) | (1 << 11))
        delta = rng.randrange(1, 32)
        if not any(bit(a & delta) for g in gates for a in g):
            continue
        new, out = compile_pair(n, gates, u, 0, delta)
        counts = 0
        for x in range(32):
            v = x | (1 << n)
            w = v | (evaluate(n, new, x)[1] << (n+1))
            d = delta ^ ((evaluate(n, gates, x)[1] ^ evaluate(n, gates, x ^ delta)[1]) << (n+1))
            assert bit(w & out) == bit(d & u)
            counts += bit(w & out)
        if 0 < counts < 32:
            reductions += int(0 < len(new) < 2*len(gates))
            checked += 1
    print("actual nonconstant translated readouts, nonempty smaller DAGs", checked, reductions)


def bent_route():
    # Inputs x,y,u,v (B bits each), shared r and two independent tags.
    # The first d updates form a triangular permutation of the masked half.
    B, d = 4, 2
    n = 4*B+3
    a, b, r = 1 << (n-2), 1 << (n-1), 1 << (n-3)
    gates = []

    def mul(x, y):
        gates.append((x, y))
        return 1 << (n+len(gates))

    def channel(t, start):
        x = [mul(t, 1 << (start+i)) for i in range(B)]
        for i in range(d):
            x[i+2] ^= mul(x[i], x[i+1])
        u = 0
        for i in range(B):
            u ^= mul(x[i], (1 << (start+B+i)) ^ r)
        return u

    u, v = channel(a, 0), channel(b, 2*B)
    out = mul(u, b ^ (1 << n)) ^ mul(v, a ^ (1 << n)) ^ mul(u, v)
    assert len(gates) == 4*B+2*d+3

    def table(z):
        return [sign((permutation(j % (1 << B)) & (j >> B ^ z)))
                for j in range(1 << (2*B))]

    def permutation(x):
        for i in range(d):
            x ^= (int((x >> i & 3) == 3) << (i+2))
        return x

    assert sorted(map(permutation, range(16))) == list(range(16))
    for z in (0, 15):
        val = table(z)
        assert {abs(x) for x in walsh(val)} == {1 << B}
    clauses = Counter()
    for i in range(256):
        for j in range(256):
            z = (i ^ (j >> 2)) & 1
            x = i ^ (j << 8) ^ (r*z)
            answers = []
            for tag in (a, b, a ^ b):
                tr = evaluate(n, gates, x ^ tag)[1]
                answers.append(bit((tr << (n+1)) & out))
                if tag == a:
                    assert (tr >> (2*B+d)) & ((1 << (2*B+d))-1) == 0
                if tag == b:
                    assert (tr & ((1 << (2*B+d))-1)) == 0
            p, q, h = answers
            assert h == p*q and p*q-2*p*h-2*q*h+3*h+h*(1-h) == 0
            clauses[p, q] += 1
    assert len(clauses) == 4
    # Every affine subspace of F_2^4 with dimension >=1 and every linear probe.
    flats = {tuple(range(16))}
    for _ in range(3):
        sub = set()
        for V in flats:
            for a in range(1, 16):
                for c in range(2):
                    S = tuple(x for x in V if bit(a & x) == c)
                    if len(S) >= 2:
                        sub.add(S)
        flats.update(sub)
    f = [sign((x & 3) & (x >> 2)) for x in range(16)]
    for V in flats:
        assert max(abs(sum(f[x]*sign(a & x) for x in V)) for a in range(16)) <= 4
    # The bound is attained for all h from 0 to B for ordinary inner product.
    for h in range(B+1):
        assert sum(sign((x & y) >> h) for x in range(16) for y in range(16)) == 1 << (B+h)
    gamma = F(23210, 28371)
    assert gamma*F(21, 20) < 1 < gamma*(F(21, 20)+F(1, 4))
    assert gamma*F(6, 5) < 1
    print("tagged honest clause samples, affine flats, Walsh tests", dict(clauses),
          len(flats), 16*len(flats))


def odd_rows(n, rng):
    a = [0, 0]
    for i in range(2, n+1):
        v = rng.getrandbits(i-2) << 1
        a.append(v ^ (bit(v) ^ 1))
    return a


def core(n, rows, raw):
    w = raw & 3
    for i in range(2, n+1):
        b = (raw >> i & 1) ^ ((w >> (i-1) & 1)*bit(rows[i] & w))
        w ^= b << i
    return w >> n


def full(n, rows, d):
    active = [i for i in range(2, n+1) if i == n or (d >> i) & 1]
    R = (1 << n)-1-sum(1 << (i-1) for i in active)
    return 2*len(active) == n and rank(rows[i] & R for i in active) == len(active)


def dyck(n, h):
    m = n//2-h-1
    fixed = sum(1 << i for i in range(n-h, n))
    seen = 0
    for moves in it.combinations(range(h+2, n-h), m):
        if any(t-h-1 < 2*(i+1) for i, t in enumerate(moves)):
            continue
        seen += 1
        yield fixed | sum(1 << j for j in moves)
    assert seen*(m+1) == comb(2*m, m)


def certify_core():
    trials, forced = 0, 0
    for n in (4, 6):
        bank = [[v for v in range(1 << (i-1)) if bit(v)] for i in range(2, n+1)]
        for d in range(0, 1 << n, 4):
            if (d.bit_count()+1)*2 != n:
                continue
            # The first active B is odd and nonzero. Later rows project uniformly.
            prob, height = F(1), 1
            first = True
            for i in range(2, n+1):
                if i == n or (d >> i) & 1:
                    if height <= 0:
                        prob = F(0)
                        break
                    if not first:
                        prob *= 1-F(1, 1 << height)
                    height -= 1
                    first = False
                else:
                    height += 1
            count, good = 0, 0
            for seq in it.product(*bank):
                count += 1
                rows = [0, 0]+list(seq)
                if full(n, rows, d):
                    good += 1
                    # All four linear bits in positions 0,1 leave the norm intact.
                    for low in range(4):
                        v = sum(sign(core(n, rows, x))*sign((d | low) & x)
                                for x in range(1 << n))
                        assert abs(v) == 1 << (n//2)
            assert F(good, count) == prob
            trials += count
            forced += good
    print("odd triangular full-rank checks, successes", trials, forced)


def invertible(n, rng):
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        if rank(rows) == n:
            return rows


def get_example(n, m, q, seed):
    # Mapping omega -> L omega. Last q output rows have singleton x groups.
    rng = random.Random(seed)
    assert q <= 2*m-n
    for trial in range(200):
        rows = odd_rows(n, rng)
        f = [sign(core(n, rows, b)) for b in range(1 << n)]
        ft = walsh(f)
        scale = 1 << (n//2)
        assert all(v % scale == 0 for v in ft)
        good = [i for i in range(1 << n) if full(n, rows, i)]
        assert all(abs(ft[i]) == scale for i in good)
        assert all(any(f[v] != f[v ^ (1 << i)] for v in range(1 << n)) for i in range(n))
        if len(good) < 1 << (n-(5 if n == 10 else 7)):
            continue
        for _ in range(12):
            L = invertible(n, rng)
            vals = [apply(L, i) for i in range(1 << n)]
            code = [v + ((i >> 2) << n) for i, v in enumerate(vals)]
            if min(v.bit_count() for v in code[1:]) < (3 if n == 10 else 4):
                continue
            supp = [code[i] for i in range(1 << n) if ft[i]]
            delta = [x ^ supp[0] for x in supp]
            if rank(delta) < n or any(not any((x >> i) & 1 for x in delta)
                                      for i in range(2*n-2)):
                continue
            reps = [vals[i] & ((1 << (n-q))-1) for i in good
                    if vals[i] >> (n-q) == (1 << q)-1]
            if len(reps) < 1 << (n-q-(5 if n == 10 else 7)):
                continue
            return rows, f, ft, L, code, good, reps
    raise AssertionError("no coupled example")


def components(vectors, k):
    # Connected components of a binary linear code from reduced row echelon form.
    basis = {}
    for x in vectors:
        for i, row in sorted(basis.items()):
            if x >> i & 1:
                x ^= row
        if x:
            j = (x & -x).bit_length()-1
            for i, row in list(basis.items()):
                if row >> j & 1:
                    basis[i] ^= x
            basis[j] = x
    parts = [1 << i for i in range(k)]
    for row in basis.values():
        touch = sum(a for a in parts if a & row)
        parts = [a for a in parts if not a & row]+[touch]
    return len(parts)


def input_group(j, n, m):
    return j//2 if j < 2*(n-m) else j-(n-m)


def weight(x, n, m):
    return len({input_group(i, n, m) for i in range(n) if x >> i & 1})


def quotient(n, m, q, seed):
    rows, f, ft, L, code, good, reps = get_example(n, m, q, seed)
    low = (1 << (n-q))-1
    G = [0]*(1 << n)
    for i, v in enumerate(code):
        p = v % (1 << n)
        G[p] = (ft[i] // (1 << (n//2))) << (m-weight(p, n, m))
    # Column quotient in the original right coordinates (two bits missing).
    unit = {v % (1 << n): v >> n for v in code}
    K = span([unit[1 << j] for j in range(n-q, n)])
    columns = {min(unit[a] ^ k for k in K) for a in reps}
    assert 4*len(columns) >= len(reps)
    assert all(unit[a | (u << (n-q))] ^ unit[a] in K
               for a in reps for u in range(1 << q))
    counts = Counter()
    for i in good:
        counts[code[i] & low] += 1
    cancels = solids = 0
    for a in reps:
        row = [G[a | (u << (n-q))] for u in range(1 << q)]
        assert row[-1] and all(row[-1] and row[j] % (2*abs(row[-1])) == 0
                               for j in range(len(row)-1))
        assert all(walsh(row))
        assert sum(row)
        cancels += int(abs(sum(row)) < sum(map(abs, row)))
        solids += int(counts[a] > 1)
    assert min(cancels, solids) > 0
    # The spacing of each row is for all sign choices, not only characters.
    # Exhaust those signs for the eight-term quotient.
    if q == 3:
        for a in reps:
            v = [G[a | (t << (n-q))] for t in range(8)]
            assert all(sum(x*sign(w & (1 << i)) for i, x in enumerate(v))
                       for w in range(256))
    # Dyck patterns forcing odd, nonzero signed entries.
    hits = [sum(full(n, rows, d) for d in dyck(n, h)) for h in range(1, n//2)]
    cols = [v for i, v in enumerate(code) if ft[i]]
    pivots = [x ^ cols[0] for x in cols]
    assert components(pivots, 2*n-2) == 1
    if n == 10:
        # Every balanced split of the 18 non-flag coordinates.
        c = [code[1 << i] for i in range(n)]
        ct = transpose(c, 2*n-2)
        minimum = n
        for J in it.combinations(range(1, 2*n-2), n-2):
            u = set(J) | {0}
            d = rank(ct[i] for i in u) + rank(r for i, r in enumerate(ct) if i not in u) - n
            minimum = min(minimum, d)
        print("balanced splits, minimum rank sum minus dimension", comb(17, 8), minimum)
        print("witness n=10 rows B[2:] and L", rows[2:], L)
    print("quotient n,m,q support, full, distance, certified, multiple, cancelling, walk hits",
          n, m, q, len(cols), len(good), min(v.bit_count() for v in code[1:]),
          len(reps), solids, cancels, hits)
    return rows, L, f


def mask_program(n, m, rows, L):
    """C(t,a,x,y) with shift t. Left z_i=(x_j+t)y_i."""
    N, gates = n+m+2, []
    t, a, one = 1 << (N-2), 1 << (N-1), 1 << N

    def mul(u, v):
        gates.append((u, v))
        return 1 << (N+len(gates))

    for i in range(n):
        mul((1 << (n+input_group(i, n, m))) ^ t, 1 << i)
    w = [p << (N+1) for p in transpose(L, n)]
    for i in range(2, n+1):
        b = 0
        for j in range(i-1):
            if rows[i] >> j & 1:
                b ^= w[j]
        g = mul(w[i-1], b)
        if i < n:
            w[i] ^= g
    h = mul(t, a)
    mul(one ^ h, g)
    assert rank(r & (one-1) for gate in gates for r in gate) == N
    return gates


def faulty(N, gates, x, e):
    v = x | (1 << N)
    for i, (a, b) in enumerate(gates):
        p = (bit(a & v)*bit(b & v)) ^ ((e >> i) & 1)
        v ^= p << (N+1+i)
    return v >> (N+len(gates))


def signed_check():
    # Entire common-error experiment for s=9, N=9.
    n, m, N = 4, 3, 9
    rng = random.Random(29290)
    rows = odd_rows(n, rng)
    L = invertible(n, rng)
    gates = mask_program(n, m, rows, L)
    H = []
    for e in range(512):
        H.append(sum(sign(faulty(N, gates, v, e) ^ faulty(N, gates, v ^ 128, e))
                     for v in range(512)))
    G = walsh(H)
    f = [sign(core(n, rows, j)) for j in range(16)]
    ft = walsh(f)
    A, B = [], []
    for b in range(16):
        u, w = 0, 0
        for raw in range(128):
            y, x = raw & 15, raw >> 4
            z = sum(((x >> input_group(i, n, m)) & (y >> i) & 1) << i for i in range(n))
            c = f[b ^ apply(transpose(L, n), z)]
            u += c
            w += c*f[b ^ apply(transpose(L, n), z ^ y)]
        A.append(u)
        B.append(w)
    for e in range(512):
        b = apply(transpose(L, n), e & 15) ^ (((e >> 4) & 3) << 2)
        eg, eh = (e >> 6) & 1, (e >> 7) & 1
        assert H[e] == 2*(sign(eg)*A[b]+(128 if eh else B[b]))
    wa = walsh(A)
    wb = walsh(B)
    predicted = [0]*512
    for d in range(16):
        p = apply(L, d)
        i = p | ((d >> 2) << 4)
        assert wa[d]*(1 << weight(p, n, m)) == 128*ft[d]
        predicted[i | 64] = wa[d]*64
        predicted[i] = 32*(wb[d]+2048*(d == 0))
        predicted[i | 128] = 32*(wb[d]-2048*(d == 0))
    assert G == predicted and sum(G) == 512*H[0]
    # Actual affine cosets of masks, with arbitrary character weights.
    tests = 0
    for j in range(1, 9):
        for _ in range(32):
            V = span(invertible(9, rng)[:j])
            ortho = [x for x in range(512) if all(not bit(x & w) for w in V)]
            k, t = rng.randrange(512), rng.randrange(512)
            left = sum(sign(t & (k ^ v))*G[k ^ v] for v in V)
            right = len(V)*sum(H[t ^ e]*sign(k & e) for e in ortho)
            assert left == right
            tests += int(sum(G[k ^ v] != 0 for v in V) >= 2)
    assert tests > 0
    print("signed complete nonzeros, multiple-term coset identities", sum(x != 0 for x in G), tests)


def actual_coupled():
    n, m, N = 10, 8, 20
    rows, L, f = quotient(n, m, 3, 29016)
    gates = mask_program(n, m, rows, L)
    assert len(gates) == 21
    S = 0
    T = transpose(L, n)
    vals = [apply(T, z) for z in range(1024)]
    for x in range(256):
        a = sum(((x >> input_group(i, n, m)) & 1) << i for i in range(n))
        for y in range(1024):
            p, q = f[vals[a & y]], f[vals[(a & y) ^ y]]
            S += p*q + p
    assert abs(S) < 1 << 19 and F(S, 1 << 19) == F(33217, 65536)
    assert any(p != f[0] for p in f)
    Z = [0]*(1 << m)
    size = [0]*(1 << m)
    for z in range(1 << n):
        support = 0
        for i in range(n):
            if z >> i & 1:
                support |= 1 << input_group(i, n, m)
        Z[support] += f[vals[z]]
        size[support] += 1
    for j in range(m):
        for u in range(1 << m):
            if (u >> j) & 1:
                Z[u] += Z[u ^ (1 << j)]
                size[u] += size[u ^ (1 << j)]
    means = [F(t, v) for t, v in zip(Z, size)]
    assert sum(x*(1+y) for x, y in zip(means, reversed(means))) == F(S, 1 << n)
    rng = random.Random(29311)
    for _ in range(500):
        raw, e = rng.randrange(1 << N), rng.randrange(1 << 21)
        x, y = (raw >> n) & 255, raw & 1023
        t, a = (raw >> 18) & 1, raw >> 19
        z = sum((((x >> input_group(i, n, m)) ^ t) & (y >> i) & 1) << i for i in range(n))
        b = vals[z ^ (e & 1023)] ^ (((e >> n) & 255) << 2)
        u = core(n, rows, b) ^ (e >> 18 & 1)
        assert faulty(N, gates, raw, e) == (u*(1 ^ (a*t) ^ (e >> 19 & 1))) ^ (e >> 20)
    print("paired 21/20 clean mean", F(S, 1 << 19))
    quotient(16, 14, 6, 29015)


def bounds():
    # Generic large-n estimates used for binary distance and submatrix ranks.
    # H(1/16) < 3/8 by raising to the sixteenth power.
    assert 16**16 < (1 << 6)*15**15
    # Number of k-dimensional subspaces is at most 4 * 2^(k*(n-k)).
    for n in range(1, 60):
        v = F(1)
        for k in range(1, n+1):
            v *= F((1 << (n-k+1))-1, (1 << k)-1)
            assert v <= 4*(1 << (k*(n-k)))
    # Local gate tests used by the trusted compiler and the clause score.
    for A, B, Z, W in it.product(range(2), repeat=4):
        p = A*B - 2*A*Z - 2*B*Z + 3*Z + Z*W
        assert p >= A*B*W and (Z != A*B or p == A*B*W)
        assert A*B == (A+B-(A ^ B))//2
        assert 2*sign(A*B) == 1 + sign(A) + sign(B) - sign(A ^ B)
    assert 1-(F(23210, 28371)*F(21, 20)) > 0


def differences():
    # Bit 0 of affine-mask integers denotes the constant.
    def product(a, b):
        v = set()
        for i in range(a.bit_length()):
            if not (a >> i) & 1:
                continue
            for j in range(b.bit_length()):
                if (b >> j) & 1:
                    v ^= {tuple(sorted(t for t in (i, j) if t))}
        return v

    def solve(n, gates, out, delta):
        s = len(gates)
        X = range(1 << n)
        traces = [evaluate(n, gates, x)[1] for x in X]
        obs = [1 | (x << 1) | (traces[x] << (n+1)) for x in X]
        masks = {}
        leaves = []

        def scan(zeros, ones):
            def simplify(mask):
                return (mask & ~(zeros | ones)) ^ bit(mask & ones)

            def lin(mask):
                return simplify(((mask & ((1 << n)-1)) << 1)
                                | ((mask >> n) & 1) | ((mask >> (n+1)) << (n+1)))

            D = []
            def diff(mask):
                v = bit(mask & delta)
                for i, a in enumerate(D):
                    if mask >> (n+1+i) & 1:
                        v ^= a
                return v

            for A, B in gates:
                a, b = diff(A), diff(B)
                terms = product(a, lin(B)) ^ product(b, lin(A)) ^ product(a, b)
                c = 0
                for term in sorted(terms):
                    if len(term) == 2 and term[0] != term[1]:
                        u = 1 << term[0]
                        scan(zeros | u, ones)
                        scan(zeros, ones | u)
                        return
                    c ^= 1 << (term[0] if term else 0)
                D.append(c)
            leaves.append((zeros, ones, diff(out)))

        scan(0, 0)
        exact = 0
        for x, v in enumerate(obs):
            truth = bit(out & (delta ^ ((traces[x] ^ traces[x ^ delta]) << (n+1))))
            pred = [bit(v & z) for a, b, z in leaves if not v & a and (v & b) == b]
            assert pred == [truth]
            exact += 1-2*truth
        total = F(0)
        for a, b, z in leaves:
            bits = [1 << i for i in range(n+s+1) if (a | b) >> i & 1]
            for j in span(bits):
                if j ^ z not in masks:
                    masks[j ^ z] = sum(sign(v & (j ^ z)) for v in obs)
                total += F(sign(b & j)*masks[j ^ z], 1 << len(bits))
        assert total == exact
        return len(leaves), exact

    # One common pin even with a changed predecessor in every descendant.
    chain = [(1, 2)]+[(1 << 11 | (1 << i), 1 << (i+4)) for i in range(2, 6)]
    leaves, bias = solve(10, chain, 15 << 12, 1)
    assert (leaves, bias) == (2, 512)
    rng = random.Random(29396)
    nonconstant = branching = 0
    for _ in range(240):
        gates = [tuple(rng.getrandbits(6+i) for _ in range(2)) for i in range(5)]
        l, h = solve(5, gates, 1 << 10, rng.randrange(1, 32))
        if abs(h) < 32:
            nonconstant += 1
            branching += int(l > 1)
    assert branching
    print("trusted parity trees: nonconstant, genuinely branching", nonconstant, branching)

def layered():
    # Small replicas of the five kinds of product layers. At a cut after
    # compression/growth, test the actual bank on prefix-affine planes.
    rng = random.Random(29410)
    n = 8
    outputs = []
    for base, code_count, pats in ((5, 3, 1), (6, 4, 1), (9, 6, 2)):
        for trial in range(40):
            gates = []
            for i in range(base+1):
                gates.append(tuple(rng.getrandbits(n+1+i) for _ in range(2)))
            bank = [1 << i for i in range(n+1)]
            bank += [rng.getrandbits(n+base+2) for _ in range(2)]

            def draw():
                y = 0
                for row in bank:
                    if rng.getrandbits(1):
                        y ^= row
                return y

            for count in (code_count, pats):
                old = len(gates)
                for _ in range(count):
                    gates.append((draw(), draw()))
                bank.extend(1 << (n+1+i) for i in range(old, len(gates)))
            gates.append((draw(), draw()))
            gates.append((1 << (n+len(gates)), draw()))
            s = len(gates)
            tab = [evaluate(n, gates, x) for x in range(256)]
            if rank(mask & 255 for g in gates for mask in g) < 8:
                continue
            traces = [z for w, z in tab]
            if any(len({(v >> i) & 1 for v in traces}) == 1 for i in range(s)):
                continue
            prefix = [(v % (2 << base)) for v in traces]
            # Each plane is a genuine prefix-affine flat by its four-point sum.
            fields = []
            for u, v, w in plane_list(n):
                if prefix[0] ^ prefix[u] ^ prefix[v] ^ prefix[w]:
                    continue
                bank_end = base+1+code_count
                # Remove later suffix contributions from all suffix operands.
                W = [apply([a for g in gates[bank_end:] for a in g],
                           x | 256 | ((traces[x] % (1 << bank_end)) << 9))
                     for x in (0, u, v, w)]
                for h in (1, 2, 3):
                    d0, d1 = W[0] ^ W[h], W[1 if h != 1 else 2] ^ W[3 if h != 3 else 2]
                    assert {d0, d1} == {W[i] ^ W[i ^ h] for i in range(4)}
                    if d0 != d1:
                        fields.append((d0, d1))
            if fields and grids(n, traces) == 0:
                break
        else:
            raise AssertionError("no nonconstant bank systems")
        sizes, _ = corners(n, gates)
        mask = n+1+3
        parents = [i for i, g in enumerate(gates) if i >= 3 and max(g) < 1 << mask]
        dep = {((a | b) >> mask) for a, b in gates[3:]}
        pair_count = sum(1 << (i-3) in dep for i in parents)
        outputs.append((s, trial+1, sizes[-1], len(parents), pair_count, len(fields),
                        sum(0 in row for row in fields)))
    print("layered (s,trial,size,parents,pairs,nonconstant systems,feasible)", outputs)


def main():
    assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
    assert os.sched_getaffinity(0) == {6} and os.nice(0) >= 10
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1048576*1024
    bounds()
    grid_bound()
    density_check()
    dense_models()
    layered()
    nonanchor()
    pin_test()
    spectral()
    syntax_cheat()
    compiler()
    differences()
    bent_route()
    certify_core()
    signed_check()
    actual_coupled()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
