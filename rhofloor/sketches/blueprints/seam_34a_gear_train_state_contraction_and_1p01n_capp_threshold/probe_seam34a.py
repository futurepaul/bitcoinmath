if not __debug__: raise RuntimeError("checks require assertions")

import os
import resource
import sys
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(340134)
bits = (0, 1)


def cube(n):
    return range(1 << n)


def dot(x, y):
    return (x & y).bit_count() & 1


def sg(x):
    return 1 - 2 * x


def total(xs):
    y = 0
    for x in xs:
        y ^= x
    return y


def val(a, x):
    return dot(a, 2*x+1)


def lin(row, xs):
    ans = 0
    while row:
        p = row & -row
        ans ^= xs[p.bit_length()-1]
        row ^= p
    return ans


def echelon(rows):
    piv = {}
    for j, v in enumerate(rows):
        p = 1 << j
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v, p
                break
            w, q = piv[i]
            v ^= w
            p ^= q
    return piv


def coords(v, piv):
    p = 0
    while v:
        w, q = piv[v.bit_length()]
        v ^= w
        p ^= q
    return p


def basis(rows):
    return [v for v, _ in echelon(rows).values()]


def rank(rows):
    return len(echelon(rows))


def meet(P, S):
    # During reduction, track the part in S, including previous S rows.
    piv = {v.bit_length(): (v, 0) for v in basis(P)}
    out = []
    for v in S:
        u = v
        while v and v.bit_length() in piv:
            w, q = piv[v.bit_length()]
            v ^= w
            u ^= q
        if v:
            piv[v.bit_length()] = v, u
        else:
            out.append(u)
    assert len(out) == len(P)+len(S)-rank(P+S)
    return out


def scramble(n):
    T = [1 << (i+1) for i in range(n)]
    for _ in range(7*n if n >= 2 else 0):
        i, j = rng.sample(range(n), 2)
        T[i] ^= T[j]
    assert rank(T) == n
    return [1]+T


class Program:
    def __init__(self, n):
        self.n = n
        self.rows = []
        self.out = 0

    def mul(self, a, b):
        p = 2 << (self.n+len(self.rows))
        assert 0 <= a < p and 0 <= b < p
        self.rows.append((a, b))
        return p

    def bill(self, s, num=101, den=100):
        assert len(self.rows) == s and den*s <= self.n*num
        assert 0 <= self.out < 2 << (self.n+s)

    def run(self, x, noise=0):
        y = x
        for i, (a, b) in enumerate(self.rows):
            z = (val(a, y) & val(b, y)) ^ (noise >> i & 1)
            y |= z << (self.n+i)
        return val(self.out, y), y >> self.n

    def sites(self, shift=None):
        n, s = self.n, len(self.rows)
        copies = 1 if shift is None else 2
        def rebase(v, j):
            low = v % (2 << n)
            return (low ^ dot(low >> 1, shift if j else 0)
                    ^ ((v ^ low) << (j*s)))
        sites = []
        for i, (a, b) in enumerate(self.rows):
            sites.append([rebase(v, j) for j in range(copies)
                          for v in (a, b, 2 << (n+i))])
        sites.append([total(rebase(self.out, j) for j in range(copies))])
        return n+s*copies, sites

    def mean(self, shift=None):
        def point(x):
            return self.run(x)[0] ^ (0 if shift is None else self.run(x ^ shift)[0])
        return F(sum(map(point, cube(self.n))), 1 << self.n)


def trellis(N, sites):
    # Homogeneous labels, translated only in the local table.
    rows = [[a >> 1 for a in site] for site in sites]
    suf = [[]]
    for r in reversed(rows):
        suf.append(basis(r+suf[-1]))
    P, I, states, width = [], [], {0: 1}, 0
    for site, r in zip(sites, rows):
        suf.pop()
        P = basis(P+r)
        J = meet(P, suf[-1])
        width = max(width, len(J))
        B = I[:]
        for a in r:
            if rank(B+[a]) > len(B):
                B.append(a)
        piv = echelon(B)
        U = [coords(v, piv) for v in r]
        V = [coords(v, piv) for v in J]
        nxt = {}
        for h, count in states.items():
            for y in cube(len(B)-len(I)):
                word = h | (y << len(I))
                z = [dot(a, word) ^ (b & 1) for a, b in zip(U, site)]
                if len(z) > 1 and any(z[i]*z[i+1] != z[i+2] for i in range(0, len(z), 3)):
                    continue
                j = sum(dot(a, word) << i for i, a in enumerate(V))
                nxt[j] = nxt.get(j, 0) + count*(sg(z[0]) if len(z) == 1 else 1)
        I, states = J, nxt
    assert not I
    return states.get(0, 0) << (N-len(P)), width


def check_trellis():
    rich = 0
    for n in range(2, 9):
        for _ in range(7):
            c = Program(n)
            for i in range(n):
                c.mul(*(rng.randrange(2 << (n+i)) for _ in bits))
            c.out = rng.randrange(2 << (2*n))
            c.bill(n)
            for shift in (None, rng.randrange(1, 1 << n)):
                N, sites = c.sites(shift)
                ans, width = trellis(N, sites)
                expected = c.mean(shift)
                assert ans == (1-2*expected)*(1 << n)
                T = scramble(N)
                assert (ans, width) == trellis(N, [[lin(v, T) for v in z] for z in sites])
                rich += expected not in (0, 1, F(1, 2))
    assert rich > 10
    # Full 33A path lengths at m=6. Keep t as a raw coordinate.
    m = 6
    n = 100*m
    c = Program(n)
    t, h, u, v, w, *other = [2 << i for i in range(n)]
    X, Y, R = other[:m], other[m:2*m], other[2*m:]
    A = [x ^ y for x, y in zip(X, Y)]
    path = A[:5]+X+R
    P = path[:99*m//2], path[99*m//2:]
    def common(p):
        return total(c.mul(a ^ t, b) for a, b in zip(p, p[1:])) ^ c.mul(t, total(p[1:]))
    a, b = common(P[0]) ^ total(P[1]), common(P[1]) ^ total(P[0][5:])
    H = a ^ c.mul(h, a ^ b)
    y = [a ^ t for a in A]
    p, q = y[0] ^ y[1], c.mul(y[0], y[1])
    for i in y[2:-1]:
        p, q = p ^ c.mul(i, 1 ^ q), q ^ c.mul(i, p ^ q)
    T = 1 ^ p ^ q ^ c.mul(y[-1], 1 ^ p)
    c.out = H ^ c.mul(c.mul(u ^ t, v ^ w ^ c.mul(v, w)), T)
    c.bill(101*m)
    sign, width = trellis(*c.sites(1))
    assert F(1, 2)-F(sign, 2 << n) == F(33, 128) and 3 < width < 24
    print("trellis", rich, "33A paired width", width)
    # A pure chain, dependent ANDs, and a nondecaying affine update.
    a = Program(10)
    z = 2
    for i in range(1, 10):
        z = a.mul(z, 2 << i)
    a.out = z
    a.bill(9)
    assert a.mean() == F(1, 1024) < F(1, 6)
    b = Program(10)
    z = 2
    for _ in range(9):
        z = b.mul(z, 2)
    b.out = z
    b.bill(9)
    assert b.mean() == F(1, 2) > F(1, 6)
    d = Program(10)
    z = 2
    for i in range(4):
        z = (4 << (2*i+1)) ^ d.mul(z, 4 << (2*i))
    d.out = z
    d.bill(4)
    assert d.mean() == F(1, 2) and 2*F(1, 16) <= F(1, 6) < 3*F(1, 16)


def matmul(A, B):
    h = len(A)//2
    if not h:
        return [[A[0][0]*B[0][0]]]
    def split(M):
        return [[row[j:j+h] for row in M[i:i+h]] for i in (0, h) for j in (0, h)]
    def add(M, N, sign=1):
        return [[a+sign*b for a, b in zip(r, s)] for r, s in zip(M, N)]
    a, b, c, d = split(A)
    e, f, g, h0 = split(B)
    m = matmul(add(a, d), add(e, h0))
    n = matmul(add(c, d), e)
    p = matmul(a, add(f, h0, -1))
    q = matmul(d, add(g, e, -1))
    r = matmul(add(a, b), h0)
    s = matmul(add(c, a, -1), add(e, f))
    t = matmul(add(b, d, -1), add(g, h0))
    left, right = add(add(add(m, q), r, -1), t), add(p, r)
    down, last = add(n, q), add(add(add(m, n, -1), p), s)
    return [x+y for x, y in zip(left+down, right+last)]


def triangle(k, blocks, a):
    dirs = []
    for group in blocks:
        assert len(dirs)+a+sum(len(args) for args, _ in group) <= k
        U = [q >> 1 for args, _ in group for q in args]
        old = len(dirs)
        for x in cube(k):
            if len(dirs) == old+a:
                break
            if not any(dot(x, u) for u in U) and rank(dirs+[x]) > len(dirs):
                dirs.append(x)
        assert len(dirs) == old+a
    for i in range(k):
        if rank(dirs+[1 << i]) > len(dirs):
            dirs.append(1 << i)
    assert len(dirs) == k
    # One arbitrary quadratic phase, distributed across edges after basis change.
    def phase(x):
        return sg(dot(x, x >> 1) ^ (x & 1))
    def weight(x, group):
        w = 1
        for args, tab in group:
            w *= tab[sum(val(u, x) << i for i, u in enumerate(args))]
        return w
    axes = [[lin(x, dirs[i*a:(i+1)*a]) for x in cube(a)] for i in range(3)]
    acc = 0
    for e in cube(k-3*a):
        b = lin(e, dirs[3*a:])
        def pair(i, x, y):
            return (weight(b ^ x ^ y, blocks[i])*phase(b ^ x ^ y)*phase(b ^ x)
                    * (phase(b) if i == 0 else 1))
        M = [[[pair(i, x, y) for y in axes[(i+2) % 3]]
              for x in axes[(i+1) % 3]] for i in range(3)]
        T = matmul(M[0], M[1])
        acc += sum(z*M[2][j][i] for i, row in enumerate(T) for j, z in enumerate(row))
    direct = sum(phase(x)*weight(x, sum(blocks, [])) for x in cube(k))
    assert direct == acc
    return acc


def dualcheck(k, triples, read):
    def signed(x):
        return sg(val(read, x))*all(val(z, x) == val(a, x)*val(b, x) for z, a, b in triples)
    direct = sum(map(signed, cube(k)))
    acc = 0
    for l in product((0, 1, 3, 5, 7), repeat=len(triples)):
        w, form = 1, read
        for f, t in zip(l, triples):
            w *= 2 if not f else sg(f == 7)
            form ^= lin(f, t)
        if form < 2:
            acc += sg(form)*w
    assert acc*(1 << k) == direct*(4**len(triples))
    return direct


def check_fast():
    seen = []
    for arity, k, a in ((1, 10, 2), (2, 11, 2), (1, 11, 3), (2, 8, 1)):
        for trial in range(4):
            blocks = []
            for i in range(3):
                v = (k-(i+1)*a)//arity
                tab = (2+trial % 2, 1) if arity == 1 else (3, 1, 1, -1)
                blocks.append([([rng.randrange(2 << k) for _ in range(arity)], tab)
                               for _ in range(v)])
            seen.append(triangle(k, blocks, a))
    assert min(seen) < 0 < max(seen)
    for j, y in product((2, 3), cube(5)):
        d = y.bit_count()
        b, p = y & 1, d % 2
        q = (d+p)*(d+p-1)//2 % 2
        term = (j if p else 1)*((j**3+j)+(j-j**3)*sg(q))//2
        assert j**(5-d) == term+(j**4-1)*(y in (0, 31))*sg(b)*(1 if b else j)
    for l, a, b in product(bits, repeat=3):
        assert sum(sg(l*x*y ^ a*x ^ b*y) for x, y in product(bits, repeat=2)) == (
            2*sg(a*b) if l else 4*(a == b == 0))
    for a, b in product(bits, repeat=2):
        assert sum(sg(x*y ^ a*x ^ b*y) for x, y in product(bits, repeat=2)) == 2*sg(a*b)
        assert sum(sg(a*x ^ b*y) for x, y in product(bits, repeat=2) if not x*y) == (3,1,1,-1)[a+2*b]
        f = ((2,0),(1,1))
        assert sum(f[x][y]*sg(a*x ^ b*y) for x, y in product(bits, repeat=2)) == 2*f[b][a]
    counts = set()
    for _ in range(60):
        t = [[rng.randrange(128) for _ in range(3)] for _ in range(4)]
        counts.add(dualcheck(6, t, rng.randrange(128)))
    assert min(counts) < 0 < max(counts) and 0 in counts
    print("triangle sums", len(seen), "cyclic range", min(counts), max(counts))


def upper(u, e):
    # u > 2^e by clearing the exponent denominator.
    j, k = e.numerator, e.denominator
    assert (u.numerator**k << max(0, -j)) > (u.denominator**k << max(0, j))


def constants():
    a, b, x, v = [F(z, 20000) for z in (11528, 3281, 8433, 4508)]
    p, c, d = F(2777, 4000), F(96, 1000), F(317, 800)
    assert 7**125 < 2**351 and 3**200 < 2**317
    j = (d-c/3)/(1-c)
    assert j > F(1, 3) and a < 1-c and d <= a*j+b
    A, X, P = [F(z, 10**9) for z in (670635148, 746570289, 618030525)]
    for u, e in ((A,-a), (X,-x), (P,-p)):
        upper(u, e)
    assert P+P**2 < 1 and (A+A*A)**20000 < 2**3281
    assert (X+X**2*A)**20000 < 2**3281
    t = (2-4*c/3)/(1-c+p)
    assert 0 < t < F(4, 3) and v < p and p*t <= v*t+1-2*v
    D, gc = F(1599,1000), F(18193,20000)
    assert max(a+b+x*(2-D), v*D+1-2*v) < gc
    gs = (a+b+x)/(1+x)
    assert gs == F(23242,28433) and gs*1223 < 1000 < F(23210,28371)*1223
    assert gs*1224 > 1000
    phi = F(161804,100000)
    assert 1+1/phi < phi and phi**4000 < 2**2777
    theta, nu, mu = F(812,10000), F(14703,10000), F(1,160)
    r, Y = F(21,10), F(4106127,10**7)
    upper(Y, -2*r*(1-p))
    assert (1+Y)**10000 < 2**4964
    assert 1-F(4964,10000) >= 2*theta*(1+r) and nu >= 1+r*p/(1+r)
    delta = 1-gc
    B, Z, T = [F(z,10**7) for z in (10107667,9400439,9960569)]
    for u, e, h in ((B, (1+nu)*mu, 309), (Z, -delta+(delta+theta+theta*delta)*mu, -1784),
                    (T, -(1-theta)*mu, -114)):
        assert e < F(h,20000)
        upper(u, F(h,20000))
    assert B*(1+Z) < 2 and 2*B+B**2*(T+Z) < 4 and mu*(1+theta) < 1
    gp = 1-mu*theta
    assert gp == F(399797,400000) and gp*10005077 < 10**7 < gp*10005078
    assert gp*101 > 100 and gp < F(999699348429,10**12)
    assert F(4*13880,100000+4*13880) < F(357,1000)
    print("single cyclic paired", gs, gc, gp)


def packing(cols, live):
    parts = [set(), set()]
    def indep(I):
        return rank(cols[i] for i in I) == len(I)
    moves = 0
    while True:
        Q = list(live-parts[0]-parts[1])
        paths = {i: [] for i in Q}
        done = False
        for i in Q:
            for j, I in enumerate(parts):
                if i in I:
                    continue
                if indep(I | {i}):
                    for u, v, k in paths[i]:
                        parts[k].remove(v)
                        parts[k].add(u)
                        moves += 1
                    I.add(i)
                    done = True
                    break
                for v in sorted(I):
                    if v not in paths and indep((I-{v}) | {i}):
                        paths[v] = paths[i]+[(i, v, j)]
                        Q.append(v)
            if done:
                break
        assert not parts[0] & parts[1] and all(indep(I) for I in parts)
        if not done:
            K = set(Q)
            D = len(K)-2*rank(cols[i] for i in K)
            assert D == len(live)-sum(map(len, parts))
            return K, D, moves, parts


def transpose(rows, m):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(rows)) for i in range(m)]


def image(rows, x):
    return sum(dot(r, x) << i for i, r in enumerate(rows))


def reverse(E, R, c, A, a, h):
    u = v = 0
    m = len(A)
    for i in reversed(range(m)):
        l = ((c[0] ^ lin(a ^ h, R) ^ lin(u, E)) >> i) & 1
        j = ((c[1] ^ lin(h, R) ^ lin(v, E)) >> i) & 1
        u |= (A[i]*l) << i
        v |= ((1 ^ A[i])*j) << i
    return u, v


def erased(E, R, c, A, B, beta, Y, w, K):
    m = len(E)
    cols = transpose(E+R, m)
    piv = echelon([cols[i] if i in K else 0 for i in range(m)])
    G = [v for v, _ in piv.values()]
    piv = echelon(G)
    H = [coords(cols[i], piv) if i in K else 0 for i in range(m)]
    Hmap = transpose(H, len(G))
    acc = num = 0
    other = sorted(set(range(m))-K)
    for h, q in product(cube(len(G)), cube(len(other))):
        dl = lin(q, [1 << i for i in other])
        offset = image(E+R, dl) ^ lin(h, G)
        if offset >> m != w:
            continue
        num += 1
        flips = offset ^ beta
        for y in cube(len(G)):
            ez = lin(y, G)
            z = 0
            ok = True
            for i, (a, b) in enumerate(zip(A, B)):
                u = b ^ dot(E[i], z) ^ ((ez >> i) & 1)
                d = u ^ ((flips >> i & 1)*(1 ^ a))
                if i not in K:
                    ok &= d == (dl >> i & 1)
                    z |= (a*d) << i
            if not ok or (image(R, z) ^ (ez >> m)) != Y:
                continue
            zk = dk = 0
            for i in K:
                u = B[i] ^ dot(E[i], z) ^ (ez >> i & 1)
                d = u ^ ((flips >> i & 1)*(1 ^ A[i]))
                zk |= (A[i]*u) << i
                dk |= d << i
            if image(Hmap, dk) != h:
                continue
            phase = dot(c[0], z ^ zk) ^ dot(c[1], z ^ zk ^ dl ^ dk)
            acc += sum(sg(phase ^ dot(a, image(Hmap, zk) ^ y)) for a in cube(len(G)))
    assert num == 1 << (len(other)+len(G)-len(R))
    return F(acc, 1 << len(G))


def check_erasure():
    paths = cover = save = both = nz = empty = 0
    for count in range(180):
        m = 5+count % 2
        E = [rng.randrange(1 << i) for i in range(m)]
        if count % 5 == 0:
            E = [0]+[1]*(m-1)
        if count % 5 == 1:
            E = [0]+[1 << i for i in range(m-1)]
        R = basis(rng.randrange(1 << m) for _ in range(count % 3))
        f = len(R)
        cols = transpose(E+R, m)
        live = {i for i in range(m) if E[i]}
        K, D, moves, parts = packing(cols, live)
        paths += moves
        cover += D == 0
        save += D > 0
        both += D > 0 and bool(R)
        assert D == max(y.bit_count()-2*rank(cols[i] for i in live if y >> i & 1)
                        for y in cube(m) if y & sum(1 << i for i in live) == y)
        c = [rng.randrange(1 << m) for _ in bits]
        beta = rng.randrange(1 << m)
        A, B = [[rng.randrange(2) for _ in range(m)] for _ in bits]
        z = [0, 0]
        for k in bits:
            for i in range(m):
                z[k] |= ((A[i] ^ k)*(B[i] ^ (k*(beta >> i & 1)) ^ dot(E[i], z[k]))) << i
        Y = image(R, z[0])
        w = image(R, z[0] ^ z[1]) ^ (1 if count % 4 == 0 and f else 0)
        target = sg(dot(c[0], z[0]) ^ dot(c[1], z[1]))*(w == image(R, z[0] ^ z[1]))
        assert erased(E, R, c, A, B, beta, Y, w, K) == target
        nz += bool(target)
        empty += not target
        acc = 0
        mask = sum(1 << i for i in live)
        for a, h in product(cube(f), repeat=2):
            u, v = reverse(E, R, c, A, a, h)
            acc += sg(dot(a, Y) ^ dot(h, w) ^ dot(v, beta) ^ lin(u ^ v, B))
        assert F(acc, 4**f) == target
        L = len(live)
        for a in cube(f):
            feasible = set()
            for word, h in product(cube(L), cube(f)):
                av = [0]*m
                for i, j in enumerate(sorted(live)):
                    av[j] = word >> i & 1
                u, v = reverse(E, R, c, av, a, h)
                feasible.add((u ^ v) & mask)
            g = rank(r & mask for r in R)
            phi = F(161804,100000)
            def zeros(p):
                t = c[0] ^ c[1] ^ lin(a, R) ^ lin(p, E)
                return L-(mask & t).bit_count()
            assert sum((2/phi)**zeros(p) for p in feasible) <= (1 << L)*phi**g
        for J in parts:
            assert rank(cols[i] for i in J) == len(J)
    for _ in range(200):
        _, _, moves, _ = packing([rng.randrange(16) for _ in range(8)], set(range(8)))
        paths += moves
    assert min(paths, cover, save, both, nz, empty) > 0
    print("packing", paths, cover, save, both, "signed", nz, empty)


def histories(P, Q, alpha, beta):
    # Tables of formal words are small here. A question splits iff it is fresh.
    leaves = []
    def visit(i, ds, f, u, b):
        assert len(ds) == 1 << (i-f-u)
        if i == len(P):
            leaves.append((ds, f, u, b))
            return
        a = {d: dot(P[i], d) ^ alpha[i] for d in ds}
        v = {d: dot(Q[i], d) ^ beta[i] for d in ds}
        for A in (a, v, {d: a[d] ^ v[d] for d in ds}):
            if len(set(A.values())) == 1:
                if A is v:
                    v = a
                a = A
                break
        for j in set(a.values()):
            I = [d for d in ds if a[d] == j]
            f1 = f+(len(I) < len(ds))
            if j:
                visit(i+1, I+[d | (1 << i) for d in I], f1, u,
                      b+(len({v[d] for d in I}) == 1))
                continue
            for k in {v[d] for d in I}:
                J = [d for d in I if v[d] == k]
                visit(i+1, J+([d | (1 << i) for d in J] if k else []),
                      f1+(len(J) < len(I)), u+1-k, b+k)
    visit(0, [0], 0, 0, 0)
    return leaves


def check_histories():
    fresh = inactive = total_leaves = 0
    for _ in range(70):
        m = n = 6
        c = Program(n)
        for i in range(m):
            c.mul(*(rng.randrange(2 << (n+i)) for _ in bits))
        c.out = rng.randrange(2 << (n+m))
        c.bill(m)
        delta = rng.randrange(1, 1 << n)
        P, Q = [[row[j] >> (n+1) for row in c.rows] for j in bits]
        a, b = [[dot(row[j] >> 1, delta) for row in c.rows] for j in bits]
        leaves = histories(P, Q, a, b)
        assert sum(F(1, 1 << f) for _, f, _, _ in leaves) == 1
        mass = F(0)
        valid = set()
        for ds, f, u, y in leaves:
            total_leaves += 1
            fresh += f
            inactive += u
            assert len(ds) == 1 << (m-f-u) and y <= m-u
            mass += F(10107667,20000000)**f*F(9400439,10**7)**u*F(9960569,10**7)**y
            assert valid.isdisjoint(ds)
            valid.update(ds)
        assert mass <= 1
        for x in cube(n):
            z, z1 = c.run(x)[1], c.run(x ^ delta)[1]
            assert z ^ z1 in valid
        for d in cube(m):
            assert (d in valid) == all(dot(P[i], d) ^ a[i] or dot(Q[i], d) ^ b[i]
                                       or not (d >> i & 1) for i in range(m))
    for x, y, a, b in product(bits, repeat=4):
        d = x*y ^ (x ^ a)*(y ^ b)
        assert d == (a*y ^ b*x ^ a*b)
        if a or b:
            assert x*y == d*(x if a else y)
        assert x*y == (x ^ y ^ 1)*y
    assert fresh and inactive and total_leaves > 70
    print("histories", total_leaves, fresh, inactive)


def crystal(n, m, late):
    # t at raw bit 0. The scaled small versions can replace each cubic sum
    # by a single mask (m=0), retaining the final three-bit conjunction.
    c = Program(n)
    s = n*101//100
    L = s-6*m-2
    assert L % 2 == 0
    P = L//2
    cut = P//2
    assert 1 <= late < P-cut
    H = []
    common = 0
    def random_raw():
        return rng.randrange(1 << (n+1)) & ~2
    def dense(forms):
        return lin(rng.randrange(1 << len(forms)), forms)
    for j in range(P):
        fixed = H[:P-late]
        if j < cut:
            A, B = dense(fixed), dense(H)
        elif j == cut:
            A = B = total(H)
        else:
            A = H[cut] ^ dense(fixed[:cut]+fixed[cut+1:])
            B = H[cut] ^ dense(H[:cut]+H[cut+1:])
        z = c.mul(A ^ random_raw(), dense(fixed) ^ random_raw())
        control = (2 if j >= P-late else dense(H)) ^ random_raw()
        w = c.mul(control, B ^ random_raw())
        H.append(z ^ w)
        common ^= z
    def mask():
        return dense(H) ^ rng.randrange(2)
    def read():
        return mask() ^ total(c.mul(c.mul(mask(), mask()), mask()) for _ in range(m))
    a, b, d = read(), read(), read()
    last = c.mul(c.mul(a, b), d)
    c.out = common ^ random_raw() ^ last
    c.bill(s)
    return c, P, cut


def compile_pair(c):
    d = Program(c.n-1)
    maps = [[1, side]+[2 << j for j in range(c.n-1)] for side in bits]
    for i, (a, b) in enumerate(c.rows):
        A, B = [(lin(a, M), lin(b, M)) for M in maps]
        v = d.mul(*A)
        w = v if A == B else d.mul(*B)
        maps[0].append(v)
        maps[1].append(w)
    d.out = total(lin(c.out, M) for M in maps)
    d.bill(len(d.rows), 2*len(c.rows), d.n)
    return d


def check_crystal():
    rng.seed(3401)
    n, m, late = 16, 0, 2
    c, P, cut = crystal(n, m, late)
    d = compile_pair(c)
    assert len(d.rows) <= 2*len(c.rows)-2*P+late
    hits = 0
    for x in cube(n-1):
        a = c.run(x*2)[0] ^ c.run(x*2+1)[0]
        assert a == d.run(x)[0]
        hits += a
    assert F(1, 6) < F(hits, 1 << (n-1)) < F(1, 3)
    for _ in range(50):
        x, y = rng.randrange(1 << n), rng.randrange(1 << len(c.rows))
        out = c.run(x, y)[0]
        for i in range(P):
            assert c.run(x, y ^ (3 << (2*i)))[0] != out
    # Full pair spectrum at one seed on a tiny two-pair circuit.
    tiny = Program(6)
    z, w = tiny.mul(4, 8), tiny.mul(2 ^ 4, 16)
    z2, w2 = tiny.mul(32, 64), tiny.mul(2 ^ 8, z ^ w)
    tiny.out = z ^ z2 ^ tiny.mul(z ^ w, z2 ^ w2)
    tiny.bill(5)
    vec = [sg(tiny.run(52, u & 31)[0] ^ tiny.run(53, u >> 5)[0]) for u in cube(10)]
    nonzero = [i for i in cube(10) if sum(z*sg(dot(i, j)) for j, z in enumerate(vec))]
    assert nonzero and min(i.bit_count() for i in nonzero) >= 4
    assert all(all(dot(i, 3 << j) for j in (0, 2, 5, 7)) for i in nonzero)
    n, m, late = 1200, 1, 251
    c, P, cut = crystal(n, m, late)
    d = compile_pair(c)
    assert len(d.rows) <= 2*len(c.rows)-2*P+late
    assert len(d.rows) == 1471
    last = P-late
    chain = 1
    for i in range(last+1, P):
        if c.rows[2*i+1][1] >> (n+2+2*last) & 1:
            chain += 1
            last = i
    assert chain*3 >= late
    raw = (2 << n)-4
    for bank in (c.rows[:2*cut], c.rows[2*cut+2:2*P]):
        assert rank((r & raw) for pair in bank for r in pair) == n-1
    for j in range(2*cut, 2*cut+2):
        assert any(v >> (n+1) == (1 << (2*cut))-1 for v in c.rows[j])
    bridge = 3 << (n+1+2*cut)
    assert all((a | b) & bridge == bridge for a, b in c.rows[2*cut+2:2*P])
    both = [0]*4
    changes = [0, 0]
    top = len(c.rows)-1
    for _ in range(384):
        x = rng.randrange(1 << (n-1))
        a, u = c.run(2*x)
        b, v = c.run(2*x+1)
        both[(u >> top)+2*(v >> top)] += 1
        changes[0] += a
        changes[1] += b
        assert a ^ b == d.run(x)[0]
        assert (u ^ v) & sum(1 << (2*i) for i in range(P)) == 0
        i = rng.randrange(P)
        e = rng.randrange(1 << len(c.rows))
        assert c.run(2*x, e)[0] != c.run(2*x, e ^ (3 << (2*i)))[0]
    assert min(both) > 0 and min(changes) > 130 and max(changes) < 255
    for n in (60000, 120000, 600000):
        m, late, L = n//3000, 211*n//1000, 1008*n//1000-2
        assert L+6*m+2 == n*101//100 and not L % 2 and late < L//4-2
        g = L+late+12*m+4
        assert g == n*1223//1000+2
        assert F(23242,28433)*g < n-1 < F(23210,28371)*g
    print("crystal", hits, "of", 1 << 15, "Walsh support", len(nonzero),
          "scaled", len(c.rows), len(d.rows), both, changes)


def check_depth():
    for _ in range(50):
        m, n = 4, 8
        c = Program(n)
        for i in range(m):
            c.mul(*(rng.randrange(2 << n) for _ in bits))
        for i in range(3):
            c.mul(*(rng.randrange(2 << (n+m)) for _ in bits))
        c.out = rng.randrange(2 << (n+7))
        c.bill(7)
        delta = rng.randrange(1, 1 << n)
        groups = {}
        for x in cube(n):
            a, z = c.run(x)
            b, w = c.run(x ^ delta)
            key = tuple(dot(r >> 1, delta ^ ((z ^ w) << n)) for row in c.rows[m:] for r in row)
            groups.setdefault(key, []).append((x, a ^ b))
        assert len(groups) <= 1 << min(m, 6)
        for g in groups.values():
            B = basis(x ^ g[0][0] for x, _ in g)
            assert 1 << len(B) == len(g)
            D = dict(g)
            coef = [D[g[0][0] ^ lin(x, B)] for x in cube(len(B))]
            for i in range(len(B)):
                for j in cube(len(B)):
                    if j >> i & 1:
                        coef[j] ^= coef[j ^ (1 << i)]
            assert all(j.bit_count() <= 2 for j, z in enumerate(coef) if z)


def check_block():
    z = F(941,1000)
    assert z**20000 * 2**1807 > 1
    def moment(rows, offsets):
        def go(i, d):
            if i == len(rows):
                return F(1)
            a, b = rows[i]
            if (dot(a, d)+2*dot(b, d)) ^ offsets[i]:
                return (go(i+1, d)+go(i+1, d | (1 << i)))/2
            return z*go(i+1, d)
        return go(0, 0)
    def worst(rows):
        return max(moment(rows, c) for c in product(range(4), repeat=len(rows)))
    good = [(0,0),(0,0),(1,2),(2,4)]
    assert worst([(0,0)]*4) == 1 and worst(good) < 1
    # 33A high moment arithmetic and 32A actual asymptotic parameter list.
    rho = F(1971,2000)
    assert 4*((3+z)/(4*rho))**10000 < 1 and rho**1000*2**21 < 1
    n, k = 10**6, 80
    M, J = n//50000, n//(5000*k)
    L = 101*n//100-6*M-4-J*k
    q = L-n//2-1-n//1000
    assert q == 508715 and L+6*M+4+J*k == 101*n//100
    assert F(101,100)*n-F(21,1000)*q < F(9994,10000)*n
    print("block max", worst(good))


def network(n, gates, delta):
    # Entries identify the outgoing port (or a leaf) and two incoming ports.
    s = len(gates)
    incoming = [[] for _ in range(n+s)]
    for j, (a, b, _) in enumerate(gates):
        incoming[a].append(2*j)
        incoming[b].append(2*j+1)
    sites = []
    next_edge = 2*s
    copies = 0
    for j, children in enumerate(incoming):
        slots = children[:]
        if j != n+s-1:
            assert slots
        while len(slots) > 1:
            sites.append(("copy", (slots.pop(), slots.pop(), next_edge), 0))
            slots.append(next_edge)
            copies += 1
            next_edge += 1
        if j < n:
            sites.append(("raw", tuple(slots), delta >> j & 1))
        else:
            i = j-n
            sites.append(("gate", (2*i, 2*i+1, *slots), gates[i][2]))
    assert copies == s+1-n
    assert 2*(next_edge-len(sites)) == 2*(s-n)
    def weight(t, x, k):
        if t == "raw":
            return int((x[0] % 2 ^ x[0] >> 1) == k)
        if t == "copy":
            return int(x[0] == x[1] == x[2])
        a, b = x[:2]
        v = sum((k >> ((a >> i & 1)+2*(b >> i & 1)) & 1) << i for i in bits)
        return int(x[2] == v) if len(x) == 3 else sg(v in (1,2))
    # Test the sweep at a small greedy order, independent of the asymptotic layout.
    cut, table = (), {(): 1}
    while sites:
        t, edges, k = min(sites, key=lambda r: len(set(cut) ^ set(r[1])))
        sites.remove((t, edges, k))
        nxt = tuple(sorted(set(cut) ^ set(edges)))
        result = {}
        for labels, mass in table.items():
            L = dict(zip(cut, labels))
            extra = [e for e in edges if e not in L]
            for new in product(range(4), repeat=len(extra)):
                L.update(zip(extra, new))
                h = weight(t, [L[e] for e in edges], k)
                if h:
                    key = tuple(L[e] for e in nxt)
                    result[key] = result.get(key, 0)+mass*h
        cut, table = nxt, result
    assert not cut
    def run(x):
        V = [x >> i & 1 for i in range(n)]
        for a, b, f in gates:
            V.append(f >> (V[a]+2*V[b]) & 1)
        return V[-1]
    expect = sum(sg(run(x) ^ run(x ^ delta)) for x in cube(n))
    assert table.get((), 0) == expect
    return expect


def check_total():
    signs = set()
    for n in range(2, 6):
        for _ in range(14):
            gates = []
            for i in range(n+1):
                j = n+i
                b = i+1 if i < n-1 else rng.randrange(j)
                gates.append((j-1 if i else 0, b, rng.randrange(16)))
            signs.add(network(n, gates, rng.randrange(1 << n)))
    assert min(signs) < 0 < max(signs) and 0 in signs
    for u, v, w in product(bits, repeat=3):
        def penalty(z):
            return u*v-2*u*z-2*v*z+3*z+z*w
        assert min(map(penalty, bits)) == penalty(u*v) == u*v*w
        assert (u+v-(u ^ v)) == 2*u*v
    print("total-gate sweep", min(signs), max(signs))


def check_B():
    # A finite B-shaped pair, without the asymptotic bank promises.
    c = Program(19)
    t = 2
    raw = lambda: rng.randrange(1 << 20) & ~2
    V = [raw(), raw()]
    Z = [c.mul(raw() ^ t, y) for y in V]
    G = c.mul(raw() ^ t, raw() ^ total(Z))
    W = []
    for i in range(4):
        P = Z+W
        a = raw() ^ (lin(rng.randrange(1 << len(P)), P) ^ G if i < 3 else t)
        b = raw() ^ G ^ lin(rng.randrange(1 << len(P)), P)
        W.append(c.mul(a, b))
    H = [1]+Z+[G]+W
    mask = lambda: lin(rng.randrange(1 << len(H)), H)
    common = total(Z) ^ c.mul(t, total(V))
    def triple():
        return c.mul(c.mul(mask(), mask()), mask())
    main = c.mul(c.mul(triple(), triple()), triple())
    c.out = common ^ main ^ c.mul(t, triple())
    c.bill(19)
    tests = set()
    for _ in range(512):
        x = 2*rng.randrange(1 << 18)
        out, z = c.run(x)
        out1, z1 = c.run(x+1)
        d = z ^ z1
        tests.add(out ^ out1)
        assert not ((d & 3).bit_count() + (d >> 7 & 1)) % 2
        for j, (u, v) in enumerate(c.rows):
            a, b = val(u, x ^ (z << 19)), val(v, x ^ (z << 19))
            da, db = dot(u >> 1, 1 ^ (d << 19)), dot(v >> 1, 1 ^ (d << 19))
            y = d >> j & 1
            if da or db:
                assert y == (db*a ^ da*b ^ da*db) and z >> j & 1 == y*(a if da else b)
            else:
                assert not y and z >> j & 1 == a*b
    assert tests == {0,1}


def main():
    check_moments()
    assert sys.flags.dont_write_bytecode and os.sched_getaffinity(0) == {6}
    assert os.nice(0) >= 10 and resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
    constants()
    check_trellis()
    check_layout()
    check_fast()
    check_erasure()
    check_histories()
    check_depth()
    check_block()
    check_B()
    check_total()
    check_crystal()
    check_joint()
    print("all checks passed")



def optimum(sites):
    # Exact subset DP as a small reference for the width decision problem.
    G = [basis(q >> 1 for q in z) for z in sites]
    n = len(G)
    ambient = rank(sum(G, []))
    ranks = [rank(sum((G[i] for i in range(n) if u >> i & 1), [])) for u in cube(n)]
    cost, prev = [0], [-1]
    for u in range(1, 1 << n):
        a, j = min((cost[u ^ (1 << i)], i) for i in range(n) if u >> i & 1)
        cost.append(max(a, ranks[u]+ranks[~u]-ambient))
        prev.append(j)
    order = []
    u = (1 << n)-1
    while u:
        order.append(sites[prev[u]])
        u ^= 1 << prev[u]
    return cost[-1], order


def check_layout():
    local = Random(3402)
    n = 7
    c = Program(n)
    for i in range(n):
        c.mul(local.randrange(2 << (n+i)), local.randrange(2 << (n+i)))
    c.out = 2 << (2*n-1)
    c.bill(n)
    for shift in (None, 1):
        N, sites = c.sites(shift)
        w, order = optimum(sites)
        acc, size = trellis(N, order)
        assert size == w and acc == (1-2*c.mean(shift))*(1 << n)
        local.shuffle(sites)
        assert optimum(sites)[0] == w
        if shift is None:
            r = rank((v >> 1) % (1 << n) for row in c.rows for v in row)
            assert w <= 2*n+1-r and min(r, w) <= n
    # Both shores of every half cut in a miniature noisy sum-pair instance.
    state = rng.getstate()
    rng.seed(3401)
    c, P, _ = crystal(16, 0, 2)
    rng.setstate(state)
    worst, best = 16, 0
    for u in cube(2*P):
        if u.bit_count() != P:
            continue
        R = [rank((v >> 2) % (1 << 15) for i, row in enumerate(c.rows[:2*P])
                  if u >> i & 1 == b for v in row) for b in bits]
        worst = min(worst, *R)
        best = max(best, *R)
    assert 7 < worst < best <= 2*P
    small = 60000
    L = 1008*small//1000-2
    assert L-200*(L-small+1) < -small//2
    assert 2*F(1, 8)*F(7, 8) == F(7, 32)
    assert F(7, 32) > F(1, 6) and 1-2*F(7, 32) > F(1, 3)
    print("layouts", w, "crystal half ranks", worst, best)


def check_moments():
    # Two-product increments on 4 variables. W lies in the quadratic part.
    def wedge(u, v):
        pairs = [(i, j) for i in range(4) for j in range(i)]
        return sum((((u >> i)*(v >> j) ^ (u >> j)*(v >> i)) & 1) << k
                   for k, (i, j) in enumerate(pairs))
    W = [1, 6]
    data = [[wedge(u, v) for v in cube(4)] for u in cube(4)]
    def project(q):
        return min(q ^ lin(j, W) for j in cube(2))
    increments = []
    for perturb in range(7):
        U, V = [[rng.randrange(64) if perturb else 0 for _ in range(4)] for _ in bits]
        counts = [0]*64
        for u, v in product(cube(4), repeat=2):
            counts[project(data[u][v] ^ lin(u, U) ^ lin(v, V))] += 1
        increments.append(sum(t*t for t in counts))
    assert min(increments) < increments[0] == max(increments)
    bound = 0
    for u in cube(4):
        T = {project(x) for x in data[u]}
        bound += sum(not project(x) for x in data[u])*sum(
            project(x) in T for row in data for x in row)
    assert bound == increments[0]
    # Moment identity for one cubic and two positions, including rank zero.
    vals = set()
    for _ in range(21):
        rows = [rng.randrange(1, 16) for _ in range(6)]
        lhs = sum(sg(total(dot(u, z)*dot(v, z)*dot(w, z) for z in rows))
                  for u, v, w in product(cube(4), repeat=3))
        rhs = 0
        for u in cube(4):
            W = [total(z for z in rows if dot(u, z) and z >> i & 1) for i in range(4)]
            rhs += 1 << (8-rank(W))
        assert lhs == rhs
        vals.add(lhs)
    assert len(vals) > 2
    # Walsh expansion of the paired decoder on uniform independent masks.
    coeff = []
    for i in cube(6):
        coeff.append(F(sum(sg((z & 7 == 7) ^ (z >> 3 == 7) ^ dot(i, z))
                           for z in cube(6)), 64))
    assert coeff[0] == F(9, 16) and sum(v*v for v in coeff) == 1
    print("moment collision counts", min(increments), max(increments))



def solve_forms(k, tests):
    # Replace every old coordinate by an affine row on a basis of the fiber.
    piv = {}
    for v in tests:
        while v > 1 and v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        if v == 1:
            return None
        if v:
            piv[v.bit_length()] = v
    ans, free = [1], 0
    for i in range(1, k+1):
        if i+1 in piv:
            ans.append(lin(piv[i+1] ^ (1 << i), ans))
        else:
            free += 1
            ans.append(1 << free)
    assert all(lin(t, ans) == 0 for t in tests)
    return free, ans


def fixed_d(c, delta):
    n, m = c.n, len(c.rows)
    signed, impossible, nonempty, cyclic = 0, 0, 0, 0
    P, Q = [[row[j] >> (n+1) for row in c.rows] for j in bits]
    a, b = [[dot(row[j] >> 1, delta) for row in c.rows] for j in bits]
    for ds, f, u, _ in histories(P, Q, a, b):
        for d in ds:
            assert len(ds) == 1 << (m-f-u)
            tests, triples = [], []
            for j, (U, V) in enumerate(c.rows):
                A, B = dot(P[j], d) ^ a[j], dot(Q[j], d) ^ b[j]
                Z = 2 << (n+j)
                y = d >> j & 1
                if A or B:
                    tests.extend([B*U ^ A*V ^ A*B ^ y, Z ^ y*(U if A else V)])
                else:
                    assert y == 0
                    triples.append((Z, U, V))
            assert len(triples) == u
            sol = solve_forms(n+m, tests)
            if sol is None:
                impossible += 1
                continue
            k, rows = sol
            residual = [tuple(lin(v, rows) for v in tri) for tri in triples]
            phase = dot(c.out >> 1, delta ^ (d << n))
            s = dualcheck(k, residual, phase)
            signed += s
            nonempty += bool(s)
            cyclic += bool(s and u)
    assert 1-2*c.mean(delta) == F(signed, 1 << n)
    return impossible, nonempty, cyclic


def gauss_sum(k, terms, linear):
    # Each pair of affine rows contributes its product to the sign.
    multiplier = 1
    while True:
        cross = set()
        for a, b in terms:
            linear ^= (a & b & ~1) ^ ((a & 1)*b) ^ ((b & 1)*(a & ~1))
            for i in range(1, k+1):
                for j in range(i+1, k+1):
                    if (((a >> i)*(b >> j)) ^ ((b >> i)*(a >> j))) & 1:
                        cross.symmetric_difference_update({(i, j)})
        if not cross:
            return 0 if linear > 1 else sg(linear)*multiplier*(1 << k)
        i, j = min(cross)
        u, v = linear >> i & 1, linear >> j & 1
        remap = [1]+[0 if h in (i,j) else 1 << (h-(h > i)-(h > j)) for h in range(1,k+1)]
        linear = lin(linear, remap)
        terms = []
        for h, l in cross-{(i, j)}:
            if i in (h, l):
                u ^= remap[h] ^ remap[l]
            elif j in (h, l):
                v ^= remap[h] ^ remap[l]
            else:
                terms.append((remap[h], remap[l]))
        terms.append((u, v))
        k -= 2
        multiplier *= 2


def check_joint():
    cases = []
    signs = set()
    for _ in range(48):
        n = 5
        c = Program(n)
        for i in range(n):
            c.mul(*(rng.randrange(2 << (n+i)) for _ in bits))
        c.out = rng.randrange(2 << (n+n))
        c.bill(n)
        cases.append(fixed_d(c, rng.randrange(1, 1 << n)))
        k = rng.randrange(2, 9)
        Q = [tuple(rng.randrange(2 << k) for _ in bits) for _ in range(6)]
        r = rng.randrange(2 << k)
        ans = gauss_sum(k, Q, r)
        assert ans == sum(sg(val(r, x) ^ total(val(a, x)*val(b, x) for a, b in Q))
                          for x in cube(k))
        signs.add(ans)
    counts = tuple(map(sum, zip(*cases)))
    assert min(counts) > 0 and min(signs) < 0 < max(signs) and 0 in signs
    print("joint", counts, "Gaussian range", min(signs), max(signs))


if __name__ == "__main__":
    main()
