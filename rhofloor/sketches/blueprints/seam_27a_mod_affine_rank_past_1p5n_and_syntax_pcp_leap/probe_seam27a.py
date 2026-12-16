"""Seam 27A. Finite algebra/inequality checks, not asymptotic proof by sampling."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import os
from random import Random
import resource
import sys

rng = Random(270427)
draw = rng.randrange
gamma = Q(23210, 28371)


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x ^= t


def xor(xs):
    r = 0
    for x in xs:
        r ^= x
    return r


def dot(x, y):
    return (x & y).bit_count() & 1


def sign(b):
    return 1 - 2 * b


def parity(x, y):
    return sign(dot(x, y))


def reduce_row(x, basis):
    for j in sorted(basis, reverse=True):
        if x >> j & 1:
            x ^= basis[j]
    return x


def insert(x, basis):
    x = reduce_row(x, basis)
    if x:
        basis[x.bit_length() - 1] = x
    return x


def echelon(rows):
    b = {}
    for x in rows:
        insert(x, b)
    return b


def rank(rows):
    return len(echelon(rows))


def span(rows):
    s = [0]
    for x in rows:
        s += [y ^ x for y in s]
    return s


def basis_of(s):
    return tuple(echelon(s).values())


def spaces(n):
    old = {(0,)}
    for i in range(n):
        new = set(old)
        for s in old:
            for x in range(1 << i, 2 << i):
                new.add(tuple(sorted(s + tuple(y ^ x for y in s))))
        old = new
    return sorted(old)


def flats(n, d):
    for s in spaces(n):
        if len(s) == 1 << d:
            for a in range(1 << n):
                if all((a ^ x) >= a for x in s):
                    yield [a ^ x for x in span(basis_of(s))]


def anf(f):
    a = list(f)
    for j in bits(len(a) - 1):
        for i in range(len(a)):
            if i >> j & 1:
                a[i] ^= a[i ^ (1 << j)]
    return a


def degree(f):
    return max((i.bit_count() for i, b in enumerate(anf(f)) if b), default=0)


def walsh(f):
    a = list(f)
    h = 1
    while h < len(f):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j+h]
                a[j], a[j+h] = u + v, u - v
        h *= 2
    return [Q(x, len(f)) for x in a]


def cubes(n, d):
    for c in product(range(1 << n), repeat=d + 1):
        yield tuple(c[0] ^ h for h in span(c[1:]))


def diff(f, v):
    return [b ^ f[x ^ v] for x, b in enumerate(f)]


def gowers(f, d):
    if d == 1:
        return Q(sum(map(sign, f)), len(f)) ** 2
    return sum(gowers(diff(f, v), d-1) for v in range(len(f))) / len(f)


def polar(f):
    return [sum((f[0] ^ f[u] ^ f[v] ^ f[u ^ v]) << j
                for j in bits(len(f)-1) for v in [1 << j])
            for i in bits(len(f)-1) for u in [1 << i]]


def outer(x, n):
    return sum(x << (i*n) for i in bits(x))


def mat_rank(m, n):
    return rank((m >> (i*n)) & ((1 << n)-1) for i in range(n))


def quadratic_checks():
    for a, b in product(range(2), repeat=2):
        assert 2*sign(a*b) == 1+sign(a)+sign(b)-sign(a^b)
    for b in range(1, 6):
        f = [dot(i >> b, i & ((1 << b)-1))
             for i in range(1 << (2*b))]
        assert rank(polar(f)) == 2*b
        assert all(abs(x) == Q(1, 1 << b) for x in walsh(list(map(sign, f))))
    all_cubes = list(cubes(3, 2))
    for word in range(256):
        f = [(word >> x) & 1 for x in range(8)]
        u = gowers(f, 2)
        assert u == Q(sum(sign(xor(f[i] for i in c)) for c in all_cubes), 512)
        spec = walsh(list(map(sign, f)))
        assert sum(t*t for t in spec) == 1 and max(map(abs, spec))**4 <= u
        v = gowers(f, 3)
        assert v >= u*u and v == (1 if degree(f) <= 2 else Q(11, 32))
        if degree(f) <= 2:
            assert u == Q(1, 1 << rank(polar(f)))
        if word:
            assert sum(f) << degree(f) >= 8
        zeros = [i for i in range(8) if not f[i]]
        p = zeros[::2][:len(zeros)//2]
        q = zeros[1::2]
        state = word ^ sum(1 << x for x in p)
        for i, j in zip(p, q):
            state &= 255 ^ (1 << i) ^ (1 << j)
        assert state == word
    print("1  polar, guards, cube moments and minimum distance: 256 words, 5 bent sizes")


def circuit(n, s):
    return [(draw(2 << (n+i)), draw(2 << (n+i))) for i in range(s)]


def eval_trace(n, gates, x):
    z = 1 | x << 1
    for i, (a, b) in enumerate(gates):
        z |= (dot(z, a)*dot(z, b)) << (n+i+1)
    return z


def pin(n, gates, z, x, y):
    points = list(range(1 << n))
    for u, v in gates:
        w = next(h for h in (u, v, u ^ v) if not dot(z[x] ^ z[y], h))
        old = len(points)
        points = [i for i in points if dot(z[x] ^ z[i], w) == 0]
        assert len(points) in (old, old//2)
    assert x in points and y in points and len(points) * 2**len(gates) >= (1 << n)
    p = [x ^ v for v in span(basis_of([x ^ i for i in points]))]
    assert set(points) == set(p)
    assert all(degree([(z[i] >> j) & 1 for i in p]) <= 1
               for j in range(1+n+len(gates)))
    return p


def swap_pairs(x, l):
    return sum(((x >> (i ^ 1)) & 1) << i for i in range(2*l))


def qbank(x, l):
    return xor(((x >> (2*i)) & 3) == 3 for i in range(l))


def linear(rows, x):
    return sum(dot(row, x) << i for i, row in enumerate(rows))


def cut_checks():
    n = 6
    collisions = changes = 0
    for trial in range(144):
        t = trial % 4
        gates = circuit(n, t)
        z = [eval_trace(n, gates, x) for x in range(1 << n)]
        x, y = rng.sample(range(1 << n), 2)
        p = pin(n, gates, z, x, y)
        rows = [draw(2 << (n+t)) for _ in range(2)]
        while rank(rows) != 2:
            rows = [draw(2 << (n+t)) for _ in range(2)]
        T = [linear(rows, i) for i in z]
        x, y = next((a, b) for a, b in combinations(range(1 << n), 2) if T[a] == T[b])
        p = pin(n, gates, z, x, y)
        suffix = circuit(2, 5)
        mask = draw(1 << 8)
        c = draw(2 << (n+t))
        f = [dot(c, zz) ^ dot(mask, eval_trace(2, suffix, v)) for zz, v in zip(z, T)]
        assert len({f[i] ^ f[i ^ x ^ y] for i in p}) == 1
        collisions += 1
        q, l = 4, 2
        M = [draw(16) for _ in range(q)]
        while rank(M) != q:
            M = [draw(16) for _ in range(q)]
        lifts = {xor(M[i] for i in bits(swap_pairs(a, l))): a for a in range(16)}
        assert len(lifts) == 16
        B = [draw(4) for _ in range(q)]
        A = [draw(4) for _ in range(q)]
        prev = [draw(1 << i) for i in range(q)]
        def middle(u):
            a = 0
            for i in range(q):
                a |= (dot(B[i], u)*(dot(A[i], u) ^ dot(a, prev[i]))) << i
            return a
        Z = [middle(u) for u in T]
        v = [(1 << i) ^ (dot(B[i], T[x]) * prev[i]) for i in range(q)]
        assert rank(v) == q
        w = [linear([1, 2, 4, 8], zz) for zz in z]
        for selected in range(16):
            coeff = xor(v[i] for i in bits(selected))
            delta = lifts[coeff]
            slope = w[x] ^ w[y] ^ delta
            g = 1 << next(bits(x ^ y))
            W = [a ^ (dot(g, i)*slope) for i, a in enumerate(w)]
            P = [i for i in p if all(not dot(B[j], T[x]^T[i]) for j in bits(selected))]
            assert len(P) << selected.bit_count() >= len(p)
            P = [x ^ d for d in span(basis_of([x ^ i for i in P]))]
            deriv = []
            for i in P:
                j = i ^ x ^ y
                assert W[i] ^ W[j] == delta and Z[i] == Z[j]
                u = linear(M, Z[i])
                d = qbank(W[i]^u, l) ^ qbank(W[j]^u, l)
                assert d == qbank(W[i], l) ^ qbank(W[j], l) ^ dot(coeff, Z[i])
                assert dot(coeff, Z[i]) == xor(dot(B[h], T[x])*dot(A[h], T[i])
                                                for h in bits(selected))
                deriv.append(d)
            assert degree(deriv) <= 1
            changes += 1
        if t:
            for b in range(1 << (t+1)):
                # Remove the last gate in a readout, check the half-correlation step.
                F = [dot(b << n, zz) for zz in z]
                u, v0 = gates[-1]
                g = b << n & ((1 << (n+t))-1)
                assert 2*max(abs(sum(sign(f0 ^ dot(i, g^a)) for i, f0 in zip(z, F)))
                             for a in (0, u, v0, u^v0)) >= len(z)
    for e in range(151):
        p = (e+1)//17
        terms = [comb(e,i)*16**(e-i) for i in range(e+1)]
        assert max(terms) == terms[p] and sum(terms) == 17**e
        assert sum(comb(e,i) for i in range(p+1))*16**(e-p)*(e+1) >= 17**e
    assert 17**25 > 4*16**25
    # Track 114 chain: injective map at the cut, constant on a last-slot hyperplane.
    for n in (4, 6, 8):
        gates = circuit(n-1, n)
        T = []
        out = []
        for i in range(1 << n):
            u = i ^ (eval_trace(n-1, gates, i >> 1) >> (2*n-1) & 1)
            T.append(u)
            v = 0
            for j in range(0, n, 2):
                v = ((u >> j & 1) ^ v)*(u >> (j+1) & 1)
            out.append(v)
        assert len(set(T)) == len(T) and not any(out[:1 << (n-1)])
    print("2  anchored pairs, suffix shifts and packing:", collisions, changes, "151 volumes")


def downsets():
    n = 4
    # Exhaust all subsets, lex tie order given by binary masks.
    order = sorted(range(1 << n), key=lambda i: (i.bit_count(), i))
    cols = {i: sum(1 << j for j in range(16) if j & i == i) for i in order}
    for S in range(1, 1 << 16):
        basis = {}
        piv = set()
        for i in order:
            if insert(cols[i] & S, basis):
                piv.add(i)
                assert all(i ^ (1 << j) in piv for j in bits(i))
        assert len(piv) == S.bit_count()
        forbidden = [i for i in order if i.bit_count() == 2 and i not in piv]
        used = 0
        for i in forbidden:
            if not i & used:
                used |= i
        u = used.bit_count()//2
        assert len(piv)*4**u <= 16*3**u
        assert len(forbidden) <= n*2*u
    # Bilinear probability grows when either operand space is restricted.
    n = 3
    raw = [sum((j >> i & 1) << j for j in range(8)) for i in range(n)]
    S = span(raw)
    checks = 0
    for slots in spaces(4):
        high = [sum((int(j & i == i)) << j for j in range(8)) for i in (3,5,6,7)]
        W = span(raw + [255] + [xor(high[i] for i in bits(s)) for s in basis_of(slots)])
        Wset = set(W)
        def mass(U, V):
            return Q(sum(a & b in Wset for a in U for b in V), len(U)*len(V))
        assert mass(W, W) <= mass(S, W) <= mass(S, S)
        for t in range(1, 4):
            A = [a for a in S if sum(a & b in Wset for b in S) >= 1 << t]
            if rank(A) >= t:
                assert rank(W) >= t*t-t-comb(t, 2)
        checks += 1
    print("3a down-sets: 65535, dense bilinear restrictions:", checks)


def return_and_growth():
    checks = 0
    for n in (5, 8, 12, 19):
        for _ in range(400):
            P = xor(outer(draw(1 << n), n) for _ in range(draw(n)))
            v = draw(1 << n)
            r = mat_rank(P, n)
            s = mat_rank(P ^ outer(v, n), n)
            assert abs(r-s) <= 1
            if rank([v] + [(P >> (i*n)) & ((1 << n)-1) for i in range(n)]) > r:
                assert s == r+1
            checks += 1
    # Exact integer certificates for the asymptotic margins.
    for B in (200, 256, 511, 800, 1024, 2048):
        m0 = B//4
        assert 8*B + m0 - 64*m0 < 0
        assert m0//2 >= B//10+2
        assert sum(comb(8*B,i) for i in range(m0)) << ((B+9)//10+1) < 1 << (6*B)
    for t in range(10, 301):
        assert 3**(10*t) * 2**(4*t) < 4**(10*t)
    # Character law of a product on every list of three nonzero two-bit columns.
    for xs in product(range(1, 4), repeat=3):
        values = [linear(xs,a) & linear(xs,b) for a in range(4) for b in range(4)]
        for u in range(8):
            M = xor(outer(xs[i], 2) for i in bits(u))
            assert sum(parity(u,x) for x in values) == 16 >> mat_rank(M, 2)
        for W in spaces(3):
            c = sum(v in W for v in values)
            dual = [u for u in range(8) if all(dot(u,w) == 0 for w in W)]
            assert c*len(dual) == sum(parity(u,x) for u in dual for x in values)
    # Greedy L to L+1 pattern upgrade, allowing a dependent last column.
    increments = 0
    for L in (2,3,4):
        for _ in range(25):
            T = 4
            N = T*L
            groups = []
            for i in range(T):
                xs = [(1 << j) ^ draw(1 << j) for j in range(i*L, (i+1)*L)]
                groups.append(xs + [xor(xs) ^ draw(1 << (i*L))])
            for mask in range(1, 1 << T):
                x = [v for i in bits(mask) for v in groups[i]]
                assert rank(x) >= L*mask.bit_count()
                assert mat_rank(xor(outer(v,N) for v in x), N) >= (L-1)*mask.bit_count()
                increments += 1
    # Distance vs compression, including the first nonzero example with two active pairs.
    rows = (1,2,4,3,5,6)
    for i in range(1,8):
        v = linear(rows,i)
        assert sum(bool(v >> j & 3) for j in range(0,6,2)) >= 2
    for n in (256, 1024, 4096):
        h, b = n//16, 5*n//8
        assert sum(comb(b,i)*3**i for i in range(n//100+1)) < 1 << (2*b-n-h)
    print("3b rank-one updates, pattern growth:", checks, increments)


def activation_checks():
    trials = 0
    for n in (5, 6, 8):
        for _ in range(175):
            T = draw(2, n+1)
            E = [(1 << i) | draw(1 << i) for i in range(T)]
            u = draw(1, 3)
            H = [draw(1 << n) for _ in range(u)]
            D = [xor(H[i] for i in bits(draw(1 << u))) for _ in E]
            a = draw(1 << n)
            U = linear(E,a)
            d = linear(D,a)
            v = draw(1 << n)
            b = linear(D,v)
            other = [x for x in range(1 << n) if linear(D,x) == b]
            zero = [linear(E,x) for x in other]
            out = [(U & y)^((U ^ d) & (y ^ b)) for y in zero]
            assert all(z == ((U ^ d) & b) ^ (y & d) for y,z in zip(zero,out))
            assert len(set(zero)) >= 1 << max(0,T-u)
            assert len(set(out)) >= 1 << max(0,d.bit_count()-u)
            W = span(draw(1 << T) for _ in range(u))
            assert sum(x in W for x in out)*(1 << d.bit_count()) <= len(out)*(1 << (2*u))
            trials += 1
    # Every rank-2 projection of this compressed family spans across all eligible sets.
    code = [1,2,3,4,5,6,7]
    for s in combinations(code, 4):
        assert rank(s) == 3
    print("3c activated rows with fixed full differences:", trials)


def moment_checks():
    # Enumerate the trilinear law for scalar and translated cube experiments.
    n, d = 2, 2
    cube_list = list(cubes(n, d))
    checks = 0
    for v in (None,1):
        H = [1, 2, 4, 7]
        mask = [linear(H,x) for x in range(8)]
        total = [a & b & c for a,b,c in product(mask,repeat=3)]
        samples = [t if v is None else t + tuple(i ^ v for i in t) for t in cube_list]
        rows = [xor(1 << i for i in t) for t in samples]
        beta = {}
        for w in range(16):
            rank_sum = 0
            for u in range(8):
                M = xor(outer(H[j], 3) for j in bits(w) if dot(H[j],u))
                rank_sum += Q(1, 1 << mat_rank(M, 3))
            beta[w] = rank_sum/8
            assert beta[w] == Q(sum(parity(w,t) for t in total), len(total))
            checks += 1
        vals = [Q(sum(parity(w, t) for w in rows),len(rows)) for t in range(16)]
        for t,x in enumerate(vals):
            f = [t >> i & 1 for i in range(4)]
            assert x == gowers(f if v is None else diff(f,v), 2)
        # m = 2 independent triple products, T = 2 independent cubes.
        left = sum(total.count(i)*total.count(j)*vals[i ^ j]**2
                   for i,j in product(range(16),repeat=2))/len(total)**2
        right = sum(beta[i ^ j]**2 for i,j in product(rows,repeat=2))/len(rows)**2
        assert left == right
    # Isolate each matrix by exactly one selector per reserved sample.
    for _ in range(200):
        n, ell = 8, 3
        masks = [1 << i for i in range(ell)]
        outside = [[draw(1 << n) for _ in range(4)] for _ in range(4)]
        groups = [[[draw(1 << (n-ell)) << ell for _ in range(4)]
                   for _ in range(2)] for _ in masks]
        for u, g in zip(masks, groups):
            for s in g:
                s[0] ^= u
        def weighted(u, samples):
            return xor(outer(y,n) for s in samples for y in s if dot(u,y))
        for u,g in zip(masks, groups):
            assert weighted(u, outside + sum(groups, [])) == (
                weighted(u, outside) ^ xor(outer(s[0],n) for s in g))
    # Independent draws of coefficients on an independent list.
    for _ in range(30):
        cols = [draw(1 << i) ^ (1 << i) for i in range(8)]
        assert set(linear(cols, u) for u in range(256)) == set(range(256))
    for counts in product(range(1,6), repeat=4):
        if max(abs(sum(parity(i,j)*counts[i] for i in range(4)))
               for j in range(1,4))*8 <= sum(counts):
            assert 8*min(counts) >= sum(counts)
    print("3d trilinear characters:", checks, "two second moments, 600 selector identities")


def dense_spectrum():
    # A reproducible finite spectrum, not an estimate of the asymptotic constants.
    n = 6
    sub = list(flats(n,4))
    all_v = range(1,1 << n)
    def metrics(f):
        def u2_num(g):
            w = [sign(x) for x in g]
            h = 1
            while h < 16:
                for i in range(0,16,2*h):
                    for j in range(i,i+h):
                        w[j],w[j+h] = w[j]+w[j+h],w[j]-w[j+h]
                h *= 2
            return max(map(abs,w)), sum(x**4 for x in w)
        scalar = [u2_num([f[i] for i in p]) for p in sub]
        worst = max(x for x,_ in scalar), max(y for _,y in scalar)
        # U^2 and Fourier on all four-flats, including all parallel shifts.
        assert Q(scalar[0][1],16**4) == gowers([f[i] for i in sub[0]], 2)
        affine_count = 0
        for v in all_v:
            dv = diff(f,v)
            # The Boolean input derivative is invariant under its direction.
            assert not any(diff(dv,v))
            affine_count += sum(degree([dv[i] for i in p]) <= 1 for p in sub)
        return worst, affine_count
    best = None
    for _ in range(96):
        g = circuit(n,9)
        z = [eval_trace(n,g,x) for x in range(64)]
        mask = draw(1 << 16)
        f = [dot(mask,t) for t in z]
        # Select by maximum Fourier coefficient on the entire cube.
        score = max(abs(x) for x in walsh(list(map(sign,f))))
        if best is None or score < best[0]:
            best = score, f
    assert len(sub) == 2604
    worst, count = metrics(best[1])
    print("3e six-bit stress:", len(sub), "flats, max |Walsh|, U2^4:",
          Q(worst[0],16), Q(worst[1],16**4), "affine differences:", count, "/", len(sub)*63)


def single_gate_verifier():
    # Truth-table Walsh expansion is only an independent small certificate oracle.
    def plus(a,b):
        return [x+y for x,y in zip(a,b)]
    def mul(a,b):
        return [sum(t*b[k^j] for j,t in enumerate(a)) for k in range(len(a))]
    def cert(a, b, z, gate):
        want = mul(a,b)
        if gate:
            one = [1]+[0]*(len(a)-1)
            want = [(i+j+k-l)/2 for i,j,k,l in zip(one,a,b,want)]
        error = plus(z, [-x for x in want])
        return mul(error,error)[0]
    for _ in range(110):
        n = 3
        gates = circuit(n,6)
        x = [eval_trace(n, gates, i) for i in range(8)]
        mask = draw(1 << 10)
        bit = [dot(i,mask) for i in x]
        shift = draw(1,8)
        u = walsh([sign(t) for t in bit])
        v = walsh([sign(bit[i ^ shift]) for i in range(8)])
        z = walsh(list(map(sign,diff(bit,shift))))
        assert cert(u,v,z,False) == 0
        assert mul(u,v)[0] == Q(8-2*sum(diff(bit,shift)),8)
        for j,(a,b) in enumerate(gates):
            L = [parity(a,x[i ^ shift]) for i in range(8)]
            R = [parity(b,x[i ^ shift]) for i in range(8)]
            Z = [parity(1 << (n+1+j),x[i ^ shift]) for i in range(8)]
            assert cert(walsh(L),walsh(R),walsh(Z),True) == 0
            Z[0] *= -1
            assert cert(walsh(L),walsh(R),walsh(Z),True) == Q(1,2)
    assert cert([Q(1),0], [Q(-1),0], [Q(1),0], False) == 4
    assert degree([0,0,0,1]) == 2
    false_message = (0,1)
    assert sum(false_message) == 1 and false_message[0] == 0
    assert any(false_message[i] != 0 for i in (0,1))
    for u,v,w,z in product(range(2),repeat=4):
        e = u*v-2*u*z-2*v*z+3*z+z*w
        assert e >= u*v*w and (z != u*v or e == u*v*w)
        assert 2*e == -u-v+w+3*z-(u^v)+2*(u^z)+2*(v^z)-(z^w)
    # A broken route pays at least the true violation.
    for u,v,w,a,b,c,z in product(range(2),repeat=7):
        assert (u^a)+(v^b)+(w^c)+a*b-2*a*z-2*b*z+3*z+z*c >= u*v*w
    for n in range(1,7):
        for a in range(1 << n):
            for b in range(1 << n):
                assert sum(parity(a^b,x) for x in range(1 << n)) == (a==b)*(1 << n)
        assert rank([sum(int(x & a == a) << x for x in range(1 << n))
                     for a in range(1 << n) if a.bit_count() <= 2]) == 1+n+comb(n,2)
    tau = Q(17,100)
    assert gamma*(Q(21,20)+tau) < 1 < gamma*Q(21,20)+tau
    assert gamma*Q(101,100)+tau < 1 and 1/gamma > Q(122,100)
    assert 3*gamma > 1 and 5*gamma > 4
    print("4  single-run sign certificates: 660 honest gates, 660 single-position errors")
    print("   headrooms at 21/20:", 1-gamma*Q(21,20), 1/gamma-Q(21,20))


def quartic_checks():
    # Private coefficient in the standard and colored projections.
    for N in (4,9,13,32,45):
        r = 1
        while r*r < N:
            r += 1
        labels = [divmod(i,r) for i in range(N)]
        quartics = [(a,b,c,d) for a,b in labels for c,d in labels]
        assert len(set(quartics)) == N*N
        for i,j in combinations(range(N),2):
            bit = (i ^ j) & -(i ^ j)
            def leading(p,q):
                a,b = labels[p]
                c,d = labels[q]
                return frozenset(((0,p & bit,a),(1,p & bit,b),
                                  (0,q & bit,c),(1,q & bit,d)))
            private = leading(i,j)
            assert len(private) == 4
            assert sum(leading(p,q) == private for p,q in combinations(range(N),2)) == 1
        for subset in combinations(range(N),4):
            mask = 0
            while len({v & mask for v in subset}) != 4:
                x,y = next((i,j) for i,j in combinations(subset,2) if not (i^j)&mask)
                mask |= (x^y) & -(x^y)
            assert mask.bit_count() <= 3
    # The separating literals yield degree <=15, even for long binary indices.
    for _ in range(50):
        ids = rng.sample(range(1 << 20),16)
        for x in ids:
            m = 0
            for y in ids:
                m |= (x^y) & -(x^y)
            assert m.bit_count() <= 15 and sum(not (m & (z^x)) for z in ids) == 1
    # Check every pair of quadratic coefficient rows on three indices.
    M = 3
    accepted = new = 0
    for a,b in product(range(1 << (2*M)),repeat=2):
        l,k = a & 7, b & 7
        r,s = a >> M, b >> M
        if rank((l,k)) > 1 or rank((r,s)) > 1:
            continue
        U = [(s if l >> i & 1 else 0) ^ (r if k >> i & 1 else 0) for i in range(M)]
        if any(u & ~(1 << i) for i,u in enumerate(U)):
            continue
        accepted += 1
        if any(U):
            new += 1
            i = next(i for i,u in enumerate(U) if u)
            assert rank(U) == 1 and set(span((a,b))) == {0,1 << i,8 << i,9 << i}
    # Test (5) by full Boolean polynomial multiplication, allowing old quartic terms.
    for _ in range(500):
        def poly():
            mask = draw(512)
            p = {1 << i for i in range(12) if draw(2)}
            if draw(2):
                p.add(0)
            for i in bits(mask):
                p.add((3,12,15)[i//3] << (4*(i%3)))
            return mask,p
        a,p = poly()
        b,q = poly()
        R = set()
        for x in p:
            for y in q:
                R.symmetric_difference_update([x|y])
        for i,j in product(range(3), repeat=2):
            if i == j and (a|b) >> (i+6) & 1:
                continue
            expected = ((a >> i & (b >> (3+j))) ^ (b >> i & (a >> (3+j)))) & 1
            assert expected == (((3 << (4*i)) | (12 << (4*j))) in R)
    # A product with the new pivot cannot smuggle a second quadratic into its row.
    # The colored projection keeps i and j disjoint and kills opposite-side quartics.
    cubic_checks = 0
    for alpha,beta in ((1,0),(0,1),(1,1)):
        for a,b in product(range(32),repeat=2):
            vals = []
            for u in range(16):
                m = int(u & 3 == 3)
                vals.append((dot(a,u|16) ^ (alpha*m))*(dot(b,u|16) ^ (beta*m)))
            coeff = anf(vals)
            if not (coeff[7] or coeff[11]):
                assert not coeff[12]
                cubic_checks += 1
    assert cubic_checks == 768
    # All off-diagonal fillings and independent biased diagonal entries.
    diag = [1 << (5*i) for i in range(4)]
    off = [1 << i for i in range(16) if i%5]
    masses = [3**(4-i.bit_count()) for i in range(16)]
    maximum = 0
    for base in span(off):
        acc = sum(w*(16 >> mat_rank(base ^ a,4)) for w,a in zip(masses,span(diag)))
        maximum = max(maximum, acc)
    assert Q(maximum,16*256) == Q(7,8)**4 < Q(2,3)
    # Shared toggle, both orientations, with full width affine additions.
    for _ in range(400):
        n = draw(1,17)
        mask = (1 << (4*n))-1
        x = draw(mask+1)
        y = draw(mask+1)
        a = draw(mask+1)
        def out(z):
            return xor(int((z >> (4*i)) & 15 == 15) for i in range(n))
        traces = [out(a ^ x ^ (t*(x^y))) for t in (0,1)]
        assert traces[0] ^ traces[1] == out(a^x) ^ out(a^y)
    print("5  trace-product row pairs:", accepted, "allowed,", new,
          "nonzero, exact maximum diagonal bias", Q(maximum,4096))


def bent(b, u):
    y = u & ((1 << b)-1)
    x = u >> b
    return dot(x,y) ^ (y == (1 << b)-1)


def restrict_walsh(u, spec, cosets):
    return sum(c*parity(u,t) for t,c in enumerate(spec) if t in cosets)


def real_barrier():
    pairs = 0
    for b in range(1,5):
        n = 1 << (2*b)
        F = [sign(bent(b,x)) for x in range(n)]
        spec = walsh(F)
        assert all(abs(c) == Q(1, 1 << b) for c in spec)
        assert Q(sum(F)**2,n*n) == Q(1,n)
        if b <= 3:
            exact = 0
            for u,v,t,r in product(range(n),range(n),range(2),range(2)):
                a = u ^ (t*(u^v))
                z = u ^ ((1-t)*(u^v))
                exact += r*(bent(b,a) ^ bent(b,z))
            assert Q(exact,4*n*n) == (1-Q(1,n))/4
        for _ in range(15):
            h = draw(b+1)
            D = set(span(draw(n) for _ in range(2*h)))
            S = {t ^ j for j in D for t in [1]}
            assert sum(spec[i]**2 for i in S) == Q(len(D),n)
            # An arbitrary extension product contributes only its two new masks.
            gates = circuit(2*b,h)
            T = span([a >> 1 & (n-1) for gate in gates for a in gate])
            z = [eval_trace(2*b,gates,i) for i in range(n)]
            m = draw(n << (1+h))
            freq = walsh([parity(m,w) for w in z])
            assert all(not c or (i ^ (m >> 1 & (n-1))) in T for i,c in enumerate(freq))
            assert len(set(T)) <= 4**h
        if b > 2:
            continue
        # Exhaust the annihilator on every cylinder basis, not only a few coefficients.
        for _ in range(45):
            h = draw(b+1)
            data = []
            K = 0
            for _side in range(2):
                D = set(span(draw(n) for _j in range(2*h)))
                reps = sorted({min(i ^ a for a in D) for i in range(n)})
                chosen = rng.sample(reps,draw(len(reps)+1))
                K += len(chosen)
                R = set()
                alpha = [Q(0)]*n
                for i in chosen:
                    S = {i ^ t for t in D}
                    R.update(S)
                    val = [abs(restrict_walsh(x,spec,S)) for x in range(n)]
                    assert sum(val)**2 <= n*sum(c*c for c in val)
                    assert sum(c*c for c in val) == len(D)
                    for x in range(n):
                        for y in range(x):
                            if all(dot(x^y,t) == 0 for t in D):
                                assert val[x] == val[y]
                    alpha = [x+y for x,y in zip(alpha,val)]
                dual = [(F[x]-restrict_walsh(x,spec,R))/(1+alpha[x]) for x in range(n)]
                inner = Q(sum(a*y for a,y in zip(dual,F)),n)
                assert max(map(abs,dual)) <= 1 and inner >= 1-Q(sum(alpha),n)
                assert all(walsh(dual)[i] == 0 for i in R)
                data.append((inner,dual,R))
            A,B = data
            assert A[0]*B[0] >= 1-Q(K*2**h,2**b)
            for x in range(n):
                for i in A[2]:
                    assert not sum(A[1][y]*B[1][x]*parity(i,y) for y in range(n))
                for i in B[2]:
                    assert not sum(A[1][x]*B[1][y]*parity(i,y) for y in range(n))
            if 0 in A[2] or 0 in B[2]:
                laws = [[1+c*A[1][x]*B[1][y] for x in range(n) for y in range(n)]
                        for c in (1,-1)]
                assert all(min(L) >= 0 and sum(L) == n*n for L in laws)
                means = [sum(L[x*n+y] for x in range(n) for y in range(n)
                             if F[x] != F[y])/(2*n*n) for L in laws]
                assert means[1]-means[0] == A[0]*B[0]/2
            if len(A[2]) == n or len(B[2]) == n:
                assert K*4**h >= n
            pairs += 1
    # Saturation of the pointwise coset bound by an isotropic space.
    n = 16
    spec = walsh([parity(i >> 2,i & 3) for i in range(n)])
    assert sum(spec[:4]) == 1
    print("6  two-sided normalized duals:", pairs, "bent spectra through 8 variables")


def additional_checks():
    # Every quadratic on five bits has a constant plane through each point.
    # At a current constant line, test the translated constant identities.
    vals = range(32)
    monos = [i for i in vals if i.bit_count() == 2]
    quad_cols = [sum(int(i & x == i) << x for x in vals) for i in monos]
    for w in span(quad_cols):
        for t in range(32):
            color = (w >> t) & 1
            v = next(j for j in range(1,32) if (w >> (t^j)) & 1 == color)
            candidates = [i for i in range(32) if i < (i ^ v)
                          and (w >> (i^t)) & 1 == color
                          and (w >> (i^t^v)) & 1 == color]
            assert 0 in candidates and len(candidates) >= 2 and len(candidates) % 2 == 0
    # The differential stabilizer is a subspace. Test the quotient criterion
    # directly on every nonempty affine image direction.
    U = spaces(4)
    for _ in range(96):
        f = [draw(2) for i in range(16)]
        for d in range(4):
            P = tuple(i for i in range(16) if degree(diff(f,i)) <= d)
            assert P in U
            for V in U:
                if len(V) == 1:
                    continue
                rows = span(basis_of(V))
                z = draw(16)
                g = [f[z^v] for v in rows]
                for i,v in enumerate(rows):
                    if v in P:
                        assert degree(diff(g,i)) <= d
    # A nondegenerate derivative-cube trilinear moment, including the raw
    # sign test on the product of two independent readout triples.
    H = [1,2,4,8,3,5,9,14]
    L = [linear(H,a) for a in range(16)]
    counts = [0]*256
    for a,b,c in product(L,repeat=3):
        counts[a & b & c] += 1
    moments = [0]*256
    for c in cubes(3,2):
        moments[xor((1 << x) ^ (1 << (x^4)) for x in c)] += 1
    def phi(w):
        m = []
        for u in range(16):
            M = xor(outer(H[i],4) for i in bits(w) if dot(u,H[i]))
            m.append(Q(1,1 << mat_rank(M,4)))
        return sum(m)/16
    beta = phi(255)
    assert 0 < beta < 1 and 0 < moments[255] < 512
    assert beta == Q(sum(n*parity(255,i) for i,n in enumerate(counts)),4096)
    assert moments[0]+moments[255] == 512
    lhs = sum(counts[i]*counts[j]*(moments[0]+moments[255]*parity(i,255)
              *parity(j,255))**2 for i,j in product(range(256),repeat=2))
    rhs = sum(moments[i]*moments[j]*phi(i^j)**2 for i,j in product((0,255),repeat=2))
    assert lhs == rhs*4096**2
    # Numerical example of the doubling schedule with its first and last union bills.
    N = 1 << 100
    r = 1 << 28
    B = (r//64)**2
    total = steps = 0
    while B <= N//1024:
        M = 8*B+(100*N*r+B-1)//B
        assert 10*((r+1)*N+8*B*r+M)-(M-2*B)*B < -10*N*r
        total += M
        B *= 2
        steps += 1
    assert total*32 < N and 256*steps < r//4096
    print("7  line extensions: 32768, shift quotients: 384, nonconstant moment:", beta,
          "doubling stages:", steps)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert sys.dont_write_bytecode and "error" in sys.warnoptions
    assert os.getpriority(os.PRIO_PROCESS,0) >= 10
    assert os.sched_getaffinity(0) == {6}
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
    quadratic_checks()
    cut_checks()
    downsets()
    return_and_growth()
    activation_checks()
    moment_checks()
    dense_spectrum()
    single_gate_verifier()
    quartic_checks()
    real_barrier()
    additional_checks()
    print("seam27a: PASS")


if __name__ == "__main__":
    main()
