"""Round 15A. Run with nice -n 10 taskset -c 4 python3 -W error -B probe_alien15a.py."""
import ast
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def span(rows):
    piv = {}
    for x in rows:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return list(piv.values())


def kernel(rows, n):
    piv = {x.bit_length()-1: x for x in span(rows)}
    for i in range(n):
        if i not in piv:
            x = 1 << i
            for j in sorted(piv):
                x |= ((x & piv[j]).bit_count() % 2) << j
            yield x


def inertia(a):
    """Exact symmetric LDL, checking zero pivots as well."""
    a = [row[:] for row in a]
    ds = []
    for i, row in enumerate(a):
        d = Q(row[i])
        assert d >= 0 and all(row[j] == a[j][i] for j in range(i+1, len(a)))
        if not d:
            assert not any(row[i+1:])
            continue
        ds.append(d)
        cols = [j for j in range(i+1, len(a)) if row[j]]
        for j in cols:
            for k in cols:
                a[j][k] -= row[k]*row[j]/d
    return ds


def add(p, q, c=1):
    z = dict(p)
    for x, t in q.items():
        z[x] = z.get(x, 0) + c*t
        if not z[x]:
            del z[x]
    return z


def mul(p, q):
    z = {}
    for x, a in p.items():
        for y, b in q.items():
            z[x | y] = z.get(x | y, 0) + a*b
    return {x: a for x, a in z.items() if a}


def linear(*terms):
    p = {}
    for c, q in terms:
        p = add(p, q, c)
    return p


def rank_two():
    one = {0: 1}
    for n in (3, 4):
        def wire(i):
            return {1 << i: 1}
        u, w, v, z = [[wire(n*k+i) for i in range(n)] for k in range(4)]
        m = [[wire(4*n+n*i+j) for j in range(n)] for i in range(n)]
        rows = []
        for i, j in product(range(n), repeat=2):
            for a, b, c in [(u[i], v[j], m[i][j]), (w[i], z[j],
                             add(one, m[i][j], -1) if i == j else m[i][j])]:
                rows.extend([add(mul(a, b), c, -1), mul(c, add(one, a, -1)), mul(c, add(one, b, -1))])
        piv = {}
        def reduce_poly(p):
            while p:
                i = max(p, key=lambda x: (x.bit_count(), x))
                if i not in piv:
                    break
                p = add(p, piv[i], -p[i])
            return p
        reg = [one] + [wire(i) for i in range(4*n+n*n)]
        for f in rows:
            for var in reg if n == 3 else [one]:
                rem = reduce_poly(mul(f, var))
                if rem:
                    i = max(rem, key=lambda x: (x.bit_count(), x))
                    piv[i] = {k: Q(t, rem[i]) for k, t in rem.items()}
        if n == 4:
            # Exact coefficients in the dual after eliminating the off-diagonal moments.
            L, beta = Q(7, 8), -Q(35, 48)
            t = 1-2*beta-4*L
            assert t < 0 < 2*L**2+t
            A, B = 2*L**2+(2*L**2+t)*2/3, (2*L**2+t)/3
            X, Y, P, C = -A-2*t/3, -B+t/3, 4*beta*L+A, beta**2+B/2
            assert X < Y < 0 and P-(X+Y)/2 == Q(41, 288)
            assert C+P*Q(3, 4)+(X+Y)/16 == -Q(7, 576)
            # Expand the entire certificate into squares and reduce over the gate rows.
            sos = {}
            def square(q, weight):
                nonlocal sos
                assert weight >= 0
                sos = add(sos, mul(q, q), weight)
            def half_sum(aa, bb, sign):
                return [linear((Q(1,2),a),(Q(sign,2),b)) for a,b in zip(aa,bb)]
            R, S = half_sum(u,w,1), half_sum(v,z,1)
            B, D = half_sum(u,w,-1), half_sum(v,z,-1)
            slope = P-(X+Y)/2
            for i in range(n):
                sq = linear((1,B[i]),(1,D[i]),(-1,m[i][i]),(Q(1,2),one))
                square(sq, (slope-(X+Y)/2)/(2*n))
                square(linear((1,R[i]),(1,S[i]),(-Q(3,2),one)), slope/(2*n))
                square(add(B[i],D[i],-1), (Y-X)/(4*n))
                for j in range(n):
                    if i != j:
                        square(linear((1,m[i][j]),(-beta,one),(-L,R[i]),(-L,S[j])), Q(1,12))
            for left,right,sign,weight in [(R,S,1,2*L**2+t),(B,D,-1,-t)]:
                diff = [add(a,b,sign) for a,b in zip(left,right)]
                average = linear(*[(Q(1,4),add(a,b,-sign)) for a,b in zip(left,right)])
                square(average, weight/3)
                for i,j in permutations(range(n),2):
                    square(add(diff[i],diff[j],-1), weight/96)
            assert not reduce_poly(add(sos,one,Q(7,576)))
            continue
        # Simplex Gram. New private residual per ordered off-diagonal mask.
        def dot(a, b):
            return sum(x*y for x, y in zip(a, b))
        def e(i):
            return [Q(3*(i == j)-1, 3) for j in range(3)]
        gram = [[1]+[0]*15]
        for k in range(4):
            for i in range(3):
                gram.append([Q(3, 4)]+[(-1)**k*a for a in e(i)] +
                            [(1 if k < 2 else -1)*a for a in e(i)]+[0]*9)
        for i, j in product(range(3), repeat=2):
            if i == j:
                gram.append([Q(1, 2)]+[2*a for a in e(i)]+[0]*12)
            else:
                gram.append([Q(19, 32)]+[0]*3+[Q(19, 24)*(a-b) for a,b in zip(e(i),e(j))]
                            +[int(3*i+j == k) for k in range(9)])
        resid = Q(19*13,1024)-Q(19,24)**2*Q(3,8)
        assert resid == Q(19,3072)
        weights = [1]+[Q(3,32)]*3+[Q(3,16)]*3+[resid]*9
        mat = [[dot(x,[b*d for b, d in zip(y, weights)]) for x in gram] for y in gram]
        assert len(inertia(mat)) == 11
        moment = {next(iter(a)) | next(iter(b)): mat[i][j]
                  for i, a in enumerate(reg) for j, b in enumerate(reg)}
        assert all(mat[i][i] == mat[i][0] for i in range(len(reg)))
        for f in rows:
            assert sum(val*moment[x] for x, val in f.items()) == 0
        c, g, d = [], [], []
        for i in range(n):
            c.append(linear(*[(Q(b, 2), a[i]) for a, b in zip((u, w, v, z), (1, -1, 1, -1))]))
            g.append(linear(*[(Q(b, 2), a[i]) for a, b in zip((u, w, v, z), (1, 1, -1, -1))]))
            d.append(add(m[i][i], one, -Q(1, 2)))
        lam, k = Q(27, 16), Q(3, 2)
        sos = {}
        for vec, coef in [(c, 1), (d, lam**2), (g, 3)]:
            mean = linear(*[(Q(1, 3), a) for a in vec])
            sos = add(sos, mul(mean, mean), coef)
        for i, j in permutations(range(3), 2):
            odd = linear((1, c[i]), (-1, c[j]), (-lam, d[i]), (lam, d[j]))
            even = linear((1, g[i]), (-1, g[j]), (-k, m[i][j]), (k/3, one))
            sos = add(add(sos, mul(odd, odd), Q(1, 18)), mul(even, even), Q(1, 6))
        # Symmetrize in the two factors, transposition and index permutations.
        # The displayed squares already have these symmetries.
        assert not reduce_poly(add(sos, one, Q(295, 1024)))
        for i in range(n):
            assert not reduce_poly(mul(add(one, u[i], -1), add(one, w[i], -1)))
            for j in range(n):
                if i != j:
                    assert not reduce_poly(mul(add(one, u[i], -1), mul(w[i], z[j])))

    # Off-diagonal implication closure after the two row reductions above.
    for i,j,k in permutations(range(3)):
        closure = {(0,i)}
        for _ in range(3):
            closure |= {(1-t,b) for t,a in closure for b in range(3) if a != b}
        assert (1,j) in closure and (0,k) in closure and (1,i) in closure
    print("1A r=2 n=3,4: PSD rank 11 / dual <= -7/576; degree-3 SOS = -295/1024, SA implications checked")


def hyperbola(n, r):
    # Sparse Gram rows in independent centered coordinates. Use a name for each wire.
    means, rows, piv, gates, triples = [1], [{0: 1}], [1], [], []
    def new(mu, d, coeff=None):
        h = len(rows)
        means.append(mu)
        piv.append(d)
        rows.append({0: mu, h: 1, **(coeff or {})})
        return h
    u = [[new(-Q(1, 3), Q(8, 9)) for _ in range(r)] for _ in range(n)]
    v = [[new(-Q(1, 2), Q(3, 4)) for _ in range(r)] for _ in range(n)]
    for i, j in product(range(n), repeat=2):
        leaves = []
        for k in range(r):
            a, b = u[i][k], v[j][k]
            c = new(0, Q(1, 6), {a: Q(3, 4), b: Q(2, 3)})
            leaves.append(c)
            gates.append((a, b, c))
        while len(leaves) > 3:
            t = new(0, 1)
            triples.append((*leaves[:2], t, 1))
            leaves = [t]+leaves[2:]
        triples.append((*leaves, (-1)**(i == j)))
    def gram(i, j):
        return sum(a*piv[x]*rows[j].get(x, 0) for x, a in rows[i].items())
    assert all(gram(i, i) == 1 for i in range(len(rows))) and min(piv) == Q(1, 6)
    if n == 4:
        assert inertia([[gram(i, j) for j in range(len(rows))] for i in range(len(rows))]) == piv
    # Check every changed triple is consistent with every forcing pair.
    forced, leaf_pairs = {}, set()
    for a, b, c in gates:
        assert 1+means[a] == gram(a, c) and 1+means[b] == gram(b, c)
        assert 1+means[a]+means[b] == gram(a, b)
        leaf_pairs.update(combinations(sorted((a, b, c)), 2))
    for a, b, c, sign in triples:
        for x, y, z in [(a,b,c), (a,c,b), (b,c,a)]:
            assert gram(x, y) == means[z] == 0
            for w in range(1, len(rows)):
                if w in (x, y):
                    assert means[y if w == x else x] == sign*gram(w, z)
                    continue
                key = tuple(sorted((x, y, w)))
                val = sign*gram(z, w)
                assert forced.setdefault(key, val) == val
                if val:
                    assert not any(t in leaf_pairs for t in combinations(key, 2))
                    assert gram(x, w) == gram(y, w) == 0
                    assert abs(means[w])+abs(val) <= 1
    if r == 3:
        # X_a is the product of two spins in a common row, opposite parity.
        x = [gates[k][2] for k in range(3)]
        y = [gates[k+3][2] for k in range(3)]
        assert all(gram(i, j) == Q(1, 2) for i, j in zip(x, y))
        for i, j, k in permutations(range(3)):
            assert forced[tuple(sorted((x[i], x[j], x[k])))] == -1
            assert forced[tuple(sorted((y[i], y[j], y[k])))] == 1
        # In the spin ring reduce the full negative square by degree-four multiples.
        def lifted(i, j, k):
            a, b, c = 1 << i, 1 << j, 1 << k
            d, e, f = a << 3, b << 3, c << 3
            return add({a^b^d^e: 1, c^d^e: 1}, {c^d^e: -1, c^f: 1})
        square = {0: Q(21,4)}
        for i in range(3):
            square[(1 << i) ^ (8 << i)] = -3
        for i,j in combinations(range(3),2):
            four = (1 << i) ^ (8 << i) ^ (1 << j) ^ (8 << j)
            square[four] = 2
            square = add(square, lifted(i,j,3-i-j), -2)
        assert all(key.bit_count() <= 2 for key in square)
        assert sum(t*(Q(1,2) if key else 1) for key,t in square.items()) == -Q(9,4)
        assert 3-6*Q(1, 2) == 0 and 3-6*Q(1, 2)-(3*Q(1, 2))**2 == -Q(9, 4)
    print(f"1A r={r} n={n}: {len(rows)-1} wires, {len(forced)} forced distinct triples, min pivot 1/6")


def pc_check(r, n):
    # Rank of the top-degree multiplication map. Test the predicted dimension
    # of its kernel via the divided-power complex (Euler characteristic).
    m, l = 2*r*n, n*n
    def u(i, k):
        return 1 << (i*r+k)
    def v(j, k):
        return 1 << (n*r+j*r+k)
    def q(i, j):
        return {u(i, k) | v(j, k) for k in range(r)}
    top = []
    for s in range(r):
        basis = {}
        for i, j in product(range(n), repeat=2):
            row = q(i, j)
            for t in combinations(range(m), s):
                mask = sum(1 << a for a in t)
                p = {mask | x for x in row if not mask & x}
                while p and max(p) in basis:
                    p ^= basis[max(p)]
                if p:
                    basis[max(p)] = p
        expected = sum((-1)**(a-1)*comb(l+a-1, a)*comb(m, s+2-2*a)
                       for a in range(1, (s+2)//2+1))
        assert len(basis) == expected
        top.append(expected)

    def minor(ii, kk):
        return {sum(u(i, k) for i, k in zip(ii, order)) for order in permutations(kk)}
    steps = 0
    for size in reversed(range(r+1)):
        for ii in combinations(range(r+1), size):
            j = next(x for x in range(r+1) if x not in ii)
            for kk in combinations(range(r), size):
                p = set()
                for i in ii+(j,):
                    c = minor(tuple(a for a in ii+(j,) if a != i), kk)
                    for t in q(i, j) | ({0} if i == j else set()):
                        p ^= {a | t for a in c}
                for k in set(range(r))-set(kk):
                    p ^= {x | v(j, k) for x in minor(ii+(j,), kk+(k,))}
                assert p == minor(ii, kk)
                steps += 1
    print(f"1B PC n={n} r={r}: ranks {top}, {steps} descent identities, degree {r+2}")


def xor_sum(xs):
    x = 0
    for a in xs:
        x ^= a
    return x


def combine(cols, x):
    return xor_sum(cols[i] for i in bits(x))


def solve(cols, target):
    basis = {}
    for i, x in enumerate(cols):
        y = 1 << i
        while x and x.bit_length() in basis:
            z, w = basis[x.bit_length()]
            x, y = x ^ z, y ^ w
        if x:
            basis[x.bit_length()] = (x, y)
    ans = 0
    while target:
        z, w = basis[target.bit_length()]
        target, ans = target ^ z, ans ^ w
    return ans


def recover(n, r, unit, beta):
    """Only q(e_i), polarization and dimensions are supplied."""
    d = 2*n*r
    mask = (1 << d)-1
    ids = range(d)
    def col(t, j):
        return (t >> (j*d)) & mask
    def mm(t, u):
        return sum(xor_sum(col(t, k) for k in bits(col(u, j))) << (d*j) for j in ids)
    def rank(t):
        return len(span(col(t, j) for j in ids))
    ident = sum(1 << (j*d+j) for j in ids)
    def pol(x, y):
        return xor_sum(combine(beta[i], y) for i in bits(x))
    def equations():
        for i, j in product(ids, repeat=2):
            rows = [0]*(n*n)
            for h in ids:
                for z in bits(beta[h][j]):
                    rows[z] ^= 1 << (i*d+h)
                for z in bits(beta[i][h]):
                    rows[z] ^= 1 << (d*d+j*d+h)
            yield from rows
    adj = list(kernel(equations(), 2*d*d))
    low = (1 << (d*d))-1
    alg = [a & low for a in adj]
    assert len(span(alg)) == len(adj) == 2*r*r
    def star(a):
        return combine(adj, solve(alg, a)) >> (d*d)
    def commute(space, elts, twist=False):
        constraints = [xor_sum((mm(x, b) ^ mm(mm(b, b) if twist else b, x))
                               << (i*d*d) for i, b in enumerate(elts)) for x in space]
        # Kernel of a list of columns by incremental elimination.
        piv, ans = {}, []
        for x, a in zip(constraints, space):
            while x and x.bit_length() in piv:
                z, b = piv[x.bit_length()]
                x, a = x ^ z, a ^ b
            if x:
                piv[x.bit_length()] = (x, a)
            else:
                ans.append(a)
        return ans

    center = commute(alg, alg)
    assert len(center) == 2
    side = next(x for x in center if x != ident)
    assert mm(side, side) == side and side ^ star(side) == ident
    def singular(e, corner):
        # Grow a commutative algebra and test its Frobenius map.
        sub = [e]
        while True:
            a = next(x for x in commute(corner, sub) if x not in (0, e)
                     and len(span(sub+[x])) > len(sub))
            sub = span(sub+[mm(b, a) for b in sub])
            while True:
                new = span(sub+[mm(x, y) for x in sub for y in sub])
                if len(new) == len(sub):
                    break
                sub = new
            for fix in (0, 1):
                out = []
                piv = {}
                for x in sub:
                    z = mm(x, x) ^ (x if fix else 0)
                    while z and z.bit_length() in piv:
                        y, a = piv[z.bit_length()]
                        z, x = z ^ y, x ^ a
                    if z:
                        piv[z.bit_length()] = (z, x)
                    elif x != e:
                        out.append(x)
                if out:
                    return out[0]
            x = commute(corner, sub, True)[0]
            if rank(x) < rank(e):
                return x
            y = e
            for _ in sub:
                y = mm(x, y)
            if y == e:
                return x ^ e
            # y centralizes sub and is outside it, guaranteeing another iteration.

    e = side
    sizes = [rank(e)]
    while rank(e) > n:
        corner = span(mm(e, mm(t, e)) for t in alg)
        a = singular(e, corner)
        assert 0 < rank(a) < rank(e)
        h = combine(corner, solve([mm(a, mm(t, a)) for t in corner], a))
        e = mm(a, h)
        assert mm(e, e) == e
        sizes.append(rank(e))
    xs = span(col(e, i) for i in ids)
    ys = span(col(star(e), i) for i in ids)
    basis = [pol(x, y) for x in xs for y in ys]
    assert len(span(basis)) == n*n
    # Certify a rank-r flattening of the oriented bilinear tensor.
    other = star(side)
    coeff = [[solve(basis, pol(col(side, i), col(other, j))) for j in ids] for i in ids]
    assert all(combine(basis, coeff[i][i]) == unit[i] for i in ids)
    assert all(combine(basis, coeff[i][j] ^ coeff[j][i]) == beta[i][j]
               for i, j in product(ids, repeat=2))
    flat = [sum(((coeff[a][b] >> (n*i+j)) & 1) << (d*j+b)
                for j in range(n) for b in ids) for i in range(n) for a in ids]
    assert len(span(flat)) == r
    assert len(span([combine(beta[i], 1 << j) for i in ids for j in ids])) == n*n
    assert len(span([sum(z << (n*n*j) for j,z in enumerate(row)) for row in beta])) == d
    return xor_sum(basis[i*n+i] for i in range(n)), sizes


def scramble():
    rng = Random(1501)
    def change(m):
        a = [1 << i for i in range(m)]
        rng.shuffle(a)
        for _ in range(13*m):
            i, j = rng.sample(range(m), 2)
            a[i] ^= a[j]
        return a
    for n, r in [(3, 2), (4, 2), (4, 3), (5, 4)]:
        d = 2*n*r
        ins, outs = change(d), change(n*n)
        def uv(x):
            x = combine(ins, x)
            u = [(x >> (r*i)) & ((1 << r)-1) for i in range(n)]
            v = [(x >> (n*r+r*j)) & ((1 << r)-1) for j in range(n)]
            return combine(outs, sum(((a & b).bit_count() % 2) << k
                                     for k, (a,b) in enumerate(product(u, v))))
        unit = [uv(1 << i) for i in range(d)]
        beta = [[uv((1 << i) ^ (1 << j)) ^ unit[i] ^ unit[j]
                 for j in range(d)] for i in range(d)]
        avoided, sizes = recover(n, r, unit, beta)
        if n == 3:
            # The polar is unchanged by a linear error but the value test rejects it.
            bad = unit[:]
            bad[0] ^= 1
            try:
                recover(n, r, bad, beta)
            except AssertionError:
                pass
            else:
                raise AssertionError("linear error accepted")
        decoded = solve(outs, avoided)
        assert len(span((decoded >> (i*n)) & ((1 << n)-1) for i in range(n))) == n
        if n == 3:
            assert all(uv(i) != avoided for i in range(1 << d))
            hist = {}
            for vec in range(1, 1 << (n*n)):
                polrank = len(span(sum(((vec & x).bit_count() % 2) << j for j, x in enumerate(row))
                                   for row in beta))
                hist[polrank] = hist.get(polrank, 0)+1
            assert hist == {4: 49, 8: 294, 12: 168}
        print(f"2A scrambled ({n},{r}) ranks {sizes} -> 0x{avoided:x}, decoded rank {n}")


def rigidity():
    for n in range(2, 10):
        for r in range(1, n):
            # All disjoint blocks of size floor(n/(r+1)).
            width = n//(r+1)
            rows = [((1 << width)-1) << (i*width) for i in range(r+1)]
            assert all(combine(rows, x).bit_count() == width*x.bit_count()
                       for x in range(1, 1 << (r+1)))
            assert len(span(rows[:-1]+[0])) == r
        pair = [(1 << ((n+1)//2))-1, ((1 << ((n+1)//2))-1) << (n//2)]
        assert min(max(min(x.bit_count(), (x ^ a).bit_count()) for x in pair)
                   for a in range(1 << n)) == n//2
    # A pointwise row-radius decision procedure by enumerating row spaces, n=3.
    vals = tuple(range(8))
    def radius(mat, r):
        return min(max(min((x ^ combine(base, t)).bit_count() for t in range(1 << r)) for x in mat)
                   for base in combinations(vals, r))
    assert [max(radius(mat, r) for mat in combinations(vals, 3)) for r in range(3)] == [3, 1, 1]
    # Distinct P5 supports, common nonlinear pair. Four linear triples XOR to zero.
    triples = [(0,1,2), (0,3,4), (1,3,5), (2,4,5)]
    rows = [sum(1 << i for i in t) for t in triples]
    assert xor_sum(rows) == 0 and len(span(rows)) == 3
    assert len(span([1 << 6, 1 << 7])) == 2
    for x in range(256):
        vals = [((row & x).bit_count() % 2) ^ int(x & 192 == 192) for row in rows]
        assert xor_sum(vals) == 0
    for tau, sigma, eta in product((-1,1), repeat=3):
        # Two private directions of weights 1/4 and 3/4 per compiled gate.
        basis = [{i: 1} for i in range(9)]
        diag = [1]*9
        for tri in triples:
            a,b,c = [i+1 for i in tri]
            r = len(basis)
            basis.extend([{0:Q(tau,2),7:Q(tau,2),8:Q(tau,2),r:1},
                          {a:Q(sigma*tau,2),r+1:1}])
            diag.extend([Q(1,4),Q(3,4)])
        mat = [[sum(diag[i]*w*col.get(i,0) for i,w in row.items())
                for col in basis] for row in basis]
        assert inertia(mat) == diag
        for j, (a,b,c) in enumerate(triples):
            r = 9+2*j
            assert all(mat[r][i] == Q(tau,2) for i in [0,7,8])
            for x,y,z,t in [(a+1,r,r+1,sigma),(b+1,c+1,r+1,eta)]:
                for i1,i2,i3 in permutations((x,y,z)):
                    assert mat[i1][i2] == t*mat[0][i3]
    print("2B-C radius n=3: 3,1,1; rank-one pair n=2..9; P5 4-output dependency 256/256")


def projective():
    mult = [[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]]
    points = [x for x in product(range(4), repeat=3) if next((a for a in x if a), 0) == 1]
    adj = [set() for _ in range(42)]
    edges = []
    for i, j in product(range(21), repeat=2):
        if not xor_sum(mult[x][y] for x, y in zip(points[i], points[j])):
            adj[i].add(21+j)
            adj[21+j].add(i)
            edges.append((i, 21+j))
    assert len(edges) == 105 and all(len(a) == 5 for a in adj)
    assert all(len(adj[i] & adj[j]) == 1 for i, j in combinations(range(21), 2))
    assert all(bool((x & y).bit_count() % 2) == (x != (2*(y % 2)+y//2))
               for x, y in product((1,2,3), repeat=2))
    count = 0
    for i, j, k in combinations(range(21), 3):
        lines = [next(iter(adj[a] & adj[b])) for a,b in [(i,j),(j,k),(k,i)]]
        if len(set(lines)) < 3:
            continue
        count += 1
        cycle = [i, lines[0], j, lines[1], k, lines[2]]
        vertices = set(cycle)
        assert all((len(adj[x] & vertices) == 2 if x in vertices else len(adj[x] & vertices) <= 1)
                   for x in range(42))
        if count == 1:
            positive = {(i, lines[0])}
            for a in cycle[2:]:
                b = min(adj[a]-vertices)
                positive.add(tuple(sorted((a,b))))
    assert count == 1120 and len(positive) == 5
    active = sorted({v for edge in positive for v in edge})
    induced = [(active.index(x), active.index(y), int((x,y) in positive))
               for x,y in edges if x in active and y in active]
    assert len(active) == 10
    assert not any(all((colors[x] != colors[y]) == val for x,y,val in induced)
                   for colors in product(range(3), repeat=10))
    # Replay every old weight-0/1/2 output directly via two dot coordinates.
    for w in range(3):
        for hits in combinations(range(210), w):
            target = xor_sum(1 << (h//2) for h in hits)
            pins = sum(1 << (h//2) for h in hits if h % 2)
            a, b = [sum(1 << i for i, (x,y) in enumerate(edges) if x in side and y in side)
                    for side in ([set(edges[t]) for t in bits(target)]+[set(), set()])[:2]]
            assert a ^ b == target
            pins ^= b
            assert a ^ pins == sum(1 << (h//2) for h in hits if not h % 2)
    print("3A PG(2,4): 1120 hexagons; 22156 replays; w*=5; positive edge indices",
          sorted(edges.index(t) for t in positive))


def signed_bound():
    p, slope, margin = Q(328, 1000), Q(943, 100), Q(2189, 1000)
    split, grid = Q(23, 100), 10000
    for b in (Q(11,10), 2*p):
        a0 = 3*(p+b)-1-margin
        c = 4*(p+b)**2
        for i, (A, B, C) in enumerate([(slope, a0-c/b, 1),
                                        (slope*b, a0*b+slope*p-c, a0*p)]):
            assert A > 0
            if (b == 2*p) == (i == 0):
                assert B*B < 4*A*C
            else:
                assert A*split**2+B*split+C > 0
                assert (2*A*split+B)*(1 if b == 2*p else -1) > 0
    assert slope/(margin-Q(2, grid)) < Q(4309, 1000)
    # Live deterministic rational trajectory with signed overlaps and repeats.
    n = 6
    d = n+1
    N = (4309*d+999)//1000
    rng = Random(1503)
    def outer(u, v):
        return [[x*y for y in v] for x in u]
    def plus(*terms):
        return [[sum(s*t[i][j] for s,t in terms) for j in range(d)] for i in range(d)]
    def trace(a, b):
        return sum(a[i][j]*b[j][i] for i,j in product(range(d), repeat=2))
    def inverse(t):
        aug = [list(map(Q, row))+[Q(i == j) for j in range(d)] for i,row in enumerate(t)]
        for i in range(d):
            aug[i] = [x/aug[i][i] for x in aug[i]]
            for j in range(d):
                if i != j:
                    aug[j] = [x-aug[j][i]*y for x,y in zip(aug[j],aug[i])]
        return [row[d:] for row in aug]
    def vec(idxs):
        v = [0]*d
        for j in idxs:
            v[j] += rng.choice([-1,1])
        return v
    gates = []
    for _ in range(N):
        u = vec([rng.randrange(1,d)])
        v = vec([rng.randrange(1,d),rng.randrange(1,d)])
        v[0] = 1
        U, V = outer(u,u), outer(v,v)
        gates.append((u, v, U, V, plus((1,U),(p,V)), plus((1,outer(u,v)),(1,outer(v,u)))))
    D = plus(*[(1,g[4]) for g in gates])
    S = plus((1,D), (Q(1,grid), [[int(i == j) for j in range(d)] for i in range(d)]))
    choices, cost, signs = [], 0, []
    for u,v,U,V,B,E in gates:
        sinv = inverse(S)
        q = trace(sinv, B)
        b = Q(11,10) if q <= split else 2*p
        w = 4*(p+b)
        a = max(w*w/(4*b)-1/q, w*w*q/(4*(b*q+p)))
        a = Q(-((-a*grid)//1),grid)
        assert a-3*(p+b)+1 <= slope*q-margin+Q(1,grid)
        D = plus((1,D),(-1,B))
        trial = []
        for s in (-1,1):
            T = plus((1,S),(a,U),(b,V),(-s*w/2,E))
            assert len(inertia(T)) == d
            trial.append((trace(inverse(T),D),s,T))
        psi, s, S = min(trial)
        assert psi <= trace(sinv,D)
        choices.append(b)
        cost += q
        signs.append(s)
    assert cost <= d
    for x in product((-1,1), repeat=n):
        def evaluate(v):
            return sum(a*b for a,b in zip((1,)+x,v))
        assert any(s*evaluate(g[0])*evaluate(g[1]) < 0 for s,g in zip(signs,gates))
    print(f"3A signed: m={n}, N={N}, branch counts {choices.count(Q(11,10))}/{choices.count(2*p)}, 0/64")


def matched():
    # s0,s1,s2, then two disjoint triples (b,c,d) or (w,u,d)
    for mux in (False, True):
        target = [(1,-1,1), (1,1,-1)]
        gates = [(i,3+3*k,4+3*k,5+3*k,target[k][i]) for k in range(2) for i in range(3)]
        # Spin polynomials with squarefree XOR multiplication.
        def moment(mask):
            idx = list(bits(mask))
            if not idx or (not mux and idx == [3,6]):
                return 1
            for k in range(2):
                b, c, d = 3+3*k, 4+3*k, 5+3*k
                if mux and idx == [b,c]:
                    return -1
                if not mux and idx == [b]:
                    return -1
                if len(idx) == 3 and idx[0] < 3:
                    a = idx[0]
                    if idx[1:] == [c,d]:
                        return (-1 if mux else 1)*target[k][a]
                    if mux and idx[1:] == [b,d]:
                        return target[k][a]
                    if not mux and idx[1] < 3 and idx[2] == b:
                        return -2*target[k][a]*target[k][idx[1]]
            return 0
        single = [0]+[1 << i for i in range(9)]
        assert len(inertia([[moment(x ^ y) for x in single] for y in single])) == 8
        eqs = 0
        for i,b,c,d,t in gates:
            a, x, y, z = [1 << j for j in (i,b,c,d)]
            if mux:
                polys = [{x:1,z:-t,a^x:1,a^z:-t}, {y:1,z:-t,a^y:-1,a^z:t},
                         {x^z:1,y^z:1,0:-t,x^y:-t}]
            else:
                polys = [{y:1,z:-t,a^y:1,a^z:-t}, {y:1,z:-t,x^y:1,x^z:-t},
                         {y^z:2,0:-t,a:-t,x:-t,a^x:t}]
            for p in polys:
                for h in single:
                    assert sum(v*moment(h ^ u) for u,v in p.items()) == 0
                    eqs += 1
            # The quadratic and cubic ideals have dimensions 3 and 7.
            if i == 0:
                fibre = [j for j in range(1 << 9) if j & ~(a|x|y|z) == 0 and
                         all(sum(v*(-1)**((u & j).bit_count()) for u,v in p.items()) == 0 for p in polys)]
                assert len(fibre) == 8
                for degree in [2,3]:
                    tests = [q for q in range(1 << 9) if q & ~(a|x|y|z) == 0 and q.bit_count() <= degree]
                    prod = [[p.get(q ^ h,0) for q in tests] for p in polys
                            for h in ([0] if degree == 2 else [0,a,x,y,z])]
                    for vectors, expected in [([ [(-1)**((q & j).bit_count()) for q in tests]
                                                for j in fibre],8), (prod,len(tests)-8)]:
                        assert len(inertia([[sum(a1*b1 for a1,b1 in zip(row,col)) for col in vectors]
                                            for row in vectors])) == expected
            for j in range(1 << 9):
                def at(q):
                    return (-1)**((q & j).bit_count())
                truth = at(z)*(at(x) if at(a) == 1 else at(y)) if mux else (
                    at(y ^ z)*(-1 if at(a) == at(x) == -1 else 1))
                assert (truth == t) == all(sum(v*at(u) for u,v in p.items()) == 0 for p in polys)
        # Four-wire gate tables, followed by the forced shared-pair cancellation.
        for k in range(2):
            rel = set()
            for a,b,c,x,y,z in product((-1,1), repeat=6):
                out = tuple(z*(x if s == 1 else y) if mux else
                            y*z*(-1 if s == x == -1 else 1) for s in (a,b,c))
                if out == target[k]:
                    assert (x == -y if mux else x == -1)
                    rel.add(a*b)
            assert rel == {target[k][0]*target[k][1]}
        assert target[0][1] != target[1][1]
        # After mixed columns force XOR, two degree-three lifts determine E[a0*a1].
        assert {col[1]*col[0] for col in target} == {-1,1}
        print(f"3B {'mux' if mux else 'AND'}: {eqs} lifted identities, rank 8, level-two pair signs -1,+1")


def local_law():
    # r=4, compact 2+2 label test. Every deletion has constant multiplicity.
    pairs = [(a,b) for a,b in permutations(range(1,16),2)]
    for y in range(16):
        hist = [{} for _ in range(4)]
        for left in pairs:
            for right in pairs:
                val = sum(((a & b).bit_count() % 2) << i
                          for i,(a,b) in enumerate(product(left, right)))
                if val != y:
                    continue
                lab = left+right
                for i, h in enumerate(hist):
                    key = lab[:i]+lab[i+1:]
                    h[key] = h.get(key,0)+1
        assert all(len(set(h.values())) == 1 for h in hist)
    # Upper-bound covering for all fixed first four rows in rank three.
    for u in product(range(8), repeat=4):
        outputs = {sum(((a & v).bit_count() % 2) << i for i,a in enumerate(u)) for v in range(8)}
        assert any(1 << i not in outputs for i in range(4))
    print("1A local law: 16 pair matrices, 64 deletions; 4096/4096 bad-column covers")


def main():
    rank_two()
    local_law()
    for n, r in [(4,3), (5,3), (7,3), (4,4), (5,5), (6,6)]:
        hyperbola(n, r)
    for r,n in [(2,3), (2,4), (3,4), (3,5), (3,7), (4,5)]:
        pc_check(r, n)
    scramble()
    rigidity()
    projective()
    signed_bound()
    matched()
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    names = {a.name for a in tree.body if isinstance(a, ast.FunctionDef)}
    calls = {a.func.id for a in ast.walk(tree) if isinstance(a, ast.Call) and isinstance(a.func, ast.Name)}
    assert not names-calls, names-calls
    print(f"OK: 0/{len(names)} unused top-level functions")


if __name__ == "__main__":
    main()
