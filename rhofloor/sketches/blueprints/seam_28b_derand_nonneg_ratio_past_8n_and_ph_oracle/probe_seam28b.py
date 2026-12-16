"""Exact finite controls for Seam 28B. Run the command in SEAM_REPORT.md."""
import os
import resource
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert os.nice(0) >= 10 and os.sched_getaffinity(0) == {5}
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30


def logceil(n):
    assert n >= 1
    return (n - 1).bit_length()


def mask(values):
    return sum(int(x) << j for j, x in enumerate(values))


def bit(x, i):
    return (x >> i) & 1


def gf_mul(x, y, poly):
    q = 1 << (poly.bit_length() - 1)
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >= q:
            x ^= poly
        y >>= 1
    return z


def mat_rank(columns):
    pivots = {}
    for v in columns:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def vandermonde():
    # Direct and grouped syndrome circuits versus cut ranks on all partitions.
    for t, poly, d in [(3, 11, 4), (4, 19, 5)]:
        n = 1 << t
        cols = []
        for i in range(n):
            v, a = 0, 1
            for j in range(d - 1):
                v |= a << (t * j)
                a = gf_mul(a, i, poly)
            cols.append(v)
        h = mat_rank(cols)
        assert h <= t * (d - 1)
        assert all(mat_rank(c) == d - 1 for c in combinations(cols, d - 1))
        checks = [mask(bit(v, j) for v in cols) for j in range(t * (d - 1))]
        g = max(1, (len(checks)).bit_length() - 1)
        cost = 0
        for i in range(0, n, g):
            size = min(n-i, g)
            cost += (1 << size) - 1 - size
        cost += len(checks) * (((n+g-1)//g) - 1) + len(checks)-1
        assert cost < ((n+g-1)//g) * ((1 << g) + len(checks))
        accepted = 0
        cuts = Counter()
        for x in range(1 << n):
            syn = 0
            for j in range(n):
                if bit(x, j):
                    syn ^= cols[j]
            out = 0
            for i in range(0, n, g):
                vals = [0]
                for j in range(i, min(i+g, n)):
                    vals += [a ^ bit(x, j) for a in vals]
                out ^= mask(vals[(r >> i) & (len(vals)-1)] for r in checks)
            assert out == syn
            if syn == 0:
                accepted += 1
                assert not x or x.bit_count() >= d
            parts = [[v for j, v in enumerate(cols) if bit(x, j) == b] for b in (0, 1)]
            rank = sum(map(mat_rank, parts)) - h
            assert 0 <= rank <= h
            if n == 8:
                S, T = [{reduce(int.__xor__, a, 0)
                         for i in range(len(C)+1) for a in combinations(C, i)} for C in parts]
                assert len(S & T) == 1 << rank
            cuts[rank] += 1
        assert accepted == 1 << (n-h)
        print("Vandermonde", n, h, accepted, sorted(cuts.items()))
    # Two repetitions glued by XORs. Every site resists, and both cores are trees.
    for m in range(4, 17):
        words_out = Counter((a ^ b)*((1 << m)-1) for a, b in product(range(2), repeat=2))
        assert len(words_out) == 2 and set(words_out.values()) == {2}
        assert m + 2*(m-2) == 3*m - 4
        assert 5*(m-1)-2*m == 3*m-5


def transition(traces, assignments, n, limit):
    # Each trace is (visible bits in site order, internal wire bits).
    # A state is the actual binary string across a cut, not a rank bound.
    outputs = set(w for w, _ in traces)
    W = max(map(len, assignments))
    classes = []
    for j, cut in enumerate(assignments):
        groups = defaultdict(lambda: (set(), set()))
        for x, wires in traces:
            a, b = groups[wires & sum(1 << i for i in cut)]
            a.add(x & ((1 << j)-1))
            b.add(x >> j)
        for a, b in groups.values():
            assert all((u | (v << j)) in outputs for u in a for v in b)
            if min(len(a), len(b)) > limit:
                return False
        classes.append(groups)
    if len(outputs) <= limit:
        return True
    buckets = defaultdict(set)
    for x, wires in traces:
        for j in range(1, n+1):
            label = wires & sum(1 << i for i in assignments[j])
            a, b = classes[j][label]
            if len(a) > limit:
                prev = wires & sum(1 << i for i in assignments[j-1])
                assert len(classes[j-1][prev][0]) <= limit and len(b) <= limit
                buckets[j, prev, label, bit(x, j-1)].add(x)
                break
        else:
            assert False
    assert all(len(s) <= limit**2 for s in buckets.values())
    assert len(outputs) <= len(buckets)*limit**2 <= n*(1 << (W+3))*limit**2
    return True


def width_checks():
    rng = Random(2801)
    count = 0
    # Arbitrary cyclic local supports, including multiple traces per input.
    for n in (4, 5, 6, 7):
        cuts = [()] + [(n-1, i-1) for i in range(1, n)] + [()]
        for _ in range(85):
            tables = [rng.randrange(1, 256) for _ in range(n)]
            traces = []
            for w in range(1 << n):
                choices = [[x for x in range(2)
                            if bit(t, 4*x+2*bit(w,(i-1)%n)+bit(w,i))]
                           for i,t in enumerate(tables)]
                traces.extend((mask(x),w) for x in product(*choices))
            for limit in (1, 2, 3, 4):
                count += transition(traces, cuts, n, limit)
    # Path layout on a cubic multigraph: suppress a subdivided edge and pendant tree.
    for n in (4, 6):
        E = [(i,(i+1)%n) for i in range(n)] + [(i,i+n//2) for i in range(n//2)]
        for order in permutations(range(n)):
            def width(edges, seq):
                return max(sum((seq.index(a)<j) != (seq.index(b)<j) for a,b in edges)
                           for j in range(len(seq)+1))
            m = width(E, order)
            new = E[1:] + [(0,n),(n,1),(n,n+1),(n+1,n+2),(n+1,n+3)]
            j = min(order.index(0),order.index(1))+1
            assert width(new,order[:j]+(n,n+1,n+2,n+3)+order[j:]) <= m+2
    # Exact rational trigonometric enclosures via Machin and alternating sums.
    def atan_bounds(q):
        s = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(12))
        return s, s+F(1,25*q**25)
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    lo,hi = 16*a-4*d,16*b-4*c
    assert 3 < lo < hi < 4
    def cosine(x, m):
        return sum(F((-1)**j,factorial(2*j))*x**(2*j) for j in range(m+1))
    assert cosine(F(4,3)*lo*F(139823,10**6), 8) < F(5,6)
    assert cosine(F(4,3)*hi*F(139822,10**6), 9) > F(5,6)
    coeff = 3+F(2500000,139823)
    assert coeff > F(20879,1000) and (coeff+2)*F(1,5) > F(4575,1000)
    for n in range(3, 90):
        for s in range(n-1, 6*n):
            copies = 2*s-(s-1)-n
            assert s+copies-1 == 2*s-n
            assert (5*(2*s-n)+n)//2 == 5*s-2*n
    print("Transition controls", count, "safe volume coefficient", coeff)


# Seam 27B's recursive integer transform, included here to test the large endpoint.
def ntt(xs, root, modulus):
    if len(xs) == 1:
        return list(xs)
    a, b = (ntt(xs[j::2], root * root % modulus, modulus) for j in range(2))
    out = [0] * len(xs)
    z = 1
    for j, (x, y) in enumerate(zip(a, b)):
        out[j], out[j + len(a)] = (x + z*y) % modulus, (x - z*y) % modulus
        z = z * root % modulus
    return out


def params(r):
    length = 4
    while (2*length*logceil(r))**2 <= r:
        length *= 2
    assert r % length == 0
    a = r//length
    p = length*((2*a+logceil(length)+2+length-1)//length)
    return length, a, p


def negacyclic(x, y, r):
    mod = 2**r+1
    assert 0 <= x < mod and 0 <= y < mod
    if max(x, y) == mod-1:
        return (-min(x, y)) % mod
    if r <= 128:
        return x*y % mod
    length, a, p = params(r)
    ring = 2**p + 1
    assert length*a == r and p < r and p % length == 0
    assert (1 << (2*a+1)) * length < ring
    twist = 2**(p//length)
    w = twist*twist % ring
    assert pow(w, length//2, ring) == ring-1

    def encode(z):
        digits = [(z >> (i*a)) % 2**a for i in range(length)]
        return ntt([u*pow(twist, j, ring) % ring for j, u in enumerate(digits)], w, ring)

    vs = [negacyclic(u, v, p) for u, v in zip(encode(x), encode(y))]
    inv = pow(length, -1, ring)
    ds = ntt(vs, pow(w, -1, ring), ring)
    ds = [v*inv*pow(twist, -i, ring) % ring for i, v in enumerate(ds)]
    ds = [v if 2*v < ring else v-ring for v in ds]
    return sum(v << (a*i) for i, v in enumerate(ds)) % mod


def fast_product(x, y, b):
    assert 0 <= x < 1 << b and 0 <= y < 1 << b
    return negacyclic(x, y, 1 << logceil(2*b))


def transform_checks():
    rng = Random(2810)
    for b in (129, 512, 2048, 4096):
        for _ in range(6):
            x,y = rng.getrandbits(b),rng.getrandbits(b)
            assert fast_product(x,y,b) == x*y
    for j in (8,10,14,16):
        r = 1 << j
        for x,y in (((1<<r)-1,(1<<r)-3), (1<<r,1<<r), (rng.getrandbits(r),rng.getrandbits(r))):
            assert negacyclic(x,y,r)==x*y%((1<<r)+1)
    for j in range(8,256):
        r = 1 << j
        while r>128:
            length,a,p = params(r)
            assert 4*p<=3*r and p>=2*a+logceil(length)+2 and p%length==0
            r = p
    print("Transform products",24,"ring cases",12)


def phase(A, u, v, q):
    # Numerator in Z[z]/(z^(q/2)+1). Denominator q.
    r = [0]*(q//2)
    for j in range(q):
        for x, sign in ((0, 1), (A-u, -1)):
            y = (x+j*(v-u)) % q
            r[y % (q//2)] += (q-1-j)*sign*(1 if y < q//2 else -1)
    return tuple(r)


def pairs():
    tests = 0
    for q in (2, 4, 8, 16, 32, 64):
        for u, v in permutations(range(q), 2):
            for i, a in enumerate((u, v)):
                assert phase(a,u,v,q) == (q*i,) + (0,)*(q//2-1)
                tests += 1
    assert phase(2,0,1,4) == (4,4)
    # Exhaust the support predicates on two binary candidates and two positions.
    # Then stress the prefix search with all subsets of the possible valid words.
    def ok(a, g):
        return all(bit(g, 2*i+b) == int(a[i] == 1-b)
                   for i in (0,1) for b in (0,1))
    words2 = list(product(range(2), repeat=2))
    for g in range(16):
        assert sum(ok(a,g) for a in words2) <= 1
    for universe in range(1 << 8):
        blocked = {x for x in range(8) if bit(universe,x)}
        if len(blocked) == 8:
            continue
        j = 0
        for k in (2,1,0):
            if all(j+y in blocked for y in range(1 << k)):
                j += 1 << k
        assert j == min(set(range(8)) - blocked)
    words4 = list(product(range(4), repeat=4))
    for a,b in combinations(words4,2):
        j = next(i for i in range(4) if a[i]!=b[i])
        u,v = a[j],b[j]
        assert a[j]==u and b[j]==v and u!=v
    # Size, tail, and one-hot subset OR implementation.
    for j in (16, 24, 32, 64, 80):
        m = 1 << j
        for b in (m//(j*logceil(j)),j*logceil(j),j*j):
            s = m*b//(100*logceil(m*b))
            n = m+2*b
            assert 2*s*(9+3*logceil(3*s+n+1)) < m*b
    for t in range(1, 8):
        for pos in range(t):
            vals = [0]
            for j in range(t):
                vals += [a | (j == pos) for a in vals]
            assert all(vals[i] == bit(i,pos) for i in range(1 << t))
    print("Pair phases", tests, "conflicts", comb(len(words4),2))


# The two-site and theta catalogs adapt the exhaustive method of Seam 26B.
B, R, T = range(2), range(4), range(16)


def words(n):
    return product(B, repeat=n)


def mm(a, b):
    return mask(any(bit(a, 2 * i + k) and bit(b, 2 * k + j) for k in B) for i, j in words(2))


M = [[mm(a, b) for b in T] for a in T]
H = {(M[a][c], M[a][d], M[b][c], M[b][d]) for a, b, c, d in product(T, repeat=4)}
# Independently relabel the two endpoints of a chain.
G = sorted({min(tuple(M[M[s][x]][t] for x in h) for s, t in product((6, 9), repeat=2)) for h in H})
D = {h: tuple(mask(bool(x & m) for x in h) for m in T) for h in G}
assert (len(H), len(G)) == (8776, 2344)


@lru_cache(None)
def candidates(q):
    return [h for h in G if q.issubset(D[h])]


def path2(data, x, y, i, j):
    return sum(bit(data[x], 2 * i + t) * bit(data[2 + y], 2 * t + j) for t in B)


def flatten(f, p):
    return tuple(mask(f[sum(x << i for x, i in zip(u + v, p))] for u in words(2)) for v in words(3))


def outside(dt):
    # Third site at the first boundary index of the pair. The opposite network
    # is four arbitrary masks, one for each setting of the untouched two bits.
    for h in candidates(frozenset(dt)):
        for u, v in product(T, repeat=2):
            pre = [
                [m for m in T if D[h][M[u][m]] == i and D[h][M[v][m]] == j] for i, j in zip(dt[:4], dt[4:])
            ]
            yield from product(*pre)


def outer(i, j):
    return sum(j << (4 * k) for k in R if bit(i, k))


def center_pairs():
    # A central mask on (i,k)|(j,l) is a union of four rectangles.
    # The two slices must use the SAME row and column generators.
    db = defaultdict(set)
    for (a, b), (c, d) in product(combinations(T, 2), repeat=2):
        sets = {0}
        for x, y in product((a, b), (c, d)):
            sets.update({z | outer(x, y) for z in sets})
        for z in sets:
            db[z].update(sets)
    assert len(db) == 8776
    return db


@lru_cache(None)
def contributions(h, k):
    return tuple(
        mask(bit(u, 2 * (i // 2) + j // 2) & bit(v, 2 * (i % 2) + j % 2) for u, v in product(h, k))
        for i, j in product(R, repeat=2)
    )


def matching(m, z, db):
    # Keep even positions contributing no exterior 1. Dropping them could
    # invalidate a common-generator representation.
    possible = {0: 0}
    for i, u in enumerate(m):
        if not u & ~z:
            possible.update({x | (1 << i): v | u for x, v in possible.items()})
    return [x for x, v in possible.items() if v == z and x in db]


def layouts():
    for e in range(5):
        a, *rest = [x for x in range(5) if x != e]
        for b in rest:
            c, d = [x for x in rest if x != b]
            yield a, b, c, d, e
            yield a, b, d, c, e



def theta(t, db):
    for a, b, c, d, e in layouts():
        v = flatten(t, (a, b, c, d, e))
        w = flatten(t, (c, d, a, b, e))
        targets = [sum(w[2 * i + j] << (4 * i) for i in R) for j in B]
        for h, k in product(candidates(frozenset(v)), candidates(frozenset(w))):
            m = contributions(h, k)
            x = matching(m, targets[0], db)
            if not x:
                continue
            y = matching(m, targets[1], db)
            for j, l in product(x, y):
                if l in db[j]:
                    yield (a, b, c, d, e), h, k, (j, l)

def mm_int(a,b):
    return tuple(a[i]*b[j]+a[i+1]*b[j+2] for i in (0,2) for j in B)


def total_witness():
    f = 0xB20941F6
    t = tuple(bit(f,i) for i in range(32))
    I, X, Y = (1,0,0,1), (0,1,0,1), (0,0,1,0)
    E = ((-1,0,1,1),(1,0,0,0))
    h, a, b = (1,8,9,6), (1,8,5,9), (6,13,4,2)

    def residual(r):
        x,y,z,w,e = [bit(r,i) for i in (1,4,2,3,0)]
        c = (6,9)[e]
        d = (3,13)[e]
        return sum(path2(a,x,y,i,j)*path2(b,z,w,k,l)*bit(c,2*i+k)*bit(d,2*j+l)
                   for i,j,k,l in words(4))

    for r in range(32):
        A = I
        for j,Xj in enumerate((X,Y,X,Y)):
            A = mm_int(A,Xj if bit(r,j) else I)
        assert sum(x*y for x,y in zip(A,E[bit(r,4)])) == t[r]
        assert sum(path2(h,bit(r,0),bit(r,1),u,v)
                   * residual(16*u+8*v+4*bit(r,2)+2*bit(r,3)+bit(r,4))
                   for u,v in words(2)) == t[r]

    for j in range(5):
        assert {(0,1),(1,0)} <= {(t[r], t[r+(1<<j)]) for r in range(32) if not bit(r,j)}
    # A fooling four is a support certificate. Also compute ordinary rank by minors.
    ranks = []
    def det(M):
        if len(M)==1:
            return M[0][0]
        return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]]) for i,v in enumerate(M[0]))
    for p in combinations(range(5),2):
        q = tuple(i for i in range(5) if i not in p)
        dt = flatten(t,p+q)
        assert any(all(bit(dt[j],i) for i,j in enumerate(js))
                   and all(not(bit(dt[js[i]],k) and bit(dt[js[k]],i))
                           for i,k in combinations(R,2)) for js in permutations(range(8),4))
        for r in (4,3):
            if any(det([[bit(dt[j],i) for i in ii] for j in jj])
                   for ii in combinations(R,r) for jj in combinations(range(8),r)):
                ranks.append(r)
                break
        for i in q:
            dt = flatten(t,p+(i,)+tuple(j for j in q if j!=i))
            assert not all(any(set(L) <= {0,x,y,x|y} for x,y in combinations(T,2))
                           for L in (dt[:4],dt[4:]))
    assert len(ranks)==10
    # Every feasible mixed-arm permutation fixes s as x or x XOR b up to a complement.
    perms = [p for p in permutations(R) if tuple(1<<v for v in p) in H]
    assert len(perms)==12
    for p in perms:
        for y in B:
            assert p[y]//2 != p[2+y]//2
        assert any(p.index(z)//2 != p.index(2+z)//2 for z in B)
        for sides in product((1,2,3),repeat=4):
            # Possible s values per (i,j), encoded by a nonempty two-bit mask.
            if all(len({p.index(2*s+z)//2 for s in B if bit(side,s)}) == 1
                   for z in B for side in sides):
                assert 3 not in sides
                for y in B:
                    sizes = [sum(bit(side,p[2*x+y]//2) for side in sides) for x in B]
                    assert sum(sizes)==4 and min(sizes)<=2
    count = 0
    for p in permutations(range(5)):
        if p[3] < p[4]:
            assert next(outside(flatten(t,p)),None) is None
            count += 1
    assert count == 60
    db = center_pairs()
    assert next(theta(t,db),None) is None
    arms = sum(len(candidates(frozenset(flatten(t, (a,b,c,d,e))))) *
               len(candidates(frozenset(flatten(t, (c,d,a,b,e)))))
               for a,b,c,d,e in layouts())
    assert arms == 344
    # Center loads on chains. Four sites using at least two colors either have
    # multiplicity 3+1, or the product fooling set already exceeds eight.
    for labels in product(R,repeat=4):
        mult = sorted(Counter(labels).values(), reverse=True)
        if len(mult)>1 and mult[0]<3:
            assert prod(1<<i for i in mult)>8
    for m in range(1,100):
        assert min(b for b in range(0,4*m+1,2) if 3*b+m>=10*m) == 2*((3*m+1)//2)
    print("Total",hex(f),"pair ranks",ranks,"triple orders",count,"theta pairs",arms)


# Ordered DNFs. A literal is (row, address, desired value). Negative row
# indices denote free cells, with address zero. A None address is erased.
def consistent(term):
    return not any((r,a,1-b) in term for r,a,b in term)


def literal_search(test, raw, live, free):
    for i, term in enumerate(test):
        if all((bit(free,-r-1) if r<0 else int(r in live and raw[r]==a)) == b
               for r,a,b in term):
            return i
    return None


def actual(raw, bands, codes, free):
    live = set()
    for r in sorted(codes,key=bands.get):
        if literal_search(codes[r],raw,live,free) is not None:
            live.add(r)
    return live


def expand(test, level, H, raw, bands, codes):
    options, owner = [], []
    for i,term in enumerate(test):
        if not consistent(term):
            continue
        factors = []
        lower = []
        for r,a,b in term:
            if bands.get(r,-1) != level:
                lower.append((r,a,b))
            elif b:
                if raw[r] != a:
                    break
                factors.append(codes[r])
            elif r in H and raw[r] == a:
                break
        else:
            for ext in product(*factors):
                out = tuple(lower)+sum(ext,())
                if consistent(out):
                    options.append(out)
                    owner.append(i)
    return options, owner


def red_flags(term, raw, level, bands, active):
    return [j for j,(r,a,b) in enumerate(term)
            if not b and bands.get(r,-1)==level and raw[r]==a and r in active]


def remember(term, raw, level, bands, active):
    return {r for r,a,_ in term if bands.get(r,-1)==level and raw[r]==a and r in active}


def restore(test, raw, level, bands, codes, live, free, records):
    # The decoder has all activities of this and lower bands, but no
    # access to higher activity or any erased row's true address.
    known = dict(raw)
    for name,_ in records:
        known[name] = None
    H = set()
    for r,idx in records:
        options,order = expand(test,level,H,known,bands,codes)
        j = literal_search(options,known,live,free)
        assert j is not None
        term = test[order[j]]
        u,a,b = term[idx]
        assert (u,b)==(r,0) and known[r] is None
        known[r] = a
        H.update(remember(term,known,level,bands,live))
    assert known == raw


def ordered_search(test, level, raw, bands, codes, free, live, stats, cap=None):
    if level < 0:
        assert all(r<0 for t in test for r,a,b in t)
        return literal_search(test,raw,set(),free)
    H, records = set(), []
    while True:
        options, owner = expand(test,level,H,raw,bands,codes)
        j = ordered_search(options,level-1,raw,bands,codes,free,live,stats,cap)
        if j is None:
            result = None
            break
        result = owner[j]
        term = test[result]
        matched = sorted({r for r,a,b in term if bands.get(r,-1)==level and raw[r]==a})
        verified = {r for r in matched if ordered_search(codes[r],level-1,raw,bands,
                    codes,free,live,stats,cap) is not None}
        bad = red_flags(term,raw,level,bands,verified)
        if not bad:
            break
        H.update(verified)
        records.append((term[bad[0]][0],bad[0]))
        if cap is not None and len(records)>=cap:
            return None
        if cap is None:
            assert len(H) >= len(records)
    if cap is None:
        assert result == literal_search(test,raw,live,free) and len(set(r for r,i in records)) == len(records)
        if records:
            restore(test,raw,level,bands,codes,live,free,records)
            stats[len(records)] += 1
        stats[0] += 1
    return result


def search_controls():
    # Failure to remember positives destroys chronological decoding.
    raw = {0:0,1:1}
    test = [((0,0,0),(1,1,1)), ((1,1,0),), ()]
    codes = {0:[()],1:[()]}
    bands = {0:0,1:0}
    live = {0,1}
    assert expand(test,0,set(),raw,bands,codes)[1] == [0,1,2]
    assert expand(test,0,{0},raw,bands,codes)[1] == [1,2]
    assert expand(test,0,set(),{0:None,1:None},bands,codes)[1] == [1,2]
    assert expand(test,0,{0,1},raw,bands,codes)[1] == [2]
    # Deliberate contradictions, off-address zeros, multiple failed iterations.
    stats = Counter()
    assert ordered_search(test,0,raw,bands,codes,0,live,stats)==2
    for n in range(1,6):
        codes = {i:[()] for i in range(n)}
        bands = {i:0 for i in codes}
        test = [((i,a,0),) for i in range(n) for a in range(1)] + [()]
        for addrs in product(range(3),repeat=n):
            raw = dict(enumerate(addrs))
            ordered_search(test,0,raw,bands,codes,0,set(codes),stats)
        # Exhaust consecutive-hit tails over all choices of the first n addresses.
        for target in product(range(2), repeat=n):
            test = [((j,x,0),) for j,x in enumerate(target)] + [()]
            dist = Counter()
            for addr in product(range(2),repeat=n):
                raw = dict(enumerate(addr))
                h = ordered_search(test,0,raw,bands,codes,0,set(codes),stats)
                dist[h] += 1
            for r in range(n+1):
                assert sum(v for k,v in dist.items() if k>=r) == 1<<(n-r)
    rng = Random(2803)
    bands = {r:r//3 for r in range(9)}
    distorted = 0
    for _ in range(110):
        def gen(l, terms, width):
            def lit():
                r = rng.randrange(-4,3*l)
                return (r,rng.randrange(3) if r>=0 else 0,rng.randrange(2))
            return [tuple(lit() for _ in range(rng.randrange(1,width+1))) for _ in range(terms)]
        codes = {r:gen(l,2,2) for r,l in bands.items()}
        raw = {r:rng.randrange(3) for r in bands}
        test = gen(3,8,3)
        for free in range(16):
            live = actual(raw,bands,codes,free)
            true = ordered_search(test,2,raw,bands,codes,free,live,stats)
            assert ordered_search(test,2,raw,bands,codes,free,None,stats,4) == true
            distorted += ordered_search(test,2,raw,bands,codes,free,None,stats,1) != true
    assert distorted
    print('Wrong labels under forced one-failure cutoff', distorted)
    assert all(stats[i] for i in range(6))
    print("Ordered oracle calls and recovery histogram", sorted(stats.items()))


def first_possible(test, state, q):
    # None gives the entire singleton alphabet plus the empty choice q.
    for i,t in enumerate(test):
        possible = {}
        for r,a,b in t:
            options = range(q+1) if state[r] is None else [state[r]]
            possible.setdefault(r,set(options)).intersection_update(z for z in options if (z==a)==b)
        if all(possible.values()):
            return i, possible
    return None, {}


def projection():
    # Enumerate every completed occupancy and recover the original restriction
    # from the modified restriction and batch records.
    q = 3
    rng = Random(2813)
    stats = Counter()
    for _ in range(32):
        test = [tuple((rng.randrange(3),rng.randrange(q),rng.randrange(2))
                      for _ in range(2)) for _ in range(6)]
        for addr in product(range(q),repeat=3):
            for flags in words(3):
                old = tuple(None if f else a for a,f in zip(addr,flags))
                long = {}
                for bits in words(3):
                    filled = [q if f and b else a for a,f,b in zip(addr,flags,bits)]
                    state = list(old)
                    modified = list(addr)
                    fixed = list(flags)
                    log = []
                    while True:
                        i,ok = first_possible(test,state,q)
                        todo = [r for r in ok if state[r] is None]
                        if not todo:
                            assert i==first_possible(test,filled,q)[0]
                            break
                        for j,r in enumerate(todo):
                            pos = next(u for u,(v,a,b) in enumerate(test[i]) if v==r)
                            modified[r] = min(ok[r])
                            assert modified[r]<q
                            fixed[r] = 0
                            state[r] = filled[r]
                            log.append((pos,addr[r],bits[r],j==len(todo)-1))
                        long.setdefault(len(log),(tuple(modified),tuple(fixed),tuple(log)))
                    stats[0] += 1
                for size,(new,fl,log) in long.items():
                    state = [None if f else a for a,f in zip(new,fl)]
                    recovered = list(new)
                    flags0 = list(fl)
                    start = True
                    for pos,x,b,end in log:
                        if start:
                            i,_ = first_possible(test,state,q)
                            assert i is not None
                        r = test[i][pos][0]
                        assert not flags0[r]
                        flags0[r] = 1
                        recovered[r] = x
                        state[r] = q if b else x
                        start = end
                    assert start and tuple(recovered)==addr and tuple(flags0)==flags
                    stats[size] += 1
    print("Ordered switching completions and inverse records", sorted(stats.items()))


def batch_checks():
    # Each clause is a list of literals (row, column, desired bit).
    # Draws have independent fair flags and uniform addresses in K cells.
    rng = Random(2823)
    n, K = 4, 3
    checked = cross = 0
    for _ in range(42):
        A = [[tuple((rng.randrange(n),rng.randrange(K),rng.randrange(2))
                    for _ in range(2)) for _ in range(rng.randrange(1,5))]
             for i in range(n)]
        def wrong_clause(i,x):
            return next((c for c in A[i] if not any((x[r]==j)==b for r,j,b in c)),None)
        for world in product(range(-1,K),repeat=n):
            choices = [wrong_clause(i,world) for i in range(n)]
            if any((x<0)!=(c is not None) for x,c in zip(world,choices)):
                continue
            for batch in combinations(range(n),2):
                protected = {i for i in batch if world[i]<0 and
                             all(r not in batch or r==i for r,j,b in choices[i])}
                x = list(world)
                for i in batch:
                    x[i] = -1
                done = set()
                for j in range(2*len(batch)+1):
                    hit = next(((i,c) for i in batch if i not in done
                                and (c:=wrong_clause(i,x)) is not None),None)
                    if hit is None:
                        break
                    i,c = hit
                    for r,a,b in c:
                        cross += (r!=i)
                        if x[r]<0 and world[r]==a:
                            x[r] = a
                            break
                    else:
                        assert world[i]<0
                        done.add(i)
                assert protected <= done and j<=2*len(batch)
                checked += 1
    assert cross and checked
    for k in range(2,18):
        for a in range(k//2+1):
            mass = sum(F(1,2*k) for i in range(a,k))
            assert F(F(1,2),F(1,2)+mass) == F(k,2*k-a) <= F(2,3)
    # A count-CNF works on small sparse layers, then breaks above the width cap.
    for world in words(7):
        j = sum(world)
        if j <= 3:
            for i in range(7):
                assert bool(world[i]) == all(not all(world[k] for k in S)
                       for S in combinations([k for k in range(7) if k!=i],j))
    # Clipping the count construction at three fails on this weight-four world.
    world = (1,1,1,1,0)
    assert not all(not all(world[k] for k in S)
                   for S in combinations(range(1,5),3))
    assert world[0]
    print("Dense cross-input success/batch pairs",checked,"foreign literals tested",cross)


def cubic_layout():
    # All stub pairings on four labeled cubic vertices, including loops.
    def match(stubs):
        if not stubs:
            yield ()
            return
        for j in range(1,len(stubs)):
            for rest in match(stubs[1:j]+stubs[j+1:]):
                yield tuple(sorted(((stubs[0],stubs[j]),)+rest))
    graphs = set(match(tuple(i for i in R for _ in range(3))))
    for graph in graphs:
        N = [[v for x,y in graph for u,v in ((x,y),(y,x)) if u==i] for i in R]
        for order in permutations(R):
            previous = set()
            for j in range(5):
                prefix = set(order[:j])
                sizes = {i:sum(v not in prefix for v in N[i]) for i in prefix}
                kept = {i for i in prefix if sizes[i]<2}
                assert previous <= kept and len(kept-previous)<=4
                width = sum((a in kept)!=(b in kept) for a,b in graph)
                assert width<=sum(bool(s) for s in sizes.values())
                previous = kept
            assert len(previous)==4
        # The sweep expectation at p=1/2 only charges edges between chunks.
        for chunk in product(range(3),repeat=4):
            cut_sum = sum(sum(side[chunk[i]]!=side[chunk[j]] for i,j in graph)
                          for side in words(3))
            assert cut_sum == 4*sum(chunk[i]!=chunk[j] for i,j in graph)
    print("Cubic core multigraphs",len(graphs),"orders",24*len(graphs))


def full_three_level():
    # Three alternating levels on two inputs with fan-in two. Every raw array
    # is crossed with every root completion, including simultaneous ones.
    rng = Random(2830)
    calls = timeout_errors = 0
    bands = {0:0,1:0,2:1,3:1}
    for trial in range(8):
        # At the bottom OR the unused leaves are zero. At the middle AND
        # the unused ORs are true. At the top each input has two live bits.
        low = [rng.randrange(2) for _ in range(8)]
        mid = [rng.randrange(2) for _ in range(4)]
        def project(y):
            return mask(bit(y,j//2) if j%2==mid[j//2] else 1 for j in range(8))
        def leaves(z):
            return mask(bit(z,j//2) and j%2==low[j//2] for j in range(16))
        def target(f,i):
            return any(all(any(bit(f,8*i+4*j+2*k+l) for l in B) for k in B) for j in B)
        def gen(h):
            def lit():
                if rng.randrange(2) and h:
                    return rng.randrange(h),rng.randrange(2),rng.randrange(2)
                return -1-rng.randrange(16),0,rng.randrange(2)
            return [(lit(),lit()),(lit(),)]
        codes = {r:gen(2*bands[r]) for r in bands}
        # A Pi_3 test, indexed by (input, advice, outer universal,
        # middle existential). Last universal rejects via the ordered test.
        F0 = {p:gen(4) for p in words(4)}
        for addresses in words(4):
            raw = dict(enumerate(addresses))
            trees = {}
            for z in range(256):
                f = leaves(z)
                truth = actual(raw,bands,codes,f)
                for p,T0 in F0.items():
                    index = literal_search(T0,raw,truth,f)
                    got = ordered_search(T0,1,raw,bands,codes,f,None,None,3)
                    assert index == got
                    trees[p,z] = got is None
                    if z%23==0:
                        timeout_errors += ordered_search(T0,1,raw,bands,codes,f,None,None,1)!=got
                    calls += 1
            # Convert the tree outputs to DNFs (full paths suffice here),
            # project a second time, then exclude the false paths as a CNF.
            for i,a in words(2):
                dnf = [{z for z in range(256) if any(trees[(i,a,u,v),z] for v in B)}
                       for u in B]
                forbidden = {y for y in range(16) if any(project(y) not in d for d in dnf)}
                for y in range(16):
                    z = project(y)
                    assert target(leaves(z),i)==bool((y>>(2*i))&3)
                    assert (y not in forbidden)==all(any(trees[(i,a,u,v),z] for v in B) for u in B)
    assert timeout_errors
    print("Three-level crossed calls",calls,"forced cutoff changes",timeout_errors)


def scale():
    # Polynomial exponents are stage-specific. Avoid allocating 2^s-bit objects.
    for c in (2,10,125):
        for d in (2,3,7):
            n = 1<<24
            log_s = c*24
            L = n*(d+1)+d+2
            budget = log_s+4
            log_cost = 0
            while L <= 1<<log_s:
                log_r = budget+2
                log_cost += log_r+log_s+5
                budget = log_r+2*log_s+12
                L *= L
            assert log_cost + n//100 < n//20
            assert 2*(n//20)+10 < n//3
            assert n//4+n//20+8 < n-n//3
            assert n//4 > log_s
    print("Scale checks passed")


if __name__ == "__main__":
    vandermonde()
    width_checks()
    cubic_layout()
    transform_checks()
    pairs()
    total_witness()
    search_controls()
    projection()
    batch_checks()
    full_three_level()
    scale()
