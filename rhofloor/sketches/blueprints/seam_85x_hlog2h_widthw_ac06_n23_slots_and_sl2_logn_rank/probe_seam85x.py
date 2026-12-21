"""Exact finite checks for the six loops. Run as a standalone program."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def check(test, label):
    if not test:
        raise RuntimeError(label)


def parity(a):
    return a.bit_count() & 1


def rank2(rows):
    basis = {}
    for a in rows:
        while a:
            k = a.bit_length()
            if k not in basis:
                basis[k] = a
                break
            a ^= basis[k]
    return len(basis)


def rank3(rows):
    basis = {}
    for row in rows:
        a = [x % 3 for x in row]
        for j in range(len(a)):
            x = a[j]
            if x:
                if j not in basis:
                    basis[j] = [v * x % 3 for v in a]
                    break
                a = [(v - x * w) % 3 for v, w in zip(a, basis[j])]
    return len(basis)


def columns(i, past):
    return tuple(((y & 1) ^ ((y >> 1) & (i & 1)) ^ parity(past)) |
                 (((y & 1) * ((y >> 2) & 1) ^ ((y >> 1) & 1)) << 1) |
                 (int(y == 7) << 2) for y in range(8))


def packing():
    # Each proper monomial on the coefficient cube occurs evenly.
    for coef in range(128):
        row = [sum((coef >> a) & 1 for a in range(7) if y & a == a) % 2
               for y in range(8)]
        check(sum(row) % 2 == 0, "coefficient cube")
    counts = Counter()
    for ys in product(range(8), repeat=4):
        cols = [columns(i, ys[i-1] if i else 0)[y] for i, y in enumerate(ys)]
        # Minimal relation lengths, then disjoint packing with deletion.
        sums = [0]
        for v in cols:
            sums += [x ^ v for x in sums]
        good = [i for i, x in enumerate(sums) if x == 4]
        length = min((i.bit_count() for i in good), default=0)
        dual = any(all(parity(c & v) == (v >> 2) for v in cols) for c in range(4))
        check(dual == (not good), "primal versus dual")
        robust = all(any(not (mask & (1 << j)) for mask in good) for j in range(4))
        disjoint = any(not (a & b) for a, b in combinations(good, 2))
        counts[length, robust, disjoint] += 1
    print("cubes", sorted(counts.items()))
    check(counts == {(0,False,False):2657,(1,False,False):605,(1,True,True):115,
                     (2,False,False):490,(2,True,True):9,(3,False,False):220},
          "minimum relation lengths")

    # Compare entropies exactly via products of counts raised to counts.
    cases = 0
    for cols in combinations(range(12), 6):
        sums = [a ^ b for a, b in combinations(cols, 2)]
        n = len(sums)
        joint = n ** n
        denom = 1
        for count in Counter(sums).values():
            denom *= count ** count
        factors = 1
        for j in range(4):
            p = sum((x >> j) & 1 for x in sums)
            touches = sum((x >> j) & 1 for x in cols)
            check(p * len(cols) <= 2 * n * touches, "touch probability")
            factors *= p ** p * (n-p) ** (n-p)
        check(joint * factors <= joint ** 4 * denom, "entropy")
        cases += 1
    check(cases == 924, "syndrome cases")


def walsh(a):
    a = list(a)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                x, y = a[j], a[j+step]
                a[j], a[j+step] = x + y, x - y
        step *= 2
    return a


def scale():
    # Covering inequalities: exact dyadic charges for a range of footprints.
    H = 256
    for l in range(65):
        ratios = [F(2 ** j, H * 2 ** l) for j in range(32, 65) if j > l]
        cost = sum(F(2, v) if 2*v >= 1 else
                   2 + v.denominator.bit_length() - v.numerator.bit_length()
                   for v in ratios)
        check(cost <= 100, "dyadic tail")
    # In two parity branches vary every Boolean ternary test.
    terms = (3, 5, 8, 17)
    allowed = {x ^ y for x in (0,) + terms for y in (0,) + terms}
    census = Counter()
    for branch, test in product(range(2), range(64)):
        vals = []
        for x in range(32):
            total = sum((i+1) * parity(x & mask) for i, mask in enumerate(terms))
            score = total + 3 * ((branch - total) % 2)
            vals.append(1 - 2 * ((test >> (score % 6)) & 1))
        support = {i for i, c in enumerate(walsh(vals)) if c % 3}
        check(support <= allowed, "parity branch degree")
        census[len(support)] += 1
        for r in range(32):
            for v in support:
                shift = sum(1 - 2*((r >> j) & 1) for j in range(5) if v >> j & 1)
                check(shift == (r ^ v).bit_count() - r.bit_count(), "toggle")
    check(census == {1:32,4:32,7:64}, "support histogram")
    print("cosets", sorted(census.items()))


def mixed():
    # Enumerate every pair of maps in dimension three. Search row subspaces.
    lines = [(i,) for i in range(1, 8)]
    planes = [(a,b) for a,b in combinations(range(1,8), 2) if b < (a ^ b)]
    spaces = [(), *lines, *planes, (1,2,4)]
    maps = [(0,a,b,a^b,c,a^c,b^c,a^b^c) for a,b,c in product(range(8), repeat=3)]
    ranks = [rank2((m[1],m[2],m[4])) for m in maps]
    check(len(spaces) == 16 and len(set(maps)) == 512, "binary spaces")
    check(Counter(ranks) == {0:1,1:49,2:294,3:168}, "binary ranks")
    # A subspace works iff M images are independent modulo P images.
    hist = Counter()
    for a, m in enumerate(maps):
        for b, p in enumerate(maps):
            lower = min(ranks[a], ranks[a^b])
            if not lower:
                best = 0
            elif b == 0:
                best = ranks[a]
            else:
                best = 1
                check(any(m[x] and m[x] != p[x] for x in range(1,8)), "kernel union")
                if lower >= 2:
                    for x,y in planes:
                        if rank2((m[x],m[y],p[x],p[y])) == 2 + rank2((p[x],p[y])):
                            best = 2
                            break
            check(best >= lower//2, "parity quotient")
            hist[lower,best] += 1
    check(hist == {(0,0):1023,(1,1):47677,(2,1):76734,(2,2):108486,
                   (3,1):8064,(3,2):19992,(3,3):168}, "exact quotient table")
    print("quotients", sorted(hist.items()))
    # Duplicate two-bit vectors on the two halves of four triples.
    L = [0,2,3,1]
    U = [(5*i,5*i,5*i) for i in range(4)]
    V = [(5*i,5*L[i],5*L[L[i]]) for i in range(4)]
    def cubic(a,u,v):
        return parity((a[0]^u[0]^v[0]) & (a[1]^u[1]^v[1]) & (a[2]^u[2]^v[2]))
    def linear(r):
        return not (r & 1) and not parity(r)
    check([r for r in range(16) if linear(r)] == [0,6,10,12], "linear tables")
    dist = Counter()
    for a in product(range(4), repeat=3):
        mat = []
        for u in U:
            row = 0
            for j,v in enumerate(V):
                value = cubic(a,u,v)^cubic(a,U[0],v)^cubic(a,u,V[0])^cubic(a,U[0],V[0])
                row |= value << j
            mat.append(row)
        check(mat[0] == 0, "origin")
        check(mat[1]^mat[2] == mat[3], "row linearity")
        check(all(linear(r) for r in mat), "column linearity")
        dist[rank2(mat)] += 1
    check(dist == {0:4,1:36,2:24}, "mixed rank distribution")
    print("duplicated", sorted(dist.items()))


def combine(a,b,c):
    return [tuple((x+c*y) % 3 for x,y in zip(u,v)) for u,v in zip(a,b)]


def profile(a,b):
    return (rank3(a),rank3(b),rank3(combine(a,b,1)),rank3(combine(a,b,-1)),
            rank3([tuple(u)+tuple(v) for u,v in zip(a,b)]))


def extension_rank(a,b):
    # Restriction of scalars of B-iA.
    real = [tuple(v)+tuple(u) for u,v in zip(a,b)]
    imag = [tuple(-x for x in u)+tuple(v) for u,v in zip(a,b)]
    return F(rank3(real + imag),2)


def pencil():
    counts = Counter()
    for a,b,c,d in product(range(3), repeat=4):
        h,k = [(a,0),(0,b)],[(c,0),(0,d)]
        r = profile(h,k)
        check(sum(r[:4]) == 3*r[4], "diagonal pencil")
        counts[r[4]] += 1
    check(counts == {0:1,1:16,2:64}, "diagonal profiles")
    h = [(1,1),(1,-1)]
    k = [(1,-1),(-1,-1)]
    # Direct span of three symmetric atoms.
    atoms = [[(a*a,a*b),(a*b,b*b)] for a,b in [(2,0),(0,2),(2,2)]]
    for mat in (h,k):
        coefs = (mat[0][0]-mat[0][1],mat[1][1]-mat[0][1],mat[0][1])
        s = [(0,0),(0,0)]
        for atom,c in zip(atoms,coefs):
            s = combine(s,atom,c)
        check(rank3(combine(mat,s,-1)) == 0, "symmetric span")
    # Two selector positions at three distinct private frequencies.
    mats = [[],[]]
    for row,s in product((1,2,3),range(2)):
        for side in range(2):
            line = []
            for col,t in product((1,2,3),range(2)):
                vals = []
                for y in range(8):
                    main = parity(row & y) ^ (s*t) ^ (side*(s^t))
                    extra = parity((row^4) & y) ^ (s & t)
                    vals.append((-1)**main + (-1)**extra)
                line.append(walsh(vals)[col] % 3)
            mats[side].append(line)
    check(profile(*mats) == (6,6,6,6,6), "private blocks")
    check(extension_rank(*mats) == 3, "extension loss")
    print("pencils", profile(*mats), extension_rank(*mats))


def walk(x,y,p):
    edges = [(x[i],y[j]) for i in range(len(x)) for j in (i,i-1)]
    labels = tuple(sum(a**d * b * (-1)**i for i,(a,b) in enumerate(edges)) % p
                   for d in (1,2))
    return edges,labels


def spectral():
    n = 5
    triples = list(product(range(n),repeat=3))
    counts = Counter()
    # Rational squares of the normalized magnitudes for an uneven mask.
    a = [[(3*i+2*j+i*j) % n for j in range(n)] for i in range(n)]
    total = sum(map(sum,a))
    r = [1+F(n*sum(row),total) for row in a]
    s = [1+F(n*sum(col),total) for col in zip(*a)]
    m = [[F(n*v,total)/(r[i]*s[j]) for j,v in enumerate(row)] for i,row in enumerate(a)]
    check(sum(r) == sum(s) == 2*n, "two weight sums")
    def contraction(tab):
        return max(map(sum,tab)) <= 1 and max(map(sum,zip(*tab))) <= 1
    check(contraction(m), "row or column has squared norm above one")
    check(not contraction([[1,0],[1,0]]), "column overflow")
    check(not contraction([[1,1],[0,0]]), "row overflow")
    trace = F(0)
    for x,y in product(triples,repeat=2):
        edges,(u,v) = walk(x,y,n)
        ctr = Counter(edges)
        counts[u==0,v==0,1 in ctr.values()] += 1
        if (u,v) == (0,0):
            term = F(1)
            for (i,j),power in ctr.items():
                check(power%2 == 0, "six-step backtracks")
                term *= m[i][j] ** (power//2)
            trace += term
    check(counts == {(False,False,True):9600,(True,True,False):2425,
                     (False,True,True):2400,(True,False,True):1200}, "walk histogram")
    check(0 < trace <= n*6**6, "tree estimate")
    check(trace == F(120555901395,464404086784), "uneven trace")
    print("six-walks", sorted(counts.items()), "trace", trace)

    def matprod(a,b):
        return tuple(tuple(sum(x*y for x,y in zip(row,col))%n for col in zip(*b))
                     for row in a)
    def tr(x,y,z):
        m = ((1,x),(0,1))
        b = ((1,0),(y,1))
        c = ((1+z,z),(-z,1-z))
        for t in (m,b,c):
            check((t[0][0]*t[1][1]-t[1][0]*t[0][1]) % n == 1, "SL determinant")
        v = matprod(matprod(m,b),c)
        return v[0][0]+v[1][1]
    for x,y,z in triples:
        delta = sum((-1)**(3-a-b-c)*tr(a*x,b*y,c*z) for a,b,c in product(range(2),repeat=3))
        check((delta-x*y*z)%n == 0, "SL mixed coefficient")


def incidence(q,d):
    vectors = list(product(range(q),repeat=d))
    return [frozenset(q*i+(sum(a*b for a,b in zip(u,v))-s)%q
                      for i,u in enumerate(vectors)) for v in vectors for s in range(q)]


def overlap(q,d):
    f = incidence(q,d)
    n = len(f)
    check(all(len(v)*q == n for v in f), "incidence degree")
    a = [[F(q*len(x & y),n) for y in f] for x in f]
    for i,j in product(range(n),repeat=2):
        check(q*a[i][j] == 1 + (i//q == j//q)*(q*(i==j)-1), "parallel classes")
    # E is the kernel of the within-class deviation projection.
    e = [[(q*x-1)*q**d for x in row] for row in a]
    for i in range(n):
        check(sum(e[i]) == 0, "centered")
        for j in range(n):
            check(sum(x*y for x,y in zip(e[i],e[j])) == n*e[i][j], "projection")
    return a


def corners():
    # A real Latin selection on the product of two cyclic groups.
    m = 13
    s = {0,1,3}
    shifts = [len({(x+a)%m for x in s} & s) for a in range(m)]
    check(shifts == [3,1,1,1,0,0,0,0,0,0,1,1,1], "difference counts")
    for a,b in product(s,repeat=2):
        for i,j in product(range(m),repeat=2):
            if (a+i)%m in s and (a-i)%m in s and (b+j)%m in s and (b-j)%m in s:
                check((i,j) == (0,0), "corner exclusion")
    q = F(len(s),m)
    check(sum(F(x,len(s))/q**2 for x in shifts) == m/q, "conditional Gram mean")
    # In the separate Gram model compute both uncut and projected values.
    coarse,fine = (overlap(3,d) for d in (1,2))
    q = 3
    counts = Counter()
    for x,y in product(coarse[0],fine[0]):
        raw = x*y
        if raw != 1:
            check(2*raw <= 1, "two sides")
        counts[raw*q*q,x*q] += 1
    print("overlaps", sorted(counts.items()))
    check(counts == {(0,0):54,(0,1):12,(0,3):2,(1,1):144,(3,1):6,(3,3):24,(9,3):1},
          "overlap spectrum")
    f = incidence(3,2)
    check(min(len(u & v) for u,v in product(f,repeat=2) if u & v) == 3,
          "no unique completion")


def bracket_checks():
    # a+b*i*sqrt(3), scaled by 4. Values of 4*h are integral pairs.
    for target,residue in product((-1,1),(0,1,2)):
        u = int(target == 1 and residue != 0)
        v = int(target == -1 and residue == 0)
        w = (0,1,-1)[residue]*u
        e0 = 2*(4,-2,-2)[residue] - 2*(1+3*target)
        check(e0 == 12*(v-u), "mistake sum")
        for sign in (-1,1):
            e1 = ((1+target)*((4,-2,-2)[residue]-4),
                  (1+target)*sign*(0,2,-2)[residue])
            check(e1 == (-12*u,sign*4*w), "oriented bracket")
    for i,j in product(range(2),repeat=2):
        # Coefficients of u,v,w in E0 - i*E+ - j*E-.
        loss = F(4,3)*(3*(i+j-1))**2 + 9 + 12*(i-j)**2
        check(loss == 21, "weighted Cauchy")
    check(F(2310,2401)+F(1,2**15) < F(31,32), "tilt threshold")


def truncation():
    # On C4, S={0,1} gives Gram spectrum (1,1/2,0,1/2).
    # Multiply the real projection kernels on two factors.
    cos = (1,0,-1,0)
    raw = [(1+cos[x])*(1+cos[y]) for x,y in product(range(4),repeat=2)]
    projected = [1+cos[x]+cos[y] for x,y in product(range(4),repeat=2)]
    for a,b in product(range(4),repeat=2):
        def value(tab):
            return F(sum(tab[4*x+y]*cos[(a*x+b*y)%4]
                         for x,y in product(range(4),repeat=2)),16)
        val = value(raw)
        check(val == (1,F(1,2),0,F(1,2))[a]*(1,F(1,2),0,F(1,2))[b],
              "product spectrum")
        check(value(projected) == (val if 3*val >= 1 else 0), "spectral cutoff")
    check(raw[1] == projected[1] == 2 and min(projected) == -1, "overlap survives")


def data_checks():
    pair = ([(1,1),(1,-1)],[(1,-1),(-1,-1)])
    witness = dict(cube=columns(1,2), subset=(1,2,4,8), masks=(3,5,8,17),
                   m=(1,2,4), p=(2,4,3), pair=pair, path=((0,1,2),(0,1,3)),
                   weights=(1,2,3), ap=(0,1,3), neighborhoods=incidence(3,2),
                   common=(1,2,4,7))
    def distinct(w):
        labels = w["subset"]
        return len({a^b for a,b in combinations(labels,2)}) == 6
    def pencil_ok(w):
        return profile(*w["pair"]) == (2,2,2,2,2)
    def cycle(w):
        edges,(u,v) = walk(*w["path"],5)
        return len(set(edges)) == 6 and u == 0 and v != 0
    def ap_free(w):
        s = w["ap"]
        return all(x == y or (2*y-x)%13 not in s for x,y in product(s,repeat=2))
    def parallel(w):
        f = w["neighborhoods"]
        return all(len(a&b) == (9 if i==j else 0 if i//3==j//3 else 3)
                   for i,a in enumerate(f) for j,b in enumerate(f))
    def parity_map(w):
        return rank2(w["m"]) == rank2(w["p"]) == rank2([a^b for a,b in zip(w["m"],w["p"])]) == 3
    def xor_all(values):
        total = 0
        for v in values:
            total ^= v
        return total
    obligations = {
        "cube": lambda w: xor_all(w["cube"]) == 4,
        "subset": distinct,
        "masks": lambda w: all(v.bit_count() <= 2 for v in w["masks"]),
        "p": parity_map,
        "pair": pencil_ok,
        "path": cycle,
        "weights": lambda w: sum(w["weights"]) == 6 and min(w["weights"]) >= 1,
        "ap": ap_free,
        "neighborhoods": parallel,
        "common": lambda w: xor_all(w["common"]) == 0 and rank2(w["common"]) == 3,
    }
    def damage(key,value):
        return key,dict(witness,**{key:value})
    f = witness["neighborhoods"].copy()
    f[1] = f[0]
    mutations = {
        "full-degree leak": damage("cube",witness["cube"][:-1]+(4,)),
        "syndrome collision": damage("subset",(1,2,4,7)),
        "excess frequency": damage("masks",(3,5,7,17)),
        "parity aligns": damage("p",witness["m"]),
        "dependent pencil": damage("pair",(pair[0],pair[0])),
        "cycle degenerates": damage("path",((0,1,2),(0,1,1))),
        "uncoupled witness lost": damage("path",((0,1,2),(0,1,2))),
        "missing weight floor": damage("weights",(0,2,4)),
        "progression": damage("ap",(0,1,2)),
        "column cloning": damage("neighborhoods",f),
        "wrong common label": damage("common",(1,2,4,6)),
    }
    return witness,obligations,mutations


def main():
    packing()
    scale()
    mixed()
    bracket_checks()
    pencil()
    spectral()
    corners()
    truncation()
    w,obligations,mutations = data_checks()
    for name,test in obligations.items():
        check(test(w), name)
    for label,(expected,damaged) in mutations.items():
        check([k for k,test in obligations.items() if not test(damaged)] == [expected], label)
    print("verified",len(mutations),"damaged witnesses")


if __name__ == "__main__":
    main()


