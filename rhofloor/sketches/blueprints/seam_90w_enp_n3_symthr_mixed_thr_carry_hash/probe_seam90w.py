from collections import Counter
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import comb, prod


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


def cube(n):
    return tuple(product(range(2), repeat=n))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def blocks(test):
    m = [comb(4, j) for j in range(5)]
    grid = list(product(range(5), repeat=2))
    maxima, variation, lines = [], [], []
    for b in ((1, -1), (1, 1)):
        group = {}
        def mass(i, j):
            return m[i]*m[j] if 0 <= i <= 4 and 0 <= j <= 4 else 0
        for i, j in grid:
            group.setdefault(j-b[1]*i, []).append((i, j))
        maxima.append(sum(max(mass(*pt) for pt in g) for g in group.values()))
        variation.append(sum(abs(mass(i, j)-mass(i-1, j-b[1]))
                             for i, j in product(range(-1, 6), repeat=2)))
        lines.append(group)
    test("line variation", variation, [2*z for z in maxima])
    need(4*max(m)*16-max(variation) == 132, "binomial peak slack")
    box, full = Counter(), Counter()
    for g, h in product(*[v.values() for v in lines]):
        seen = set()
        for (i, j), (k, l) in product(g, h):
            x, y = i+k-4, j+l-4
            key = (10*(x-y), 10*x+y)
            need(key not in seen, "triangular injection")
            seen.add(key)
            box[key] += prod(m[u] for u in (i, j, k, l))
    for i, j in product(range(-4, 5), repeat=2):
        full[10*(i-j), 10*i+j] += comb(8, i+4)*comb(8, j+4)
    need(max(box.values()) <= prod(maxima), "maximum box mass")
    test("overlap convolution", [box[k] for k in sorted(full)], [full[k] for k in sorted(full)])
    powers = [2*(n//8) for n in (16, 24)]
    avg = [F(sum(e*(j == a)+f*(j == b) for a in range(1, 16) for b in range(1, 24)), 345)
           for j in range(24) for e, f in [powers]]
    test("packing weights", avg, [F(0)]+[F(4, 15)+F(6, 23)]*15+[F(6, 23)]*8)


def tensor(test):
    q = 3
    low, desired = [], []
    for x, y, z in product(range(q+1), range(q+1), range(q+2)):
        data = []
        for t in range(7):
            first = sum(((x == 0)+t*(x == i))*((y == 0)+t*(y == i))*((z == 0)+t*(z == i))
                        for i in range(1, q+1))
            second = prod((j == 0)+t*t*(1 <= j <= q) for j in (x, y, z))
            last = (x == y == 0)*(1-q*t)*((z == 0)+t**3*(z == q+1))
            data.append(t*first-second+last)
        coeff, b = [F(0)]*7, [F(1)]
        for j in range(7):
            for i, c in enumerate(b):
                coeff[i] += c*data[0]
            b = [F(v-j*w, j+1) for v, w in zip([0]+b, b+[0])]
            data = [v-u for u, v in zip(data, data[1:])]
        a, b, c = sorted((x, y, z))
        hit = (x == y == 0 and z == q+1) or (a == 0 and 1 <= b == c <= q)
        low.extend(coeff[:4])
        desired.extend([0, 0, 0, int(hit)])
    test("tensor basis", low, desired)
    pairs = []
    for i, j in product(range(6), repeat=2):
        if i == j:
            continue
        for split in combinations(set(range(6))-{i, j}, 2):
            a = set(split) | {i}
            b = (set(range(6))-a-{j}) | {i}
            if all(len(a & d)!=1 and len(b & c)!=1 for c,d in pairs):
                pairs.append((a, b))
                break
    need(len(pairs) >= 2, "packing")
    def side(s):
        for h, digits in enumerate(product((1, 2), repeat=3)):
            col = dict(zip(sorted(s), digits))
            yield tuple(col.get(i, 0) for i in range(6)), h+1
    out, truth = Counter(), Counter()
    for (a, _), (_, b) in product(pairs, repeat=2):
        for (x, v), (y, w) in product(side(a), side(b)):
            if all(i == j or not i*j for i, j in zip(x, y)):
                key = tuple((0 if i else 3) if i == j else i+j for i, j in zip(x, y))
                if key.count(0) == 1:
                    out[key] += v*w
    for a, b in pairs:
        for digits in product((1, 2), repeat=4):
            d = dict(zip(sorted(a ^ b), digits))
            key = tuple(d.get(j, 0 if j in a else 3) for j in range(6))
            for t in (1, 2):
                truth[key] += prod(1+dot((4, 2, 1), [d.get(i, t)-1 for i in sorted(s)]) for s in (a, b))
    need(out.keys() == truth.keys(), "output support")
    test("tiled products", [out[k] for k in truth], list(truth.values()))
    bad = 2*66*65*33**2
    need(bad < 2*198**4 < 2**64//67 < comb(64, 32), "split bound")
    need(66*65*64**64*67**2 >= 66**66, "tile volume")


def lift(y, r):
    return sum(comb(2*r-1, j)*y**j*(1-y)**(2*r-1-j) for j in range(r, 2*r))


def algebra(test):
    scores = sorted(dot(x, (2, -1, 1, 3)) for x in cube(4))
    miss = [sum((scores[i//4*4]>=t) != (v>=t) for i,v in enumerate(scores)) for t in range(-2,9)]
    test("tied buckets", miss, [(-sum(v<t for v in scores))%4 for t in range(-2,9)])
    el = range(4)
    def mul(a, b):
        t = (a if b & 1 else 0) ^ (2*a if b & 2 else 0)
        return t ^ 7 if t & 4 else t
    test("trace", [z ^ mul(z, z) for z in el], [0, 0, 1, 1])
    rows = [tuple(a ^ mul(b, i) for i in el) for a, b in product(el, repeat=2)]
    test("independent", [len({(v[i], v[j]) for v in rows}) for i, j in combinations(el, 2)], [16]*6)
    test("linear hash", [(u & (mul(t, t) ^ 1)).bit_count() % 2 for u,t in product(el,repeat=2)],
         [(dot(divmod(u,2),divmod(v,2))%2) for u in el for v in (1,0,2,3)])
    moments, targets, votes = [], [], []
    for x in cube(4):
        w = sum(x)
        counts = [sum(b for b, z in zip(x, v) if not z) for v in rows]
        moments.append(sum((4*c-w)**2 for c in counts))
        targets.append(48*w)
        votes.append(prod(1-c for c in counts))
        need(16*counts.count(1) >= 16*(4*w-w*(w-1)), "isolation")
    test("pair moments", moments, targets)
    raw = [sum(F(comb(w,v)*3**(w-v)*(4*v-w)**4,4**w) for v in range(w+1))
           for w in range(1,15)]
    test("fourth moment", raw, [21*w+54*comb(w,2) for w in range(1,15)])
    test("AND", votes, [1]+[0]*15)
    got, want = [], []
    for q in (2, 3, 5, 7):
        for w in range(23):
            v = (w+1)//4
            lo, hi = max(0, 4*v-3), min(22, 4*v+3)
            a = [1]+[0]*6
            for b in [1]*w+[0]*(22-w):
                a = [a[0]]+[(z+b*y) % q for y, z in zip(a, a[1:])]
            values = [int(j % 6 == 0) for j in range(lo, hi+1)]
            # Differences at the left endpoint, translate by negative binomials.
            ans = 0
            for j in range(len(values)):
                ans += values[0]*sum(a[t]*(-1)**(j-t)*comb(lo+j-t-1, j-t)
                                     for t in range(j+1) if lo or t < j)
                if not lo:
                    ans += values[0]*a[j]
                values = [b-c for c, b in zip(values, values[1:])]
            got.append(lift(ans, 4) % q**4)
            want.append(int(w % 6 == 0))
    test("MOD windows", got, want)


def recover(rows):
    piv = {}
    for q, a, b, val in rows:
        row = {14*i+j:F(1) for i in range(a, 14, q) for j in range(b, 14, q)}
        while row:
            k = min(row)
            u = row.pop(k)
            if k not in piv:
                piv[k] = ({j:F(c, u) for j, c in row.items()}, F(val, u))
                break
            r, t = piv[k]
            val -= t*u
            for j, c in r.items():
                row[j] = row.get(j, 0)-c*u
                if not row[j]:
                    del row[j]
        else:
            need(not val, "consistent")
    out = [0]*196
    for k in reversed(range(196)):
        r, t = piv[k]
        out[k] = t-sum(out[j]*c for j, c in r.items())
    return out


def aggregate(test):

    def heads(a, z):
        i, j, k = a
        x, y = z
        b = (i+x >= 1, j+y >= 2, i+j+k >= 2, k+x-y >= 1)
        u, v, w, t = b
        return (u, 1-v, w*t, (v+w+4*t) % 6 == 0), (1-u, v, w, 1-t)
    cases = list(product(cube(2), cube(3)))
    lists, bases, direct = [], [], []
    for z, a in cases:
        old, new = heads((0, z[0], 0), z), heads(a, z)
        bases.append(tuple(map(sum, old)))
        lists.append([tuple(s*(1-t) for s, t in zip(x, y))
                      for b, c in zip(old, new) for x, y in ((c, b), (b, c))])
        direct.append(tuple(map(sum, new)))
    def atom(a,x,y):
        return lists[16*x+8*y+a][0]
    def sep(i,j):
        return sum((x==u)*(x==v)*atom(a,u,y)[i]*atom(a,v,y)[j]
                   for (x,y),a,(u,v) in product(cube(2),range(8),cube(2))
                   if a%2==x^y)
    ij=list(product(range(4),repeat=2))
    test("masked",[sep(i,j) for i,j in ij],
         [sum(d[0][i]*d[0][j] for ((x,y),a),d in zip(cases,lists) if a[2]==x^y)
          for i,j in ij])
    # Fourth moments by full expansion before summing over assignments.
    def cost(seed):
        score = 0
        for h in range(4):
            for ids in product(range(4), repeat=4):
                coef = prod(2*seed[j]-1 for j in ids)
                score += coef*sum(prod(data[h][j] for j in ids) for data in lists)
        return score % 2**24
    weights = {s:cost(s) for s in cube(4)}
    test("moment pass", list(weights.values()),
         [sum((2*dot(s, x)-sum(x))**4 for data in lists for x in data) for s in cube(4)])
    seed = ()
    for i in range(4):
        sums = [sum(v for s, v in weights.items() if s[:i+1] == seed+(b,)) for b in range(2)]
        seed += (int(sums[1] < sums[0]),)
    need(16*weights[seed] <= sum(weights.values()), "conditional")
    actual, groups = [0]*196, {}
    rec = []
    for (z, a), base, data in zip(cases, bases, lists):
        v = tuple(dot(seed, x) for x in data)
        shift = tuple(b+2*(v[i]-v[i+1]) for b, i in zip(base, (0, 2)))
        e = [sum(x)-2*t for x, t in zip(data, v)]
        u, w = [6+e[i]-e[i+1] for i in (0, 2)]
        m=tuple(b-c for b,c in zip(data[0],data[1]))
        diff=dot(m,(15,-72,33,1))
        rs=(diff%11,diff%23)
        g = groups.setdefault((z,v,shift,rs,sum(m)%6),len(groups))
        actual[14*u+w] += 1 << (6*g)
        rec.append((u, w, g))
    equations = []
    for q in (13, 11, 7, 5, 3, 2):
        for a, b in product(range(q), repeat=2):
            buckets = Counter()
            for u, w, g in rec:
                y = (1-pow(u-a, q-1, q))*(1-pow(w-b, q-1, q))
                buckets[g] += lift(y+q*(g+1), 4)
            val = sum((c % q**4) << (6*g) for g, c in buckets.items())
            equations.append((q, a, b, val))
    out = recover(equations)
    test("joint inversion", out, actual)
    recon = Counter()
    mix=0
    for (z,_,(x,y),rs,r),g in groups.items():
        f=heads((0,z[0],0),z)[0]
        D=next(t for t in range(-121,122) if (t%11,t%23)==rs)
        for j, c in enumerate(out):
            u,w=x+j//14-6,y+j%14-6
            h=(int(c)>>(6*g))%64
            recon[u,w]+=h
            mix+=h*((101*(u-w)+D+dot(f,(15,-72,33,1))>=0)^((r+sum(f))%6==2))
    test("hybrid",[mix],[sum((dot(u,(116,29,134,102))>=101*sum(v))^(sum(u)==2)
                             for z,a in cases for u,v in [heads(a,z)])])
    test("paired", [recon[t] for t in product(range(5), repeat=2)],
         [direct.count(t) for t in product(range(5), repeat=2)])

def cells(test):
    W=((9,1,0,1,1,1,1,1),(8,0,2,0,0,0,0,0),(8,1,-1,1,0,0,0,0))
    q=(2,2,1)
    A=cube(3)
    f=[[dot(a,w[:3]) for a in A] for w in W]
    U=[(set(t),[abs(dot(b,[w[j] for j in t])) for w in W])
       for i in range(1,4) for t in combinations(range(8),i)
       for b in product((-1,1),repeat=i)]
    packed=[]
    for i in range(3):
        free=set()
        for t,v in sorted(U,key=lambda e:-e[1][i]):
            if v[i] and free.isdisjoint(t):
                need(len(free|t)==len(free)+len(t),'packing')
                free.update(t)
                if i or len(free)>=6:
                    break
        packed.append(free)
    counts=[sum(q[i] for i in range(3) if j in packed[i]) for j in range(8)]
    test("heavy",counts,[5,3,3,2,2,2,2,0])
    need([j for j,c in enumerate(counts) if 8*c>30]==[0],"frozen")
    def build(C,P):
        if len(P)==2:
            return len(C),None
        choices={}
        for i,r in enumerate(f):
            x,y=min(r[a] for a in C),max(r[a] for a in C)
            if x==y:
                continue
            D=1<<(y-x-1).bit_length()
            used=set()
            for t,v in sorted(U,key=lambda e:-e[1][i]):
                if used.isdisjoint(t) and 2*v[i]>=D and not any(v[j] for j in P):
                    used.update(t)
            need(not used.isdisjoint({1,2}),"greedy hits")
            choices[i]=(x,y,[build([a for a in C if r[a]==v],P+[i])
                             for v in sorted({r[a] for a in C})])
        return len(C),choices
    roots=[build(list(t),[]) for t in (range(4),range(4,8))]
    a,b=[],[]
    for z in cube(5):
        cut=[c-dot(z,w[3:]) for c,w in zip((3,2,1),W)]
        def dp(t):
            size,D=t
            if D is None:
                return size,[size]
            live=[i for i,(x,y,k) in D.items() if x<cut[i]<=y]
            if sum(q[i] for i in live)<=1:
                return 0,[0]
            best,allways=[],[]
            for i in live:
                trials=[dp(u) for u in D[i][2]]
                best.append(sum(x for x,y in trials))
                allways.extend(map(sum,product(*(y for x,y in trials))))
            return min(best),allways
        for t in roots:
            v,w=dp(t)
            a.append(v)
            b.append(min(w))
    test("cell DP",a,b)


def hybrid(test):
    got,want=[],[]
    for x in cube(5):
        w=dot(x,(1001,-3755,790,-101,2047))
        V=[(a*b)%16384 for a,b in zip(x,(1001,-3755,790,-101,2047))]+[8192]
        def carry(b):
            Q=0
            g=[]
            for h in range(-b%4+b,0,-4):
                j=b-h
                u=sum((a>>j if j>=0 else a<<-j)%16 for a in V)
                q,r=divmod(u,16)
                g.append(r+Q)
                Q=q
            return Q+sum(a>=16 and all(t==15 for t in g[i+1:]) for i,a in enumerate(g))
        H=[]
        for b in range(15):
            K=carry(b)-(1<<(14-b))*carry(14)
            h=sum(a>>b for a in V)+K
            H.append(h)
            for R in (5,7,11,13,17):
                need((sum((a>>b)%R for a in V)+K)%R==h%R,"prime")
        got.extend(H)
        want.extend((w+8192)>>j for j in range(15))
        cuts=(0,w+8192,8193,16383,8201-101*sum(x))
        need(max(cuts)==(1<<14)-1,"endpoint")
        for cut in cuts:
            def eq(j):
                return all((H[j]-(cut>>j))%r==0 for r in (5,7,11,13,17))
            got.append(eq(0)+sum(eq(j+1) and H[j]%2>cut>>j&1 for j in range(14)))
            want.append(w+8192>=cut)
    test("word carries and cuts",got,want)


def walls(test):
    def votes(b):
        return [(2*i+int((i,j)==(1,b)),j) for i,j in product(range(8),repeat=2)]
    def sig(b):
        return [sum(u%q==a and v%q==c for u,v in votes(b))
                for q in range(1,4) for a,c in product(range(q),repeat=2)]
    exact=[Counter((x%q,y%q) for x,y in votes(6))[a,c]
           for q in range(1,4) for a,c in product(range(q),repeat=2)]
    test("joint collision",sig(0),exact)
    test("XOR",[sum((x>=3)^(y>=5) for x,y in votes(i)) for i in (0,6)],[37,35])
    test("factorial",[120%j for j in range(1,6)],[0]*5)
    test("parity",[sum((-1)**sum(x) for x in cube(4) if
         x[:j]+x[j+1:]==v) for j in range(4) for v in cube(3)]+
         [sum((-1)**sum(x) for x in cube(4) if any(x))],[0]*32+[-1])


def code(test):
    def m(a,b):
        t=0
        while b:
            if b&1:
                t^=a
            a=(a<<1)^(285 if a&128 else 0)
            b>>=1
        return t
    F8=range(256)
    def div(a,b):
        return next(j for j in F8 if m(j,b)==a)
    test("inverses",[m(x,div(1,x)) for x in range(1,256)],[1]*255)
    def van(x,S):
        t=1
        for u in S:
            t=m(t,x^u)
        return t
    Z=list(F8)
    for a in (1,2,4,8):
        Z=[m(z,z^Z[a]) for z in Z]
    test("additive",[Z[x] for x in F8],[van(x,range(16)) for x in F8])
    Y=Z[::16]
    need(len(set(Y))==16,"fiber count")
    def P(x,y):
        return m(x,x)^m(y,x^11)^7
    def interp(a,v,x):
        t=0
        for i,y in zip(a,v,strict=True):
            S=set(a)-{i}
            t^=m(y,div(van(x,S),van(i,S)))
        return t
    def row(j,i):
        return P(i if i<64 else (16*max(4,j))^(i-64),Y[j])
    test("row fibers",[row(j,i+16*min(4,j)) for j in range(16) for i in range(16)],
         [P(x,Z[x]) for x in F8])
    c=[row(j,x) for x in range(64) for j in range(16)]
    test("column copy",c,[P(x,y) for x in range(64) for y in Y])
    # One corrupted row is killed by E=y+Y[1].
    R=[row(1,i)^23 for i in range(16)]
    test("row locator",[m(Y[1]^y,(interp(range(16),R,x) if y==Y[1] else P(x,y)))
         for x,y in product(range(8),Y)],[m(y^Y[1],P(x,y)) for x,y in product(range(8),Y)])
    # Sylvester determinant of X^2+X+y and yG+y^2+y in characteristic two.
    result=[]
    for y in Y:
        a=[y,1,1]
        b=[y,y,y]
        D=[a+[0],[0]+a,b+[0],[0]+b]
        val=0
        for s in permutations(range(4)):
            z=1
            for r,j in zip(D,s):
                z=m(z,r[j])
            val^=z
        result.append(val)
    test("resultant",result,[m(z,z) for y in Y for z in [m(y,y)^y]])
    # Quadratic identity and quotient on eight consecutive times.
    def A(x):
        return interp(range(8),[i%2 for i in range(8)],x)
    f=[m(A(x),A(x)^1) for x in F8]
    q=[div(f[i],van(i,range(8))) for i in range(8,16)]
    test("division",f,[m(van(i,range(8)),interp(range(8,16),q,i)) for i in F8])


def machine(test):
    test("penalty",[a*b-2*a*c-2*b*c+3*c for a,b,c in cube(3)],[0,3,0,1,0,1,1,0])
    out=set()
    for bits in cube(6):
        v=list(range(4))
        for i,bit in enumerate((1,2,1)):
            for j,x in enumerate(t for t in range(4) if not t&bit):
                if bits[2*i+j]:
                    v[x],v[x^bit]=v[x^bit],v[x]
        out.add(tuple(v))
    def trace(s):
        mem={}
        for j,(u,v) in enumerate(zip((1,0,1,0),s)):
            if mem.get(u,0)!=v:
                return False
            mem[u]=1-v
        return True
    test("events",[trace(s) for s in cube(4)],
         [all(s[j]==(1-s[j-2] if j>=2 else 0) for j in (1,3,0,2)) for s in cube(4)])
    test("routing",[p in out for p in permutations(range(4))],[True]*24)
    test("successors",[i^((2*((i+1)&(-i-1)))-1) for i in range(31)],list(range(1,32)))
    test("diagonal",[sum(all(a==b for a,b in zip(x,x[1:])) and x[-1]!=x[0]
                         for x in cube(d)) for d in range(2,9)],[0]*7)


def data_checks():
    witness, checks, controls = {}, {}, {}
    def test(name, actual, expected):
        need(name not in witness,name)
        need(len(actual)>0,name)
        witness[name] = tuple(actual)
        target = tuple(expected)
        checks[name] = lambda data: data[name] == target
    for run in (blocks, cells, tensor, algebra, aggregate, hybrid, walls, code, machine):
        run(test)
    for name, values in witness.items():
        changed = list(values)
        changed[len(changed)//2] += 1
        controls[name] = name, {**witness, name: tuple(changed)}
    return witness, checks, controls


if __name__ == "__main__":
    data, checks, controls = data_checks()
    need(len(checks) == 37, "coverage")
    for name, check in checks.items():
        need(check(data) and not check(controls[name][1]), name)
    print("Seam 90W verified", len(checks), "obligations and", len(controls), "controls")
    print("Recovered joint bins", len(data["joint inversion"]))
    print("Discard histogram", sorted(Counter(data["cell DP"]).items()))
