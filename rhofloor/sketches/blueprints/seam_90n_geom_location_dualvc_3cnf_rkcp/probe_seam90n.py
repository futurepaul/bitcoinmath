from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


def comb(n,k):
    return len(list(combinations(range(n),k)))


def ck(cond, where):
    if not cond:
        raise RuntimeError(where)


def bits(n):
    return product(range(2), repeat=n)


def parts(x):
    return (s for j in range(len(x)+1) for s in combinations(x, j))


def graph():
    edges = list(combinations(range(4), 2))
    def defect(y):
        return tuple(v for v in range(4)
                     if sum(y[e] for e, pair in enumerate(edges) if v in pair) % 2 != (v == 0))
    sols = {y: defect(y) for y in bits(6)}
    ck(all(sols.values()), "odd total")
    for s in parts(range(4)):
        cut = sum(len(set(e).intersection(s)) == 1 for e in edges)
        ck(cut >= min(len(s), 4-len(s)), "expansion")
    good = {}
    for c in parts(range(6)):
        if len(c) > 3:
            continue
        large = [set(s) for s in parts(range(4)) if len(s) >= 3 and
                 all(j in c or ((a in s) == (b in s)) for j, (a,b) in enumerate(edges))]
        g = min(large, key=len)
        for z in bits(len(c)):
            rec = tuple(zip(c,z,strict=True))
            loc = {d[0] for y,d in sols.items() if len(d) == 1 and
                   all(y[j] == b for j,b in rec)} & g
            ck(not loc or loc == g, "toggle")
            good[rec] = bool(loc)
            for v in range(4):
                if all(v in edges[j] for j in c) and len(c) == 3:
                    ck(bool(loc) == (sum(z) % 2 == (v == 0)), "incident")
    ck(all(good[t] for c in good if good[c] for t in parts(c)), "nesting")
    return len(good), sum(good.values()), Counter(map(len,sols.values()))[1]


def route():
    inc = ((0,),(0,1),(1,))
    tuples = [(a,t) for a in range(3) for t in bits(len(inc[a]))]
    paths = []
    for e,r in product(range(2),repeat=2):
        paths.append(([p for p in tuples if (e,r) in zip(inc[p[0]],p[1],strict=True)],2*e+r))
    paths.append(([p for p in tuples if p[0]==1],4))
    left,right = {},{}
    failures = Counter()
    for x,y in product(bits(2),bits(4)):
        active = {p: int(p[1] == tuple(x[e] for e in inc[p[0]])) for p in tuples}
        colors = y+(1,)
        edges = []
        ports = defaultdict(list)
        for path,i in paths:
            flow = int(i==4)
            for j,p in enumerate(path):
                transit = (i,j)
                port = (p,i)
                ports[p].append(port)
                edges.append((transit,port,active[p],colors[i]))
                flow ^= active[p]
                if j+1<len(path):
                    edges.append((transit,(i,j+1),flow,colors[i]))
            ck(flow==0,"path end")
        for p,chain in ports.items():
            parity = 0
            for a,b in zip(chain,chain[1:]):
                parity ^= colors[a[1]]
                edges.append((a,b,active[p],parity))
        syndrome = Counter({(4,0):1})
        degree = Counter()
        for a,b,l,r in edges:
            for n in (a,b):
                degree[n] += 1
                syndrome[n] ^= l&r
        L = tuple(e[2] for e in edges)
        R = tuple(e[3] for e in edges)
        ck(left.setdefault(x,L)==L and right.setdefault(y,R)==R, "separation")
        target = {ports[p][-1] for p in tuples if active[p] and
                  sum(y[2*e+x[e]] for e in inc[p[0]])%2 != (p[0]==1)}
        ck({n for n in degree if syndrome[n]}==target and target, "projection")
        ck(max(degree.values())<=3 and sum(degree.values())==2*len(edges),"degree")
        for t in bits(2):
            p = (1,t)
            last = ports[p][-1]
            pair = [(l,r) for a,b,l,r in edges if last in (a,b)]
            d = (active[p],1),(active[p],y[t[0]]^y[2+t[1]])
            ck(tuple(pair)==d,"last port")
            ck((pair==[(1,1),(1,0)])==(last in target),"match")
        failures[len(target)] += 1
    return len(left),len(right),len(degree),len(edges),tuple(sorted(failures.items()))


def clauses():
    def gate(a,b,z):
        return (not z or a) and (not z or b) and (z or not a or not b)
    for a,b,z in bits(3):
        ck(gate(a,b,z)==(z==(a&b)), "gate clauses")
    counts = []
    for m in (1,2,3):
        def match(data,want):
            z = int(data[0]==want[0])
            for a,b in zip(data[1:],want[1:],strict=True):
                z = next(v for v in (0,1) if gate(z,a==b,v))
            return z
        def parity(x):
            return sum(a&b for a,b in zip(x[:m],x[m:],strict=True))%2
        for x in bits(2*m):
            ck(parity(x)==sum(x[i] and x[i+m] for i in range(m))%2,"AND")
        count = 0
        for charge in (0,1):
            forbidden = [w for w in bits(2*m) if parity(w)!=charge]
            count += len(forbidden)
            for x in bits(2*m):
                bad = [w for w in forbidden if match(x[:m],w[:m]) and match(x[m:],w[m:])]
                ck(bad==([x] if parity(x)!=charge else []),"clause projection")
        counts.append(count)
    return tuple(counts)


def spread(A,c,factor=1):
    for s in parts([j for j in range(len(A[0])) if j not in dict(c)]):
        h = Counter(tuple(x[j] for j in s) for x in A)
        ck(max(h.values())*2**len(s)<=factor*len(A),"spread")


def peel():
    rows = list(product(range(3),repeat=2))
    def groups(A,c,answer,cost):
        rem = A[:]
        mass = []
        while 2*len(rem)>=len(A):
            z = Counter(map(answer,rem)).most_common(1)[0][0]
            by = defaultdict(list)
            for x in rem:
                if answer(x)==z:
                    for d in parts(tuple(enumerate(x))):
                        if set(c)<=set(d):
                            by[d].append(x)
            d = max(by,key=lambda s:len(by[s])*2**len(s))
            G = by[d]
            spread(G,d)
            ck(len(G)*4*2**(len(d)-len(c))>=len(A),"step")
            ck(len(G)*cost*2**len(d)>=len(rows) and
                    3**len(d)<=cost*2**len(d),"potential")
            mass.extend(G)
            rem = [x for x in rem if x not in G]
            yield G,d
        spread(mass,c,2)
    out = Counter()
    for a in range(512):
        def ans(x):
            return (a>>(3*x[0]+x[1]))&1
        for A,c in groups(rows,(),ans,4):
            for G,d in groups(A,c,lambda x:sum(x)%2,16):
                out[len(d)] += len(G)
    return tuple(sorted(out.items()))


def scans():
    hist = Counter()
    for c in ((),((0,2),)):
        A = [x for x in product(range(4),repeat=3) if set(c)<=set(enumerate(x))]
        h = 3-len(c)
        for cut in range(-3,4):
            order = sorted(A,key=lambda x:(x[1]-x[0]>cut,x[0]+x[2]))
            for t in range(7):
                sec = {x for x in A if x[1]-x[0]<=cut and x[0]+x[2]<=t}
                ck(sec==set(order[:len(sec)]),"two cuts")
            for fixed in (False,True):
                seq = sorted(order,key=lambda x:fixed and x[:2]!=(2,1))
                chosen = []
                count = Counter()
                records = {}
                for x in seq:
                    ss = list(parts(tuple(enumerate(x))[len(c):]))
                    full = [s for s in ss if count[s]==2**(h-len(s))]
                    if not full:
                        chosen.append(x)
                        count.update(ss)
                    else:
                        d = c+full[0]
                        W = [z for z in chosen if set(d)<=set(enumerate(z))]
                        ck(len(W)==2**(3-len(d)),"cap")
                        spread(W,d)
                        records[x] = d
                lost = set()
                for j in range(h+1):
                    sat = [s for s,n in count.items() if len(s)==j and n==2**(h-j)]
                    bound = comb(h,j)*2**j
                    ck(len(sat)<=bound,"incidence")
                    ck(bound*2**(h-j)==comb(h,j)*len(chosen),"capacity")
                    if j+len(c)>=2:
                        for s in sat:
                            lost.update(x for x in seq if set(s)<=set(enumerate(x)))
                def short(d):
                    return len(d)<2
                ck(tuple(map(short,(A[0][:1],A[0][:2])))==(True,False),"threshold")
                ck(all(short(records[x]) for x in set(A)-lost),"survival")
                ck(not fixed or all(x in lost for x in A if x[:2]==(2,1)),"equality")
                ck(Q(len(lost),len(A))<=2**h*Q(2,4)**(2-len(c)),"relative")
                hist[len(c),len(lost)] += 1
    return tuple(sorted(hist.items()))


def search():
    vs = set(range(5))
    scores = Counter()
    for arcs in product(*[[s for s in parts(range(i+1,5)) if len(s)<=2] for i in range(5)]):
        if set().union(*arcs)!=vs-{0}:
            continue
        frontier = [set().union(*arcs[:i])-set(range(i)) for i in range(1,6)]
        for tail in bits(4):
            y = (1,)+tail
            def ok(i):
                return y[i] and not any(y[j] for j in arcs[i])
            lo,hi = 0,5
            while hi-lo>1:
                m = (lo+hi)//2
                if any(y[i] for i in frontier[m-1]):
                    lo = m
                else:
                    hi = m
            ck(ok(lo),"cut")
            scores[lo] += 1
    return tuple(sorted(scores.items()))


def pyramid():
    h = 4
    grid = [(i,j) for i in range(h+1) for j in range(i+1)]
    paths = [{(i,sum(b[:i])) for i in range(h+1)} for b in bits(h)]
    hist = Counter()
    for k in range(h+1):
        for F in combinations(grid,k):
            live = [p for p in paths if p.isdisjoint(F)]
            if live:
                ends = {j for p in live for i,j in p if i==h}
                ck(len(ends)+k>=h+1,"endpoint adversary")
                hist[len(ends)] += 1
    return tuple(sorted(hist.items()))


def sampling():
    rows = list(product(range(3),repeat=2))
    def target(i,j):
        return {e:b for e,b in ((i,j%2),(3+j,i%2)) if e<3 or i!=j}
    D = [target(*x) for x in rows]
    hist = Counter()
    for y in bits(6):
        mass = sum(all(y[e]==b for e,b in d.items()) for d in D)
        total = 0
        for z in bits(6):
            X = [sum(4**len(d) for d in D if all(y[e]==b and z[e]==a
                     for e,b in d.items())) for a in range(2)]
            hist.update(X)
            total += sum(X)
        ck(total<=128*4*mass,"label mean")
    expected = 0
    for d,f in product(D,repeat=2):
        shared = d.keys()&f.keys()
        if all(d[e]==f[e] for e in shared):
            expected += 4**len(shared)
    ck(sum(x*x*n for x,n in hist.items())==8192*expected,"moment")
    ck(sum(x*n for x,n in hist.items())==8192*9,"mean")
    ck(128*10<3*511 and 3**15<4**16 and 1024==2*512,"tail")
    return hist[0],Q(expected,81)


def ports():
    n = 8
    table = set()
    for j in range(4):
        r = 2**j
        for H in range(n):
            a = H//r
            ck([i for i in range(n) if i//r==a]==list(range(a*r,(a+1)*r)),"prefix")
    for y in bits(4):
        sec = []
        for H in range(n+4):
            u = min(H,n-1)
            steps = [min(i,H) for i in range(n)]
            steps += [u+min(u,s) for s in range(1,n)]
            ck(all(b-a in (0,1) for a,b in zip(steps,steps[1:])) and
                    steps[-1]==2*u,"pyramid arcs")
            i,j = divmod(u//2,2)
            z = y[i]^y[2+j]
            for w in range(3):
                live = [a for a in range(n) if (H<=a or a==n-1) and 3*(a-H)<=w-1]
                ck(u in live or w==0,"off grid")
                if H<n:
                    ck(live==([H] if w else []),"scaled")
            if H<n:
                sec.append(z)
                ck((u<=H and 3*(u-H)<=y[i]+y[2+j]-1)==bool(y[i] or y[2+j]),"selector")
        table.add(tuple(sec))
        if y[2:]==(0,0):
            ck(sec==[y[t//4] for t in range(n)],"index")
    for data in bits(4):
        for i in range(4):
            a,j = divmod(i,2)
            ck(data[2*a:2*a+2][j]==data[i],"block")
    err = Counter()
    for F in parts(range(32)):
        if len(F)>2:
            break
        misses = sum((2*i in F or 2*i+1 in F) for i in range(16))
        ck(misses<=2,"majority")
        err[misses] += 1
    ck(3**2*4**16<2**12*3**16,"ball")
    return len(table),tuple(sorted(err.items()))


def product_limit():
    points = list(product(range(5),repeat=2))
    def ok(S):
        return all(len({x[i]<=r for x in S})==1 or len({x[i]>=r for x in S})==1
                   for i in range(2) for r in range(5))
    even = [x for x in points if not any(a%2 for a in x)]
    ck(all(not ok(p) for p in combinations(even,2)),"packing")
    groups = defaultdict(list)
    for x in points:
        groups[tuple(a//2 for a in x)].append(x)
    ck(all(map(ok,groups.values())) and len(groups)==len(even),"tiling")
    return len(groups),sum(map(len,groups.values()))


def trace():
    X = list(product(range(8),repeat=2))
    families = [(lambda x:x[0]),(lambda x:x[1]),(lambda x: x[0]//4)]
    bins = []
    for f in families:
        blocks = []
        for a in sorted(set(map(f,X))):
            level = [x for x in X if f(x)==a]
            if not blocks or len(blocks[-1])+len(level)>16:
                blocks.append([])
            blocks[-1].extend(level)
        bins.append({x:i for i,g in enumerate(blocks) for x in g})
        ck(len(blocks)<=20,"quantiles")
    atoms = defaultdict(list)
    for x in X:
        atoms[tuple(b[x] for b in bins)].append(x)
    predicates = list({frozenset(x for x in X if f(x)<=a)
                       for f in families for a in set(map(f,X))})
    for S in parts(predicates):
        if len(S)>3:
            break
        patterns = {tuple(x in p for p in S) for x in X}
        ck(len(patterns)<=1+len(S)+comb(len(S),2),"VC")
    hist = Counter()
    for tests in combinations(predicates,2):
        dirty = 0
        for A in atoms.values():
            if any(0<len(p.intersection(A))<len(A) for p in tests):
                dirty += len(A)
            else:
                for p in tests:
                    order = sorted(A,key=sum)
                    sec = [x for x in A if x in p and sum(x)<=7]
                    ck(set(order[:len(sec)])==set(sec),"clean")
        ck(dirty<=32,"spoilage")
        hist[dirty] += 1
    return len(atoms),tuple(sorted(hist.items()))


def locate():
    lines = tuple((a,b,-c) for a,b,c in
                  ((2,1,9),(1,3,17),(3,-2,3),(1,-3,-7),(4,3,31),(2,-1,11)))
    box = ((0,0),(14,0),(0,14))
    def val(l,p):
        a,b,c = l
        return a*p[0]+b*p[1]+c
    def cross(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    def clip(poly,l):
        out = []
        for a,b in zip(poly,poly[1:]+poly[:1]):
            u,w = val(l,a),val(l,b)
            ck(u and w,"simple")
            if u>0:
                out.append(a)
            if u*w<0:
                z = tuple(Q(u*t-w*s,u-w) for s,t in zip(a,b))
                ck(val(l,z)==0,"intersection")
                out.append(z)
        return tuple(out)
    def triangulate(S):
        cells = [box]
        for l in S:
            cells = [g for p in cells for f in (l,tuple(-a for a in l))
                     if (g:=clip(p,f))]
        tris = [(p[0],a,b) for p in cells for a,b in zip(p[1:],p[2:])]
        ck(sum(cross(*t) for t in tris)==196 and min(cross(*t) for t in tris)>0,"area")
        ck(len(tris)<=4*(len(S)+3)**2,"flags")
        return tris
    def conflict(t,l):
        a = [val(l,z) for z in t]
        return min(a)<0<max(a)
    def inside(t,x):
        return all(cross(a,b,x)>=0 for a,b in zip(t,t[1:]+t[:1]))
    X = [(i,j) for i,j in product(range(1,13),repeat=2) if i+j<14
         and all(val(l,(i,j)) for l in lines)]
    hist = Counter()
    def solve(A,F,depth):
        if not F:
            ck(depth<=3,"round count")
            for l in lines:
                ck(len({val(l,x)>0 for x in A})==1,"signs")
                order = sorted(A,key=lambda x:x[0]-x[1])
                sec = {x for x in A if val(l,x)>0 and x[0]-x[1]<=2}
                ck(set(order[:len(sec)])==sec,"prefix")
            hist[depth] += len(A)
            return
        for S in parts(F):
            tris = triangulate(S)
            left = [tuple(l for l in F if conflict(t,l)) for t in tris]
            if 2*max(map(len,left))<len(F):
                break
        ck(2*max(map(len,left))<len(F),"cutting")
        by = defaultdict(list)
        for x in A:
            i = next(i for i,t in enumerate(tris) if inside(t,x))
            by[i].append(x)
        for i,G in by.items():
            solve(G,left[i],depth+1)
    solve(X,lines,0)
    ck(sum(hist.values())==len(X),"all points")
    return len(triangulate(lines)),tuple(sorted(hist.items()))


def bounds():
    totals = []
    for g in (24,26):
        v = 1<<g
        K,tau,T = 16*v,v//16,v*isqrt(v)
        for i in range(3):
            if i:
                m,r,j,b,c,p = v,v//2,v//4,v//5,v*v//64,v//16
                d,L = (2,v*v//512) if i==2 else (isqrt(v)//256,T)
            else:
                m,r,j,b,c,p = 8192*g,11*g,8*g,6*g,128*v*g,2*g
                d,L = 32,v*g
            L += g+2
            ck((2*d+2)*L<=c and r>=10+4+g+j,"budgets")
            h = d*(2*L+tau+10)
            ck(2*d*L<h<3*d*L,"trace size")
            ck(max(h,c)+L+g+K+1<tau*(m-r),"deletion")
            s = 8*(d+1)**2*(L+2*d+2)
            ck(d+1<=s,"simplex")
            bits_s = p+(s-1).bit_length()
            rounds = (L+p-1)//p
            ck(rounds*(1+d*(bits_s+2))<=2*d*L,"location")
            slot = (2+(d+1)*(K*m+1)).bit_length()
            def fits(limit):
                return bits_s+slot+1<=limit
            edge = bits_s+slot+1
            ck(tuple(map(fits,(edge-1,edge,b)))==(False,True,True),"map")
            enc = 10*(L+v*(K*m+1)+v)+h+c+K*(m+1)+6
            ck(enc.bit_length()<=b
                    and (2*c+8).bit_length()+b<j,"union")
            totals.append(rounds+enc)
        a = tau*v
        ck(a==32*(v*v//512) and (a*v).bit_length()+b<v,"states")
        ck(T//3>32*v+1 and isqrt(v)*(v*(isqrt(v)//2)-1)>c,"examples")
    return tuple(totals)


def data_checks():
    w = {f.__name__:f() for f in (graph,sampling,peel,scans,route,clauses,
         search,pyramid,ports,product_limit,trace,locate,bounds)}
    goal = dict(graph=(233,217,32),sampling=(2542,Q(188,81)),
        peel=((0,904),(1,1004),(2,282)),scans=(((0,28),10),((0,32),4),((1,12),14)),
        route=(4,16,32,35,((1,48),(3,16))),clauses=(4,16,64),
        search=((0,160),(1,160),(2,192),(3,274),(4,542)),
        pyramid=((1,143),(2,641),(3,462),(4,96),(5,6)),
        ports=(8,((0,1),(1,48),(2,480))),product_limit=(9,25),
        trace=(16,((0,21),(16,56),(28,16),(32,12))),locate=(37,((1,17),(2,46))),
        bounds=(8854437208239124777163, 755578641770027746919659, 755578641774838096068999, 153476910922316927469919, 48357032856753814250850655, 48357032856836277499068835))
    checks = {k:(lambda t,key=k:t[key]==goal[key]) for k in goal}
    def damage(x):
        if type(x) is tuple:
            return x[:-1]+(damage(x[-1]),)
        return x+1
    controls = {"alter_"+k:(k,dict(w,**{k:damage(w[k])})) for k in goal}
    return w,checks,controls


def main():
    w,checks,controls = data_checks()
    ck(set(w)==set(checks),"coverage")
    for key,test in checks.items():
        ck(test(w) is True,key)
        print(key,w[key])
    for name,(target,candidate) in controls.items():
        first = next((k for k,test in checks.items() if not test(candidate)),None)
        ck(first==target,name)
    print("passed",len(checks),len(controls))


if __name__=="__main__":
    main()
