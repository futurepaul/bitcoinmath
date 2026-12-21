from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt


def require(cond, where):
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
    require(all(sols.values()), "odd total")
    for s in parts(range(4)):
        cut = sum(len(set(e).intersection(s)) == 1 for e in edges)
        require(cut >= min(len(s), 4-len(s)), "expansion")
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
            require(not loc or loc == g, "toggle")
            good[rec] = bool(loc)
            for v in range(4):
                if all(v in edges[j] for j in c) and len(c) == 3:
                    require(bool(loc) == (sum(z) % 2 == (v == 0)), "incident")
    require(all(good[t] for c in good if good[c] for t in parts(c)), "nesting")
    return len(good), sum(good.values()), Counter(map(len,sols.values()))[1]


def sample():
    rows = list(product(range(3), repeat=2))
    def target(x):
        return x[1] % 2, x[0] % 2
    hist = Counter(sum((z[i],z[3+j]) == target((i,j)) for i,j in rows)
                   for z in product(range(4), repeat=6))
    total = 0
    for x,y in product(rows,repeat=2):
        shared = [i for i in range(2) if x[i] == y[i]]
        if all(target(x)[i] == target(y)[i] for i in shared):
            total += 4**len(shared)
    sq = sum(c*(16*n)**2 for n,c in hist.items())
    second = Q(total,len(rows)**2)
    require(sq == 4**6*total, "overlap")
    require(second <= (1+Q(4,3))**2, "moment bound")
    return second,hist[0]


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
            require(flow==0,"path end")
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
        require(left.setdefault(x,L)==L and right.setdefault(y,R)==R, "separation")
        target = {ports[p][-1] for p in tuples if active[p] and
                  sum(y[2*e+x[e]] for e in inc[p[0]])%2 != (p[0]==1)}
        require({n for n in degree if syndrome[n]}==target and target, "projection")
        require(max(degree.values())<=3 and sum(degree.values())==2*len(edges),"degree")
        failures[len(target)] += 1
    return len(degree),len(edges),tuple(sorted(failures.items()))


def clauses():
    def gate(a,b,z):
        return (not z or a) and (not z or b) and (z or not a or not b)
    for a,b,z in bits(3):
        require(gate(a,b,z)==(z==(a&b)), "gate clauses")
    counts = []
    for m in (1,2,3):
        def match(data,want):
            z = int(data[0]==want[0])
            for a,b in zip(data[1:],want[1:],strict=True):
                z = next(v for v in (0,1) if gate(z,a==b,v))
            return z
        def parity(x):
            return sum(a&b for a,b in zip(x[:m],x[m:],strict=True))%2
        count = 0
        for charge in (0,1):
            forbidden = [w for w in bits(2*m) if parity(w)!=charge]
            count += len(forbidden)
            for x in bits(2*m):
                bad = [w for w in forbidden if match(x[:m],w[:m]) and match(x[m:],w[m:])]
                require(bad==([x] if parity(x)!=charge else []),"clause projection")
        counts.append(count)
    return tuple(counts)


def branch():
    # All one-bit encoders of four independent binary letters.
    letters = list(bits(4))
    masks = [sum(z[i]<<j for j,z in enumerate(letters)) for i in range(4)]
    best = ties = 0
    for a in range(1<<16):
        n = a.bit_count()
        d = sum(abs(2*(a&m).bit_count()-n) for m in masks)
        if d > best:
            best,ties = d,0
        ties += d==best
    require(4*best**2 <= 64**2,"variation")
    # Two levels of two-way branching. Reveal a next letter at
    # intermediate copies, test both prefix-aware and blind states.
    ys = list(bits(4))
    xs = list(bits(2))
    hist = Counter()
    for policy in range(4):
        for delta in (Q(1,16),Q(1,2)):
            def tree(path):
                j = len(path)
                def pref(y):
                    return tuple(y[2*k+i] for k,i in enumerate(path))
                if j==2:
                    return [{x for x in xs if 2*x[0]+x[1]==2*pref(y)[0]+pref(y)[1]} for y in ys]
                def up(kids,states):
                    f = [set() for y in ys]
                    for a in set(states):
                        ids = [i for i,s in enumerate(states) if s==a]
                        zs = {pref(ys[i]) for i in ids}
                        require(len(zs)<=2,"orders")
                        for x in xs:
                            ps = [Q(sum(x in w[i] for i in ids),len(ids)) for w in kids]
                            if max(ps)>delta:
                                for i in ids:
                                    f[i].add(x)
                            else:
                                require(all(n<=delta for n in ps),"threshold")
                    return f
                kids = []
                for i in range(2):
                    w = tree(path+(i,))
                    state = [(pref(y) if policy&1 else (),y[2*j+i]) for y in ys]
                    kids.append(up([w],state))
                state = [(pref(y),y[2*j]) if j and policy&2 else pref(y) for y in ys]
                require(len(set(state))==((1,1,1,1),(2,2,4,4))[j][policy],"state alphabet")
                f = up(kids,state)
                for i,w in enumerate(kids):
                    drops = sum(x[:j]==pref(y) and x[j]==y[2*j+i] and
                                x not in f[k] and x in w[k]
                                for k,y in enumerate(ys) for x in xs)
                    require(Q(drops,16*2**(1-j))<=4*delta,"forced law")
                return f
            hist[len(tree(())[0])] += 1
    return best,ties,tuple(sorted(hist.items()))


def spread(A,c,factor=1):
    for s in parts([j for j in range(len(A[0])) if j not in dict(c)]):
        h = Counter(tuple(x[j] for j in s) for x in A)
        require(max(h.values())*2**len(s)<=factor*len(A),"spread")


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
            require(len(G)*4*2**(len(d)-len(c))>=len(A),"step")
            require(len(G)*cost*2**len(d)>=len(rows) and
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
                require(sec==set(order[:len(sec)]),"two cuts")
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
                        require(len(W)==2**(3-len(d)),"cap")
                        spread(W,d)
                        records[x] = d
                lost = set()
                for j in range(h+1):
                    sat = [s for s,n in count.items() if len(s)==j and n==2**(h-j)]
                    require(len(sat)<=comb(h,j)*2**j,"incidence")
                    if j+len(c)>=2:
                        for s in sat:
                            lost.update(x for x in seq if set(s)<=set(enumerate(x)))
                require(all(len(records[x])<2 for x in set(A)-lost),"survival")
                require(not fixed or all(x in lost for x in A if x[:2]==(2,1)),"equality")
                require(Q(len(lost),len(A))<=2**h*Q(2,4)**(2-len(c)),"relative")
                hist[len(c),len(lost)] += 1
    return tuple(sorted(hist.items()))


def search():
    # All reachable ordered binary DAGs on five vertices and all root-true labels.
    vs = set(range(5))
    scores = Counter()
    for arcs in product(*[[s for s in parts(range(i+1,5)) if len(s)<=2] for i in range(5)]):
        if set().union(*arcs)!=vs-{0}:
            continue
        frontier = [set().union(*arcs[:i])-set(range(i)) for i in range(1,6)]
        nodes = [(0,)]
        for a in nodes:
            nodes.extend(a+(j,) for j in arcs[a[-1]])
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
            require(ok(lo),"cut")
            a = 0
            while not ok(a):
                a = next(i for i in arcs[a] if y[i])
            require(ok(a),"step")
            tree = nodes[:]
            depth = 0
            while len(tree)>1:
                for p in tree:
                    sub = [b for b in tree if b[:len(p)]==p]
                    if len(tree)<=4*len(sub)<=3*len(tree):
                        break
                else:
                    raise RuntimeError("centroid")
                old = len(tree)
                tree = sub if y[p[-1]] else [z for z in tree if z not in sub]
                require(0<len(tree)<old,"progress")
                depth += 1
            require(ok(tree[0][-1]),"unroll")
            require(depth<=3*(len(nodes)-1).bit_length(),"cost")
            # Leave at most two vertices outside the separator, then restrict to descendants.
            G = vs
            start = 0
            while len(G)>1:
                sep = sorted(G)[int(len(G)>=4):-1]
                require(len(sep)==(1,2,2,3)[len(G)-2],"separator cardinality")
                last = [j for j in sep if y[j]]
                if last:
                    start = last[-1]
                    nxt = [j for j in arcs[start] if y[j]]
                    if not nxt:
                        break
                    start = nxt[0]
                new = {start}
                for i in sorted(G-set(sep)):
                    if i in new:
                        new.update(set(arcs[i])&G-set(sep))
                require(2*len(new)<=len(G),"shrink")
                require(all(not y[j] for i in new for j in arcs[i] if j not in new),"exits")
                G = new
            require(ok(start),"separator")
            scores[depth] += 1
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
                require(len(ends)+k>=h+1,"endpoint adversary")
                hist[len(ends)] += 1
    return tuple(sorted(hist.items()))


def bounds():
    require(16*9*2<2**14 and 16<63,"geometric")
    data = []
    for lg in (24,26):
        v = 1<<lg
        K = 16*v
        tau = v//16
        for ii in (False,True):
            if ii:
                T = v*isqrt(v)
                m,r,j,b,u,c,p = v,v//2,v//4,v//5,v*v//512,v*v//64,v**4
                chunk,q,neg = isqrt(v),v//2,4*T
                width,sep,d = v//8,isqrt(v)//256,v//32
            else:
                T = v*lg
                m,r,j,b,u,c,p = 8192*lg,11*lg,8*lg,6*lg,T,128*T,v**3
                chunk,q,neg = 1,12*lg,86*T
                width,sep,d = 3*lg,32,v
            if ii:
                require((c<<6,u<<9)==(1<<(2*lg),)*2,"quadratic")
            t = tau//chunk
            require(chunk*t==tau and t*q+4<T and
                    (t*chunk*m).bit_length()+q<=m,"branch resources")
            square = 64*t*t
            require(isqrt(square)==8*t,"square")
            require(square.bit_length()+j<=q and
                    (8*t*(q+1)).bit_length()+T+chunk*m<=neg,"loss")
            def enough(e):
                return e>=j+7+4+lg
            edge = j+6+K.bit_length()
            require(tuple(map(enough,(edge-1,edge,r)))==(False,True,True),"sampling")
            require(v*(K*m+1)<=p,"local cuts")
            # Bound the full test count logarithm by (2c+8) times 2^b.
            require((c+K*(1+m)+4).bit_length()<=b and
                    (4*p+6+3*(u+1)+K*m+1).bit_length()<=b,"names")
            require((2*c+8).bit_length()+b<=j,"union")
            require(1+c+2*u+K<tau*(m-r),"terminal")
            for a in (0,1,tau//2,tau-1):
                require(c+a*r-a*m+(tau-a)*(r-m)==c+tau*(r-m),"cancel")
            require((p-1).bit_length()+max(width,sep)<=b and
                    max(6*u,T*(5+sep),d*(2+width))<=c,"search")
            data.append((t,chunk,d))
    return tuple(data)


def data_checks():
    w = dict(parity=graph(),moment=sample(),branch=branch(),peel=peel(),scans=scans(),
             search=search(),pyramid=pyramid(),bounds=bounds(),route=route(),gates=clauses())
    goal = dict(parity=(233,217,32),moment=(Q(76,27),2366),branch=(12,992,((0,4),(4,4))),
                peel=((0,904),(1,1004),(2,282)),scans=(((0,28),10),((0,32),4),((1,12),14)),
                search=((2,648),(3,552),(4,128)),pyramid=((1,143),(2,641),(3,462),(4,96),(5,6)),
                bounds=((1048576,1,16777216),(256,4096,524288),
                        (4194304,1,67108864),(512,8192,2097152)),
                route=(32,35,((1,48),(3,16))),gates=(4,16,64))
    checks = {k:(lambda t,key=k:t[key]==goal[key]) for k in goal}
    def damage(x):
        if type(x) is tuple:
            return x[:-1]+(damage(x[-1]),)
        return x+1
    controls = {"alter_"+k:(k,dict(w,**{k:damage(w[k])})) for k in goal}
    return w,checks,controls


def main():
    w,checks,controls = data_checks()
    require(set(w)==set(checks),"coverage")
    for key,test in checks.items():
        require(test(w) is True,key)
        print(key,w[key])
    for name,(target,candidate) in controls.items():
        first = next((k for k,test in checks.items() if not test(candidate)),None)
        require(first==target,name)
    print("passed",len(checks),len(controls))


if __name__=="__main__":
    main()
