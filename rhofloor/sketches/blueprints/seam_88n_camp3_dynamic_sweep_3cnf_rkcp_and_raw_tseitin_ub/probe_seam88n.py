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
    require(sq == 4**6*total and Q(total,81) <= (1+Q(4,3))**2, "overlap")
    return Q(total,81), hist[0]


def sweep(order):
    chosen = []
    caps = Counter()
    saved = {}
    for x in order:
        subsets = list(parts(tuple(enumerate(x))))
        sat = [s for s in subsets if caps[s] == 2**(3-len(s))]
        if sat:
            c = max(sat,key=len)
            wit = [z for z in chosen if set(c) <= set(enumerate(z))]
            require(len(wit) == 2**(3-len(c)), "prefix")
            for t in parts(tuple(j for j in range(3) if j not in dict(c))):
                hist = Counter(tuple(z[j] for j in t) for z in wit)
                require(max(hist.values())*2**len(t) <= len(wit), "spread")
            saved[x] = c
        else:
            chosen.append(x)
            caps.update(subsets)
    lost = set()
    for j in range(4):
        full = [s for s,n in caps.items() if len(s) == j and n == 2**(3-j)]
        require(len(full) <= comb(3,j)*2**j, "incidence")
        if j >= 2:
            lost.update(x for x in order if any(set(c) <= set(enumerate(x)) for c in full))
    require(set(chosen) <= lost and all(len(saved[x]) < 2 for x in set(order)-lost), "loss")
    return len(chosen),len(lost)


def geometry():
    rows = list(product(range(4),repeat=3))
    a = {x: x[0]+x[2] for x in rows}
    b = {x: x[1]-x[0] for x in rows}
    totals = Counter()
    for s in range(-3,4):
        order = sorted(rows,key=lambda x:(b[x] > s,a[x]))
        totals[sweep(order)] += 1
        for cut in range(7):
            sec = [x for x in rows if a[x] <= cut and b[x] <= s]
            require(set(order[:len(sec)]) == set(sec), "quadrant")
    last = {}
    for z in product(range(4),repeat=2):
        order = sorted(rows,key=lambda x:x[:2] != z)
        totals[sweep(order)] += 1
        last[z] = set(order[:4])
        require(all(4*x[0]+x[1] == 4*z[0]+z[1] for x in last[z]), "packed")
        require(sweep(order[:4]) == (2,4), "forced loss")
    def root(delta):
        table = last
        for j in (1,0):
            table = {z:{x for x in rows if Q(sum(x in table[z+(i,)] for i in range(4)),4)>delta}
                     for z in product(range(4),repeat=j)}
        return len(table[()])
    return tuple(sorted(totals.items())),root(Q(1,5)),root(Q(1,4))


def traces():
    points = range(8)
    spaces = [frozenset(s) for s in parts(points) if 0 in s and
              all(a^b in s for a,b in product(s,repeat=2))]
    def key(s,y):
        return tuple((a&y).bit_count()%2 for a in sorted(s))
    fibers = {(s,y):{z for z in points if key(s,z)==key(s,y)} for s in spaces for y in points}
    def mean(s,y,events):
        f = fibers[s,y]
        return Q(sum(events[z] for z in f),len(f))
    counts = Counter()
    for w in spaces:
        for l in spaces:
            t = w & l
            for y in points:
                def law(a):
                    f = fibers[a,y]
                    return {u:Q(n,len(f)) for u,n in Counter(key(w,z) for z in f).items()}
                require(law(l)==law(t), "intersection conditioning")
                counts[len(t)] += 1
    # Compute every trace of a single-origin error on the full lattice.
    full = frozenset(points)
    data = {full: [z in (0,3) for z in points]}
    delta = Q(1,2)
    for t in sorted(spaces,key=len,reverse=True):
        if t != full:
            data[t] = [any(mean(t,y,data[w]) > delta for w in data if t < w) for y in points]
            require(sum(data[t])*delta <= sum(sum(data[w]) for w in data if t < w), "Markov")
    for w,l in product(spaces,repeat=2):
        for y in points:
            if not data[w&l][y]:
                require(mean(l,y,data[w]) <= delta,"arc")
    return tuple(sorted(counts.items())),sum(map(sum,data.values()))


def conditional():
    # Diamond with reused bottom vertex, arbitrary joint law and exclusions.
    states = [[0]*8,[0,0,0,0,1,1,1,1],[0,1,1,2,2,2,0,0],list(range(8))]
    children = [(1,2),(3,),(3,),()]
    delta = Q(1,3)
    loss = {}
    for u in reversed(range(4)):
        for s in set(states[u]):
            ys = [y for y in range(8) if states[u][y]==s]
            gone = {s}
            for w in children[u]:
                marginal = Counter(states[w])
                joint = Counter(states[w][y] for y in ys)
                lam = max(Q(8*n,len(ys)*marginal[t]) for t,n in joint.items())
                for x in range(8):
                    p = Q(sum(x in loss[w,states[w][y]] for y in ys),len(ys))
                    q = Q(sum(x in loss[w,t] for t in states[w]),8)
                    require(p <= lam*q, "likelihood")
                    if p > delta:
                        gone.add(x)
            loss[u,s] = gone
    return tuple(sorted(loss[0,0])),sum(map(len,loss.values()))


def mixed():
    # Deterministic merges, two weak exits and a fully dependent exit.
    grid = range(16)
    states = [[0]*16,[y%4 for y in grid],[y%2 for y in grid],
              [y//4 for y in grid],[y//8 for y in grid],[y%8 for y in grid]]
    arcs = [[(1,"weak")],[(2,"det"),(3,"weak")],[(3,"weak")],
            [(4,"det")],[(5,"free")],[]]
    delta = Q(1,3)
    lost = {}
    removed = 0
    for u in reversed(range(len(states))):
        for a in set(states[u]):
            ys = [y for y in grid if states[u][y]==a]
            D = set()
            for w,kind in arcs[u]:
                def ok(y):
                    return (u,w,a,states[w][y])!=(1,3,2,3)
                def hit(y):
                    return x in lost[w,states[w][y]]
                ns = Counter(states[w][y] for y in ys)
                if kind=="det":
                    require(len(ns)==1,"functional")
                if kind=="weak":
                    removed += sum(not ok(y) for y in ys)
                    for y in ys:
                        b = states[w][y]
                        if ok(y):
                            require(ns[b]*16<=len(ys)*states[w].count(b),"weak transition")
                for x in grid:
                    p = Q(sum(hit(y) for y in ys),len(ys))
                    q = Q(sum(hit(y) for y in grid),16)
                    if (q if kind=="weak" else p)>delta:
                        D.add(x)
                    if x not in D:
                        require(Q(sum(hit(y) and ok(y) for y in ys),len(ys))<=delta,"exception")
            lost[u,a] = D | {(u+a)%16}
    return removed,tuple(sorted(lost[0,0])),sum(map(len,lost.values()))


def bounds():
    require(16*9*2 < 2**14 and 2*8 < 63, "geometric")
    out = []
    for lg in (26,28):
        v = 1<<lg
        for second in (False,True):
            H,T,J,r,d,c = ((v,v*isqrt(v),v**4,6*lg,isqrt(v)//128,4) if second else
                           (8192*lg,v*lg,v**3,5*lg,5,86))
            K = 16*v
            e = T+K+(r-H)*(v//16)
            require(2**r >= 128*K*J and v**3//16+v*(K*H+1) <= J//8, "caps and sections")
            require(2*T+e+d*((3+c)*T) < -1, "projection")
            require(2+T+e+d*(2+(1+c)*T) < -1, "regions")
            require(1+2*T+K*r-c*T < -2 and 1+T+K*H+3*(J//8)-J < -2, "union")
            require(c*T>H, "chain")
            if not second:
                require(e+T+98*T+2*(98*T+88*T)<-1, "mixed exponent")
                require(e <= -509*T and T+e+(400+c)*T < -1, "likelihood slack")
            out.append((T,H,d))
    return tuple(out)


def patterns():
    # Full pair-uniform ternary-address example over the five-element field.
    rows = [(a,b) for a,b in product(range(5),repeat=2)]
    hs = [[a+i*b for i in (1,2,3)] for a,b in rows]
    for i,j in combinations(range(3),2):
        require(len({(h[i]%5,h[j]%5) for h in hs})==25,"pair uniform")
    seen = set()
    for y in product(range(5),repeat=3):
        g = [z+5*sum(y) for z in y]
        seen.add(tuple(t%5 for t in g))
        for h in hs:
            for a,b in zip(h,g,strict=True):
                require((a%5==b%5)==any(a-b==5*j for j in range(-15,5)), "offsets")
    feasible = best = 0
    masks = [tuple(1<<(a%5) for a in h) for h in hs]
    for x,y,z in product(range(32),repeat=3):
        amounts = (x.bit_count(),y.bit_count(),z.bit_count())
        total = sum(amounts)
        hits = [bool(a&x)+bool(b&y)+bool(c&z) for a,b,c in masks]
        second = 5*total+2*sum(i*j for i,j in combinations(amounts,2))
        require(sum(hits)==5*total and sum(n*n for n in hits)==second, "moments")
        if 2*sum(map(bool,hits))<=25:
            require(2*sum(hits)**2<=25*second,"deletion")
            feasible += 1
            best = max(best,total)
    # Enumerate both random coefficient vectors on two binary inputs.
    collisions = 0
    for r,s,t,u in product(range(4),repeat=4):
        images = [((r*a+s*b)%4,(t*a+u*b)%4) for a,b in bits(2)]
        collisions += sum(x==y for x,y in combinations(images,2))
    require(16*collisions==6*4**4,"random collision")
    return len(seen),feasible,best,collisions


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


def raw():
    faces = tight = 0
    for m in range(8):
        B = m+1
        for S,s,T,t in product(range(8),range(8),range(B),range(B)):
            wedge = S>=s and B*(S-s)+T<=t
            packed = B*S+T==B*s+t
            require(wedge==(S==s and T<=t) and packed==(S==s and T==t), "tilt")
            require(wedge==(packed or (S>=s and B*(S-s)+T<=t-1)), "cover")
            faces += wedge
            tight += packed
    mismatch = 0
    for a,b,c,d in bits(4):
        require((a<=-b)==(a==0 and b==0), "rectangle")
        if a^b^c^d:
            require((a^c)+(b^d)==1, "child")
            mismatch += 1
        if not (a^c) and not (a^d):
            require((b^c)==(b^d), "inactive")
    # Repeated edges of K4. Run the equality scan to an actual failed equation.
    edges = list(combinations(range(4),2))
    leaf = Counter()
    for x in bits(6):
        group = list(range(4))
        def total(g):
            return sum(x[j] for v in g for j,e in enumerate(edges) if v in e)
        s = next(z for z in range(12,-1,-2) if total(group)==z)
        while len(group)>1:
            mid = len(group)//2
            l,r = group[:mid],group[mid:]
            require(l and r and l+r==group, "strict tree descent")
            m = 3*len(l)
            t = next(z for z in range(m,-1,-1) if
                     (m+1)*total(group)+total(l)==(m+1)*s+z)
            group,s = (l,t) if t%2 != (0 in l) else (r,s-t)
        vals = [x[j] for j,e in enumerate(edges) if group[0] in e]
        code = sum(b<<j for j,b in enumerate(vals))
        require(tuple((code>>j)&1 for j in range(3))==tuple(vals) and
                sum(vals)==s and s%2 != (group[0]==0),"raw leaf")
        leaf[group[0]] += 1
    return faces,tight,mismatch,tuple(leaf[i] for i in range(4))


def data_checks():
    w = dict(mixed=mixed(),parity=graph(),moment=sample(),sweep=geometry(),projection=traces(),
             conditional=conditional(),budgets=bounds(),patterns=patterns(),
             routing=route(),gates=clauses(),packed=raw())
    checks = {
        "mixed":lambda t:t["mixed"]==(1,(0,2,3,4,5),42),
        "parity":lambda t:t["parity"]==(1+12+60+160,233-4*4,4*2**3),
        "moment":lambda t:t["moment"]==(Q(76,27),2366),
        "sweep":lambda t:t["sweep"]==((((8,24),4),((8,28),12),((8,32),7)),64,0),
        "projection":lambda t:t["projection"]==(((1,1032),(2,840),(4,168),(8,8)),4),
        "conditional":lambda t:t["conditional"]==((0,1,2),17),
        "budgets":lambda t:t["budgets"]==((1744830464,212992,5),(549755813888,67108864,64),
                                            (7516192768,229376,5),(4398046511104,268435456,128)),
        "patterns":lambda t:t["patterns"]==(5**3,221,3,6*16),
        "routing":lambda t:t["routing"]==(32,35,((1,48),(3,16))),
        "gates":lambda t:t["gates"]==(4,16,64),
        "packed":lambda t:t["packed"]==(960,288,8,(16,)*4),
    }
    damaged = dict(mixed=(1,(0,2,3,4,5),41),parity=(233,218,32),moment=(Q(77,27),2366),
                   sweep=(w["sweep"][0],64,1),projection=(w["projection"][0],5),
                   conditional=((0,1),17),budgets=w["budgets"][:-1]+((4398046511104,268435456,129),),
                   patterns=(125,221,4,96),routing=(32,35,((1,47),(3,17))),gates=(4,16,63),
                   packed=(960,287,8,(16,)*4))
    return w,checks,{"damage_"+k:(k,dict(w,**{k:z})) for k,z in damaged.items()}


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
