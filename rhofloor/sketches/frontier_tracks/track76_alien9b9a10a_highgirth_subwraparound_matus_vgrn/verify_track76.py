"""Exact independent checks for Track 76. Python standard library only."""

import ast
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "RhoFloor" / "Frontier"
MUTATIONS = []


def reject(label, check):
    try:
        check()
    except AssertionError:
        MUTATIONS.append(label)
        return
    raise AssertionError("mutation survived " + label)


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    return adj


def distances(adj, start, removed=None):
    dist = [10000] * len(adj)
    dist[start] = 0
    q = deque([start])
    while q:
        v = q.popleft()
        for u in adj[v]:
            if u != removed and dist[u] > dist[v] + 1:
                dist[u] = dist[v] + 1
                q.append(u)
    return dist


def sparsest(n, edges, demands):
    def count(mask, pairs):
        return sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in pairs)
    return min(Q(count(m, edges), d) for m in range(1 << (n - 1))
               if (d := count(m, demands)))


def route(edges, demands, rows, rate):
    mass, load = Counter(), Counter()
    for w, path in rows:
        assert w > 0
        mass[path[0], path[-1]] += w
        for e in zip(path, path[1:]):
            load[frozenset(e)] += w
    assert mass == Counter({d: rate for d in demands})
    assert set(load) <= {frozenset(e) for e in edges}
    assert max(load.values()) <= 1
    return load


def metric(n, edges, demands, weights, value):
    d = [[0 if i == j else 999 for j in range(n)] for i in range(n)]
    for (i, j), w in zip(edges, weights, strict=True):
        assert w >= 0
        d[i][j] = d[j][i] = w
    for k, i, j in product(range(n), repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    assert Q(sum(weights), sum(d[a][b] for a, b in demands)) == value


def finite():
    pet = [e for i in range(5) for e in
           [(i, (i+1)%5), (i, i+5), (i+5, 5+(i+2)%5)]]
    demands = [(2,5),(1,3),(7,8)]
    w = [1,1,2,1,0,1,1,1,1,1,1,1,0,0,1]
    metric(10, pet, demands, w, Q(13,8))
    reject("Petersen price", lambda: metric(10, pet, demands, [0]+w[1:], Q(13,8)))
    full = list(product(range(3), range(3,6)))
    miss = [e for e in full if e != (2,3)]
    six = list(combinations(range(3),2)) + list(combinations(range(3,6),2))
    triple = [(0,1),(4,5),(2,3)]
    datasets = [
        (10, pet, demands, 16, Q(13,8), Q(5,3),
         "8:2105 1:2169405 1:23405 5:2385 5:275 6:279405 7:1043 6:123 6:1683 "
         "7:16943 11:758 1:72168 4:7238 1:79438 1:7940168 8:7968"),
        (6, miss, triple, 14, Q(8,7), Q(4,3),
         "6:031 5:041 5:051 5:405 5:415 6:425 4:2403 4:2413 4:2503 4:2513"),
        (6, miss, six, 6, Q(2,3), Q(3,4),
         "2:031 1:041 1:051 4:042 4:152 4:314 4:305 1:405 1:415 2:425"),
        (6, full, six, 4, Q(3,4), 1,
         "2:031 1:041 1:032 1:042 1:052 1:142 2:152 1:314 2:324 1:305 1:315 1:325 2:405 1:415"),
        (5, list(product(range(2),range(2,5))), [(0,1),(2,3),(3,4),(2,4)], 8, Q(3,4), 1,
         "2:021 2:031 2:041 3:203 3:213 3:304 3:314 3:204 3:214")]
    for n, edges, pairs, den, rate, cut, data in datasets:
        paths = [(Q(int(a), den), list(map(int,p))) for a,p in
                 (row.split(":") for row in data.split())]
        route(edges, pairs, paths, rate)
        assert sparsest(n, edges, pairs) == cut
        if n != 10:
            metric(n, edges, pairs, [1]*len(edges), rate)
    reject("missing primal route", lambda: route(edges,pairs,paths[1:],rate))
    return miss, triple


def peel(n, edges, pairs, level):
    arcs = [a for e in edges for a in (e,e[::-1])]
    removed = {i for i,(a,b) in enumerate(arcs) if level[a] > level[b]}
    todo = sorted(((s,t) for s,t in pairs if level[s] > level[t]), key=lambda e: level[e[0]])
    adj = [[] for _ in range(n)]
    for i,(a,b) in enumerate(arcs):
        if i not in removed:
            adj[a].append(b)
    for i,(_,t) in enumerate(todo):
        seen = {s for s,_ in todo[i:]}
        q = list(seen)
        for v in q:
            for u in adj[v]:
                if u not in seen:
                    seen.add(u)
                    q.append(u)
        assert t not in seen
    return removed, len(todo)


def planar(edges, pairs, x):
    assert all(a+b == 10 and min(a,b) >= 0 for a,b in zip(x[::2], x[1::2]))
    for level in product(range(4),repeat=6):
        removed,k = peel(6,edges,pairs,level)
        assert sum(x[i] for i in removed) >= 12*k
    coeff, rhs = Counter(), 0
    for scale, digits in zip([2,1,1,1,2,1], ["132132","323223","212132","213213","213221","321021"]):
        removed,k = peel(6,edges,pairs,list(map(int,digits)))
        rhs += scale*k
        coeff.update({i:scale for i in removed})
    assert rhs == 20
    assert sum(max(coeff[i], coeff[i+1]) for i in range(0,16,2)) == 24


def fano(edges, pairs, offset=6):
    assert sum(a < 7 for a,_ in pairs) == 14
    totals, coeff = [],Counter()
    for levels,scale in [((2,1,0),1),((0,2,1),3)]:
        ab = ba = k = 0
        for j in range(7):
            p,l = (j+offset)%7,7+j
            left = {p} | {b for a,b in edges if a==p}
            right = {l} | {a for a,b in edges if b==l}
            assert len(left | right) == 8
            level = [levels[0 if i in left else 2 if i in right else 1] for i in range(14)]
            removed,count = peel(14,edges,pairs,level)
            coeff.update({i:scale for i in removed})
            ab += sum(i%2 == 0 for i in removed)
            ba += sum(i%2 == 1 for i in removed)
            k += count
        totals.append((ab,ba,k))
    assert totals == [(0,63,98),(42,21,98)]
    assert [coeff[i] for i in range(42)] == [6]*42
    assert Q(6*21,98*4) == Q(9,28)


def synthemes(rem):
    if not rem:
        yield []
    else:
        for b in rem[1:]:
            for rest in synthemes([v for v in rem[1:] if v != b]):
                yield [(rem[0],b)] + rest


def cages():
    duads = list(combinations(range(6),2))
    tc = [(duads.index(p),15+j) for j,row in enumerate(synthemes(list(range(6)))) for p in row]
    heawood = [((l+d)%7,7+l) for l in range(7) for d in (0,1,3)]
    bal = [((l+d)%7,7+l) if d<5 else (7+l,(l+d)%7) for l in range(7) for d in (2,4,5,6)]
    fano(heawood, bal)
    reject("Fano offset", lambda: fano(heawood,bal,2))
    assert sparsest(14,heawood,bal)==Q(1,3)
    for n, edges, d, k, rate in [(14,heawood,3,28,Q(1,4)),(30,tc,4,120,Q(3,32))]:
        adj = adjacency(n,edges)
        dist = [distances(adj,i) for i in range(n)]
        pairs = [(i,j) for i,j in combinations(range(n),2) if dist[i][j]==d]
        assert len(pairs)==k and len(edges)==3*n//2 and max(map(max,dist))==d
        paths = []
        girth = n
        for u in range(n):
            for z in adj[u]:
                punctured = distances(adj,z,u)
                for v in adj[u]-{z}:
                    girth = min(girth,punctured[v]+2)
                    for s in range(n):
                        if dist[s][z]+1 == dist[s][u]:
                            assert dist[s][u]+distances(adj,v,u)[s]+1 >= 2*d
            for h in range(1,d+1):
                for v in adj[u]:
                    branch = [s for s in range(n) if dist[s][u]+1==dist[s][v]==h]
                    assert len(branch)==2**(h-1)
        assert girth == 2*d
        for s,t in pairs:
            q = [[s]]
            for _ in range(d):
                q = [path+[v] for path in q for v in adj[path[-1]]
                     if dist[v][t]+1==dist[path[-1]][t]]
            assert len(q)==3
            paths.extend((rate/3,path) for path in q)
        route(edges,pairs,paths,rate)
        assert k*d*rate==len(edges)
        if n==30:
            for i,j in product(range(n),repeat=2):
                a2=len(adj[i]&adj[j])
                a3=sum(len(adj[z]&adj[j]) for z in adj[i])
                side=(i<15)==(j<15)
                assert a3==4*(j in adj[i])+(not side)
                assert (8*(i==j)-(dist[i][j]==4))==6*(i==j)+a2-side
            # A nonzero centered +2 eigenvector from (A^2+2A)(e0-e1).
            z=[len(adj[i]&adj[0])-len(adj[i]&adj[1])+2*((0 in adj[i])-(1 in adj[i])) for i in range(n)]
            assert sum(z[:15])==sum(z[15:])==0 and any(z)
            assert all(sum(z[j] for j in adj[i])==2*z[i] for i in range(n))
            assert Q(3,32)<Q(1,10)
    for q in range(2,101):
        assert (q+1)**2*q < (3*q*q-(q+1)*q)**2
    assert Q(20,243)<Q(1,12)


def butterfly():
    edges=[(3,0),(3,1),(0,5),(0,4),(5,2),(4,1),(2,4)]
    adj=adjacency(6,edges)
    assert distances(adj,0)[1]==distances(adj,3)[4]==2
    assert all((a<3)!=(b<3) for a,b in edges)
    assert {0,1} <= adj[3]&adj[4]
    for x,y in product(range(2),repeat=2):
        assert ((x^y)^y,(x^y)^x)==(x,y)
    def summary(mask,fun):
        return all((mask>>i^mask>>j)&1 or fun(a,i)==fun(a,j)
                   for i,j,a in product(range(4),range(4),range(2)))
    assert not any(summary(m,lambda a,i:(i>>a)&1) for m in range(16))
    for p,q,r in product(range(2),repeat=3):
        assert any(summary(m,lambda a,i:p*a^q*(i&1)^r*(i>>1)) for m in range(16))
    dag=[(0,1),(0,3),(1,2),(1,4),(2,3),(3,4)]
    demands=[(1,3),(0,2),(2,4),(0,4)]
    for m in range(32):
        def out(es):
            return sum((m>>a)&1 and not ((m>>b)&1) for a,b in es)
        assert out(dag)>=out(demands)
    assert all(a<b for a,b in dag)
    twisted=[[2,3],[0,1,2],[1,4],[0,3,4]]
    assert Counter(e for row in twisted for e in zip(row,row[1:])) == Counter(dag)
    assert [p[0] for p in twisted]==[demands[i][0] for i in (2,1,0,3)]
    assert [p[-1] for p in twisted]==[t for _,t in demands]


def mixers(k,extra):
    s,c,t = ([f"{v}{i}" for i in range(k)] for v in "sct")
    edges=[("a","b")]+[(i,"a") for i in s]+[("b",j) for j in t]+list(zip(c,t))
    edges+=[(s[i],c[j]) for i,j in permutations(range(k),2)]
    paths=[(Q(1,k),[s[i],"a","b",t[i]]) for i in range(k)]
    for i,j in permutations(range(k),2):
        paths.extend([(Q(1,2*k),[s[i],c[j],t[j],"b",t[i]]),
                      (Q(1,2*k),[s[i],"a",s[j],c[i],t[i]])])
    if extra:
        paths.extend((Q(1,k*(k-1)*(k-2)),[s[i],c[j],s[l],c[i],t[i]])
                     for i,j,l in permutations(range(k),3))
    load=route(edges,list(zip(s,t)),paths,1+Q(extra,k))
    for i in range(k):
        assert load[frozenset((c[i],t[i]))]==Q(k-1+extra,k)
        for j in range(k):
            if i!=j:
                assert load[frozenset((s[i],c[j]))]==Q(1,k)+Q(3*extra,k*(k-1))
    assert load[frozenset(("a","b"))]==1
    if extra:
        side=set(s+c+["a"])
        assert sum((a in side)!=(b in side) for a,b in edges)==k+1
    if k==2:
        side={s[0],c[1],t[1]}
        assert sum((a in side)!=(b in side) for a,b in edges)==2


def cascade(length):
    # A stage joins the old spine vertex p to the new one q.
    spine, zig, edges, rows = ["s2"],["s2"],[("c2","t2")],[]
    for r in range(1,length+1):
        i=1 if r==1 else r+1
        s,t,a,p,q=f"s{i}",f"t{i}",f"a{r}",spine[-1],f"b{r}"
        edges.extend([(s,a),(a,p),(p,t),(a,q),(q,t),(s,"c2")])
        rows.extend([(Q(1,2),[s,a,p,t]),(Q(1,2),[s,a,q,t])])
        spine.extend([a,q])
        zig.extend([t,q])
    edges.append((spine[-1],"t2"))
    rows.extend((Q(1,2),p+["t2"]) for p in [spine,zig])
    pairs=[(f"s{i}",f"t{i}") for i in range(1,length+2)]
    load=route(edges,pairs,rows,1)
    assert not load[frozenset(("c2","t2"))]
    side={"c2","s1","t2"} if length==1 else {"a1","b1","s2","t1","t3"}
    assert sum((a in side)!=(b in side) for a,b in edges)==sum((a in side)!=(b in side) for a,b in pairs)
    # Follow the direct, forward and reversed fractions separately.
    fwd,rev,done = Q(1),Q(0),Q(0)
    for _ in range(length):
        done+=fwd/4
        fwd,rev=3*fwd/4,3*rev/4+Q(1,4)
    assert done+rev==2*(1-Q(3,4)**length)
    assert (done+rev>1)==(length>=3)
    if length==3:
        assert done+rev==Q(37,32)


def linear_combination(terms):
    coeff = Counter()
    for a,b,c,k in terms:
        for i,sign in ((a|c,1),(b|c,1),(c,-1),(a|b|c,-1)):
            coeff[i]+=sign*k
    return {i:v for i,v in coeff.items() if v}


def identities(copy_weight):
    ing=[(1,2,4,1),(1,2,8,1),(4,8,0,1),(1,2,0,-1)]
    common=[(1,2,24,1),(4,8,16,1),(1,16,12,1),(8,16,1,1),(8,16,2,1),
            (4,16,11,1),(8,16,7,1),(2,16,13,1)]
    sig=[(2,4,1,1),(1,2,4,1)]
    for u,v in [(1,4),(4,1)]:
        left=[(2,16,u,1),(2,u,16,1)]
        right=[(2,16,v,-1),(2,v,16,-1)]
        pair=[(v,16,u,1),(2,u,v|16,1)]
        master=ing+left+[(u,16,2,1),(v,16,2,-1),(16,v|8,u|2,copy_weight)]
        assert linear_combination(master)==linear_combination(common+pair)
        assert linear_combination(left+sig+right+[(16,v,u|2,2)])==linear_combination(pair*2)


def elemental(h,n):
    assert h[0]==0
    for m in range(1<<n):
        for i in range(n):
            a=m|1<<i
            assert h[m]<=h[a]
            for j in range(i):
                b=m|1<<j
                assert h[a]+h[b]>=h[m]+h[a|b]


def vamos(s,asymmetric,delta=0):
    r=(Q(9*s+6,10*s+6) if asymmetric else Q(6*s*s+21*s+6,6*s*s+22*s+6))+delta
    h=[0 if not i else 2*r if i.bit_count()==1 else 3 if i in (3,5,6,9,10) else
       4*r for i in range(16)]
    if asymmetric:
        h[5]=6*r-3
    elemental(h,4)
    def info(i,j,k=0):
        return h[i|k]+h[j|k]-h[k]-h[i|j|k]
    def matus(a,b,c,d):
        ing=info(a,b,c)+info(a,b,d)+info(c,d)-info(a,b)
        return s*ing+info(a,c,b)+(s*(s+1)//2)*(info(b,c,a)+info(a,b,c))
    assert min(matus(*p) for p in permutations((1,2,4,8))) == 0
    return r


def transcript(h):
    assert len(h)==1024
    elemental(h,10)
    assert all(h[i]==22*i.bit_count() for i in range(16))
    assert all(h[16<<i]==26 for i in range(6))
    pairs=[(0,1),(2,3),(3,4),(2,4)]+[(a,b) for b in range(2,5) for a in (0,1)]
    for m in range(32):
        masks=[0,0,0]
        for i,(a,b) in enumerate(pairs):
            masks[((m>>a)&1)+((m>>b)&1)] |= 1<<i
        a,c,b=masks
        assert h[c]==h[c&1008] and h[a|c]+h[b|c]==h[c]+h[1023]
    stars=[sum(1<<i for i,e in enumerate(pairs) if i>=4 and v in e) for v in range(5)]
    assert Q(sum(h[m] for m in stars)-h[1008],26)==Q(92,13)>6
    assert Q(3,4)<Q(h[1],26)==Q(11,13)<1


def shannon(coefficient):
    rules=[(7,511),(64,36),(20,8),(289,192),(138,272),(288,1),(136,2),
           (11,511),(257,228),(134,280),(24,4),(384,4),(504,7)]
    def close(m):
        while True:
            before=m
            for a,b in rules:
                if m&a==a:
                    m |= b
            if m==before:
                return m
    assert len({close(m) for m in range(512)})==87
    rows=[(8,64,4,coefficient),(8,128,0,1),(16,32,0,1),(16,256,0,1),
          (32,256,16,1),(64,128,12,1)]
    c=Counter([8,16,32,64,128,256])
    c.subtract(linear_combination(rows))
    d=Counter()
    for m,v in c.items():
        d[close(m)]+=v
    assert {m:v for m,v in d.items() if v}=={0:3,4:1,511:2}


def transforms():
    for n in (2,4,8,16,32,64):
        signs=[[(-1)**((i&j).bit_count()) for i in range(n)] for j in range(n)]
        for a,r,c in product(range(n),repeat=3):
            z=sum(x*y for x,y in zip(signs[r^a],signs[c]))
            assert z%3==(n*(r==c^a))%3
        assert all(signs[r^a][j]==signs[r][j]*signs[a][j]
                   for r,a,j in product(range(n),repeat=3))
    for n in (8,16):
        w=pow(3,16//n,17)
        for k,r,c in product(range(n),repeat=3):
            s=sum(pow(w,j*(c+k-r),17) for j in range(n))
            assert s*pow(n,-1,17)%17==(r==(c+k)%n)


def subdivision():
    original=[(0,1),(1,2),(2,3),(3,0),(0,4),(2,5)]
    for pad in range(4):
        for factor in range(1,6):
            edges=[]
            n=6
            for a,b in original:
                length=factor*(1+pad*(b==4))
                path=[a,*range(n,n+length-1),b]
                edges.extend(zip(path,path[1:]))
                n+=length-1
            adj=adjacency(n,edges)
            b=distances(adj,4)[5]
            g=min(distances(adj,z,u)[v]+2 for u in range(n) for z,v in combinations(adj[u],2))
            assert g==4*factor and Q(g,b)==Q(4,4+pad)


def main():
    assert __debug__, "assertions must be enabled"
    tree=ast.parse(Path(__file__).read_text())
    defs={n.name for n in tree.body if isinstance(n,ast.FunctionDef)}
    uses={n.id for n in ast.walk(tree) if isinstance(n,ast.Name) and isinstance(n.ctx,ast.Load)}
    assert not defs-uses, defs-uses
    edges,pairs=finite()
    split=[10,0,5,5,6,4,4,6,0,10,5,5,4,6,10,0]
    planar(edges,pairs,split)
    reject("PdE split",lambda:planar(edges,pairs,[9,1]+split[2:]))
    cages()
    butterfly()
    transforms()
    subdivision()
    for k in range(2,13):
        mixers(k,0)
        if k>2:
            mixers(k,1)
    reject("mixer overcapacity",lambda:mixers(4,2))
    for length in range(1,33):
        cascade(length)
    identities(3)
    reject("master coefficient",lambda:identities(2))
    shannon(1)
    reject("directional coefficient",lambda:shannon(2))
    data=(LEAN/"Track76Rank.lean").read_text()
    h=b"".join(bytes.fromhex(x)[::-1] for x in re.findall(r"=> 0x([0-9a-f]{64})",data))
    transcript(h)
    reject("polymatroid rank",lambda:transcript(h[:1]+bytes([23])+h[2:]))
    sym=[vamos(s,False) for s in range(1,101)]
    asym=[vamos(s,True) for s in range(1,101)]
    assert Q(15,16)<sym[0]==Q(33,34) and all(a<b<1 for a,b in zip(sym,sym[1:]))
    assert all(a>b>Q(9,10) for a,b in zip(asym,asym[1:]))
    reject("V1 improved rate",lambda:vamos(5,False,Q(1,10000)))
    reject("V3 improved rate",lambda:vamos(5,True,Q(1,10000)))
    print("PASS finite flows=5 cages=2 PG=99 Fano rows=14 PdE potentials=4096")
    print("PASS mixer instances=21 cascades=32 Walsh orders=6 DFT orders=2 subdivisions=20")
    print("PASS entropy identities=4 Vamos vectors=200 closed masks=87 transcript ranks=1024")
    print(f"PASS rejected mutations={len(MUTATIONS)} top-level functions={len(defs)} unused=0")


if __name__=="__main__":
    main()
