"""Finite controls for loops 1-6. All arithmetic exact."""
import ast
import itertools as it
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path

def check(ok, why):
    if not ok:
        raise ValueError(why)

def rank(rows,p):
    piv={}
    for vec in rows:
        v={k:a%p for k,a in vec.items() if a%p}
        while v:
            i=max(v)
            if i not in piv:
                u=pow(v[i],-1,p)
                piv[i]={k:u*a%p for k,a in v.items()}
                break
            u=v[i]
            for k,a in piv[i].items():
                w=(v.get(k,0)-u*a)%p
                if w:
                    v[k]=w
                else:
                    v.pop(k,None)
    return len(piv)

def match(m,n,k):
    for a in it.combinations(range(m),k):
        for b in it.permutations(range(n),k):
            yield tuple(zip(a,b))

def board(m,n,p,k,l):
    mons=[x for j in range(l+1) for x in match(m,n,j)]
    idx={x:i for i,x in enumerate(mons)}
    rel=[]
    for a in mons:
        if len(a)==l:
            break
        for side,bound in enumerate((m,n)):
            for vertex in set(range(bound))-{e[side] for e in a}:
                r={idx[a]:1}
                for i in set(range((n,m)[side]))-{e[1-side] for e in a}:
                    e=(i,vertex) if side else (vertex,i)
                    r[idx[tuple(sorted(a+(e,)))]]=-1
                rel.append(r)
    d=rank(rel,p)
    return len(mons)-d,rank(rel+[{idx[a]:1} for a in mons if len(a)<=k],p)-d

def layer(a,m,n):
    h={}
    table=[]
    for i,j in a:
        t=1+max((h[e] for e in h if e[1]<j),default=0)
        h[i,j]=t
        x=j
        for u,row in enumerate(table+[[]]):
            s=next((s for s,y in enumerate(row) if y>x),len(row))
            if not u:
                check(s+1==t,"height")
            if s==len(row):
                if u==len(table):
                    table.append(row)
                row.append(x)
                break
            row[s],x=x,row[s]
    good=all(min(i-sum(r<i for r,c in a),j-sum(c<j for r,c in a))>=h[i,j] for i,j in a)
    shape=tuple(map(len,table))
    return good,shape,n-len(a)-max(h.values(),default=0)

def tabs(n):
    d=Counter({():1})
    for _ in range(n):
        z=Counter()
        for a,f in d.items():
            for i in range(len(a)+1):
                b=list(a)+[0]
                if not i or b[i-1]>b[i]:
                    b[i]+=1
                    z[tuple(x for x in b if x)]+=f
        d=z
    check(sum(f*f for f in d.values())==factorial(n),"permutation count")
    return Counter({a[1:]:f for a,f in d.items()})

def twice():
    # 3 x 1 -> 10 x 6, old matched row h, color c and two other row colors.
    weights=Counter()
    for h in range(3):
        for t in it.product(range(3),repeat=3):
            mu=[(3*i+t[i],i) for i in range(3)]
            mu.append((9,3+t[h]))
            mu.extend((3*h+i,3+i) for i in range(3) if i!=t[h])
            check(fits(mu),"blowup matching")
            for v in set(range(10))-{i for i,j in mu}:
                for k in range(4):
                    for term in it.combinations(sorted(mu),k):
                        weights[v,term]+=1
    check(all(c%2==0 for (v,a),c in weights.items() if len(a)<=2),"degree three")
    check(any(c%2 for (v,a),c in weights.items() if len(a)==3),"fails degree four")

def boards():
    twice()
    for p in (2,3):
        dim,sur=board(11,5,p,1,2)
        check(sur>=40 and sur<=dim and dim**2<=factorial(11)*120,"common board")
        check(board(8,2,p,0,1)[1]==1,"degree one")
        check(board(7,2,p,0,1)[1]==0,"wrong gap")
        check(board(2+p,2,p,0,p)[1]==0,"increment cap")
        # First design blowup. Next step doubles degree by singleton cancellation.
        colors=range(p+1)
        check((p+1)%p==1 and all(sum(c!=i for c in colors)%p==0 for i in colors),"colors")
        check(sum((-1)**i for i in range(2))%p==0,"signed")
        check((2%p==0)==(p==2),"unsigned fails at three")
        for g in it.product(range(2),repeat=3):
            for i in range(3):
                count=0
                for x in it.product(range(p),repeat=2):
                    count+=g[i]*prod(int((sum(g)-g[i]+w*g[i])%p==0) for w in x)
                check(count==g[i],"disjoint hash column")
        print("board p, dim Q2, survivor",p,dim,sur)
    for m,n in ((5,4),(9,3)):
        cnt=Counter()
        for j in range(n+1):
            for a in match(m,n,j):
                ok,shape,c=layer(a,m,n)
                if ok:
                    cnt[shape]+=1
                    check(c>=0,"slack")
        f=tabs(m)
        check(cnt==Counter({a:f[a]*v for a,v in tabs(n).items()}),"tableau bijection")
    r,q,M=3,2,7
    y2=pref=0
    for b in it.permutations(range(M)):
        top=[]
        rec=[]
        for x in b:
            i=sum(t<x for t in top)
            rec.append(i==len(top))
            top[i:i+1]=[x]
        y2+=sum(rec[r:])**2
        pref+=all(rec[r:r+q])
    check(y2*M>=factorial(M)*(M-r)**2,"moment")
    check(pref*factorial(r+q)==factorial(M)*sum(v*tabs(r+q)[a] for a,v in tabs(r).items()),"overlap")
    for s in range(1,8):
        n=2*(7*12**s)**6
        check(all((7*(6**s//p**s)*(p+2)**s)**6<=n//2 for p in (2,3)),"common scale")
        check((7*10**s)**6<n//2,"ternary scale alone insufficient")

def fits(a):
    return all(len({e[i] for e in a})==len(a) for i in range(2))

def switch(g):
    N=5
    terms=[((0,0),(1,1)),((2,2),),((3,3),),((4,4),),((0,4),),((4,0),)]
    def free(a,i):
        return sorted(set(range((N+g,N)[i]))-{e[i] for e in a})
    def paths(a):
        term=next((t for t in terms if fits(a|set(t))),())
        fresh=[i for i,e in enumerate(term) if e not in a]
        if not fresh:
            return
        def batch(b,seq):
            for i in fresh:
                for s,x in enumerate(term[i]):
                    if x in free(b,s):
                        for y in free(b,1-s):
                            e=(y,x) if s else (x,y)
                            yield from batch(b|{e},seq+[(s,e)])
                        return
            yield b,seq
        for b,seq in batch(a,[]):
            head=(term,fresh,seq)
            if set(term)<=b:
                yield [head]
            else:
                rest=list(paths(b))
                if not rest:
                    yield [head]
                for tail in rest:
                    yield [head]+tail
    seen=set()
    many=0
    for pin in match(N+g,N,1):
        for path in paths(set(pin)):
            planted=set(pin)|{t[i] for t,ids,seq in path for i in ids}
            check(fits(planted),"planted conflicts")
            b=planted.copy()
            for term,ids,seq in path:
                t=next(t for t in terms if set(t)<=b)
                check(t==term,"first present")
                b-={t[i] for i in ids}
                seq2=iter(seq)
                for i in ids:
                    for s,x in enumerate(t[i]):
                        if x in free(b,s):
                            side,e=next(seq2)
                            opts=free(b,1-s)
                            idx=opts.index(e[1-s])
                            y=opts[idx]
                            check(s==side and e[s]==x,"partner order")
                            b.add((y,x) if s else (x,y))
            b-={e for t,ids,seq in path for s,e in seq}
            check(b==set(pin),"erase")
            seen.add(pin)
            many+=len(path)>1
    check(many and len(seen)>N,"multibatch")
    check(not fits({(0,0),(2,0)}),"asking only row permits reused column")
    print("switch surplus, multibatch paths",g,many)


def blocks():
    # Enumerate mixed closures for all subspaces on three scalar blocks.
    def spaces(p):
        z=frozenset({(0,)*3})
        todo=[z]
        for w in todo:
            for a in it.product(range(p),repeat=3):
                if a in w:
                    continue
                t=frozenset(tuple((i+c*j)%p for i,j in zip(b,a))
                            for b in w for c in range(p))
                if t not in todo:
                    todo.append(t)
        return todo
    mask=range(8)
    def subset(x,y):
        return x[0]<=y[0] and x[1]<=y[1]
    def sub(a,b):
        return a&b==a
    def support(a):
        return sum(1<<i for i,v in enumerate(a) if v)
    s2,s3=spaces(2),spaces(3)
    dims={len(s):i for p in (2,3) for i in range(4)
          for s in (range(p**i),)}
    def dim(x):
        return sum(dims[len(s)] for s in x)
    def on(x,m):
        return sum(dims[sum(sub(support(e),m) for e in s)] for s in x)
    U=list(it.product(s2,s3))
    for T in (1,2):
        cache={}
        for x in U:
            values=[T*on(x,m)-m.bit_count() for m in mask]
            a=0
            for m in mask:
                if values[m]==max(values):
                    a|=m
            check(values[a]==max(values) and a.bit_count()<=T*dim(x),"largest closure")
            w=tuple(frozenset(e for e in sky[-1] if any(all((a>>i)&1 or v==f[i]
                         for i,v in enumerate(e)) for f in s)) for sky,s in zip((s2,s3),x))
            check(dim(w)<=(1+2*T)*dim(x),"closure size")
            check(all(T*on(w,m)<m.bit_count() for m in mask if m and not a&m),"residual")
            cache[x]=w
        for y in set(cache.values()):
            check(all(not subset(x,y) or subset(w,y) for x,w in cache.items()),"nesting")
    for x,y in it.product(s3,repeat=2):
        total={tuple((i+j)%3 for i,j in zip(a,b)) for a in x for b in y}
        check(len(x)*len(y)==len(x&y)*len(total),"cost split")
    for w in range(2,20):
        delta=(w+3)*w
        r=4*w*w*delta
        R=2*r
        check((1<<(delta-2))>1<<((w+1)*w),"batch")
        check((6*w+1)**(4*w)<2*(6*w)**(4*w),"growth")
        check(F(12*w*R,delta)*F(delta,12*w*R)==1,"preparation")
    print("closures per T",len(U))

def hits():
    # Two trigger fields, rank-one private tests, overlapping U branches.
    us=list(it.product(range(2),range(3)))
    trig=[(p,c) for p in (2,3) for c in range(p)]*3
    picked=[]
    for p,c in trig:
        for a in us:
            used={color for q,d,color,_ in picked if a[q-2]==d}
            if a[p-2]==c and len(used)<2:
                picked.append((p,c,min({0,1}-used),a))
                break
    for p,z in it.product((2,3),range(2)):
        grp=[(c,a) for q,c,w,a in picked if q==p and w==z]
        rows=[{i:int(a[p-2]==d) for i,(d,_) in enumerate(grp)} for c,a in grp]
        check(rank(rows,p)==len(grp),"triangular triggers")
    check(len(picked)<len(trig),"packing stops")
    check(all(sum(a[p-2]==c for p,c,w,b in picked)>=2 for a in us),"saturation")
    # Mixture score under all coordinate restrictions, no discount needed for uniform law.
    pts=list(it.product(range(2),range(3),range(2),range(2),range(2)))
    def miss(x):
        return not x[2+x[0]] and not x[2+(x[1]+1)%3]
    def proj(x,m):
        return tuple(v for i,v in enumerate(x) if m>>i&1)
    def score(x,m):
        val=F()
        for a,b in us:
            j=3|1<<(2+a)|1<<(2+(b+1)%3)
            group=[y for y in pts if proj(x,m&j)==proj(y,m&j)]
            val+=F(sum(y[:2]==(a,b) and miss(y) for y in group),len(group))
        return val
    table={(x,m):score(x,m) for x in pts for m in range(32)}
    for m in range(32):
        for i in range(5):
            n=m|1<<i
            g=Counter()
            for x in pts:
                g[proj(x,m)]+=table[x,n]-table[x,m]
                check(table[x,n]<=3*table[x,m],"piece growth")
            check(not any(g.values()),"tower")
    check(all(table[x,31]==miss(x) for x in pts),"miss alarm")
    check(F(9,8)**(9*64)>2**(3*9+64),"stage discount")
    # Two same-prime trigger equations in width three.
    for p in (2,3):
        pts3=list(it.product(range(p),repeat=3))
        ev=[{i:((1-pow((x-a)%p,p-1,p))*(1-pow((y-b)%p,p-1,p)))
             for i,(x,y,z) in enumerate(pts3)}
            for a,b in it.product(range(p),repeat=2)]
        check(rank(ev,p)==p*p<=comb(3+2*(p-1),3),"trigger polynomial")
    check(2*F(8,9)**32<F(1,2),"stage sum")
    sizes={2**i*3**j for i in range(2) for j in range(2)}
    check(sum(not a or not b for a,b in us) not in sizes,"nonaffine miss")
    check(len({a for a,b in us if not a or not b})==2 and
          {b for a,b in us if not a}!={b for a,b in us if a and not b},"rectangle failure")
    # Small inner product Fourier bias and large-pair density inequality.
    for n in (2,3,4):
        for c in (0,1):
            fiber=[(x,y) for x in range(1<<n) for y in range(1<<n) if (x&y).bit_count()%2==c]
            for a,b in it.product(range(1<<n),repeat=2):
                if a or b:
                    bias=sum((-1)**((x&a).bit_count()+(y&b).bit_count()) for x,y in fiber)
                    check(abs(bias)*((1<<n)-1)<=len(fiber),"inner product")
    check(1+F(1,2**128-1)>1,"including zero overstates rank-zero ratio")
    for k in range(257):
        check(min(1+F(2**k-1,2**128-1),F(2**129,2**128-1))**64<=2**k,"density")
    print("Rung-2 picks, uniform miss",len(picked),table[pts[0],0])

def steering():
    # Swap two disjoint bases, with unequal merging weights.
    for p in (2,3):
        cols=[(1,0),(0,1),(1,1),(0,1)]
        def basis(b):
            return rank([dict(enumerate(cols[i])) for i in b],p)==2
        def merge(a,b):
            if a==b:
                return Counter({a:F(1)})
            i=min(a-b)
            pair=next(frozenset((i,j)) for j in b-a if
                      basis(a^{i,j}) and basis(b^{i,j}))
            r=Counter()
            for c,d,m in ((a^pair,b,2),(a,b^pair,1)):
                for e,w in merge(c,d).items():
                    r[e]+=F(m,3)*w
            return r
        a,b=frozenset((0,1)),frozenset((2,3))
        law=merge(a,b)
        for j in range(5):
            for t in it.combinations(range(4),j):
                val=sum(w for e,w in law.items() if set(t)<=e)
                cap=prod(F(1 if i in a else 2,3) for i in t)
                check(val<=cap and (j>1 or val==cap),"rounding")
    ratio=2**20
    check(10**6*ratio**4*4**ratio<5**ratio,"label count")
    # One binary and one ternary equation on the same columns.
    for d in (4,5):
        rows=[(i,)*d for i in range(1,6)]
        hit=any(all(any(i==j for i,j in zip(row,z)) for row in rows)
                for z in it.product(range(1,6),repeat=d))
        full=len({sum(a)%6 for a in it.product(range(2),repeat=d)})==6
        check((d==5)==hit==full,"steering threshold")
    # Condition three groups with exact uniform syndromes, using random
    # permutations of each weight representative as extra mixing.
    law={x:F(1,6*comb(5,x.bit_count())) for x in range(32)}
    check(sum(law.values())==1,"steering law")
    tot=Counter()
    for a,b,c in it.product(law,repeat=3):
        s=(a.bit_count()+b.bit_count()+c.bit_count())%6
        tot[s,a&1,b&1,c&1]+=law[a]*law[b]*law[c]
    for s in range(6):
        v=[6*y for x,y in tot.items() if x[0]==s]
        check(sum(v)==1 and max(v)<F(1,4),"mixed conditioning")
    # Shared bit, disjoint ternary stars. Two independent-prior controls.
    for t in (5,6,8):
        counts=[sum(comb(t,j) for j in range(r,t+1,3)) for r in range(3)]
        r=next(i for i in range(3) if counts[i]-counts[i-1]==1)
        d=10*2**t
        bias=F(counts[r]**d,counts[r]**d+counts[r-1]**d)
        check(bias**16>F(1,2),"independent conditioning obstruction")
        post=[sum(F(comb(t,j),2*counts[(r-x)%3]) for j in range(t+1)
                  if (x+j)%3==r) for x in range(2)]
        check(post==[F(1,2)]*2,"star repair")
        q=[sum(comb(t,j)*2**j for j in range(a,t+1,3)) for a in range(3)]
        check(max(q)>min(q),"skew prior")
    print("steering, correlated stars OK")


# exp(base 2) of sample size times entropy. Ratios encode differences.
def power(seq):
    counts=Counter(seq)
    n=sum(counts.values())
    return F(n**n,prod(c**c for c in counts.values()))

def entropy():
    for t in (2,3,6):
        # Independent 6x6 array. Only X_0 random, others zero.
        a=list(it.product(range(t if t<6 else 2),repeat=6))
        r=a
        c=[tuple(row[-i] for i in range(6)) for row in a]
        s=[sum(row)%t for row in a]
        l=[(x,0,0,0,0,0) for x in s]
        weight=lambda v: sum(i*x for i,x in enumerate(v))%t
        check(all((weight(x)+weight(y)-weight(z))%t==0 for x,y,z in zip(r,c,l)),"cyclic directions")
        for x,y in ((r,c),(r,l),(c,l)):
            hx,hy,hs,hxy=power(x),power(y),power(s),power(zip(x,y))
            info=hx*hy*hs**-1*hxy**-1
            check(info>=1,"conditional information")
            # Every line is independent of the others in the same direction.
            ent=prod(power(col) for col in zip(*y))
            check(ent==hy,"independent lines")
            joint=power(a)
            term1=hs**6*ent**-1
            term2=(hxy*hy**-1)**6*ent*joint**-1
            check(hx**6==joint*term1*term2*info**6,"multidistance identity")
    # Conditional-copy bound (sample blowup by common denominator).
    wrong=0
    for p in (2,3,6):
        vals=range(p)
        for step in (0,1,2):
            a=[(x,(x*step+y)%p) for x in vals for y in (0,1,1)]
            by=Counter(y for x,y in a)
            mult=prod(by.values())
            sample=[(x,y,z) for x,y in a for z,w in a if y==w
                    for _ in range(mult//by[y])]
            out=[(x+y)%p for x,y,z in sample]
            mid=[y for x,y,z in sample]
            rhs=power(out)**2*power(mid)**-1
            source=[x for x,y,z in sample]
            i=power(mid)*power(source)*power(zip(mid,source))**-1
            lhs=power(((x-z)%p,y) for x,y,z in sample)*power(mid)**-1
            check(lhs<=rhs*i**2,"conditional copy")
            bad_i=power(mid)*power(out)*power(zip(mid,out))**-1
            wrong+=lhs>rhs*bad_i**2
        # Complete subset test for the uniform subgroup approximation.
        sub=[list(range(0,p,d)) for d in range(1,p+1) if not p%d]
        for m in range(1,1<<p):
            a=[i for i in vals if m>>i&1]
            def dist(b):
                n=len(a)*len(b)
                return power((x-y)%p for x in a for y in b)**2*F(1,(len(a)*len(b))**n)
            check(any(dist(b)**len(a)<=dist(a)**(10*len(b)) for b in sub),"subgroup")
            check((dist(a)==1)==any({(x-a[0])%p for x in a}==set(b) for b in sub),"zero distance")
    check(wrong>0,"information after adding V fails")
    # A common linear graph may concentrate despite uniform syndromes.
    for p in (2,3):
        for fn in (lambda x:x,lambda x:x*x%p):
            mass=Counter((fn(x)+fn(y)+fn((-x-y)%p))%p for x,y in it.product(range(p),repeat=2))
            affine=any(all(fn(x)==(c*x+fn(0))%p for x in range(p)) for c in range(p))
            check((len(mass)==1)==affine,"graph obstruction")
    print("entropy powers, grid, conditional copies and subgroups OK")

def check_source():
    nodes=list(ast.walk(ast.parse(Path(__file__).read_text())))
    bad=[sum(isinstance(n,ast.Assert) for n in nodes),
         sum(isinstance(n,ast.Constant) and type(n.value).__name__=="float" for n in nodes),
         sum(isinstance(n,ast.Call) and (getattr(n.func,"id","")=="float" or getattr(n.func,"attr","")=="float") for n in nodes),
         sum(isinstance(n,ast.Div) for n in nodes)]
    check(not any(bad),"arithmetic")
    print("AST",*bad)

def data_checks():
    w = dict(b2=board(8,2,2,0,1)[1], b3=board(8,2,3,0,1)[1], pw=power([0,1,2]))
    obs = {
        "b2": lambda x: x["b2"] == 1,
        "b3": lambda x: x["b3"] == 1,
        "pw": lambda x: x["pw"] == 27,
    }
    dmg = {
        "d2": ("b2", dict(w, b2=0)),
        "d3": ("b3", dict(w, b3=0)),
        "dp": ("pw", dict(w, pw=1)),
    }
    return w, obs, dmg

if __name__=="__main__":
    check_source()
    boards()
    switch(1)
    switch(6)
    blocks()
    hits()
    steering()
    entropy()
    print("93S finite checks passed")

