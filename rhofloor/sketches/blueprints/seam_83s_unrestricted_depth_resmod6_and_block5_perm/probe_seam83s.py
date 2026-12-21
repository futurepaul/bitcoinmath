"""Seam 83S. Finite proof in section 5 and exact checks for the other sections."""
from fractions import Fraction
from functools import lru_cache
from copy import deepcopy
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter

def norm(v):
    a=next((x for x in v if x),1)
    return tuple(a*t%3 for t in v)

def points(n):
    return sorted({norm(x) for x in product(range(3),repeat=n) if any(x)})

def rank(rows):
    return len(elim(rows))


def triples():
    p=[(0,)*3]+points(3)
    moves=canon(3)
    for rs in combinations_with_replacement(p,5):
        if any(tuple(sorted(t[r] for r in rs))<rs for t in moves): continue
        if rank(rs)==3: yield tuple(zip(*rs))
P=points(5)
I=range(5)
Q=list(combinations(I,2))

def pair(a,b): return tuple((a[i]*b[j]+a[j]*b[i])%3 for i,j in Q)

def tripleset(a,b,c):
    return triple(pair(a,b),c)
comps=[tuple((Q.index(tuple(sorted(set(I)-{i,j,k}))),k) for k in I if k!=i and k!=j) for i,j in Q]

def triple(p,c):
    return tuple((p[i]*c[j]+p[k]*c[l]+p[r]*c[s])%3 for (i,j),(k,l),(r,s) in comps)
quadmap=[[(Q.index(tuple(sorted((i,j)))),j) for j in I if i!=j] for i in I]

def quad(t,c):
    return tuple((t[i]*c[j]+t[k]*c[l]+t[r]*c[s]+t[m]*c[n])%3 for (i,j),(k,l),(r,s),(m,n) in quadmap)

def fours(initial):
    for X in initial:
        t=tripleset(*X)
        for d in P:
            if not any(quad(t,d)) and rank((*X,d))==4: yield X+(d,)

def canon(n):
    p=[(0,)*n]+points(n)
    return [{r:norm(tuple(r[j]*k for j,k in zip(order,(1,*sign)))) for r in p}
           for order in permutations(range(n)) for sign in product((1,2),repeat=n-1)]

def unique(cols,n):
    moves=canon(n)
    seen=set()
    for X in cols:
        rs=tuple(sorted(map(norm,zip(*X))))
        if rs in seen: continue
        seen.update(tuple(sorted(t[r] for r in rs)) for t in moves)
        yield X

def fives(initial):
    for X in initial:
        ts=[tripleset(*s) for s in combinations(X,3)]
        for e in P:
            a=[quad(t,e) for t in ts]
            if rank(a)<=1 and rank(X+(e,))==5:
                yield X+(e,)

def linquad(X):
    L=[quad(tripleset(a,b,c),d) for a,b,c,d in combinations(X,4)]
    H=[tripleset(*t) for t in combinations(X,3)]
    return L,H

def dims(X):
    L,H=linquad(X)
    return rank(L),rank(H)

def elim(M):
    piv={}
    for r in M:
        v=r
        for i,a in piv.items():
            if v[i]:
                v=tuple((x-v[i]*y)%3 for x,y in zip(v,a))
        if any(v):
            piv[next(i for i,e in enumerate(v) if e)]=norm(v)
    return list(piv.values())

def gens(X):
    # Complement the row set of each squarefree column product.
    L,H=linquad(X)
    cub=list(combinations(I,3))
    C=[tuple(pair(a,b)[Q.index(tuple(sorted(set(I)-set(c))))] for c in cub) for a,b in combinations(X,2)]
    def ex(t):return tuple(int(i in t) for i in I)
    groups=[(list(combinations(I,1)),L),(Q,H),(cub,C),
            (list(combinations(I,4)),[[int(i==j) for j in I] for i in I])]
    return [dict((ex(t),v) for t,v in zip(ids,row) if v)
            for ids,group in groups for row in elim(group)]

def divides(a,b):return all(x<=y for x,y in zip(a,b))

def add(a,b):return tuple(x+y for x,y in zip(a,b))

def sub(a,b):return tuple(x-y for x,y in zip(a,b))

def shift(f,a):return {add(t,a):y for t,y in f.items()}

def red(f,g,a,c):
    for t,x in g.items():
        m=add(t,a);y=(f.get(m,0)-x*c)%3
        if y:f[m]=y
        elif m in f:del f[m]

def gb(G,order=tuple(I)):
    def key(t):
        return tuple(t[j] for j in order)
    # Process pairs by degree. Each successful insertion grows the lead ideal.
    M={}
    todo=[(sum(next(iter(f))), f.copy()) for f in G]
    while todo:
        todo.sort(key=lambda u:-u[0])
        deg,f=todo.pop()
        while f:
            m=max(f,key=key)
            t=next((a for a in M if divides(a,m)),None)
            if t is None:break
            red(f,M[t],sub(m,t),f[m])
            if m in f:
                raise ValueError("leading monomial did not cancel")
        if not f:continue
        f={a:b*f[m]%3 for a,b in f.items()}
        for t,g in M.items():
            if not any(x*y for x,y in zip(m,t)):continue
            l=tuple(map(max,m,t))
            h=shift(f,sub(l,m));red(h,g,sub(l,t),1)
            if h:todo.append((sum(l),h))
        M[m]=f
    return tuple(sorted(M))


@lru_cache(None)
def ctest(M):
    # Independent cross-check via multigraded Cech complexes.
    # Recurse on negative coordinates by inverting one variable.
    # Its worst possible negative exponent is -1.
    n=len(M[0])
    # nonnegative a. if some a_j >= max exponent, complex cone
    for a in product(*(range(max(v)) for v in zip(*M))):
        edges={sum(1<<i for i,x in enumerate(t) if x>a[i]) for t in M}
        if 0 in edges:continue
        # test low and high k
        faces=[[] for _ in range(n+2)]
        for mask in range(1<<n):
            if not any(t&mask==t for t in edges):
                faces[mask.bit_count()].append(mask)
        r=0
        for k,L in enumerate(faces):
            if not L:break
            B=faces[k+1]
            w=rank([tuple(((-1)**((y & ((y^x)-1)).bit_count())%3 if x&y==x else 0) for x in L) for y in B]) if B else 0
            if len(L)>w+r and sum(a)+2*k>n-2:return (a,k)
            r=w
    for i in range(n):
        Ms={t[:i]+t[i+1:] for t in M}
        if not any(not any(t) for t in Ms):
            C=ctest(tuple(sorted(t for t in Ms if not any(v!=t and divides(v,t) for v in Ms))))
            if C:return C
    return None

def addcubes(G,mask):
    return G+[{tuple(3*int(i==j) for i in I):1} for j in I if mask>>j&1]

def sparse_rank(columns):
    piv={}
    for a in columns:
        while a:
            i=min(a)
            if i not in piv:
                piv[i]=a
                break
            b=piv[i]
            c=a[i]*b[i]
            for j,d in b.items():
                e=(a.get(j,0)-c*d)%3
                if e:a[j]=e
                elif j in a:del a[j]
    return len(piv)


@lru_cache(None)
def ttest(M):
    # Direct signed deletion test. Include the full coordinate exponent grid.
    n=len(M)
    Z=(0,)*len(M[0])
    layers=[{} for _ in range(n+2)]
    layers[0][()]=Z
    for k in range(1,n+1):
        for T in combinations(range(n),k):
            layers[k][T]=tuple(map(max,layers[k-1][T[:-1]],M[T[-1]]))
    for a in product(*(sorted({0,*v}) for v in zip(*M))):
        rank0=0
        for k in range(1,n+1):
            if sum(a)<=2*(k-1):break
            F={T for T,l in layers[k].items() if divides(a,l)}
            # Every coface of an eligible face is already eligible.
            rank1=sparse_rank(({T[:j]+T[j+1:]:1+j%2 for j in range(k+1)
                               if T[:j]+T[j+1:] in F}
                               for T in layers[k+1])) if F else 0
            if len(F)!=rank0+rank1:return a,k
            rank0=rank1
    return None


def equal(actual,expected):
    if actual!=expected:
        raise ValueError((actual,expected))


def certificate(X):
    G=gens(X)
    for k in (4,2):
        F=[f for f in G if sum(next(iter(f)))<=k]
        for o in (tuple(I),tuple(reversed(I))):
            for mask in (0,1,2,4,8,16):
                M=gb(addcubes(F,mask),o)
                obstruction=ttest(M)
                equal(bool(ctest(M)),bool(obstruction))
                if not obstruction:
                    return k,o[0],mask
    raise ValueError(X)


def classify():
    a=list(triples())
    b=list(fours(a))
    c=list(unique(b,4))
    d=list(fives(c))
    u=list(unique(d,5))
    counts=tuple(map(len,(a,b,c,d,u)))
    equal(counts,(421,3313,423,2085,349))
    strata=Counter(dims(X) for X in u)
    equal(strata,{(1,5):160,(1,6):130,(1,7):33,(0,4):12,
                  (0,5):8,(1,4):3,(0,6):3})
    tests=Counter(certificate(X) for X in u)
    equal(tests,{(4,0,0):304,(4,0,4):10,(2,0,0):8,(4,0,2):8,
                 (4,4,2):8,(4,4,1):6,(4,4,0):4,(4,0,16):1})
    print("five-block census",counts,"certificates",sorted(tests.items()))
    return u


def verify_coefficients(u):
    # Independent row expansion in squarefree w, missing-row bit masks.
    for X in u:
        A={(0,0):1}
        for i in I:
            T=Counter()
            for (w,z),n in A.items():
                T[w,z|(1<<i)]+=n
                for j,col in enumerate(X):
                    if not (w>>j)&1:
                        T[w|(1<<j),z]+=n*col[i]
            A=T
        equal(A.get((31,0),0)%3,0)
        for d,rows in zip((1,2),linquad(X)):
            cols=combinations(I,5-d)
            for J,r in zip(cols,rows,strict=True):
                w=sum(1<<j for j in J)
                equal(tuple(A.get((w,sum(1<<i for i in T)),0)%3
                            for T in combinations(I,d)),r)


def evaluate(w):
    # Four-pair witnesses. Ordinary squarefree row multiplication.
    values={0:1}
    for row in w:
        edge=[(1<<i,a) for i,a in enumerate(row) if a]
        R=Counter()
        for M,x in values.items():
            for b,y in edge:
                if not M&b:
                    R[M|b]+=x*y
        values={M:x%3 for M,x in R.items() if x%3}
    return tuple(sorted(Counter((t&255).bit_count() for t in values).items()))


def triangular(case):
    R=[[0]*8 for _ in range(8)]
    for j in range(0,8,2):
        R[j][j:j+2]=[1,1]
        R[j+1][j:j+2]=[1,2]
    links=(
        (),
        ((0,1),(0,2),(1,3),(2,3)),
        ((0,2),(1,2),(0,3),(1,3),(2,3)),
        ((0,2),(1,2),(0,3),(1,3)),
        ((0,2),(1,3)))
    for i,j in links[case]:
        R[2*i][2*j:2*j+2]=[1,(i+2*j)%3]
        R[2*i+1][2*j:2*j+2]=[1,1]
    S=[[int(i==j) for j in range(8)] for i in range(8)]
    for k in range(35):
        i=k%8
        j=(i+1+(k*k)%7)%8
        S[i]=[(x+y)%3 for x,y in zip(S[i],S[j])]
    equal((rank(R),rank(S)),(8,8))
    return [x+y for x,y in zip(R,S)]


def gradient_counts():
    # Projected cubic coefficient on two two-planes, all pairs of functionals.
    V=list(product(range(3),repeat=2))
    def times(x,y,a):
        b=sum(i*j for i,j in zip(y,a))
        return tuple(i*b%3 for i in x)
    hist=Counter()
    for a,b in product(V,repeat=2):
        r=rank([times(x,y,a)+times(y,x,b) for x,y in product(V,repeat=2)])
        equal(r,0 if not any(a+b) else (3 if any(a) and any(b) else 2))
        hist[r]+=1
    return dict(hist)


def cuts(n,b):
    # Minimum possible charge on the first-spine-intercept walk.
    opt=[0]
    for i in range(1,n+1):
        candidates=[]
        exits=set()
        for j in range(1,i+1):
            exits.add((i-j)%b)
            charge=2+len(exits)
            if charge>=b:break
            candidates.append(charge+opt[i-j])
        opt.append(min(candidates))
    return opt[-1]


def fibers():
    # Toy affine output law with an exact hidden dense residue.
    out=[]
    for x in product(range(8),repeat=3):
        if sum(v.bit_count()>=2 for v in x)%2:continue
        h=sum((i+1)*((x[i//3]>>(i%3))&1) for i in range(9))%6
        out.append((x,h))
    return out


def test_path(x,h,flags,rows):
    terms=[(0,1,1),(1,2,3),(0,2,2),(0,1,4)]
    # Witness sets after dense reading. Tails depend on two edges.
    def passes(u,t):
        i,j,c=t
        return (h+u[i].bit_count()+2*u[j].bit_count())%6==c
    known=set()
    history=[]
    possible=rows
    for step in (2,1,0):
        deferred=set()
        for t in terms:
            tail=set(t[:2])
            if tail&deferred:continue
            if not any(passes(u,t) for u in possible):continue
            fresh=tail-known
            if len(fresh)>step:raise ValueError("tail length")
            known.update(i for i in fresh if flags>>i&1)
            history.append((t,tuple((i,x[i]) for i in sorted(known))))
            deferred.update(fresh-known)
            possible=[u for u in possible if all(u[i]==x[i] for i in known)]
            if tail<=known and passes(x,t):
                return True,tuple(history)
        known.update(deferred)
        possible=[u for u in possible if all(u[i]==x[i] for i in known)]
    if any(passes(x,t) for t in terms):raise ValueError("false negative")
    return False,tuple(history)


def interchange():
    draws=fibers()
    equal(len(draws),256)
    by_h={h:[x for x,t in draws if t==h] for h in range(6)}
    paths=Counter()
    hits=Fraction()
    joint={}
    for f in range(8):
        mass=Fraction(3**(3-f.bit_count()),4**3)
        by_f=Counter()
        by_t=Counter()
        pairs=Counter()
        for x,h in draws:
            y=tuple(x[i] for i in range(3) if (f>>i)&1)
            hit,t=test_path(x,h,f,by_h[h])
            event=h,hit,t
            by_f[y]+=1
            by_t[event]+=1
            pairs[y,event]+=1
            paths[hit,len(t)]+=1
        for (y,t),n in pairs.items():
            a=Fraction(by_f[y],256)*Fraction(n,by_f[y])
            b=Fraction(by_t[t],256)*Fraction(n,by_t[t])
            equal(a,b)
            if t[1]:hits+=mass*a
        joint[f]=len(pairs)
    equal(sum(paths.values()),2048)
    return hits,tuple(joint.values()),dict(paths)


def stabilizer():
    base=(0,1,2,3,4,5)
    checks=0
    for mask in range(1,64):
        A={i for i in base if mask>>i&1}
        for a,b,c in product(base,repeat=3):
            U={0,a,b,c}
            V={(a+b+c-t)%6 for t in U}
            C={(x+y)%6 for x in A for y in U}
            if len(C)==len(A):
                equal(C,A)
                equal({(x+y)%6 for x in A for y in V},A)
                checks+=1
    return checks


def data_checks():
    # A genuine cube repair and a failing initial ideal from the same block.
    rows='00001 00110 00121 11000 12001'.split()
    X=tuple(zip(*(map(int,r) for r in rows)))
    G=gens(X)
    lead=gb(addcubes(G,1),tuple(reversed(I)))
    old=gb(G)
    w=dict(block=X,mask=1,terms=lead,defect=old,
           flags=(Fraction(17,32),(142,182,180,256,180,229,256,256)),
           separator=90,gradient={0:1,2:16,3:64},support=372,
           pair=triangular(2),spectrum=((1,44),(2,480),(3,1606),(4,1909),(5,726),(6,83)))
    obligations={
        "basis":lambda d: rank(d["block"])==5 and dims(d["block"])==(0,4),
        "leads":lambda d: gb(addcubes(gens(d["block"]),d["mask"]),
                              tuple(reversed(I)))==d["terms"],
        "dual":lambda d: ttest(d["terms"]) is None and ttest(d["defect"]) is not None,
        "observer":lambda d: interchange()[:2]==d["flags"],
        "spine":lambda d: cuts(64,8)==d["separator"],
        "tangent":lambda d: gradient_counts()==d["gradient"],
        "sumsets":lambda d: stabilizer()==d["support"],
        "permanents":lambda d: evaluate(d["pair"])==d["spectrum"]}
    edits={}
    def vary(label,name,key,value):
        a=deepcopy(w)
        a[key]=value
        edits[label]=(name,a)
    vary("repeated_column","basis","block",X[:-1]+(X[0],))
    vary("omit_cube","leads","mask",0)
    vary("drop_lead","leads","terms",lead[1:])
    vary("lose_obstruction","dual","defect",lead)
    vary("mistie_branch","observer","flags",(Fraction(9,16),w["flags"][1]))
    vary("free_side_exit","spine","separator",89)
    vary("gradient_collapse","tangent","gradient",{0:1,2:80})
    vary("omit_coset","sumsets","support",371)
    Y=deepcopy(w["pair"])
    Y[0][4]=(Y[0][4]+1)%3
    vary("change_link","permanents","pair",Y)
    return w,obligations,edits


def main():
    w,checks,edits=data_checks()
    for name,test in checks.items():
        equal((name,test(w)),(name,True))
    for label,(target,changed) in edits.items():
        first=next((name for name,test in checks.items() if not test(changed)),None)
        equal((label,first),(label,target))
    model=interchange()
    equal(model[2],{(False,1):816,(True,2):599,(True,3):413,(False,2):144,(True,1):76})
    print("observer",str(model[0]),model[1],"stabilizers",w["support"])
    prices=[cuts(i*i,i) for i in range(4,13)]
    equal(prices,[48,51,60,75,90,109,130,153,176])
    print("spine",prices,"gradient ranks",w["gradient"])
    spectra=tuple(evaluate(triangular(i)) for i in I)
    equal(spectra,(
        ((1,33),(2,371),(3,1082),(4,699)),
        ((1,35),(2,467),(3,1810),(4,2298),(5,1031),(6,114)),
        w["spectrum"],
        ((1,44),(2,458),(3,1616),(4,1883),(5,739),(6,83)),
        ((1,38),(2,442),(3,1492),(4,1525),(5,397),(6,22))))
    print("four-pair nonzero minors",tuple(sum(c for _,c in R) for R in spectra))
    verify_coefficients(classify())
    print("dual and Cech tests agree, direct coefficient checks passed")


if __name__=="__main__":
    main()
