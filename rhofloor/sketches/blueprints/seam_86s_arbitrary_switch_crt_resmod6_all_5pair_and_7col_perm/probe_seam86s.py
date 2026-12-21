"""Seam 86S. Matrices of columns, symmetric tensors in row order."""
from itertools import combinations_with_replacement as cw, combinations as cb,permutations as perm, product as prod
from collections import Counter
def rank(A):
    D={}
    for a in A:
        for i,b in D.items():
            if a[i]:
                a=tuple((x-y*a[i])%3 for x,y in zip(a,b))
        if any(a):
            i=next(j for j,v in enumerate(a) if v)
            D[i]=tuple(v*a[i]%3 for v in a)
    return len(D)
idx=range(7)
V=[(0,)*i+(1,)+z for i in idx for z in prod(range(3),repeat=6-i)]
V.sort(key=lambda v:sum(map(bool,v)))
def coeff(A,n):
    F={0:1}
    for a in A:
        G={}
        for K,m in F.items():
            for i,v in enumerate(a):
                if v and not K>>i&1:
                    J=K+(1<<i)
                    G[J]=(G.get(J,0)+v*m)%3
        F=G
    return lambda *I:F.get((1<<n)-1-sum(1<<i for i in I),0)
def sym(f,n):
    return tuple(tuple(f(i,j) if i!=j else 0 for j in range(n)) for i in range(n))
def matrices(A):
    F=coeff(A,7)
    return [sym(lambda i,j:F(i,j,k) if k not in (i,j) else 0,7) for k in idx]
def masks(M):
    return tuple(sum((v==b)<<(7*i+j) for i,a in enumerate(M) for j,v in enumerate(a)) for b in (1,2))
def add(x,y):
    a,b=x;c,d=y
    z=~(a+b);w=~(c+d)
    return (a&w)+(z&c)+(b&d),(b&w)+(z&d)+(a&c)
def dots():
    L=[]
    for i in idx:
        L.append(tuple(sum((a[i]==b)<<j for j,a in enumerate(V)) for b in (1,2)))
    ort=[0]*16384
    for v,(a,b) in zip(prod(range(3),repeat=7),spanbits(L[::-1])):
        p,q=[sum((x==y)<<i for i,x in enumerate(v)) for y in (1,2)]
        ort[p+128*q]=~(a+b)
    return ort
def neighbors(A,ort):
    n=len(V)
    N=list(map(masks,matrices(A)))
    D=spanbits(N)
    R=[]
    for a in V:
        p,q=D[sum(x*3**i for i,x in enumerate(a))]
        b=(1<<n)-1
        for i in idx:
            b &=ort[(p&127)+((q&127)<<7)]
            p>>=7;q>>=7
            if not b:break
        R.append(b)
    return R
def signs(n):
    T=list(prod((1,),*((n-1)*[(1,2)])))
    seen=set()
    maps=[tuple(T.index(tuple(a[i]*a[P[0]]*b%3 for i,b in zip(P,(1,*S)))) for a in T) for P in perm(range(n)) for S in prod((1,2),repeat=n-1)]
    for R in cw(range(len(T)),7):
        if R in seen or len(set(R))<n:continue
        seen.update(tuple(sorted(m[i] for i in R)) for m in maps)
        A=tuple(zip(*(T[i] for i in R)))
        if rank(A)==n:yield A
# Smallest neighborhood first, indices break ties.
def pairs(R):
    mask={}
    for i,r in enumerate(R):
        n=r.bit_count()
        if n<4:continue
        if n not in mask:mask[n]=sum(1<<j for j,z in enumerate(R) if z.bit_count()>=n)
        b=mask[n]&r
        while b:
            t=b&-b
            b-=t
            j=t.bit_length()-1
            if R[j].bit_count()==n and j<i:continue

            C=R[j]&b
            if C:yield i,j,C
def spanbits(N):
    R=[(0,0)]
    for u in N:
        R=R+[add(v,u) for v in R]+[add(v,u[::-1]) for v in R]
    return R
def points(X):
    while X:
        t=X&-X
        if t<=0:raise RuntimeError("invalid point mask")
        X-=t
        yield t.bit_length()-1
# Bit planes contain four 7x7 matrices per slot, one per omitted column.
def filt(A,ort,R):
    F=[coeff(A[:i]+A[i+1:],7) for i in range(4)]
    N=[]
    for i in idx:
        B=[]
        for j in idx:
            for f in F:
                B.extend(sym(lambda h,k:f(i,j,h,k) if i!=j and i not in (h,k) and j not in (h,k) else 0,7))
        N.append(masks(B))
    tensor=spanbits(N)
    sup=[[(j,x-1) for j,x in enumerate(a) if x] for a in V]
    old=-1
    for i,j,C in pairs(R):
        if old!=i:
            old=i
            p,q=tensor[sum(x*3**t for t,x in enumerate(V[i]))]
            U=[]
            for h in idx:
                r=(p&lim,q&lim)
                U.append((r,r[::-1]))
                p>>=196;q>>=196
        p=q=0
        for h,b in sup[j]:
            a,d=U[h][b]
            z=~(p+q);w=~(a+d)
            p,q=(p&w)+(z&a)+(q&d),(q&w)+(z&d)+(p&a)
        for h in range(28):
            C &=ort[(p&127)+((q&127)<<7)]
            if not C:break
            p>>=7;q>>=7
        if C:
            for k in points(C):
                if R[k].bit_count()==R[i].bit_count() and k<i:continue
                yield i,j,k
lim=(1<<196)-1
# Collect common annihilators, to test independence of all seven columns.
def colors(A,ort):
    def key(a):
        p,q=masks([a])
        return ort[p+128*q]
    r=(1<<1093)-1
    for a in A:r&=key(a)
    lines=[key(V[j]) for j in points(r)]
    C=[sum(((L>>j)&1)<<t for t,L in enumerate(lines)) for j in range(1093)]
    return C
def norm(v):
    if next(x for x in v if x)==1:return v
    return tuple(-x%3 for x in v)
def autos(A):
    T=list(zip(*A))
    for I in perm(range(4)):
        for s in prod((1,2),repeat=3):
            rows=[tuple(v[i]*v[I[0]]*u%3 for i,u in zip(I,(1,*s))) for v in T]
            if sorted(rows)!=T:continue
            U=[tuple(j for j,w in enumerate(rows) if w==v) for v in set(T)]
            for P in prod(*(perm(g) for g in U)):
                order=tuple(i for g in sorted(P,key=lambda p:rows[p[0]]) for i in g)
                yield tuple((i,T[i][I[0]]) for i in order)
def reduce7(A,T):
    W={tuple(sorted(V[i] for i in t)) for t in T}
    G=list(autos(A))
    while W:
        B=min(W)
        for g in G:
            W.discard(tuple(sorted(norm(tuple(v[i]*z%3 for i,z in g)) for v in B)))
        yield A+B
def dense():
    ort=dots()
    for A in signs(4):
        R=neighbors(A,ort)
        C=colors(A,ort)
        T=[(i,j,k) for i,j,k in filt(A,ort,R) if not C[i]&C[j]&C[k]]
        if T:yield from reduce7(A,T)
def indices(r):
    for i in range(r):
        a=3**i
        yield from range(a,2*a)
def pencil(H,n):
    J=[]
    B=[sum((M[i] for M in H),()) for i in range(n)]
    for j,v in enumerate(B):
        if rank([B[i] for i in J]+[v])>len(J):J.append(j)
    D=spanbits([masks([B[i]]) for i in J])
    W={}
    L=(1<<n)-1
    for k in indices(len(J)):
        p,q=D[k]
        if not p+q:raise RuntimeError("lost quotient coordinate")
        s=(p+q)&-(p+q)
        r=(s.bit_length()-1)//n*n
        u,v=p>>r&L,q>>r&L
        c=[]
        for _ in H:
            a,b=p&L,q&L
            if not a+b:c.append(0)
            elif a==u and b==v:c.append(1)
            elif a==v and b==u:c.append(2)
            else:break
            p>>=n;q>>=n
        else:
            x=tuple(k//(3**j)%3 for j in range(len(J)))
            W.setdefault(tuple(c),[]).append(norm(x))
    return len(J),rank(sum(W.values(),[])),W,J
def forms(A):
    n=len(A)
    return [sym(coeff([v for j,v in enumerate(A) if j not in E],n),n) for E in cb(range(n),2)]
def projects(n):
    return [(0,)*i+(1,)+z for i in range(n) for z in prod(range(3),repeat=n-i-1)]
def weight(a):
    return sum(map(bool,a))
def five():
    T=[(0,0,0)]+projects(3)
    images=[]
    for P in perm(range(3)):
        for b,c in prod((1,2),repeat=2):
            images.append([0]+[T.index(norm(tuple(v[i]*s%3 for i,s in zip(P,(1,b,c))))) for v in T[1:]])
    L=projects(5)
    seen=set()
    for I in cw(range(14),5):
        if I in seen:continue
        seen.update(tuple(sorted(f[i] for i in I)) for f in images)
        A=tuple(zip(*(T[i] for i in I)))
        if rank(A)<3:continue
        h=max(map(weight,A))
        H=sym(coeff(A,5),5)
        cand=[x for x in L if weight(x)>=h and all(sum(a*b for a,b in zip(r,x))%3==0 for r in H)]
        for j,x in enumerate(cand[:-1]):
            B=A+(x,)
            if rank(B)<4:continue
            W=cand[j+1:]
            for k in range(3):
                M=sym(coeff(B[:k]+B[k+1:],5),5)
                W=[y for y in W if all(sum(a*b for a,b in zip(r,y))%3==0 for r in M)]
                if not W:break
            for y in W:
                if rank(B+(y,))==5:yield B+(y,)
def small():
    seen=set()
    for A in five():
        if tuple(sorted(map(norm,A))) in seen:continue
        for P in perm(range(5)):
            for S in prod((1,2),repeat=4):
                seen.add(tuple(sorted(norm(tuple(v[i]*s%3 for i,s in zip(P,(1,*S)))) for v in A)))
        yield A

def dot(v,w):
    return sum(a*b for a,b in zip(v,w))%3
def mv(H,v):
    return tuple(dot(r,v) for r in H)
def restrict(H,l):
    j=next(i for i,c in enumerate(l) if c)
    B=[tuple(((i==k)-(j==k)*l[i]*l[j])%3 for k in range(5)) for i in range(5) if i!=j]
    return [tuple(tuple(dot(mv(M,x),y) for y in B) for x in B) for M in H]
def require(x,y):
    if x!=y:raise RuntimeError((x,y))
def check_zero(A):
    n=len(A)
    if rank(A)!=n:return False
    for j in range(n):
        f=coeff(A[:j]+A[j+1:],n)
        if any(f(k) for k in range(n)):return False
    return True
def lifts(A,H,W,J):
    for G in W.values():
        for x in G:
            v=tuple(x[J.index(i)] if i in J else 0 for i in range(5))
            l=next(w for M in H if any(w:=mv(M,v)))
            B=tuple(a+(0,0) for a in A)+(v+(1,1),(0,)*5+(1,2))
            require(check_zero(B),True)
            require(pencil(forms(B),7)[:2],(2,2))
            yield pencil(restrict(H,l),4)[:2]
def audit():
    F=Counter()
    L=Counter()
    for A in small():
        require(check_zero(A),True)
        H=forms(A)
        r,s,W,J=pencil(H,5)
        F[r,s]+=1
        L.update(lifts(A,H,W,J))
    D,E=Counter(),Counter()
    for A in dense():
        require(check_zero(A),True)
        H=forms(A)
        D[pencil(H,7)[:2]]+=1
        P={pair:k for k,pair in enumerate(cb(idx,2))}
        transpose=[sym(lambda i,j:H[P[min(i,j),max(i,j)]][u][v],7) for u,v in P]
        E[pencil(transpose,7)[:2]]+=1
    return F,L,D,E

# CRT domain and cross-characteristic rank checks
def modrank(rows,p):
    piv={}
    for v in rows:
        a=list(v)
        for i in range(len(a)):
            z=a[i]
            if not z:continue
            if i not in piv:
                piv[i]=[(x*z)%p for x in a]
                break
            a=[(x-z*y)%p for x,y in zip(a,piv[i])]
    return len(piv)
def fiber_ranks():
    cells=list(prod(range(2),repeat=9))
    for b in range(5):
        cell=[x for x in cells if sum(x)%5==b]
        for p in (2,3):
            yield modrank([tuple((a-b)%p for a,b in zip(x,cell[0])) for x in cell],p)
def foreign(n,p,q,d):
    basis=[x for x in range(1<<n) if x.bit_count()<=d]
    Z=[x for x in range(1<<n) if not x.bit_count()%q]
    M=[[int(x&v==v) for v in basis] for x in Z]
    return len(basis)-modrank(M,p)
def growth():
    # All low degrees of the two independent coordinates of a 5-flow.
    V5=list(prod(range(5),repeat=2))
    co=[(i,j,(i+j)%5) for i,j in V5]
    # theta graph with sum zero after negating the last edge
    D=[[(x[i]==a)*1 for x in co] for i in range(3) for a in range(5)]
    for p in (2,3):
        yield modrank(D,p)
        for a in range(5):
            yield modrank([[z*(x[0]==a) for x,z in zip(co,v)] for v in D],p)
def transfer(a):
    x,y=a
    return ((y-x)%3,(x+y)%3)
def bil(a,b):
    return (a[0]*b[0]-a[1]*b[1])%3
def local():
    P=list(prod(range(3),repeat=2))
    for a,b in prod(P,repeat=2):
        f,g=transfer(a),transfer(b)
        require(bil(f,g),(a[0]*b[1]+a[1]*b[0])%3)
        t=((b[0]-b[1])%3,(b[0]+b[1])%3)
        require(bil(f,t),dot(a,b))
    # Independent triples of coefficient slots for the cubic lemma.
    C=Counter()
    for v in prod(range(3),repeat=5):
        q=dict(zip(cb(range(4),2),(1,*v)))
        e=lambda i,j:q[min(i,j),max(i,j)]
        a=(1,0,-e(1,2)%3,-e(1,3)%3)
        b=(0,1,-e(0,2)%3,-e(0,3)%3)
        if any((e(i,j)*u[k]+e(i,k)*u[j]+e(j,k)*u[i])%3
               for u in (a,b) for i,j,k in cb(range(4),3)):continue
        require(max(weight(a),weight(b))<=2,True)
        C[weight(a),weight(b)]+=1
    return C

# A concrete diagonalization with a nonzero common radical
def example():
    rows=((1,1,0,0),(0,1,1,0),(1,0,1,1))
    return [tuple(tuple(sum(x*v[i]*v[j] for x,v in zip(c,rows))%3
                        for i in range(4)) for j in range(4))
            for c in [(1,1,0),(0,0,1)]]
def data_checks():
    A=((0,0,1,1,1),(0,0,0,1,1),(0,0,0,1,2),(1,1,1,2,2),(1,2,1,2,2))
    v=(0,0,1,2,2)
    B=tuple(a+(0,0) for a in A)+(v+(1,1),(0,)*5+(1,2))
    H=forms(A)
    l=next(w for M in H if any(w:=mv(M,v)))
    def cubic(X):
        R=restrict(H,X["normal"])
        return X["normal"]==l and pencil(R,4)[:2]==(3,2)
    def groups(X):
        r,s,G,_=pencil(example(),4)
        return (r,s,sorted((w,len(g)) for w,g in G.items()))==X["groups"]
    good=dict(block=B,normal=l,groups=(3,3,[((0,1),1),((1,0),4)]),
              ranks=(9,)*10,growth=(13,5,5,5,5,5)*2,obstruction=(0,8,0,35),
              map=(1,0),correction=2)
    tests={
        "zero cofactors":lambda X:check_zero(X["block"]),
        "cubic restriction":cubic,
        "projective classes":groups,
        "fibers":lambda X:tuple(fiber_ranks())==X["ranks"],
        "cylinder ranks":lambda X:tuple(growth())==X["growth"],
        "mixed obstruction":lambda X:tuple(foreign(8,p,q,d+z)
            for p,q,d in ((2,3,2),(3,2,3)) for z in (0,1))==X["obstruction"],
        "pair transfer":lambda X:transfer((1,2))==X["map"],
        "two shifts":lambda X:bil(transfer((1,2)),transfer((2,1)))==X["correction"]
    }
    changes=[
        ("erase pivot","zero cofactors","block",B[:-1]+(B[-2],)),
        ("rotate hyperplane","cubic restriction","normal",(1,0,0,0,0)),
        ("lose direction","projective classes","groups",(3,3,[((0,1),1),((1,0),3)])),
        ("fixed parity","fibers","ranks",(8,)+(9,)*9),
        ("lost image","cylinder ranks","growth",(14,5,5,5,5,5)*2),
        ("spurious annihilator","mixed obstruction","obstruction",(1,8,0,35)),
        ("swap outputs","pair transfer","map",(0,1)),
        ("drop cross term","two shifts","correction",1)]
    return good,tests,{name:(check,{**good,key:value}) for name,check,key,value in changes}
def main():
    good,tests,_=data_checks()
    for name,predicate in tests.items():
        if not predicate(good):raise RuntimeError(name)
    R=[tuple(foreign(n,p,q,d+z) for p,q,d in ((2,3,(n-2)//3),(3,2,(n-1)//2))
             for z in (0,1)) for n in range(2,9)]
    require(R,[(0,2,0,1),(0,2,0,3),(0,0,0,3),(0,5,0,10),
               (0,5,0,10),(0,0,0,35),(0,8,0,35)])
    require(local(),{(2,2):16,(1,2):4,(2,1):4,(1,1):1})
    print("Mixed nullities",R)
    print("Fiber, cylinder, transfer, group and cubic checks passed")
    require(list(points(13)),[0,2,3])
    require(len(V),1093)
    require(len(list(signs(4))),30)
    F,L,D,E=audit()
    require(F,{(5,1):9,(4,0):9,(5,0):3,(5,2):2})
    require(L,{(3,2):10,(4,0):3})
    require(D,{(7,0):90,(7,1):84,(7,2):37,(6,0):18,(6,1):9,(7,4):6,
               (6,3):5,(7,3):4,(4,0):1})
    require(E,{(7,0):114,(7,1):81,(7,2):15,(7,3):13,(6,0):11,(6,1):10,
               (6,2):5,(5,1):2,(6,3):2,(4,0):1})
    for name,C in zip(("five","cubic","columns","rows"),(F,L,D,E)):
        print(name,sum(C.values()),sorted(C.items()))
if __name__=="__main__":
    main()
