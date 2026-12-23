"""Small exact instances for 93X. Every check runs with optimization."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, comb
from collections import Counter

checks = 0

def check(ok, name):
    global checks
    checks += 1
    if not ok:
        raise ValueError(name)

def dot(x,y):
    return (x & y).bit_count() % 2

def sign(b):
    return 1-2*(b%2)

def bits(n):
    return product(range(2),repeat=n)

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def diag(v):
    return [[x*c for x in row] for c,row in zip(v,eye(len(v)))]

def mul(a,b):
    return [[sum(i*j for i,j in zip(x,y)) for y in zip(*b)] for x in a]

def add(a,b,k=1):
    return [[i+k*j for i,j in zip(x,y)] for x,y in zip(a,b)]

def scale(k,a):
    return [[k*x for x in row] for row in a]

def kron(a,b):
    return [[i*j for i in x for j in y] for x in a for y in b]

def reduce_matrix(a,p=0,invert=False):
    n=len(a)
    m=len(a[0])
    conv=(lambda x:x%p) if p else F
    a=[list(map(conv,x)) for x in a]
    if invert:
        a=[x+y for x,y in zip(a,eye(n))]
    h=0
    for j in range(m):
        u=next((i for i in range(h,n) if a[i][j]),None)
        if u is None:
            continue
        a[h],a[u]=a[u],a[h]
        v=pow(a[h][j],-1,p) if p else F(1,a[h][j])
        a[h]=[conv(x*v) for x in a[h]]
        for i in range(n):
            if i!=h and a[i][j]:
                a[i]=[conv(x-a[i][j]*y) for x,y in zip(a[i],a[h])]
        h+=1
    if invert:
        check(h==n==m,'singular')
        return [x[n:] for x in a]
    return h

def inv(a):
    return reduce_matrix(a,invert=True)

def rank(a,p=2):
    return reduce_matrix(a,p)

def lattice():
    I=eye(4)
    J=diag([1,-1,1,1])
    for v in range(2):
        a=4**v
        c=2**(v+1)
        B=[[1,0,2,2],[1,0,0,2],[1,0,2,0],[0,F(1,a),0,0]]
        d=[[0]*4 for _ in I]
        d[1][0]=a
        check(mul(J,d)==scale(-1,mul(d,J)),'odd')
        for t in range(4):
            P=mul(mul(inv(B),diag([sign(dot(t,x)) for x in range(4)])),B)
            check(all(y.denominator==1 for row in P for y in row),'lattice')
            C=add(mul(d,P),mul(P,d),-1)
            check(all(y%(c*c)==0 for row in C for y in row),'commutator')
        D=add(kron(d,I),kron(J,d))
        E=kron(I,I)
        check(mul(D,D)==scale(0,E),'square')
        bad=add(kron(d,I),kron(I,d))
        check(mul(bad,bad)!=scale(0,E),'lost Koszul sign')
        check(rank(D)==(6 if not v else 0),'tensor rank')
        H=kron(J,J)
        q=scale(F(1,2),add(E,H,-1))
        G=add(E,D,F(1,c))
        Gi=add(E,D,F(-1,c))
        check(mul(G,Gi)==E,'inverse')
        A=scale(c,mul(mul(G,add(q,kron(P,P),F(-1,2**v))),Gi))
        check(all(y%2==0 for row in add(A,mul(H,D),-1) for y in row),'reduction')
    for l in range(1,10):
        counts=Counter(sum(t) for t in product((1,-1,0,0),repeat=l))
        check(all(counts[i]==comb(2*l,l+i) for i in range(-l,l+1)),'walk')
    for v in range(5):
        l=64*(v+1)**2
        check(2*sum(comb(2*l,l+i) for i in range(-2*v,2*v+1))<=4**l,'tail')
    for b in range(2):
        for z in range(-4,6):
            check(b*b+2*b*z-2*b*b*z==b,'majority with one corrupt')

def sparse():
    # Ordered disjoint triples span all off-diagonal coefficient tests.
    for n in (6,7):
        T=list(combinations(range(n),3))
        A=[[int(i in a and j in b) for i in range(n) for j in range(n) if i!=j]
           for a,b in product(T,repeat=2) if not set(a)&set(b)]
        check((rank(A)==n*(n-1))==(n==7),'triple threshold')
    for table in product(range(3),repeat=4):
        for a,b in bits(2):
            check(3*(table[a+2*b]-table[0])%3==0,'diagonal plane')
            check(3*a*b%2==a*b,'internal pivot')
    check(2*1%2==0 and 2%3!=0,'even repetition fails')
    for c in product(range(2),repeat=6):
        i,j,k,l,m,n=c
        A=[[0,i,j,k],[i,0,l,m],[j,l,0,n],[k,m,n,0]]
        if i:
            check(rank(A)==2+2*((n+j*m+k*l)%2),'Schur')
        for x,y,z in bits(3):
            q=lambda a:i*a*y+j*a*z+k*y*z+l*a+m*y+n*z
            check((q(x)-q(1-x))%6==((2*x-1)*(i*y+j*z+l))%6,'duplicate')
    for a in range(6):
        check((3*(a%2)+4*(a%3))%6==a,'CRT')
    for m in (2,3):
        T=[[((x.bit_count()+y.bit_count())+dot(x,1<<i)*dot(y,1<<j))%3
            for x,y in product(range(1<<m),repeat=2)] for i,j in product(range(m),repeat=2)]
        check(rank(T,3)==m*m,'distinct dense controls')
        for x,y in product(range(1<<m),repeat=2):
            check((3*(x&y).bit_count())%6==3*dot(x,y),'resonance')

def address():
    for y in range(16):
        for u,v in product(range(8),repeat=2):
            rows=[u,v]
            a=sum(dot(x,7)<<i for i,x in enumerate(rows))
            t=0
            for b in range(4):
                parts=[[1-dot(b,1<<i),dot(x,3),dot(x,4)] for i,x in enumerate(rows)]
                t+=dot(y,1<<b)*sum(prod(z) for z in product(*parts))
            check(t%2==dot(y,1<<a),'chunk CNFs')
    for mask in range(4):
        images={sum(dot(y,1<<(a^mask))<<a for a in range(4)) for y in range(16)}
        check(len(images)==16,'permuted table')
    check(len({x&1 for x in range(4)})<4,'frozen address row')
    # Encode every completed sequence of query batches and decode it.
    clauses=[[(0,0),(1,1)],[(1,0),(2,1)],[(2,1),(3,0)],[(0,1),(3,1)]]
    def first(r):
        return next((cl for cl in clauses if all(r[i] in (-1,b) for i,b in cl)),[])
    seen=set()
    def paths(r,enc,record,origin):
        cl=first(r)
        live=[(j,i,b) for j,(i,b) in enumerate(cl) if r[i]<0]
        if not live:
            return
        for s in bits(len(live)):
            f,g=r[:],enc[:]
            info=[]
            for (j,i,b),z in zip(live,s):
                f[i]=z
                g[i]=b
                info.append((j,z))
            rec=record+(tuple(info),)
            key=tuple(g),rec
            check(key not in seen,'switch collision')
            seen.add(key)
            h=g[:]
            pos=[]
            for batch in rec:
                C=first(h)
                check(C and all(h[i]==b for i,b in C),'decode clause')
                for j,z in batch:
                    i=C[j][0]
                    pos.append(i)
                    h[i]=z
            check(h==f,'branch bits')
            for i in pos:
                h[i]=-1
            check(h==origin,'restriction recovered')
            paths(f,g,rec,origin)
    for a in product((-1,0,1),repeat=4):
        paths(list(a),list(a),(),list(a))
    check(any(len(rec)>1 for g,rec in seen),'multibatch')
    check(len({g for g,rec in seen})<len(seen),'no advice collision')


# Twelfth roots in Z[w], w^4=w^2-1. Rotate a coefficient vector.
def rot(v,k):
    a,b,c,d=v
    for _ in range(k%12):
        a,b,c,d=-d,a,b+d,c
    return a,b,c,d

def plus(*vs):
    return tuple(map(sum,zip(*vs)))

def graph():
    one=(1,0,0,0)
    check(rot(rot(one,11),1)==one and plus(*(rot(one,i) for i in range(12)))==(0,)*4,'roots')
    # Mixed graph is a path, shifts range over Z/12.
    def phase(j,x):
        a,b,c,d=x
        return j*a+(j%3)*b+c+d*j+2*(j%2)*a*b+4*(j%3)*b*c+6*c*d
    def val(x):
        return plus(*(rot((j-2,0,0,0),phase(j,x)) for j in range(7)))
    def ratio(j,i,y):
        return (phase(j,y[:i]+(1,)+y[i+1:])-phase(j,y[:i]+(0,)+y[i+1:]))%12
    for z in bits(4):
        for i in range(4):
            # Mode among functions, not separately at each evaluation.
            rows=[tuple(ratio(j,i,r+z[i:]) for r in bits(i)) for j in range(7)]
            mode,n=Counter(rows).most_common(1)[0]
            check(n*12**(1+int(i!=0))>=7,'mode count')
            j=rows.index(mode)
            for x in bits(4):
                y=x[:i]+z[i:]
                w=x[:i+1]+z[i+1:]
                b=ratio(j,i,y)
                v0=val(y[:i]+(0,)+y[i+1:])
                v1=val(y[:i]+(1,)+y[i+1:])
                u=plus(v1,rot(v0,b+6))
                rhs=tuple((x[i]-z[i])*t for t in rot(u,-b*z[i]))
                check(plus(rot(val(y),b*(x[i]-z[i])),rhs)==val(w),'transport')
    check(rot(one,2)!=rot(one,4),'distinct gradients')
    for k in (1,2,4,8):
        X=eye(k)
        check(rank(X)==k and rank(add(X,X,-1))==0,'quotient collapse')
    check(rank([[1,1],[1,1]])==1 and rank([[0,1],[1,0]])==2,'masking is not minimization')
    for p in (2,3):
        for v in product(range(p),repeat=3):
            for x in bits(3):
                q=sum(v[i]*v[j]*x[i]*x[j] for i,j in combinations(range(3),2))
                z=sum(a*b for a,b in zip(v,x))
                u=comb(z%4,2) if p==2 else 2*(z*z-sum(a*a*b for a,b in zip(v,x)))
                check((q-u)%p==0,'outer square')

def bergman():
    # Independent graph phases and a Walsh dictionary with two functions.
    T=[]
    R=[]
    for x,y,z,v,u in product(range(4),repeat=5):
        w=3
        for t in (x,y,z,v):
            w&=(t+1)%4
        T.append(sign(w.bit_count()+(u==0)))
        R.append([a*b for a in (1,sign(x&y&1),sign(dot(x,y))) for b in (1,sign(z))])
    check(F(sum(T),len(T))==F(1,2)*F(7,8)**2,'nonzero mean')
    A=list(zip(*R))
    G=mul(A,R)
    c=mul(inv(G),mul(A,[[x] for x in T]))
    W=[1-t*y[0] for t,y in zip(T,mul(R,c))]
    check(min(W)>0 and min(W)<max(W),'positive nontrivial')
    W=[F(v*len(T),sum(W)) for v in W]
    check(sum(W)==len(T),'density')
    check(all(sum(t*w*x for t,w,x in zip(T,W,row))==0 for row in A),'all quotient tests')
    check(any(sum(t*x for t,x in zip(T,row))!=0 for row in A),'uniform fails')
    for weights in product((-1,0,1),repeat=3):
        bad=[]
        for t,r in zip(T,R):
            if t*sum(a*b for a,b in zip(weights,r[::2]))<=0:
                bad.append(r[:2])
        check(rank(bad,0)==2,'error injection')
    check(rank([[1,1],[1,1]],0)<2,'one parity cell missing')

def uniformity():
    # Full fourth cube of the quartic bit: the derivative is a determinant.
    def diff(f,h):
        return [x*f[i^h] for i,x in enumerate(f)]
    z=[sign(x==15) for x in range(16)]
    good=0
    for a in range(16):
        r=diff(z,a)
        for b in range(16):
            s=diff(r,b)
            for c in range(16):
                t=diff(s,c)
                for d in range(16):
                    w=diff(t,d)
                    check(min(w)==max(w),'fourth derivative constant')
                    good+=w[0]
    check(good==16**4-2*15*14*12*8,'full cube')
    # Fix off-diagonal entries. All 16 base values and all diagonal replacements.
    for p in (2,3):
        K=range(p)
        vectors=list(product(K,repeat=4))
        for i in range(4):
            check(all(len({(y-x)%p for y in K})==p for x in K),'Haar change')
        for S in range(1,16):
            i=(S&-S).bit_length()-1
            for x in vectors:
                def vertex(x):
                    return tuple((x[j]+sum((1-x[j] if j==k else k+j)
                        for k in range(4) if S>>k&1))%p for j in range(4))
                y=list(x)
                y[i]=(y[i]+1)%p
                check(vertex(x)==vertex(y),'missing block')
        check(sum(prod(a)%p==0 for a in product(K,repeat=3))==(7 if p==2 else 19),'survival')
    check((1+1)%3==2,'bit cube not Haar on trits')
    # 000210 binary integration and an exact rank-metric obstruction.
    for S in range(1,8):
        f=[(1<<(S.bit_count()-1))*int(x&S==S) for x in range(8)]
        terms=[a for a in product(range(3),repeat=3) if sum(1<<i for i in set(a))==S]
        for h in product(range(8),repeat=3):
            a=f
            for j in h:
                a=[(a[x^j]-a[x])%8 for x in range(8)]
            u=4*sum(prod(dot(j,1<<i) for j,i in zip(h,y)) for y in terms)%8
            check(a==[u]*8,'nonclassical integration')
    def outer(a,b):
        return [[dot(a,1<<i)*dot(b,1<<j) for i in range(3)] for j in range(3)]
    for a,b in product(range(8),repeat=2):
        D=add(add(outer(a,a),outer(b,b)),outer(a^b,a^b))
        check(rank(D)==2*int(bool(a and b and a!=b)),'approximate not exact')
        check(rank(add(D,add(outer(a,b),outer(b,a))))==0,'rank cocycle')
    # The bit divided by 16 has nonvanishing fourth difference.
    a=[0,1]
    for _ in range(4):
        a=[(a[x^1]-a[x])%16 for x in range(2)]
    check(a==[8,8],'depth too high')

def star():
    # Three vertices: root and two tips. Compare path masks and killed powers.
    P=[[F(3,4),F(1,8),F(1,8)],[F(1,2),F(1,2),0],[F(1,2),0,F(1,2)]]
    for a,b in product((-1,0,1),repeat=2):
        flags=[1,1-a*a,1-b*b]
        H=mul(mul(diag(flags),P),diag(flags))
        R=eye(3)
        X,Y=eye(3),H
        vals=[]
        for l in range(6):
            total=0
            for seq in product(range(3),repeat=l):
                w=(0,)+seq
                if w[-1]==0:
                    total+=prod(P[i][j] for i,j in zip(w,w[1:]))*prod(flags[i] for i in set(w))
            check(total==R[0][0],'distinct tip product')
            vals.append(X[0][0])
            R=mul(R,H)
            X,Y=Y,add(scale(2,mul(H,Y)),X,-1)
        f=F(1,6)+sum(F(6-l,18)*vals[l] for l in range(1,6))
        check(0<=f<=1 and ((f>=F(2,3))==(a==b==0)),'short Fejer walk')
    check((1-2)**2!=1-2,'signed symbol is not kill flag')


def jets():
    # 000211 parameters and a Hermite interpolation model.
    B=[2*1024**i for i in (2,1,0)]
    check(B[0]==2**21 and all(sum(B[i+1:])*768<=B[i] for i in range(3)),'degrees')
    check(F(769,767)**3<=F(65,64) and 3*65**2<=4*64**2,'kernel loss')
    check(8*4*2<=64 and 58*21**3<8**8,'halving')
    H=[[x**j for j in range(4)] for x in (0,1)]
    H+=[[0]+[j*x**(j-1) for j in range(1,4)] for x in (0,1)]
    check(rank(H,5)==4 and rank(H[:2],5)==2,'double roots')
    check(rank(kron(kron(H,H),H),5)==64,'translated grid')
    check(rank([H[0],H[0],H[2],H[2]],5)<4,'repeated nodes')
    # Matrix diag(t,t-1,t-2), three distinct simple drops.
    check(sum(3-rank(diag([t-i for i in range(3)]),5) for t in range(5))==3,'drop')
    # Nonconstant family of polynomial solutions (a,t*a).
    for t in range(5):
        values=set()
        for a,b in product(range(5),repeat=2):
            u=(a+b*t)%5
            values.add((u,b,t*u%5,(u+t*b)%5))
        check(len(values)==25,'kernel jet')
    # In the square-zero algebra represent a monomial by the bit at its subset.
    def times(a,b):
        z=0
        for i in range(8):
            if a>>i&1:
                for j in range(8):
                    if b>>j&1 and not i&j:
                        z^=1<<(i|j)
        return z
    I=range(0,256,2)
    check(times(2,2)==0 and times(2,4)==8,'nilpotents')
    check(times(times(2,4),16)==128,'trilinear extraction')
    # g=x+yz. Second equation g*w+yzw. After g=0 count top coefficients.
    def mono(s):
        return 2*(s&1)+4*((s>>1)&1)+16*((s>>2)&1)
    count=0
    for y,z,w in product(range(8),repeat=3):
        a,b,c=map(mono,(y,z,w))
        h=times(a,b)
        u=times(h,c)
        check(u==128*int(rank([[dot(r,1<<i) for i in range(3)]
              for r in (y,z,w)])==3),'singular Taylor component')
        count+=int(u==0)
        for x in (0,2,10,64,128):
            g=x^h
            check(g^h==x and times(g,c)^u==times(x,c),'formal change')
    check(count==512-7*6*4 and count<512,'positive defect')
    # Exhaust all higher coefficients in one factor. Other factors are by symmetry.
    for x in I:
        check(times(times(x,4),16)==(128 if x&2 else 0),'higher terms')
    for a,b,c in bits(3):
        check(sum((x*y+a*x+b*y+c)%2==0 for x,y in bits(2))<=3,'coset bound')
    # Tiny triangular sweep for the contraction F=xyz.
    zero=[x for x in bits(3) if prod(x)==0]
    for u,p in product(zero,repeat=2):
        G=lambda v:[prod(u[:i]+v[i:]) for i in range(3)]
        if any(G(p)):
            continue
        A=[[G(p[:j]+(1-p[j],)+p[j+1:])[i] for j in range(3)] for i in range(3)]
        check(rank(A)>=sum(A[i][i] for i in range(3)),'triangular')
        for i in range(3):
            check(not A[i][i]*(u[i]+p[i]),'two kernel points')
    # Basis projection and the replication lower bound in the quadratic extension.
    def gf(a,b):
        c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
        return c^7 if c&4 else c
    check(sum(gf(gf(a,b),c)==0 for a,b,c in product(range(4),repeat=3))*8**8
          >=64*7**8,'extension')
    for a,b in product(range(4),repeat=2):
        v=gf(a,b)&1
        check(v==((a&1)*(b&1)^((a>>1)*(gf(2,b)&1))),'descent')
    check(gf(2,2)&1 and not (2&1),'projection not multiplicative')

def nof():
    U=range(4)
    L=list(product(U,repeat=2))
    A=[[sign(dot(x,z)*dot(y,v)) for z,v in L] for x,y in L]
    check(rank(A,0)==10 and rank(A,3)==10,'flattening')
    check(rank(A,2)==1,'wrong field')
    B=[[dot(x,y) for x in U] for y in U]
    check(rank(B,0)==3,'bit matrix')
    check(sum(sum(r) for r in A)*32==23*256,'contraction via bias')
    check(sum(not(dot(x,z) and y) for x,y,z in product(U,repeat=3))==46,'contraction')
    for s in (3,4,5):
        cols=list(range(1,1<<s,2))*s
        d=[sum(dot(a,i) for i in cols) for a in range(1,1<<s)]
        check(d[0]==len(cols) and 2*min(d)==len(cols),'shared output code')
        check(all(dot(2,i^i)==0 for i in cols),'identical slices cancel')
        H=[sum(sign(dot(a,i)+dot(i,1)+dot(i,2)*dot(i,4))
              for i in range(1<<s)) for a in range(1<<s)]
        check(H[0]==0 and sum(bool(v) for v in H)==4,'nonlinear output')
        for i in range(1<<s):
            check(sum(v*sign(dot(a,i)) for a,v in enumerate(H))==
                  (1<<s)*sign(dot(i,1)+dot(i,2)*dot(i,4)),'inversion')
    # Exact independent direct product and constant transcript.
    for k in (3,4):
        rows=list(bits(k))
        cnt=Counter(2*prod(a)+prod(b) for a,b in product(rows,repeat=2))
        q=F(2**k-2,2**k)
        for mask in U:
            c=sum(v*sign(dot(mask,i)) for i,v in cnt.items())
            check(F(c,sum(cnt.values()))==q**mask.bit_count(),'independent character')
        check(F(4*cnt[0],sum(cnt.values()))==(1+q)**2,'joint success')
        upper=F(63,64)
        check(F(4*cnt[0],sum(cnt.values()))<=(1+upper)**2
              and upper**(2**(k-1))>=q,'direct product bound')
        if k==4:
            check(F(31,32)**8<q,'overstrong eighth-root estimate')
    # 000161 XOR product model, two groups of two three-party columns.
    depth=0
    for x,y,z in product(range(16),repeat=3):
        vals=[int((x>>j)&3==a)*dot(a,(y&z)>>j) for j in (0,2) for a in U]
        t=sum(vals)
        depth=max(depth,t)
        check(sign(t)==sign(dot(x&y,z))==1-2*t+4*comb(t,2),'overlap expansion')
    check(depth==2 and sign(2)!=1-2*2,'real sum fails')
    # Four outer Walsh inverses on the original five-leg selector star.
    for x in U:
        for q in product(U,repeat=4):
            c=prod(sum(sign(dot(x,b)+dot(y,b)) for b in U) for y in q)
            check(c==4**4*int(q==(x,)*4),'selector diagonal')
    for x,y,z,v,a in product(U,repeat=5):
        c=sum((-2)**i.bit_count() for i in U if i&(x&y&z&v&a)==i)
        check(c==sign(dot(x&y&z&v,a)),'shared pure terms')

def data_checks():
    k = kron(eye(2), eye(2))
    w = dict(rk=rank(k, 2), c=58*21**3, cap=8**8, ip=dot(3, 3))
    obs = {
        "rk": lambda x: x["rk"] == 4,
        "prank": lambda x: x["c"] == 537138 and x["c"] < x["cap"],
        "ip": lambda x: x["ip"] == 0,
    }
    dmg = {
        "bad_rk": ("rk", dict(w, rk=3)),
        "bad_c": ("prank", dict(w, c=8**8)),
        "bad_ip": ("ip", dict(w, ip=1)),
    }
    return w, obs, dmg

if __name__=='__main__':
    for test in (lattice,sparse,address,graph,bergman,uniformity,star,jets,nof):
        test()
        print(test.__name__,'ok')
    print('exact checks',checks)

