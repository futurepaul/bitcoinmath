from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from fractions import Fraction
from functools import lru_cache

def require(condition):
    if not condition:
        raise ValueError("witness mismatch")

def norm(row):
    s = next((x for x in row if x),1)
    return tuple(s*x%3 for x in row)

def reps():
    R=[x for x in product(range(3),repeat=3) if norm(x)==x]
    acts=[tuple(R.index(norm([a*v[i] for a,i in zip((1,)+u,t)])) for v in R)
          for t in permutations(range(3)) for u in product((1,2),repeat=2)]
    seen=set()
    for idx in combinations_with_replacement(range(len(R)),6):
        if idx in seen:continue
        seen.update(tuple(sorted(map(a.__getitem__,idx))) for a in acts)
        cols=sorted((index[norm(c)] for c in zip(*(R[i] for i in idx))),key=weight.__getitem__)
        if min(cols)>=0 and len({codes[x] for x in cols})==3 and lin3(*cols):yield tuple(cols)

def indices(mask):
    while mask:
        k=mask&-mask
        yield k.bit_length()-1
        mask-=k

def lin3(a,b,c):
    return a!=b and (orth[a]&orth[b]&orth[c]).bit_count()==13

def pack(row):
    return sum(x<<(2*i) for i,x in enumerate(row))

space=list(product(range(3),repeat=6))
V=sorted([x for x in space if norm(x)==x and any(x)],key=lambda v:-v.count(0))
weight=[6-x.count(0) for x in V]
index={v:i for i,v in enumerate(V)}
index[(0,)*6]=-1
D=range(6)
orth=[sum(1<<i for i,y in enumerate(V) if sum(a*b for a,b in zip(x,y))%3==0) for x in V]
allbits=(1<<len(V))-1
table=[0]*4096
for v in space:table[pack(v)]=orth[index[norm(v)]] if any(v) else allbits
def kernel(M):
    return (table[M&4095]&table[(M>>12)&4095]&table[(M>>24)&4095]&
            table[(M>>36)&4095]&table[(M>>48)&4095]&table[M>>60])
def add(x,y):
    # 2-bit ternary digits. Ones and twos swap on doubling.
    overlap=x ^ y
    h= x & y
    return (overlap & ~(((overlap&odd)>>1) | ((overlap&even)<<1))) | ((h&odd)>>1) | ((h&even)<<1)
even=sum(1<<(2*j) for j in range(36))
odd=even<<1
def partial(A,B,C):
    p=[0,A,2*(A&even)+((A&odd)>>1)]
    q=[0,B,2*(B&even)+((B&odd)>>1)]
    r=[0,C,2*(C&even)+((C&odd)>>1)]
    return [add(t,u) for a in p for b in q for t in [add(a,b)] for u in r]
head=[9*a+3*b+c for a,b,c,d,e,f in V]
tail=[9*d+3*e+f for a,b,c,d,e,f in V]
def row(T,x):
    L,R=T
    return add(L[head[x]],R[tail[x]])
triads=[(i,j,k,sorted(set(D)-{i,j,k})) for i,j,k in combinations(D,3)]
def triple(A,B,C):
    a,b,c=V[A],V[B],V[C]
    M=[0]*6
    for i,j,k,other in triads:
        val=(a[i]*(b[j]*c[k]+b[k]*c[j])+a[j]*(b[i]*c[k]+b[k]*c[i])+a[k]*(b[i]*c[j]+b[j]*c[i]))%3
        if val:
            u,v,w=other
            M[u]|=val<<(12*v+2*w)|val<<(12*w+2*v)
            M[v]|=val<<(12*u+2*w)|val<<(12*w+2*u)
            M[w]|=val<<(12*v+2*u)|val<<(12*u+2*v)
    return partial(*M[:3]),partial(*M[3:])
starts=[weight.index(w) for w in weight]
codes=[tuple(map(bool,x)) if x.count(0)==4 else i for i,x in enumerate(V)]
rank={(3**i-1)//2:6-i for i in range(7)}
def check_pair(X,Y):
    A=kernel(X)
    B=kernel(Y)
    return (rank[A.bit_count()]+rank[B.bit_count()]+rank[kernel(add(X,Y)).bit_count()]
            +rank[kernel(add(X,((Y&even)<<1)+((Y&odd)>>1))).bit_count()]==3*rank[(A&B).bit_count()])
def mats(abc,d,e,f,T,tests):
    for Q in [T]+tests:
        for x in ([d,e,f] if Q is T else [e,f]):
            yield row(Q,x)
    for i,j in combinations(abc+(d,),2):
        yield row(triple(i,j,e),f)

def survives(block,H):
    seen=[]
    for A in block:
        if not A or A in seen:
            H['repeat']+=1
            continue
        if any(not check_pair(A,B) for B in seen):return False
        seen.append(A)
    return True
@lru_cache(None)
def search():
    H=Counter()
    for abc in reps():
        a,b,c=abc
        common=orth[a]&orth[b]&orth[c]
        T=triple(a,b,c)
        H["3"]+=1
        for d in range(starts[c],len(V)):
            if codes[d] in (codes[a],codes[b],codes[c]): continue
            U=common&orth[d]
            if U.bit_count()!=4: continue
            K=kernel(row(T,d))
            H["4"]+=1
            if K.bit_count()<4: continue
            if K==allbits: H["zero"]+=1
            K &= ~((1<<(d+1))-1)
            if K.bit_count()<2:continue
            tests=None
            for e in indices(K):
                if codes[e] in (codes[a],codes[b],codes[c],codes[d]): continue
                U1=U&orth[e]
                if U1.bit_count()!=1:continue
                L=K&~((1<<(e+1))-1)&~orth[U1.bit_length()-1]
                if not L:continue
                H["5"]+=1
                L &= kernel(row(T,e))
                if not L:continue
                if not tests: tests=[triple(i,j,d) for i,j in combinations(abc,2)]
                for Q in tests:
                    L &= kernel(row(Q,e))
                    if not L:break
                for f in indices(L):
                    if codes[f] in (codes[a],codes[b],codes[c],codes[d],codes[e]): continue
                    H["6"]+=1
                    if survives(mats(abc,d,e,f,T,tests),H):
                        raise ValueError(("unresolved six",abc,d,e,f))
    return tuple(H[i] for i in ("3","4","zero","5","6","repeat"))


def multiply(P,v):
    result=Counter()
    for mask,value in P.items():
        for i,x in enumerate(v):
            bit=1<<i
            if x and not mask&bit:
                result[mask|bit]+=x*value
    return {m:c%3 for m,c in result.items() if c%3}

def square_product(vectors):
    ans={0:1}
    for v in vectors:
        ans=multiply(ans,v)
    return ans

@lru_cache(None)
def four():
    points=[v for v in product(range(3),repeat=4) if any(v) and norm(v)==v]
    perp=[sum(1<<i for i,y in enumerate(points) if sum(a*b for a,b in zip(x,y))%3==0)
          for x in points]
    zeros={t for t in combinations(range(40),3) if not square_product(points[j] for j in t)}
    counted=0
    for a,b,c,d in combinations(range(40),4):
        if perp[a]&perp[b]&perp[c]&perp[d]:continue
        if (a,b,c) not in zeros:continue
        if all(t in zeros for t in combinations((a,b,c,d),3)):
            masks=Counter(tuple(i for i,x in enumerate(points[j]) if x) for j in (a,b,c,d))
            require(len(masks)==2 and all(len(s)==n==2 for s,n in masks.items()))
            counted+=1
    return len(zeros),counted

def unpack(M):
    return [[(M>>(12*i+2*j))&3 for j in D] for i in D]

def gauss(A):
    B=[list(r) for r in A]
    k=0
    for i in range(len(B[0])):
        for j in range(k,len(B)):
            if B[j][i]%3:
                B[k],B[j]=B[j],B[k]
                B[k]=[x*B[k][i]%3 for x in B[k]]
                for l in range(k+1,len(B)):
                    B[l]=[(x-B[l][i]*y)%3 for x,y in zip(B[l],B[k])]
                k+=1
                break
    return k

@lru_cache(None)
def cross():
    counts=[0]*7
    prev=0
    for j in range(len(V)):
        a,b,c,d=[(j*k+h)%len(V) for k,h in ((1,1),(9,7),(17,51),(39,33))]
        M=row(triple(a,b,c),d)
        P=square_product(V[i] for i in (a,b,c,d))
        A=[[0 if i==l else P.get(63^(1<<i)^(1<<l),0) for l in D] for i in D]
        require(A==unpack(M))
        r=gauss(A)
        counts[r]+=1
        require(r==rank[kernel(M).bit_count()])
        B=unpack(prev)
        total=r+gauss(B)
        for s in (1,2):
            total+=gauss([[(x+s*y)%3 for x,y in zip(u,v)] for u,v in zip(A,B)])
        require((total==3*gauss(A+B))==check_pair(M,prev))
        prev=M
    return tuple(counts)


# The miniature keeps one frozen bit per address, with live symbol 2.
terms=(((0,0),(1,1)),((1,0),(3,0)),((2,1),(0,1)),((2,0),(3,1)),((3,1),))

def first_term(rho):
    for term in terms:
        if all(rho[i] in (2,b) for i,b in term):
            return term
    return ()

def charges(rho,batches=()):
    term=first_term(rho)
    batch=[j for j,(i,_) in enumerate(term) if rho[i]==2]
    if not batch:
        return
    for values in product(range(2),repeat=len(batch)):
        new=list(rho)
        for j,b in zip(batch,values):
            new[term[j][0]]=b
        step=(term,tuple(batch),values)
        steps=batches+(step,)
        if sum(len(t) for _,t,_ in steps)>=2:
            yield steps
        else:
            yield from charges(new,steps)

def encode(rho,steps):
    changed=list(rho)
    record=[]
    for term,batch,values in steps:
        for j in batch:
            i,b=term[j]
            changed[i]=b
        record.append((batch,values))
    return tuple(changed),tuple(record)

def decode(changed,record):
    arr=list(changed)
    used=set()
    for batch,values in record:
        term=first_term(arr)
        require(term and all(arr[i]==b for i,b in term))
        for j,b in zip(batch,values):
            i=term[j][0]
            require(i not in used)
            used.add(i)
            arr[i]=b
    for i in used:
        arr[i]=2
    return tuple(arr)

def decode_test():
    seen=set()
    p=Fraction(1,2048)
    def mass(rho):
        s=rho.count(2)
        return p**s*((1-p)/2)**(len(rho)-s)
    total=Fraction(0)
    hist=Counter()
    for rho in product(range(3),repeat=4):
        total+=mass(rho)
        for steps in charges(rho):
            changed,record=encode(rho,steps)
            require((changed,record) not in seen)
            seen.add((changed,record))
            require(decode(changed,record)==rho)
            u=rho.count(2)-changed.count(2)
            require(mass(rho)==mass(changed)*(2*p/(1-p))**u)
            hist[u]+=1
    require(total==1)
    return hist[2],hist[3]

def ratios():
    p=Fraction(1,1024)
    hit=Fraction(1,1)-(1-p)**32768
    require(int(hit*(2**32))==2**32-1)
    require(int(2*(1-Fraction(1,2**32))**(2**16))==1)
    require(Fraction(23,24)**24<Fraction(1,2))
    return 32*p/(1-p),128*p/(1-p)


def eye(i,n=10):
    return tuple(int(i==j) for j in range(n))

def sub(x,y):
    return tuple((a-b)%3 for a,b in zip(x,y))

def family(R,S):
    # Return support of the w,z coefficient table in the square quotient.
    return square_product(tuple(r)+tuple(s) for r,s in zip(R,S))

def obstacle():
    # Order X,Y,A,B,C. First colour 0..4, second 5..7, free Y 8,9.
    S=[eye(i) for i in (0,5,8,9)]
    S+=[sub(eye(i),eye(0)) for i in range(1,5)]
    S+=[sub(eye(i),eye(5)) for i in range(6,8)]
    R=[[0]*10 for _ in S]
    for j in range(0,10,2):
        R[j][j:j+2]=[1,1]
        R[j+1][j:j+2]=[1,2]
    for i,j in ((0,4),(0,8),(2,4),(2,8),(4,6)):
        R[i][j]=1
        R[i+1][j+1]=1
    require(gauss(S)==gauss(R)==10)
    counts=[]
    for i in (4,2):
        W=family([r[i:] for r in R[i:]],S[i:])
        for mask in W:
            z=mask>>(10-i)
            require(z&31 and z&224)
        counts.append(len(W))
    F=family(R,S)
    require(F)
    return tuple(counts)+(len(F),min((m>>10).bit_count() for m in F))

def growth():
    # Two three-dimensional summands, two-dimensional incidence,
    # plus an arbitrary new projected coordinate.
    H=Counter()
    for j in range(0,len(V),7):
        for k in range(0,len(V),19):
            old=[V[j],V[k]]
            r=gauss(old)
            if not any(V[j][:3]):old=[a[3:]+a[:3] for a in old]
            m=gauss([a[:3] for a in old])
            x=next(v for v in V if not any(v[3:]) and gauss([a[:3] for a in old]+[v[:3]])>m)
            require(x[3:]==(0,0,0))
            require(gauss([a[:3] for a in old]+[x[:3]])==m+1)
            for y in (V[(j+k)%len(V)],V[(j*7+k)%len(V)]):
                W=old+[x,y]
                new=gauss(W)-gauss([a[:3] for a in W])
                require(new<=r)
                H[new]+=1
    return tuple(H[i] for i in range(3))


def data_checks():
    witness={
        "charge":(78,4),
        "ratios":(Fraction(32,1023),Fraction(128,1023)),
        "growth":(57,1937,86),
        "obstacle":(592,7874,31089,2),
        "cross":(1,0,46,40,110,93,74),
        "four":(536,3),
        "six":(1340,192993,2458,521914,47964,140108),
    }
    obligations={
        "path replay":lambda w:w["charge"]==decode_test(),
        "restriction weights":lambda w:w["ratios"]==ratios(),
        "projection pivot":lambda w:w["growth"]==growth(),
        "coloured supports":lambda w:w["obstacle"]==obstacle(),
        "direct minors":lambda w:w["cross"]==cross(),
        "four matrices":lambda w:w["four"]==four(),
        "six matrices":lambda w:w["six"]==search(),
    }
    mutations={}
    for key,name in zip(witness,obligations,strict=True):
        v=witness[key]
        changed=dict(witness)
        changed[key]=v[:-1]+(v[-1]+1,)
        mutations["change "+key]=(name,changed)
    return witness,obligations,mutations

if __name__=="__main__":
    data,checks,_=data_checks()
    for label,predicate in checks.items():
        if not predicate(data):
            raise ValueError(label)
    for label,value in data.items():
        print(label,*value)

