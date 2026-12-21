r"""Seam 85S. Exact finite audits. Matrix families are stored by columns.

The five-pair witness in witness() uses pairs X,Y,A,B,C in this order,
diagonal rows (1,1),(1,-1), identity links X,Y to A,C and A to B.
With coordinates numbered from zero the independent row forms are
X=(z0,z5), Y=(z8,z9), A,B=(zi-z0 for i=1,...,4), C=(zi-z5 for i=6,7).
In particular the four counts use both columns at each of A,B,C.
In the old one-at-a-time test every suffix monomial needs at least
one coordinate from 0,...,4 and one from 5,...,7 since neither chain
can be filled locally. Even inserting Y first cannot remove this need.
Modulo suffix forms those two coordinates already span X.

Local game appendix (section 1 of the report).
Pay $2q$ per score and one per whole edge up to $B$. For a set $C$ of at most $B$ edges take the marginal on it of uniform solutions with one charge toggled in the giant after deletion of $C$. Assume every other original component has even charge. A spanning tree per component solves the equations from its leaves. Flipping a remaining path transports the toggle bijectively. Hence these laws are consistent by nesting of giants. Give each edge independently a uniform triple over its four-element output fiber. Denote the resulting marginal by $\nu_C$.

Supported dimensions are supermodular by sums and intersections, giving union closure of maxima. Adding rows increases closure since dimension gains increase in $X$ by quotient injection. Indeed compare old and new maxima to their intersection and union respectively. Read edges close, and comparison with just the read edges bounds $|C|$ by cost. For the projected spaces $U_p$ off $C$,

$q\sum_p\dim U_p[X]<|X|\quad(\emptyset\ne X\subseteq E\setminus C) \tag{1}$

by comparison with $C\cup X$. Record closed bits of positive mass and answers inducing linear functionals on the open spaces after subtracting constants and closed contributions. Such states restrict since supported relations are respected. Their mass is $M=\nu_C(\text{bits})/\prod p^{\dim U_p}$.

For any open outputs, the functional readings on independent conditional bits have probability $(1\pm m^{-12})/\prod p^{\dim U_p}$. To see this, a character pair on $w$ active edges costs at most $a^w$, $a=23/24$, in absolute mean. Two fiber patterns differing at an active bit give the bound $(2+\sqrt3)/4<a$. For each field there is a distribution of coordinate evaluation bases on $U_p$ with expected load per block at most $1/q$. For nonnegative block costs, greedily take cheapest independent evaluations. The number needed above each threshold equals the dimension supported above it. Integrating (1) bounds cost by the sum of costs divided by $q$. If the convex hull missed the box of upper bounds, the shortest displacement from box to hull would be nonnegative, supported on tight bounds and strictly separating by differentiating squared distance along segments. This contradicts the cost bound.

For a row on $s$ blocks the number $H$ of nonzero basis evaluations has mean at most $s/q$, so $a^{s/4}\le\mathbb E a^{qH/4}$. Joint weight dominates half the sum. By bijective readings and $a^{24}<1/2$,

$\sum_{0\ne u\in U_2\times U_3}a^{w(u)/2}\le\prod_p(1+(p-1)a^{q/4})^{\dim U_p}-1<m^{-20}.$

Expanding equality indicators in additive characters by geometric sums proves the estimate, in particular realizability.

Sample children on any batch proportionally to mass. Their sum is $(1\pm4m^{-12})M$. Indeed choose a toggle in the new giant and condition on old closed bits. Each child has probability within relative $m^{-12}$ of its mass divided by the old bit probability, by mixing off new closure. They exhaust the old readings, to which old mixing applies. Path probabilities thus agree within factor two with final over initial mass, caching repeats. Two adaptive trees from the same start, seeing only their own restricted histories, can be interchanged within factor four on any event if combined cost fits. Replay gives a bijection since restrictions are states and every compatible transition is possible. A feasible prescription on $1\le j\le q/8$ open edges costs at most $4j$ bits of probability. Output constraints cost at most $j$ by affine uniformity, triples $2j$ more. Fixing them drops character weights by at most $j$, so the half-weight estimate still applies by (1). Normalization and sampling lose at most another factor two.

Every feasible score answer has probability at least $\delta=2^{-21}$. Reduce each prime component to minimum open weight modulo old rows. Short components of weight $\le q/8$ close on the query since adding missing blocks gains a dimension if any remain. For fixed outputs and old readings, the answer law up to additive $m^{-10}$ is evaluation of short parts on fresh conditional bits with independent uniform long parts. Each answer character expands over a coset of open rows with unit phases, denominator $1\pm m^{-12}$. Relative to a minimum $r_0$, every other $r_0+u$ has weight at least $w(u)/2$ by minimality and triangle inequality. A character using a long part has minimum above $q/8$. Otherwise the short representatives together have weight at most $q/4$ and are the unique minimum. Apply the estimate and invert the six characters. Mixing changes relative output probabilities by at most $4m^{-12}$.

A child supplies witnessing outputs for the short parts. Greedily add edge supports growing their sumset from zero, at most five additions in the group of order at most six. All remaining supports lie in its stabilizer for either output. Indeed no growth makes all translate differences stabilize it, and a support is zero and the three coefficients or their total minus that set. Differences generate a subgroup containing both. Matching the selected outputs costs at most $2^5$ by affine uniformity. For any remaining values each attainable sum then has conditional mass at least $4^{-5}$ by convolution. Uniform long components cost at most six. Comparing with child sampling as above proves the claim.

Cubic appendix (section 6 of the report).
**Cubic test.** If $xQ$ dies for a family of quadratics on five forms independent together with $x$, the matrices on those five directions diagonalize simultaneously on some four-dimensional subspace. Restrict first to six independent columns. Normalize $x$ to ones on its support of size $s$, and choose a common radical vector $v$ there in the six-dimensional domain with $x(v)=1$ (annihilating the five forms). We seek four independent images under the five-form map with pairwise zero cross entries.

Writing $h$ for a transformed matrix, on distinct indices
$x_i h_{jk}+x_j h_{ik}+x_k h_{ij}=0$.
For $s\le2$ take the outside axes plus the all-ones support vector at two. These five directions work before dropping dependencies. For $s\ge3$ outside axes are separate diagonal positions by the equations. On three keep a support axis independent of the outside axes after projection. This is possible by dropping one supported index with nonzero radical component. On five or more all off-diagonals within support are equal (subtract triples differing in one index, leaving pair sums of differences zero). If any supported $v_i=0$ this common entry vanishes by $hv=0$, else the supported blocks are proportional, again diagonalizable by completing squares.

At four, opposite edges are equal with the three values summing to zero by the triple equations. Drop an axis with $v_i\ne0$, leaving three independent supported images. If all four $v_i$ are nonzero the block family has dimension at most two since diagonals are determined. Choose a vector with nonzero self-pairing for one form and a nonzero common orthogonal partner (zero family trivial). If any supported $v_i=0$, that row gives another independent equation on edge values since the remaining three $v$ entries cannot be constant. Thus mixed entries have dimension at most one. If only one zero, at most one free diagonal remains and the preceding argument works. With two or more zeros take a retained nonzero-$v$ axis and a combination of zero-$v$ axes orthogonal to it. If only one nonzero $v_i$, all edges vanish by its column. This proves the test.

"""
from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter

def check(ok,what):
 if not ok:
  raise RuntimeError(what)

def norm(v):
 h=next((i for i in v if i),1)
 return tuple(i*h%3 for i in v)
def proj(n):
 return sorted({norm(v) for v in product(range(3),repeat=n) if any(v)},key=lambda v:(n-v.count(0),v))
def rank(A):
 P={}
 for v in A:
  for i in range(len(v)):
   x=v[i]
   if not x:continue
   if i in P:v=tuple((a-x*b)%3 for a,b in zip(v,P[i]))
   else:P[i]=norm(v);break
 return len(P)
def pref(n):
 seen=set()
 rows=sorted(proj(3)+[(0,0,0)])
 actions=[{r:norm(tuple(r[i]*a%3 for i,a in zip(p,s))) for r in rows} for p in permutations(range(3)) for s in product([1,2],repeat=3) if s[0]==1]
 for t in combinations_with_replacement(rows,n):
  if t in seen:continue
  seen.update(tuple(sorted(A[r] for r in t)) for A in actions)
  C=tuple(sorted(map(norm,zip(*t)),key=lambda v:n-v.count(0)))
  if rank(C)==3:yield C
def mul(F,v):
 G={}
 for S,a in F.items():
  for i,b in enumerate(v):
   if b and not (S>>i)&1:
    t=S|(1<<i);G[t]=(G.get(t,0)+a*b)%3
 return {s:a for s,a in G.items() if a}
def poly(C):
 f={0:1}
 for c in C:f=mul(f,c)
 return f
def h(C,n):
 f=poly(C)
 return tuple(tuple(f.get((1<<n)-1-(1<<i)-(1<<j),0) if i!=j else 0 for j in range(n)) for i in range(n))
def zeros(n=5):
 P=proj(n)
 cnt=Counter();total=0
 orth={r:sum(1<<i for i,v in enumerate(P) if sum(a*b for a,b in zip(v,r))%3==0) for r in P+[(0,)*n]}
 def ker(C):
  m=-1
  for r in h(C,n):m &= orth[norm(r)]
  return m
 def choices(m):
  while m:
   b=m&-m;m-=b
   yield b.bit_length()-1
 for C in pref(n):
  cnt['first']+=1
  m=ker(C)
  if m.bit_count()<4:continue
  for i in choices(m):
   if P[i].count(0)>C[-1].count(0):continue
   D=C+(P[i],)
   if rank(D)!=4:continue
   rest=m&(-2<<i)
   for J in combinations(D,3):
    if J!=C:rest &=ker(J)
    if not rest:break
   for j in choices(rest):
    E=D+(P[j],)
    if rank(E)==5:
     total+=1
     yield E
 check((cnt['first'],total)==(421,174),"five traversal")
def issig(C):
 return any(a.count(0)==len(C)-2 and tuple(map(bool,a))==tuple(map(bool,b)) for a,b in combinations(C,2))

def orbits():
 seen=set();L=[]
 for E in zeros():
  if tuple(sorted(E)) in seen:continue
  L.append(E)
  for p in permutations(range(5)):
   C=[tuple(v[i] for i in p) for v in E]
   for s in product([1,2],repeat=4):
    seen.add(tuple(sorted(norm(tuple(x*y%3 for x,y in zip((1,)+s,v))) for v in C)))
 check((len(L),len(seen))==(23,5715),"orbits")
 return L
def rectangle(E):
 n=len(E)
 H=[h(J,n) for J in combinations(E,n-2)]
 pairs=list(combinations(range(n),2))
 P={}
 def rem(v):
  for i in sorted(P):
   if v[i]:v=tuple((a-v[i]*b)%3 for a,b in zip(v,P[i]))
  return v
 for H1 in H:
  r=rem(tuple(H1[i][j] for i,j in pairs))
  if any(r):P[next(i for i,x in enumerate(r) if x)]=norm(r)
 Q={k:rem(tuple(int(s==k) for s in pairs)) for k in pairs}
 for A in pairs:
  B=[x for x in range(n) if x not in A]
  L=[]
  for b in B:L.append(sum((Q[tuple(sorted((a,b)))] for a in A),()))
  if len(B)-rank(L)>=2:return (len(P),True)
 return (len(P),False)
def pack(E):
 n=len(E)
 return {J:h([v for i,v in enumerate(E) if i not in J],n) for J in combinations(range(n),2)}
def pencil(H,K):
 return rank(H)+rank(K)+sum(rank([[(x+s*y)%3 for x,y in zip(X,Y)] for X,Y in zip(H,K)]) for s in [1,-1])==3*rank(H+K)
def leftover(E):
 H=pack(E);n=len(E)
 def test(b):
  L=[]
  for i in range(n):
   M=tuple(tuple(sum(b[j]*H[tuple(sorted((i,j)))][a][c] for j in range(n) if i!=j)%3 for c in range(n)) for a in range(n))
   if any(map(any,M)):
    if any(not pencil(K,M) for K in L):return False
    L.append(M)
  return rank([sum(m,()) for m in L])+1
 d={v:test(v) for v in proj(n)}
 return {v:t-1 for v,t in d.items() if t}
def compress(H,ell):
 n=len(H)
 i=next(j for j,a in enumerate(ell) if a)
 return tuple(tuple((H[j][k]-ell[j]*H[i][k]-ell[k]*H[j][i]+ell[j]*ell[k]*H[i][i])%3 for k in range(n) if k!=i) for j in range(n) if j!=i)
def surv(E):
 H=list(pack(E).values())
 return [l for l in proj(len(E)) if all(pencil(A,B) for A,B in combinations([compress(h,l) for h in H if any(map(any,h))],2))]
def signfibers(E):
 H=[sum(m,()) for m in pack(E).values()]
 Z=[tuple(i*j%3 for i in l for j in l) for l in proj(5) if all(l)]
 return max(sum(rank(H+[tuple((a-b)%3 for a,b in zip(x,y))])==6 for y in Z) for x in Z)

def dot(x,y):
 return sum(i*j for i,j in zip(x,y))%3

def derivative(E,v):
 return rank([tuple(dot(row,v) for row in m) for m in pack(E).values()])

def five():
 stats=Counter()
 for E in orbits():
  check(all(not poly(D) for D in combinations(E,4)),"cofactors")
  check(rank(E)==5 and not surv(E),"hyperplane pencils")
  rem=leftover(E)
  check(any(all(v[i] for v in rem) for i in range(5)),"shift transversal")
  size,rect=rectangle(E)
  if not rect and not issig(E):
   check(size==6,"exceptional dimension")
   check(min(derivative(E,v) for v in proj(5))>=2,"derivatives")
   check(signfibers(E)<=4,"sign fibers")
  stats[(size,rect,len(rem),issig(E))]+=1
 expected={(4,True,1,True):6,(5,True,1,True):4,(4,True,1,False):3,
           (4,False,1,True):3,(5,True,8,False):2,(5,False,1,True):2,
           (6,False,0,False):2,(6,True,0,True):1}
 check(stats==expected,"block inventory")
 print("five",sorted(stats.items()))

def small():
 for n in (2,3,4):
  counts=Counter()
  for E in combinations(proj(n),n):
   if rank(E)!=n or poly(E):continue
   rows=[tuple(f.get((1<<n)-1-(1<<j),0) for j in range(n))
         for f in (poly(S) for S in combinations(E,n-1))]
   r=rank(rows)
   counts[r]+=1
   if r<2:
    check(n==4 and issig(E),"small rank")
  check(counts==({2:1},{2:57,3:12},{0:3,1:192,2:10398,3:9072,4:1728})[n-2],"small inventory")
  print("small",n,sorted(counts.items()))

def cubic():
 # For each normalized support of x on 6 axes compute the dimension
 # of the space of mixed quadrics killed by x.
 pairs=list(combinations(range(6),2))
 dims=[]
 for m in range(1,7):
  A=[tuple(int(i in T and j in T and sum(T)-i-j<m) for i,j in pairs)
     for T in combinations(range(6),3)]
  dims.append(len(pairs)-rank(A))
 check(dims==[5,5,2,2,1,1],"cubic kernel")
 for v in product(range(3),repeat=4):
  if not sum(v)%3 or not any(t==0 for t in v):continue
  i=v.index(0)
  check(rank([(1,1,1),v[:i]+v[i+1:]])==2,"opposite edges")
 print("cubic",dims)

def witness():
 # Row form matrix [R S] of the obstruction. Count the degree-two
 # coefficients with one local column taken at X and Y.
 Z=(0,5,8,9,1,2,3,4,6,7)
 links={(0,2),(1,2),(0,4),(1,4),(2,3)}
 def row(i):
  p,t=divmod(i,2)
  a=[0]*20
  a[2*p]=1
  a[2*p+1]=1+t
  for u,v in links:
   if u==p:a[2*v+t]=1
  a[10+Z[i]]=1
  if p>=2:a[10+5*(p==4)]=2
  return tuple(a)
 M=[row(i) for i in range(10)]
 check(rank([r[10:] for r in M])==10,"substitution")
 total=Counter()
 for i,j in product(range(2),range(2,4)):
  cols=[i,j,*range(4,20)]
  d=poly([tuple(r[k] for k in cols) for r in M])
  for mask,a in d.items():
   if mask&255==255:total[i,j]+=1
 print("witness",sorted(total.items()))
 check(tuple(total[i,j] for i,j in product(range(2),range(2,4)))==(6,7,7,4),"individual witness counts")
 return sum(total.values())

def twin():
 # Two paths with one full matching. Normalize its two maps to I.
 counts=Counter()
 unit=((1,0),(0,1))
 maps=[(x[:2],x[2:]) for x in product(range(3),repeat=4)]
 for B,C in product(maps,repeat=2):
  t=[tuple((x*u+y*v)%3 for x,y in zip(unit[i],C[j]) for u,v in zip(unit[j],B[i])) for i,j in product(range(2),repeat=2)]
  counts[rank(t)]+=1
 check(counts=={4:3393,3:3120,1:48},"double path")
 print("normalized double ranks",sorted(counts.items()))

def mask_law(p,batches):
 size=max(i for a,G in batches for i in G)+1
 vals={}
 for bits in product((0,1),repeat=size):
  k=sum(bits)
  val=p**k*(1-p)**(size-k)
  for a,G in batches:
   if all(bits[i] for i in G):val*=1-F(1,2**a)
  vals[bits]=val
 return vals

def deadlines():
 # Synthetic stress test (scales 4,2,1) plus reachable tick-0 path (16,4,1 on edge 19).
 p=F(1,2**14)
 law=mask_law(p,[(4,(0,1,2,3)),(2,(1,2)),(1,(2,)),(1,(3,))])
 minimum=F(1)
 for i in range(4):
  for bits,val in law.items():
   if bits[i]:continue
   up=law[bits[:i]+(1,)+bits[i+1:]]
   minimum=min(minimum,up/(val+up))
 check(minimum>=p/4 and minimum==45* p/(128*(1-p)+45*p),"posterior")
 mult=F(65535,65536)*F(15,16)*F(1,2)
 check(mult/(16383+mult)==F(327675,11452874747) and mult/(16383+mult)>F(1,2**16),"reachable posterior")
 # The cost bounds used in the proof, on a finite grid.
 for k in range(1,65):
  H=[2**(40*t) for t in range(4*k+1)]
  due=[0]*len(H)
  for t,h in enumerate(H):
   for i in range(k.bit_length()):
    a=1<<i
    if t+2*a<len(due):due[t+2*a]+=a*(2**(42*a))*64*h
  check(all(sum(due[:t+1])<h for t,h in enumerate(H)),"clock debt")
 print("minimum posterior",minimum)

def r2(A):
 P={}
 for v in A:
  while v:
   i=v.bit_length()
   if i not in P:
    P[i]=v
    break
   v^=P[i]
 return len(P)

def group_dims(outputs,b):
 # Parity of first bits fixed. Rows in each fiber use the same order
 # as the three input coordinates.
 d=len(outputs)
 M=[r for r in product((0,1),repeat=3*d) if sum(r[::3])%2==b and
    all((sum(r[3*i:3*i+3])>=2)==g for i,g in enumerate(outputs))]
 A=[tuple((a-b)%3 for a,b in zip(v,M[0])) for v in M]
 return r2(sum((int(x!=0)<<i) for i,x in enumerate(v)) for v in A),rank(A)

def shadow():
 for d in range(3,6):
  # Instead of counting Boolean assignments, use the unit differences
  # on the other wires and all even changes on the first wires.
  even=[v for v in product(range(2),repeat=d) if sum(v)%2==0]
  check(rank(even)==d,"ternary span")
  for b in range(2):
   words=[v for v in product(range(2),repeat=d) if sum(v)%2==b]
   for i in range(d):
    check(sum(w[i] for w in words)==2**(d-2),"wire bias")
  if d==3:
   for out in product(range(2),repeat=d):
    for b in range(2):check(group_dims(out,b)==(8,9),"shadow fiber")
 print("shadow dimensions",group_dims((1,0,1),1))

def data_checks():
 E=((0,0,0,1,1),(0,1,1,0,0),(0,1,2,1,2),(1,1,2,2,1),(1,2,1,1,2))
 H=list(pack(E).values())
 item=dict(block=E,quads=H,normal=(1,1,0,0,0),flags=F(1,2**14),
           masks=[(4,(0,1,2,3)),(2,(1,2)),(1,(2,))],fiber=(8,9),
           dims=[rank(compress(m,(1,1,0,0,0))) for m in H],colors=4)
 rules={
  "independence":lambda x:rank(x["block"])==5,
  "cofactors":lambda x:all(not poly(J) for J in combinations(x["block"],4)),
  "quadrics":lambda x:list(pack(x["block"]).values())==x["quads"],
  "restriction":lambda x:[rank(compress(m,x["normal"])) for m in x["quads"]]==x["dims"],
  "signs":lambda x:signfibers(x["block"])==x["colors"],
  "posterior":lambda x:mask_law(x["flags"],x["masks"])==mask_law(item["flags"],item["masks"]),
  "shadow":lambda x:group_dims((1,0,1),1)==x["fiber"]}
 damage={
  "repeat column":("independence",dict(item,block=E[:4]+E[:1])),
  "change last":("cofactors",dict(item,block=E[:4]+((1,0,0,0,0),))),
  "wrong minor":("quadrics",dict(item,quads=H[::-1])),
  "wrong cut":("restriction",dict(item,normal=(1,0,0,0,0))),
  "fiber cap":("signs",dict(item,colors=5)),
  "expose failure":("posterior",dict(item,masks=item["masks"][:-1])),
  "rate":("posterior",dict(item,flags=F(1,2**13))),
  "parity lost":("shadow",dict(item,fiber=(9,9)))}
 return item,rules,damage

if __name__=="__main__":
 deadlines()
 shadow()
 twin()
 check(witness()==24,"five-pair witness")
 cubic()
 small()
 five()
