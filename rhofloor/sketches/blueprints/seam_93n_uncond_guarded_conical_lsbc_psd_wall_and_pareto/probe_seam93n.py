"""Finite checks of the report. No asymptotic assertion relies on finite tests."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from collections import Counter
import ast
from pathlib import Path

counts = Counter()


def check(flag, group):
    if not flag:
        raise ArithmeticError(group)
    counts[group] += 1


def mean(seq):
    seq = list(seq)
    return sum(seq) * F(1, len(seq))


def cube(n):
    return list(product(range(2), repeat=n))


def rank(rows):
    basis = {}
    for row in rows:
        a = list(map(F, row))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in basis:
                basis[i] = [v * F(1, a[i]) for v in a]
                break
            a = [x - a[i]*y for x,y in zip(a,basis[i])]
    return len(basis)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def inner_rows(f,g):
    return [[dot(u,v) for v in g] for u in f]


def lifts():
    m = 4
    ts = cube(m)
    xs = cube(2*m)
    def lift(f):
        return [[f([x[2*i+t[i]] for i in range(m)]) for t in ts] for x in xs]
    for f,d in [(sum,5),(lambda z:sum(z)**2,11),
                (lambda z:z[0]*z[1]*z[2]+z[1]*z[3],10),
                (lambda z:prod(z),16)]:
        check(rank(lift(f)) == d,'rank')
    rows = lift(lambda z:(sum(z)-2)**2)
    check(rank([r[:8] for r in rows]) == 7,'rank')
    check(rank(rows) != 5,'negative')
    # Exchangeable signed evaluation on three signs. Pair correlations -1/2.
    dist = {z:F(2-sum((2*z[i]-1)*(2*z[j]-1)
                      for i,j in combinations(range(3),2)),16) for z in cube(3)}
    check(sum(dist.values()) == 1 and min(dist.values()) < 0,'color')
    def ss(z):
        return (2*sum(z)-3)**2
    check(sum(p*(ss(z)-1) for z,p in dist.items()) == -1,'color')
    for ij in combinations(range(3),2):
        for a in cube(2):
            check(sum(p for z,p in dist.items() if tuple(z[i] for i in ij)==a)>=0,'color')
    # The missing edge obstructs midpoint detection on a path.
    check(all(sum(dist[z] for z in dist if z[0]==a and z[1]==b)==
              sum(dist[z] for z in dist if z[2]==a and z[1]==b)
              for a,b in cube(2)),'color')
    # A non-symmetric local law cannot in general be copied by color.
    for z in cube(3):
        if z[0] != z[2]:
            check((z[0],z[1],z[0]) != z,'negative')
    law = [F(1,7),F(2,7),F(3,7),F(1,7)]
    colors = [0,1,0,1]
    for i,j in [(0,1),(1,2),(2,3)]:
        check(sum(p*z[colors[i]]*z[colors[j]] for p,z in zip(law,cube(2)))==law[-1],'color')
    # Fiber moments and rank-one concentration.
    for t in ts:
        c = Counter()
        for x in xs:
            z = tuple(x[2*i+t[i]] for i in range(m))
            if x[::2]==x[1::2]:
                c[z] += 2**m*(sum(z)-2)**2
        check(all(c[z]==16*(sum(z)-2)**2 for z in ts),'fiber')
    check(mean((sum(z)-2)**4 for z in ts)==F(5,2),'fiber')
    check(mean((16*r[0])**2 if x[::2]==x[1::2] else 0
               for r,x in zip(rows,xs))==40,'negative')
    # Rational one-factor kernel, address permutation invariance.
    g = [[F(3,2)**(2*x[j]-sum(x)) for j in range(2)] for x in cube(2)]
    c = [[mean(row)]*2 for row in g]
    r = [[a-b for a,b in zip(u,v)] for u,v in zip(g,c)]
    for l,h in [(c,r),(list(zip(*c)),list(zip(*r)))]:
        check(all(not any(row) for row in inner_rows(l,h)),'fiber')
    check(dot(list(zip(*c))[0], (1,)+list(zip(*r))[0][1:]) != 0,'negative')
    # Affine lower envelope and matching ranks on K6.
    for slope in product(range(-2,3),repeat=3):
        shift = sum(max(0,-a) for a in slope)
        for z in cube(3):
            check(dot(slope,z)+shift==sum(abs(a)*(b if a>=0 else 1-b)
                                          for a,b in zip(slope,z)),'affine')
    edges = list(combinations(range(6),2))
    match = [p for p in combinations(edges,3) if len(set(sum(p,())))==6]
    slacks = [[sum(x[i]^x[j] for i,j in p)-1 for p in match]
              for x in cube(6) if sum(x)%2]
    check(rank(slacks)==10 and set(sum(slacks,[]))=={0,2},'matching')
    check(all(v*v==2*v for v in sum(slacks,[])),'matching')
    even = (1,1,0,0,0,0)
    check(min(sum(even[i]^even[j] for i,j in p)-1 for p in match)<0,'negative')
    # Fourth-power trigonometric convolution coefficients.
    for k in range(2,12):
        coeff = Counter(i+j for i,j in product(range(k),repeat=2))
        check(sum(i*i for i in coeff.values()) == (2*k**3+k)//3,'matching')


def merge():
    # Adjacent hidden pair estimate on all three-bit Boolean functions.
    bits = cube(3)
    for f in cube(8):
        means = [[mean(v for x,v in zip(bits,f) if x[i]==a)
                  for a in range(2)] for i in range(3)]
        check(sum((a-b)**2 for a,b in means)<=4*mean(v*v for v in f),'decoy')
    check(3>4*F(1,2),'negative') # revealing the same bit three times
    # Positive box recursion, explicit minimizer over a square.
    for u,v in product(range(-6,7),repeat=2):
        if u+v!=1 or min(u,v)>=0:
            continue
        h = [int(a<0) for a in (u,v)]
        j = [F(3*a,4)+F(1,8) for a in h]
        hp = [4*(a-b)+F(1,2) for a,b in zip(h,j)]
        check(all(0<=a<=1 for a in hp) and dot(j,(u,v))<=-F(1,4),'net')
    check(dot([0,1],[2,-1])<0 and dot([1,1],[2,-1])>0,'negative')
    # Frobenius square-root inequality on noncommuting PSD squares.
    def gram(a):
        return inner_rows(a,a)
    def sub(a,b):
        return [[x-y for x,y in zip(u,v)] for u,v in zip(a,b)]
    def sq(a):
        return sum(dot(x,x) for x in a)
    mats = [[[a,b],[b,c]] for a,b,c in product(range(4),repeat=3) if a*c>=b*b]
    for a,b in product(mats,repeat=2):
        check(sq(gram(sub(a,b)))<=sq(sub(gram(a),gram(b))),'merge')
    check(sq(gram([[2]]))>sq(sub(gram([[1]]),gram([[-1]]))),'negative')
    for d in [0,1]:
        a,b = mats[7],mats[-1]
        stack = a+[[3*x for x in row] for row in sub(b,a)]
        p = [[1,0,F(d,3),0],[0,1,0,F(d,3)]]
        check(gram(inner_rows(p,list(zip(*stack))))==gram([a,b][d]),'merge')


def three_lines():
    # Plane of order two. U is a bit array, V its random pointed bit.
    data = []
    for u,i in product(cube(4),range(4)):
        lines = []
        for j in (1,2,3):
            pair = tuple(sorted([i,i^j]))
            lines.append((pair,tuple(u[k] for k in pair)))
        data.append((u,(i,u[i]),*lines))
    def cond(keys,fun):
        sums = Counter()
        sizes = Counter()
        for row in data:
            key = tuple(row[i] for i in keys)
            sums[key] += fun(row)
            sizes[key] += 1
        return {k:v*F(1,sizes[k]) for k,v in sums.items()}
    def indep(given,idx):
        pairs = Counter(tuple(row[i] for i in (given,)+idx) for row in data)
        marg = [Counter((row[given],row[i]) for row in data) for i in idx]
        total = Counter(row[given] for row in data)
        return all(n*total[k[0]]**(len(idx)-1)==prod(c[k[0],x] for c,x in zip(marg,k[1:]))
                   for k,n in pairs.items())
    check(indep(1,(2,3,4)),'lines')
    check(not indep(0,(2,3,4)),'negative')
    for i,j in combinations((2,3,4),2):
        check(indep(0,(i,j)),'lines')
    def a(row):
        return F(1+sum(row[0]),5)
    def b(row):
        return F(1+sum(row[1]),5)
    ac,bc = [],[]
    for i in (2,3,4):
        check(indep(i,(0,1)),'lines')
        ac.append(cond([i],a))
        bc.append(cond([i],b))
    seven = []
    for row in data:
        x,y = a(row),b(row)
        p,q = [[d[z,] for d,z in zip(arr,row[2:])] for arr in (ac,bc)]
        terms = [x*y*F(1,s*t) for s,t in zip(p,q)]
        terms.append(y**3*prod(p))
        terms.extend(x**2*s*t for s,t in combinations(q,2))
        check(prod(terms[:4])**2*prod(terms[4:])==(x*y)**12,'lines')
        seven.append(terms)
    check(all(mean(t)<=1 for t in zip(*seven)),'lines')
    # Conditional one-factor split for the same arrays.
    for row in data:
        u,i = row[:2]
        for j in (2,3,4):
            for k in row[j][0]:
                check(u[k]==row[j][1][row[j][0].index(k)],'cell')


def cells():
    # Verify independent marks and uniform cells for L=2.
    xs = cube(4)
    ys = list(product(range(2),repeat=3))
    for s in range(2):
        cols,rows = Counter(),Counter()
        for p,r,sigma in product(cube(2),cube(2),range(2)):
            cell = [x for x in xs if all(x[2*i+p[i]]==r[i]^sigma for i in range(2))]
            rc = [(l,p[l],r[l]^s) for l in range(2)]
            cols.update(cell)
            rows.update(rc)
            check(all((x[2*l+j]^b)==(s^sigma) for x in cell for l,j,b in rc),'cell')
        check(set(cols)==set(xs) and len(set(cols.values()))==1,'cell')
        check(set(rows)==set(ys) and len(set(rows.values()))==1,'cell')
    check(any((x[0]^1)!=0 for x in xs if not x[0]),'negative')
    # Exact small-set second moment with noise parameter squared 1/2.
    for h in [[int(x==z) for x in xs] for z in xs]+[[x[0]^x[1] for x in xs]]:
        means = []
        for p,r in product(cube(2),repeat=2):
            means.append(mean(a for a,x in zip(h,xs)
                              if all(x[2*i+p[i]]==r[i] for i in range(2))))
        second = mean(a*a for a in means)
        series = sum(F(1,2**sum(u))*mean(v*(-1)**dot(x,u) for x,v in zip(xs,h))**2
                     for u in xs)
        check(second<=series and series**3<=mean(h)**4,'slices')
    # Common weight on actual cells using one marked entry among four.
    family = [[i for i,x in enumerate(xs) if x[j]==b] for j,b in ys_as_pairs()]
    tests = [[1+80*int(i==k) for i in range(16)] for k in (0,15)]
    tests.append([0]*16)
    scale = 4
    def load_factor(w):
        factors = [F(0)]*16
        for f in tests:
            for cell in family:
                z = mean(f[i]*w[i] for i in cell)
                if z:
                    for i in cell:
                        factors[i]+=F(f[i],scale*4*z)
        return factors
    w = [F(1)]*16
    check(max(load_factor(w))>1,'negative')
    for step in range(5):
        old = load_factor(w)
        v = [F(1,max(1,a)) for a in old]
        new = load_factor(v)
        check(all(a<=b for a,b in zip(v,w)),'scale')
        check(all(a<=b for a,b in zip(old,new)),'scale')
        check(all(a==1 or a*b>=1 for a,b in zip(v,new)),'scale')
        check(mean(a*b for a,b in zip(v,new))==F(2,scale),'scale')
        check(sum(a<1 for a in v)*scale<=16*len(tests),'scale')
        w = v
    # Incorrect trial weight, followed by exact bisection of the load condition.
    trial = [F(7,27) if i in (0,15) else F(1) for i in range(16)]
    # For target at 0, other target is absent in every incident cell.
    # Combined load w * 2 * (81/(7+81w)+1/(7+w)).
    check(trial[0]*load_factor(trial)[0]>1,'negative')
    lo,hi = F(0),F(1)
    for _ in range(16):
        mid = (lo+hi)*F(1,2)
        if 2*mid*(F(81,7+81*mid)+F(1,7+mid))>1:
            hi = mid
        else:
            lo = mid
    for target in [lo,hi]:
        v = [target if i in (0,15) else F(1) for i in range(16)]
        coeff = load_factor(v)
        check((coeff[0]*target<=1)==(target==lo),'scale')
        check(max(coeff[1:15])<=1,'scale')
        for f in tests[:2]:
            for cell in family:
                vals = sorted((v[i]*f[i] for i in cell),reverse=True)
                for j in range(1,9):
                    check(sum(vals[:j])**12<=scale**24*F(j,8)*sum(vals)**12,'flat')
    # Prefix removal thresholds and ties.
    scores = [i//3 for i in range(16)]
    vals = [F(1,768**sum(t<b for t in scores)) for b in scores]
    for cell in family:
        m = mean(vals[i] for i in cell)
        selected = {i for i in cell if vals[i]>=F(m,32)}
        check(selected and sum(vals[i] for i in selected)>=4*m,'prefix')
        for i in cell:
            check(all(scores[j]<=scores[i] for j in selected),'prefix')
    # A slowly decaying score need not isolate the first prefix.
    weak = [F(1,2**i) for i in range(8)]
    check(weak[1]>mean(weak)*F(1,32),'negative')


def ys_as_pairs():
    return product(range(4),range(2))


def split(values):
    if len(values)==1:
        return {():values[0]}
    left,right = values[::2],values[1::2]
    both = [min(x,y) for x,y in zip(left,right)]
    parts = [both,[x-y for x,y in zip(left,both)],[x-y for x,y in zip(right,both)]]
    return {key+(i-1,):v for i,p in enumerate(parts) for key,v in split(p).items() if v}


def eval_j(j,x,k):
    return sum(v for t,v in j.items() if len(t)-t.count(-1)<=k
               and all(b<0 or b==a for a,b in zip(x,t)))


def juntas():
    for f in cube(8):
        j = split(f)
        for i,x in enumerate(cube(3)):
            check(eval_j(j,x,3)==f[i] and 0<=eval_j(j,x,1)<=f[i],'junta')
    check(eval_j(split([0]*7+[1]),(1,1,1),2)==0,'negative')
    for a,b in product(range(1,5),repeat=2):
        f = [a*x+b*y+1 for x,y,z in cube(3)]
        check(all(eval_j(split(f),x,1)==v for x,v in zip(cube(3),f)),'junta')
    # Quantile mass, signed cross bound and arbitrary center decomposition.
    for t in (F(1,8),F(1,2),F(3,4)):
        points = [0,t,1]
        for mass in [F(1,100),F(1,4)]:
            wt = [(1-mass)*F(1,2),mass,(1-mass)*F(1,2)]
            u = dot(wt,[x*x for x in points])
            v = dot(wt,[(x-1)**2 for x in points])
            g = mass*t*(1-t)
            check(g*g<=mass*min(u,v)<=4*mass*u*v,'square')
            check(dot(wt,[(x-t)**2 for x in points])==
                  (1-t)**2*u+t*t*v-2*(1-t)*t*g,'square')
    # Concentrating everything in the open slice destroys small-mass control.
    half = F(1,2)
    check((half*(1-half))**2>F(1,100)*half**2,'negative')
    # Square-root junta product and consistent intersection estimate.
    for a,b in product(range(1,4),repeat=2):
        j = [a*a*x + b*b*y for x,y in cube(2)]
        jp = [b*b*(1-x)+a*a*y for x,y in cube(2)]
        star = [(a*x+b*y)*(b*(1-x)+a*y) for x,y in cube(2)]
        check(all(w*w>=u*v for w,u,v in zip(star,j,jp)),'square')
        check(mean(star)**2<=4*mean(j)*mean(jp),'square')
    for a in range(-2,4):
        atom = [a,a+1,a+4]
        cols = [a-3,a-1]
        gap = min(atom)-max(cols)
        u = min(atom)-F(gap,2)
        for x,y in product(atom,cols):
            check(y-x==u-x-max(0,u-y) and u-x<0,'shift')
        check(min(atom)-atom[0]==0,'negative')
        for b in range(a+4,a+8):
            for x in atom:
                check(max(0,b-max(atom))+max(atom)-x==b-x>=0,'mask')
        check(any((a+1>=x)!=(a+1>=a) for x in atom),'negative')


def correction():
    n = 5
    x = cube(n)
    chi = [(-1)**sum(t) for t in x]
    D = [1+(-1)**t[0]+v for t,v in zip(x,chi)]
    unsafe = [t[0] for t in x]
    # The unsafe part has high Fourier support even though masking leaks.
    for u in x:
        if sum(u)<=3:
            check(sum((-1)**dot(t,u)*d*b for t,d,b in zip(x,D,unsafe))==0,'selector')
    # Remove one unsafe point to force a nontrivial correction.
    good = [int(t!=(1,0,0,0,0)) for t in x]
    basis = []
    def residual(vec):
        for w in basis:
            c = F(dot(w,vec),dot(w,w))
            vec = [a-c*b for a,b in zip(vec,w)]
        return vec
    for u in x:
        if sum(u)<=2:
            vec = residual([g*(-1)**dot(t,u) for g,t in zip(good,x)])
            if any(vec):
                basis.append(vec)
    res = residual(chi)
    check(len(basis)==16 and all(dot(w,res)==0 for w in basis),'selector')
    gamma = [g*v*a for g,v,a in zip(good,chi,res)]
    check(sum(a*d*b for a,d,b in zip(good,D,unsafe))!=0,'negative')
    check(sum(a*d*b for a,d,b in zip(gamma,D,unsafe))==0,'selector')
    check(sum(a*d for a,d in zip(gamma,D))>0,'selector')
    check(residual(basis[0])==[0]*len(x),'selector')
    # Verify toggle marginals by enumeration on a five-cycle.
    sols = {}
    for u in range(n):
        sols[u] = [t for t in x if all((t[i-1]^t[i])==((i==0)^(i==u))
                                       for i in range(n))]
    for i in range(n):
        star = [(i-1)%n,i]
        laws = [Counter((t[star[0]],t[star[1]]) for t in sols[u])
                for u in range(n) if u!=i]
        check(all(l==laws[0] for l in laws),'safe')
        check(all((a^b)==(i==0) for a,b in laws[0]),'safe')
        check(any((t[star[0]]^t[star[1]])!=(i==0) for t in sols[i]),'negative')


def ties():
    offsets = [(0,0,0),(0,1,-1),(2,0,-1),(1,1,0)]
    full,naive = {},{}
    for x in product(range(6),repeat=3):
        cost = [tuple(a+b for a,b in zip(x,u)) for u in offsets]
        sets = tuple(tuple(i for i,v in enumerate(w) if v==min(w)) for w in cost)
        components = list(range(3))
        inc = [0]*len(sets)
        total = [0]*3
        for s in sets:
            total[s[0]]+=1
        naive.setdefault(tuple(total),set()).add(sets)
        for j,s in enumerate(sets):
            for i in s[1:]:
                a,b = components[s[0]],components[i]
                if a!=b:
                    components = [a if v==b else v for v in components]
                    total[i]+=1
                    inc[j]+=1
        key = tuple(inc),tuple(total)
        check(full.setdefault(key,sets)==sets and sum(inc)<=2,'ties')
    check(any(len(v)>1 for v in naive.values()),'negative')
    check(len(full)<=comb(6,2)*comb(8,2),'ties')


def pareto():
    for n in range(2,18):
        pivot = n//2
        for l in range(pivot+1):
            for r in range(pivot,n):
                for j in range(n):
                    check((l<=j<=r)==((j<=pivot and j>=l) or
                                       (j>pivot and j<=r)),'slab')
        for i in range(n):
            check([j for j in range(n) if j<i+1 and -j<1-i]==[i],'menu')
        for cap in range(1,n+1):
            groups = [range(i,min(n,i+cap)) for i in range(0,n,cap)]
            check((len(groups)-1)*cap<n<=len(groups)*cap,'menu')
            check(all(max(F(int(i in g),len(g)) for g in groups)>=F(1,cap)
                      for i in range(n)),'menu')
            if cap<n:
                check(F(1,n)<F(1,cap),'negative')
    # One array on each of two edges. Two packed bits per edge.
    for mask in cube(2):
        for j,k in product(range(4),repeat=2):
            labels = [x[:2]+x[4:6] for x in cube(8)
                      if x[j]==mask[0] and x[4+k]==mask[1]]
            freq = Counter(labels)
            check(len(freq)>=4 and len(set(freq.values()))==1,'menu')
            for removed in range(5):
                left = set(labels[removed:])-set(cube(4)[:2])
                check(len(left)>=(1-F(removed,len(labels)))*4-2,'menu')


def audit():
    p = Path(__file__)
    src = p.read_bytes()
    nodes = list(ast.walk(ast.parse(src)))
    rep = p.with_name('SEAM_REPORT.md')
    check(len(src)<=20000 and (not rep.exists() or rep.stat().st_size<=30000),'budget')
    check(not any(isinstance(n,(ast.Assert,ast.Div)) or
                  (isinstance(n,ast.Constant) and type(n.value).__name__=='float') or
                  (isinstance(n,ast.Call) and (getattr(n.func,'id','')=='float' or getattr(n.func,'attr','')=='float'))
                  for n in nodes),'audit')


def data_checks():
    w = dict(rk=rank([[1, 0], [0, 1]]), m=mean([1, 3]), dp=dot((1, 1), (1, -1)))
    obs = {
        "rk": lambda x: x["rk"] == 2,
        "mn": lambda x: x["m"] == 2,
        "dp": lambda x: x["dp"] == 0,
    }
    dmg = {
        "bad_rk": ("rk", dict(w, rk=1)),
        "bad_mn": ("mn", dict(w, m=1)),
        "bad_dp": ("dp", dict(w, dp=1)),
    }
    return w, obs, dmg


if __name__=='__main__':
    for test in [audit,lifts,merge,three_lines,cells,juntas,correction,ties,pareto]:
        test()
    for group,num in sorted(counts.items()):
        print(group,num)
    print('PASS',sum(counts.values()))

