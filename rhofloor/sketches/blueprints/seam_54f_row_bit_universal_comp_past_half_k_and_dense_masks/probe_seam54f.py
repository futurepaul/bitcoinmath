#!/usr/bin/env python3
"""Seam 54F. Exact finite checks with full-trace fault replay."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod


def require(test, why):
    if not test:
        raise RuntimeError(why)


def bit(x, i):
    return (x >> i) & 1


def sign(x, i):
    return 1 - 2*bit(x, i)


def mean(data):
    data = list(data)
    return F(sum(data), len(data))


def floor_ok(q, n, d):
    return d > 0 and q*d <= n < (q+1)*d


def lp(rows, point, prices):
    def dot(x, y):
        return sum(a*b for a,b in zip(x,y,strict=True))
    return (len(rows) == len(prices) and min(prices) >= 0
            and all(dot(row[:-1], point) <= row[-1] for row in rows)
            and tuple(dot(col,prices) for col in zip(*rows,strict=True))
            == (1,) + (0,)*(len(point)-1) + (point[0],))


def walls(fault, check):
    tables = [g for g in range(256) if g.bit_count() == 4]
    variances = []
    for mask in range(8):
        cell = [x for x in range(8) if not x & mask]
        v = mean(mean(sign(g,x) for x in cell)**2 for g in tables)
        variances.append(v == F((1 << mask.bit_count())-1, 8 if fault == 'iid' else 7))
    check('A1', all(variances))
    # Read the high bit. Three positive signs below, one above.
    family = [g for g in tables if (g & 15).bit_count() == 1]
    biases = [[mean(sign(g,x) for x in range(4*i,4*i+4)) for i in range(2)]
              for g in family]
    check('A2', len(family) == 16 and all(pair == [F(1,2),F(1 if fault == 'flip' else -1,2)]
                                          for pair in biases))
    squares = [mean(prod(1+pair[i] for i in y) for pair in biases)**2
               for y in product(range(2),repeat=5)]
    check('A3', mean(squares) == (1+F(1,16 if fault == 'discount' else 4))**5)
    # Four fixed signs and four free balanced signs.
    pinned = [g for g in tables if g & 15 == 3]
    overlap = [1-F((g ^ h).bit_count(),4) for g,h in product(pinned,repeat=2)]
    z2 = mean(mean(prod(1+sign(g,x) for x in xs) for g in pinned)**2
              for xs in product(range(8),repeat=3))
    check('A4', mean(overlap) == F(1,2) and z2 == mean((1+v)**(2 if fault == 'power' else 3)
                                                       for v in overlap))
    # Exact cross-collision decoder for two samples per side from a four-word fiber.
    counts = [sum(bool(set(x[:2]) & {a+offset for a in x[2:]})
                  for x in product(range(4),repeat=4)) for offset in (0,4)]
    check('A5', counts == [0 if fault == 'invert' else 172,0])
    rates = []
    for k in (256,400,625):
        s = 1 << (3*k//4)
        b = s
        r = s//k
        t = r//(2*k)
        # At most k comparisons of blocks, each with expected collision count 2t^2/N.
        rates.append(k*r <= s and (2*t*t if fault != 'short' else t) > 2*k*(1 << k)
                     and b*r > k**3*(1 << k))
    check('A6', all(rates))
    half = F(1,2)
    check('A7', lp([(1,-1,0,0),(0,1,-1,0),(0,1,1,1)],
                   (half,)*3,(1,half,0 if fault == 'price' else half)))
    return len(tables), str(z2), counts


def project(values, masks):
    def chi(x, u):
        return 1-2*((x & u).bit_count() % 2)
    coeff = {u:mean(v*chi(x,u) for x,v in enumerate(values)) for u in masks}
    return [sum(v*chi(x,u) for u,v in coeff.items()) for x in range(len(values))]


def tilt(fault, check):
    g = [sign(856,x) for x in range(16)]
    masks = [0,1,2,4,8]
    h = project(g,masks)
    residual = [x-y for x,y in zip(g,h)]
    check('B1', max(map(abs,h)) == F(14,16) and project(residual,masks) ==
          [int(fault == 'orthogonal')]*16)
    delta = mean(z*z for z in h)
    weights = [1-x*y for x,y in zip(g,h)]
    check('B2', min(weights)>0 and mean(weights) == 1-(0 if fault == 'normalizer' else delta))
    laws = [[(1+c*v)*(w if fault != 'uniform' else 1)/(1-delta)
             for v,w in zip(g,weights)] for c in (-1,1)]
    check('B3', all(mean(row) == 1 and all((z>0)==(v==c) for z,v in zip(row,g))
                    for row,c in zip(laws,(-1,1))))
    eq = []
    for mask in range(16):
        eq.append(all(sum((laws[0][x]-laws[1][x]) for x in range(16) if x & mask == y)==0
                      for y in range(16)))
    check('B4', [i for i,b in enumerate(eq) if b] == masks + ([15] if fault == 'full' else []))
    # A different, non-symmetric dictionary of projections, allowed separately on one row.
    shapes = [3,8]
    basis = [u for u in range(16) if any(u & m == u for m in shapes)]
    r = [v-z for v,z in zip(g,project(g,basis))]
    check('B5', len(basis)==5 and all(sum(r[x] for x in range(16) if x & m == y)==0
                                       for m in shapes+([15] if fault == 'joint' else [])
                                       for y in range(16)))
    # Rank and union exponents for k-40 bits with 32 admissible shapes at k=256.
    k, a, w = 256,32,216
    rank = a << w
    check('B6', 2*rank*(k*a+k+3) < (1 << (k-1 if fault != 'rank' else w)))
    # Full observations of opposite fibers cannot have equal distributions.
    check('B7', sum(abs(x-y) for x,y in zip(*laws)) == (16 if fault == 'tv' else 32))
    return str(delta), [i for i,b in enumerate(eq) if b], len(basis)


def mixture(fault, check):
    # One table for the entire matrix, with table-dependent label choice.
    tables = [g for g in range(16) if 0 < g.bit_count() < 4]
    def label(g):
        return sign(g,0), sign(g,1)
    def density(g,x,c):
        return F(1+c*sign(g,x),1+c*mean(sign(g,j) for j in range(4)))
    rows = [[prod(density(g,x,c) for x,c in zip(xs,label(g)))
             for xs in product(range(4),repeat=2)] for g in tables]
    check('C1', all(mean(row)==(2 if fault == 'balance' else 1) for row in rows))
    z2 = mean(mean(col)**2 for col in zip(*rows))
    pair = mean(prod(mean(density(g,x,a)*density(h,x,b) for x in range(4))
                     for a,b in zip(label(g),label(h if fault != 'shared' else g)))
                for g,h in product(tables,repeat=2))
    check('C2', z2 == pair and z2 > 1)
    # Heavy, medium and perfectly hidden dimensions on a single common table.
    g = [sign(856,x) for x in range(16)]
    h = project(g,[0,1,2,4,8])
    nu = [1-x*y for x,y in zip(g,h)]
    nu = [v/mean(nu) for v in nu]
    def marginal(law,mask):
        return [mean(law[x] for x in range(16) if x & mask == y)
                for y in range(mask+1)]
    actual, base = [], []
    for c in (-1,1):
        raw = [1+c*v for v in g]
        tilted = [v*w for v,w in zip(raw,nu)]
        reference = [z/mean(raw) for z in raw]
        actual.append([tilted,marginal(tilted,3),marginal(tilted,1)])
        base.append([reference,marginal(nu,3),marginal(nu,1)])
    check('C3', all(a[-1] == b[-1] and a[1] != b[1] for a,b in zip(actual,base))
          and actual[0][0] != (actual[0][0] if fault == 'erase' else actual[1][0]))
    masses, ratios, second = [], [], []
    inclusion = True
    for z in product(range(2),repeat=3):
        norm = F(0)
        entries = [F(0)]*4
        costs = [F(0)]*4
        for x,y,u in product(range(16),range(4),range(2)):
            cell = (x ^ y ^ (u << 1)) & 3
            val = prod(actual[b][i][v] for i,(b,v) in enumerate(zip(z,(x,y,u))))
            ref = prod(base[b][i][v] for i,(b,v) in enumerate(zip(z,(x,y,u))))
            if ref:
                norm += val*val/(128*ref)
            else:
                inclusion &= not val
            entries[cell] += val/128
            costs[cell] += ref/128
        second.append(norm)
        masses.append(entries)
        ratios.append(costs)
    ka,kb = (sum(map(max,zip(*mat))) for mat in (masses,ratios))
    check('C4', inclusion and all(sum(x)==1 for x in masses+ratios) and
          ka**2 <= max(second)*kb*(0 if fault == 'holder' else 4))
    gains, margins, floors, tests = [], [], [], []
    for k,t,e in ((900,90,300),(1600,160,600)):
        n,p,H = 1 << k,isqrt(k),1 << e
        J = (1 << p)-p-1
        R = n//(J*H)
        s = R//((255 if fault == 'cut' else 256)*k)
        ell = 1 << (4*s).bit_length()
        rank = sum(comb(k,i) for i in range(t+1))
        medium = (1 << (k//3))*(1 << (k//2))
        floors.append(floor_ok(R,n,J*H) and floor_ok(s,R,256*k) and
                      ell//2 < 4*s+1 <= ell and 128*k*s <= R)
        margins.append(576*p*p*H*H*k <= n and (J*H)**2 <= n and J*H*R <= n
                       and 1024*p*p*k*(H*rank+(n if fault == 'overload' else medium)) <= n)
        gain = (509 if k == 900 else 888) + int(fault == 'extra_bit')
        def pays(j):
            return s**p >= (48 << j)**p*256*ell**2
        tests.append(pays(gain) and not pays(gain+1))
        gains.append(gain)
    check('C5', all(floors))
    check('C6', all(margins))
    check('C7', all(tests))
    rates = []
    for beta,rho in [(0,0),(F(1,3),F(3,5)),(F(2,5),F(1,2)),(F(1,2),0)]:
        rows = [(1,-1,0,0),(0,1,-1,0),(0,0,1,1-beta),(0,0,0,1-rho-beta),(0,0,0,1-2*beta)]
        rates.append(lp(rows,(1-beta,)*3,(1,1,int(fault != 'deficiency'),0,0)))
    for a in (F(1,4),F(3,5),1):
        rates.append(lp([(1,-1,0),(0,1,1-a)],(1-a,)*2,(1,1)))
    check('C8', all(rates))
    return str(z2), str(ka), str(kb), gains


def detector(fault, check):
    # Integrate each directional difference by its exact Bernstein weights.
    # Two opposite endpoints on an h-cube, arbitrary values everywhere else.
    scores, totals, cases = [], [], 0
    for h in range(1,4):
        n = 1 << h
        for body in range(1 << (n-2)):
            f = (body << 1) | (1 << (n-1))
            parts = []
            for j in range(h):
                part = sum(F(bit(f,x | (1 << j))-bit(f,x),
                             h*comb(h-1,x.bit_count())) for x in range(n) if not bit(x,j))
                parts.append(part)
            scores.append(max(parts)*h >= (2 if fault == 'large' else 1))
            totals.append(sum(parts[int(fault == 'drop'):]) == 1)
            cases += 1
    check('D1', all(totals))
    check('D2', all(scores))
    # Uniform independent orientation of outsiders kills their drift in the mean.
    t = F(2,7)
    def mass(y):
        return t**y.bit_count()*(1-t)**(3-y.bit_count())
    avg = [mean(mass(x ^ a) for a in range(4 if fault == 'partial' else 8)) for x in range(8)]
    check('D3', avg == [F(1,8)]*8)
    # Unique sensitive witnesses may be absent on the entire fiber.
    maj = [int(x.bit_count() >= 2) for x in range(8)]
    fiber = (0,7)
    check('D4', all(maj[x] == maj[x ^ (1 << j)] for x in fiber for j in range(3))
          and maj[0] != maj[0 if fault == 'diagonal' else 7])
    # Exhaust the conflicts of all opposite monochromatic subcubes in dimension 3.
    parts = [(m,x,[z for z in range(8) if (x ^ z) & m == 0])
             for m in range(8) for x in range(8) if not x & ~m]
    pairs, found = 0,0
    for f in range(256):
        certs = [(m,x,bit(f,x)) for m,x,xs in parts if all(bit(f,y)==bit(f,x) for y in xs)]
        support = sum(1 << j for j in range(3)
                      if any(bit(f,x)!=bit(f,x ^ (1 << j)) for x in range(8)))
        for m,x,v in certs:
            for n,y,w in certs:
                if v >= w:
                    continue
                pairs += 1
                conflict = m & n & (x ^ y)
                found += bool(conflict & (0 if fault == 'none' else support))
    check('D5', pairs == found and pairs > 1000)
    orient, cheb = [], []
    for d in range(1,33):
        for j in range(1,d+1):
            orient.append(F(3,8)**(2*d-2*j)*F(1,9 if fault == 'orientation' else 8)**j
                          >= F(1,8**d))
        batch = (4096 if fault == 'variance' else 8192)*d*d
        cheb.append(F((32*d)**2,batch) <= F(1,8))
    check('D6', all(orient))
    check('D7', all(cheb))
    risks = []
    for k in range(1,24):
        m = 4*k+1
        risk = sum(comb(m,i)*7**(m-i) for i in range(m//2+1,m+1))
        risks.append(risk*(1 << ((5 if fault == 'union' else 2)*k)) <= 8**m)
    check('D8', all(risks))
    # Equality in Bessel on a one-coordinate centered test at t=1/2.
    gram = [[mean(sign(x,i)*sign(x,j) for x in range(16)) for j in range(4)]
            for i in range(4)]
    check('D9', gram == [[int(i == (j ^ int(fault == 'gram'))) for j in range(4)]
                          for i in range(4)])
    return cases, pairs, str(max(avg))


def repair(fault, check):
    # Two copies of one address-dependent mask, using disjoint leaf occurrences.
    def mask(x,p):
        return ((p & (15 if x else 7)).bit_count() % 2) ^ x
    fibers = {}
    for p in range(16):
        key = tuple(mask(x,p) for x in range(1 if fault == 'one_query' else 2))
        fibers.setdefault(key,[]).append(p)
    family = max(fibers.values(),key=len)
    check('E1', len(fibers) == 4 and len(family)==4)
    v = family[0]
    check('E2', all(mask(x,p) == mask(x ^ int(fault == 'lose_x'),v)
                    for p,x in product(family,range(2))))
    ports = [(copy,j) for copy in range(2) for j in range(4)]
    booked = ports + (ports[:4] if fault == 'nested' else [])
    check('E3', len(booked)==len(set(booked))==8 and len(booked)//2==4)
    # A singleton conflict need not be witnessed by an edge internal to F.
    check('E4', all((p ^ (1 << j)) not in family for p,j in product(family,range(4)))
          and len({bit(p,0 if fault != 'frozen' else 3) for p in family}) == 2)
    # Linear forms on three message bits. Three disjoint repairs by pairs per bit.
    hist = [0]*4
    for order in permutations(range(1,8)):
        prefix = set()
        forced = 0
        for c in order:
            helpers = [(x,c ^ x) for x in range(1,8) if 0 < x < (c ^ x)]
            forced += any(x in prefix and y in prefix for x,y in helpers)
            prefix.add(c)
        hist[forced-1] += 1
    check('E5', hist == [0,0,1008,4032] and sum((i+1)*v for i,v in enumerate(hist))
          <= (3 if fault == 'redundancy' else 4)*factorial(7))
    # Conditional on the rank of the target in [0,1], integrate the union exactly.
    law = sum(F((-1)**(j+1)*comb(3,j),2*j+1) for j in range(1,4))
    check('E6', law == (1-F(2,3)**3 if fault == 'independent' else F(19,35)) and
          7*law == mean([i+1 for i,v in enumerate(hist) for _ in range(v)]))
    # Relative forcing by keeping only certificate positions in a transversal.
    traces = []
    for f in range(16):
        # On four words 000, 011, 101, 110 use their whole assignments as certificates.
        cube = [0,3,5,6]
        conflicts = [x ^ y for i,x in enumerate(cube) for j,y in enumerate(cube)
                     if bit(f,i) != bit(f,j)]
        for mask_bits in range(8):
            if all(c & mask_bits for c in conflicts):
                seen = 0 if fault == 'forget' else mask_bits
                traces.append(all(bit(f,i)==bit(f,j) for i,x in enumerate(cube)
                                  for j,y in enumerate(cube) if not (x ^ y) & seen))
    check('E7', all(traces) and len(traces)>64)
    return len(family),hist,str(law),len(traces)


def cut_checks(fault, check):
    # Prefix tree cut with light fringes. Return total and number of pieces.
    def cut(tree,cap):
        costs = {}
        def weight(t,path):
            if isinstance(t,int):
                v = t
            else:
                v = sum(weight(child,path+(i,)) for i,child in enumerate(t))
            costs[path] = v
            return v
        total = weight(tree,())
        seen = []
        def emit(paths):
            batch = set(paths)
            seen.extend(batch)
            holes = [p+(i,) for p in batch for i in range(2)
                     if p+(i,) in costs and p+(i,) not in batch]
            roots = [p for p in batch if not p or p[:-1] not in batch]
            burden = sum(costs[p] for p in batch if p+(0,) not in costs)
            return len(holes)<=2 and len(roots)==1 and burden<=cap
        def subtree(p):
            return [v for v in costs if v[:len(p)]==p]
        def groups(p):
            acc,load = [],0
            while True:
                children = [p+(0,),p+(1,)]
                heavy = [a for a in children if costs[a]>cap]
                if len(heavy)!=1:
                    if acc:
                        yield emit(acc)
                    yield emit([p])
                    for child in children:
                        if child in heavy:
                            yield from groups(child)
                        else:
                            yield emit(subtree(child))
                    break
                light = next(c for c in children if c not in heavy)
                if load+costs[light]>cap:
                    yield emit(acc)
                    acc,load = [],0
                acc.extend([p]+subtree(light))
                load += costs[light]
                p = heavy[0]
        pieces = list(groups(())) if total>cap else [emit(subtree(()))]
        return (all(pieces) and sorted(seen)==sorted(costs) and
                (total<=cap or len(pieces)*cap<=(1 if fault=='cut_factor' else 12)*total))
    combs, balanced = [],[]
    for a,b,c in product(range(1,5),repeat=3):
        t = 0
        for v in (0,a,b,0,c)*4:
            t = (v,t)
        combs.append(cut(t,5))
        balanced.append(cut(((t,t),(t,t)),7))
    check('F1', all(combs+balanced))
    # Worst-case upper bounds from the actual address-only cut, with the
    # full permitted size, detector width, live averaging and floors.
    k = 8192
    n = 1 << k
    p = 32
    J = (1 << p)-p-1
    d = h = k//8
    limit = n*n*(1 << (k//32))
    w = n//(k*k)
    ell = (2*k*k+16-1).bit_length()
    q = 8192*h*h*(4*k+1)
    R = n//(64*J)
    s = R//(127 if fault == 'budget' else 128)
    T = limit//w
    Q = (11 if fault == 'groups' else 12)*(ell+q)*T//s
    a = Q*d
    b = 1 << (k//16)
    U = 4*Q*16384*h**4*8**d
    W = 2*U*(1 << (k//16))
    check('F2', floor_ok(w,n,k*k) and floor_ok(R,n,64*J) and floor_ok(s,R,128) and
          (J*k)**2 <= n and 2*R*J*k*32 <= n*k and 64*s<=R//2 and ell+q<=s)
    # Also use the contracted cut with exactly N residual payload subtrees.
    sparse = 12*(ell*T+q*n)//s
    check('F3', n <= T and floor_ok(sparse,12*(ell*T+q*n),s) and sparse < Q and
          floor_ok(T,limit,w) and floor_ok(Q,12*(ell+q)*T,s) and
          2**(ell-1)<2*k*k+16<=2**ell and q==8192*(k//8)**2*(4*k+1))
    check('F4', (4*(1 << (k//16))*(n+1) <= (1 << (k//(32 if fault=='moment' else 16)))**p)
          and (1 << (k//16))**16 == n)
    check('F5', 2*W < isqrt(n) and 1+b*U < (b if fault=='reuse' else isqrt(n))
          and b >= 1 << (k//32) and 32*a>k)
    # For the failure of the seed average one can discard 1/N of the seeds.
    check('F6', k*n*(n+1)*1024*h*h < 1 << (min(4*k,R//2) if fault!='seed' else k))
    audits = []
    for lam,beta,j,u in product((0,1,2),(0,F(1,3),F(1,2),1),(0,2),(0,F(1,2),1)):
        for loss in (2+(1+j)*beta,1+beta):
            v = F(lam-loss,2)
            audits.append(lp([(1,-1,0),(1,1,lam-loss)],(v,v),
                             (F(1,2),F(1,3 if fault=='dual' else 2))))
        rhs = lam-u-(1+j)*beta
        audits.append(lp([(1,0,rhs),(1,-1,0)],(rhs,rhs),(1,0)))
    check('F7', all(audits))
    return len(combs+balanced), (s.bit_length(),Q.bit_length(),W.bit_length()),len(audits)


BLOCKS = (walls, tilt, mixture, detector, repair, cut_checks)
COVERAGE = tuple(letter+str(i) for letter,n in zip('ABCDEF',(7,7,8,9,7,7),strict=True)
                 for i in range(1,n+1))
FAULTS = """
balance diagonal invert drop iid orthogonal normalizer union nested cut_factor
price cut rank joint short tv flip power variance independent orientation
reuse large forget partial discount extra_bit budget groups
shared holder gram erase deficiency overload full uniform none one_query
redundancy frozen lose_x moment seed dual
""".split()
ORACLE = {
    'iid':'A1','flip':'A2','discount':'A3','power':'A4','invert':'A5',
    'short':'A6','price':'A7',
    'orthogonal':'B1','normalizer':'B2','uniform':'B3','full':'B4','joint':'B5',
    'rank':'B6','tv':'B7',
    'balance':'C1','shared':'C2','erase':'C3','holder':'C4','cut':'C5',
    'overload':'C6','extra_bit':'C7','deficiency':'C8',
    'drop':'D1','large':'D2','partial':'D3','diagonal':'D4','none':'D5',
    'orientation':'D6','variance':'D7','union':'D8','gram':'D9',
    'one_query':'E1','lose_x':'E2','nested':'E3','frozen':'E4',
    'redundancy':'E5','independent':'E6','forget':'E7',
    'cut_factor':'F1','budget':'F2','groups':'F3','moment':'F4','reuse':'F5',
    'seed':'F6','dual':'F7'
}


def run(fault):
    trace = []
    def check(name,predicate):
        require(type(predicate) is bool, ('nonboolean',name))
        trace.append((name,predicate))
    results = [block(fault,check) for block in BLOCKS]
    names = tuple(name for name,_ in trace)
    failed = tuple(name for name,ok in trace if not ok)
    return results,names,failed


def matches(baseline, fault, visited, failed):
    return visited == baseline and bool(failed) and failed[0] == ORACLE[fault]


def main():
    require(len(set(FAULTS)) == len(FAULTS) == len(ORACLE) and set(FAULTS)==set(ORACLE),
            'fault inventory')
    require(len(set(COVERAGE)) == len(COVERAGE) == len(ORACLE)
            and set(COVERAGE)==set(ORACLE.values()), 'oracle coverage')
    results,names,failed = run(None)
    require(names==COVERAGE and not failed, ('baseline',names,failed))
    # A later correct failure never compensates for an earlier unrelated one.
    bogus = ((names[:-1], ('A2',)), (names+names[:1], ('A2',)),
             (names[::-1], ('A2',)), (names, ()), (names, ('A1','A2')))
    require(not any(matches(names,'flip',v,f) for v,f in bogus), 'negative trace controls')
    for fault in FAULTS:
        _,visited,failures = run(fault)
        require(matches(names,fault,visited,failures), ('mutant',fault,visited,failures))
    for block,result in zip(BLOCKS,results,strict=True):
        print(block.__name__,result)
    print(len(names),'predicates',len(FAULTS),'mutants',len(FAULTS)+1,'complete traces')


if __name__ == '__main__':
    main()
