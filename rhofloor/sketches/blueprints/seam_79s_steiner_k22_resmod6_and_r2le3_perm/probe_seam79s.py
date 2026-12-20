"""Seam 79S. Exact small certificates and independent negative controls."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def check(ok, label):
    if not (ok):
        raise RuntimeError(label)


def powers(n):
    return range(1 << n)


def subsets(n, k):
    return list(combinations(range(n), k))


def pivots(rows):
    basis = {}
    trace = []
    for j, row in enumerate(rows):
        a = [v % 3 for v in row]
        for i, x in enumerate(a):
            if x:
                if i in basis:
                    a[:] = [(u - x*v) % 3 for u, v in zip(a, basis[i], strict=True)]
                else:
                    basis[i] = [x*v % 3 for v in a]
                    trace.append((j, i, x))
                    break
    return tuple(trace)


def rank(rows):
    return len(pivots(rows))


def inverse(rows):
    n = len(rows)
    a = [list(r) + [int(i == j) for i in range(n)] for j, r in enumerate(rows)]
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i] % 3)
        a[i], a[j] = a[j], a[i]
        a[i] = [a[i][i]*x % 3 for x in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [(x - a[j][i]*y) % 3 for x, y in zip(a[j], a[i], strict=True)]
    check(all(a[i][j] == int(i == j) for i in range(n) for j in range(n)), 'inverse')
    return [r[n:] for r in a]


def ideal(forms, k):
    n = len(forms[0])
    return [[prod(r[i] for i in J if i not in I) if set(I) <= set(J) else 0
             for J in subsets(n, k)] for r in forms for I in subsets(n, k-2)]


def products(cols):
    n = len(cols)
    levels = [[{0: 1}]] + [[] for _ in range(n)]
    for col in cols:
        for k in reversed(range(n)):
            for f in levels[k]:
                g = {}
                for a, c in f.items():
                    for i, v in enumerate(col):
                        b = a | (1 << i)
                        if a != b:
                            g[b] = (g.get(b, 0) + c*v) % 3
                levels[k+1].append(g)
    return levels


def profiles(cols):
    n = len(cols)
    lev = products(cols)
    p = tuple(rank([[f.get(a, 0) for a in powers(n) if a.bit_count() == k]
                    for f in lev[k]]) for k in range(n+1))
    q = (1, n) + tuple(comb(n,k)-rank(ideal(cols,k)) for k in range(2,n+1))
    check(all(i >= j for i,j in zip(p,q,strict=True)), 'projection')
    return p, q


def arms(r, s):
    d = len(r)
    a, b = products(r), products(s)
    full = (1 << d)-1
    return tuple(rank([[sum(v*g.get(full ^ x, 0) for x, v in f.items()) for g in b[d-k]]
                       for f in a[k]]) for k in range(d+1))


def block(n):
    return [[int(j//2 == i//2)*(-1 if i == j and i%2 else 1)
             for i in range(n)] for j in range(n)]


def five():
    return [[1-2*int(i in s) for i in range(5)] for s in
            [(),(0,),(0,1),(0,1,3),(2,)]]


def algebra():
    b = five()
    r = inverse(b)
    traces = (pivots(b), pivots(ideal(b,2)), pivots(ideal(b,3)))
    check(profiles(b)[1] == profiles(r)[1], 'swap coordinates')
    h4 = [[(-1)**((i & j).bit_count()) for j in range(4)] for i in range(4)]
    check(inverse(block(6)) == [[2*x % 3 for x in row] for row in block(6)], 'pair inverse')
    u = block(5)
    u[4] = [1,2,1,1,1]
    s = [[int(i==j)+1 for i in range(6)] for j in range(6)]
    check((rank(s),rank(u)) == (6,5), 'bases')
    tests = (arms(h4,h4), arms(u,r), arms(block(6),s))
    # Equality-case test for a pair annihilator in degree two.
    annih = []
    for a,c in (([1,1,0,0],[0,0,1,1]), ([1,0,0,0],[0,1,0,0]),
                ([1,1,1,1],[1,2,1,2])):
        annih.append(6-rank([[sum(v[i] for i in J if set(J)-{i} == set(I))
                              for I in subsets(4,2)] for v in (a,c) for J in subsets(4,3)]))
    return traces, (profiles(r), rank([[x*x for x in row] for row in b])), tests, tuple(annih)


def plane(q):
    # Affine plane with one point per parallel class at infinity.
    n = q*q+q+1
    lines = [{q*q+m, *(x*q+(m*x+c)%q for x in range(q))}
             for m in range(q) for c in range(q)]
    lines += [{n-1, *(x*q+y for y in range(q))} for x in range(q)]
    lines.append(set(range(q*q,n)))
    check({len(a & b) for a,b in combinations(lines,2)} == {1}, 'intersections')
    check([sum(i in a for a in lines) for i in range(n)] == [q+1]*n, 'degrees')
    return lines


def merge(parents, nodes):
    work = list(nodes)
    while len(work) > 1:
        out = []
        for i in range(0,len(work)-1,2):
            out.append(len(parents))
            parents.append(work[i:i+2])
        work = out + (work[-1:] if len(work)%2 else [])
    return work[0]


def compressed(parents, names, sample):
    terminals = set()
    edges = set()
    prev = []
    for j, ps in enumerate(parents):
        lost = set().union(*(names[i]-names[j] for i in ps))
        check(len(ps) <= 2, 'indegree')
        check(len(lost) <= 1, 'head loss')
        reach = set().union(*(prev[i] for i in ps))
        if lost & sample:
            terminals.add(j)
            edges.update((i,j) for i in reach)
            reach = {j}
        prev.append(reach)
    return terminals, edges


def incidence(q):
    lines = plane(q)
    n = len(lines)
    parents = [[] for _ in lines] + [[i] for i in range(n)]
    names = [{i,n+i} for i in range(n)] + [{i,2*n+i} for i in range(n)]
    check(set().union(*names) == set(range(3*n)), "private names")
    edges = set()
    for line in lines:
        root = merge(parents, sorted(i+n for i in line))
        for ps in parents[len(names):]:
            names.append(set().union(*(names[i] for i in ps)) | {3*n})
        edges.update((i+n,len(parents)) for i in line)
        parents.append([root])
        names.append(names[root]-{3*n})
    t, e = compressed(parents,names,set(range(2*n)) | {3*n})
    check((e,len(t)) == (edges,2*n), 'incidence relation')
    check(compressed(parents,names,set(range(n))) == (set(),set()), 'alternate')
    # Count nonstar 2 by 2 subgraphs from terminal reachability.
    adj = [{j for x,j in e if x == i+n} for i in range(n)]
    return len(parents), len(t), len(e), sum(comb(len(a & b),2) for a,b in combinations(adj,2))


def packets():
    h = 4
    adj = [(0,1,2),(1,3),(0,2,3),(1,2)]
    length = 3
    a,b,c = [set(range(i*length,(i+1)*length)) for i in range(3)]
    ps, names = [], []

    def chain(parent, start, end):
        path = []
        label = start.copy()
        for x,y in zip(sorted(start),sorted(end),strict=True):
            label = (label-{x}) | {y}
            path.append(len(ps))
            ps.append([parent])
            parent = path[-1]
            names.append(label)
        return path

    upper, lower = [], []
    for _ in range(h):
        ps.append([])
        names.append(a)
        upper.append(chain(len(ps)-1,a,b))
    for line in adj:
        root = merge(ps,[upper[i][-1] for i in line])
        names.extend([b]*(len(ps)-len(names)))
        lower.append(chain(root,b,c))
    hist = [0]*(length+1)
    for mask in powers(2*length):
        sample = {i for i in range(2*length) if mask >> i & 1}
        if sample & a and sample & b:
            t,e = compressed(ps,names,sample)
            left = [max(t.intersection(path)) for path in upper]
            right = [min(t.intersection(path)) for path in lower]
            expected = {(left[i],right[j]) for j,line in enumerate(adj) for i in line}
            for path in upper+lower:
                hits = sorted(t.intersection(path))
                expected.update(zip(hits,hits[1:]))
            check(e == expected, 'ports')
            hist[len(sample & a)] += 1
    return tuple(hist), sum(map(len,adj))


def capacities(m):
    # Start with the 4m forbidden edges, append the m free edges,
    # closing the cycle by repeating the first bit without counting it twice.
    # On the free path match occupied neighbors greedily from left to right.
    d = 5*m
    dp = {(i,i,i,0):1 for i in (0,1)}
    for j in range(1,d+1):
        new = {}
        for (first,prev,k,pairs),count in dp.items():
            for bit in ((first,) if j == d else (0,1)):
                pair = prev*bit
                if pair and j <= 4*m:
                    continue
                size = k + (bit if j != d else 0)
                if size > 4 and pairs+pair > 1:
                    continue
                key = (first,bit-pair,size,pairs+pair)
                new[key] = new.get(key,0)+count
        dp = new
    sizes = [sum(v for (a,b,j,p),v in dp.items() if j == k) for k in range(d+1)]
    check(sizes[2] == comb(d,2)-4*m,'exact degree two')
    q = [1]+[0]*d
    for _ in range(m):
        q = [x+5*y+5*z for x,y,z in zip(q,[0]+q,[0,0]+q)]
    check(sum(q) == 11**m, "total quotient")
    check(all(x >= y for x,y in zip(sizes,q,strict=True)), 'quotient domination')
    counts = [0]*(d+1)
    for k,b in enumerate(sizes):
        for p in range(min(k,d-k)+1):
            counts[k+p] += comb(m,p)*4**p if p == k else b*comb(k,p)
    check(all(c >= comb(d,i) for i,c in enumerate(counts)), 'cycle capacities below the required binomial coefficient in equation (5)')
    return sum(sizes)


def mixed():
    # Threshold at 6/25. Use a rational evaluation above the golden point.
    t = Fraction(1237,2000)
    z = t+t*t
    gamma = Fraction(161805,100000)
    check(gamma**2-gamma-1 == Fraction(14321,400000000), 'golden root')
    check(10**6*((1+t)**25/gamma**25/z**6-1)//1 == 701, 'small supports')
    check(10**6*(1-z**100*(1-(t/(1+t))**2))//1 == 52277, 'collision')
    return tuple(capacities(m) for m in (8,9,10,15)), (t,z)


def carry():
    def advance(v, r):
        return tuple(v[(j-r)%6] for j in range(6))
    probs = (Fraction(1),)+(Fraction(0),)*5
    for _ in range(6):
        probs = tuple((x+y)/2 for x,y in zip(probs,advance(probs,1),strict=True))
    perm = [[int((x+y)%6 == 0) for y in range(6)] for x in range(6)]
    check(rank(perm) == 6, 'residues')
    for word in product(range(6),repeat=3):
        v = (1,0,0,0,0,0)
        for a in word:
            v = advance(v,a)
        check(v[0] == int(sum(word)%6 == 0), 'addition')
    data = []
    for m in (1,2,3):
        n = 6**m
        images = {tuple((-i)%6 for i in x) for x in product(range(6),repeat=m)}
        check(len(images) == n, 'prefix classes')
        data.append(n)
    masses = []
    layer = (Fraction(1),)
    for _ in range(4):
        layer = tuple(p/2 for p in layer for _ in (0,1))
        check((sum(layer),len(set(layer))) == (1,1), 'branch conservation')
        masses.append(layer[0])
    return probs,tuple(data),tuple(masses)


def witness():
    return (tuple(incidence(q) for q in (2,3,5)), packets(), *algebra(), *mixed(), *carry(), extra())


def mixed_certificate(cols):
    # Direct D filtration compared with the restricted quadratic quotients.
    d = len(cols)
    dual = list(zip(*inverse(cols),strict=True))
    levels = products(cols)
    piv = []
    for k,polys in enumerate(levels):
        masks = [a for a in powers(d) if a.bit_count() == k]
        piv.append([masks[j] for _,j,_ in pivots([[f.get(a,0) for a in masks] for f in polys])])
    trits = list(product(range(3),repeat=d))
    dims = []
    for m in range(d+1):
        rows = []
        order = sorted((a for a in trits if sum(a) == m),key=lambda v:v.count(2))
        for I in subsets(d,m):
            f = {(0,)*d:1}
            for i in I:
                out = {}
                for a,x in f.items():
                    for j,y in enumerate(cols[i]):
                        if a[j] != 2:
                            v = a[:j]+(a[j]+1,)+a[j+1:]
                            out[v] = (out.get(v,0)+x*y)%3
                f = out
            rows.append([f.get(a,0) for a in order])
        lead = [order[j].count(2) for _,j,_ in pivots(rows)]
        check(len(lead) == comb(d,m),'cube substitution')
        for p in range(2,m//2+1):
            k = m-p
            bound = 0
            for mask in piv[k]:
                forms = [[x for j,x in enumerate(b) if mask >> j & 1] for b in dual]
                bound += comb(k,p)-rank(ideal(forms,p))
            check(lead.count(p) <= bound,'mixed rank')
            dims.append((lead.count(p),bound,len(piv[k])*comb(k,p)))
    return tuple(dims)


def extra():
    return tuple(mixed_certificate(cols) for cols in (inverse(five()),block(6)))


# Expected ranks, packet counts, and pivot traces are part of the certificate.
REFERENCE = {
    'planes': ((35,14,21,0),(78,26,52,0),(248,62,186,0)),
    'ports': ((0,21,21,7),10),
    'elimination': (((0,0,1),(1,1,2),(2,2,2),(3,3,1),(4,4,2)),
                    ((0,0,1),(1,4,2),(2,1,1),(3,2,2),(4,3,2)),
                    ((0,0,1),(1,3,2),(2,1,2),(3,2,2),(6,6,2),
                     (7,8,1),(8,7,1),(12,5,2),(13,4,2),(15,9,2))),
    'block': (((1,5,6,10,1,1),(1,5,5,0,0,0)),1),
    'arms': ((1,4,3,4,1),(1,1,8,3,0,0),(1,6,12,5,0,0,0)),
    'annihilator': (1,1,1),
    'capacity': (710636219,8582484965,102959958576,23797513329886046),
    'threshold': (Fraction(1237,2000),Fraction(4004169,4000000)),
    'walk': tuple(Fraction(x,64) for x in (2,6,15,20,15,6)),
    'classes': (6,36,216),
    'branch': tuple(Fraction(1,x) for x in (2,4,8,16)),
    'mixed': (((0,0,6),(0,0,30)),((3,12,12),(6,24,24),(0,0,0),(1,8,8))),
}


def data_checks():
    record = dict(zip(REFERENCE,witness(),strict=True))
    predicates = {key: (lambda w,k=key: w[k] == REFERENCE[k]) for key in REFERENCE}

    def damage(t):
        if isinstance(t,tuple):
            return t[:-1]+(damage(t[-1]),)
        return t+1

    controls = {'alter-'+key:(key,{**record,key:damage(value)}) for key,value in record.items()}
    return record,predicates,controls


def main():
    record,predicates,controls = data_checks()
    for k,test in predicates.items():
        check(test(record),k)
        damaged = controls["alter-"+k][1]
        check([key for key,pred in predicates.items() if not pred(damaged)] == [k], "control")
        if k != 'elimination':
            print(k,record[k])
    print('targeted',len(controls))


if __name__ == '__main__':
    main()
