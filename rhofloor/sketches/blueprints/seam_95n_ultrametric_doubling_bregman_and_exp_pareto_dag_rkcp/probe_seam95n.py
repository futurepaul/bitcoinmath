#!/usr/bin/env python3
"""Exact finite checks for the six loops. No asymptotic claim depends on sampling."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import prod

def bits(n):
    return list(product(range(2), repeat=n))

def mean(values):
    values = list(values)
    return F(sum(values), len(values))

def rank(rows):
    a = [list(map(F, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        for i in range(r + 1, len(a)):
            t = F(a[i][j], a[r][j])
            a[i] = [x - t*y for x, y in zip(a[i], a[r])]
        r += 1
    return r

def tree(i, j, base):
    if i == j:
        return 0
    return base ** (2*(i ^ j).bit_length() + int(i < j))

def tree_ranks():
    for base in (1, 2, 9):
        mass = F(1, base**2) + F(1, base**3)
        for h in range(1, 5):
            size = 2**h
            matrix = [[tree(i, j, base) for j in range(size)] for i in range(size)]
            if rank(matrix) != size:
                return False
            if h > 1:
                b = base**(2*h)
                a = b*base
                mass = F(mass*((a+b)*mass-2), a*b*mass**2-1)
            # The augmented matrix is singular exactly at the inverse mass.
            test = [row + [1] for row in matrix] + [[1]*size + [mass]]
            if rank(test) != size:
                return False
    return True

def tree_roots():
    # Large-M quadratic+linear root at M=6400 (sqrt(M)=80).
    for i, j in product(range(32), repeat=2):
        d = [((j >> k) & 1) - ((i >> k) & 1) for k in range(5)]
        u = 80
        sq = sum(sum(u**(k+1)*d[k] for k in range(t, 5, 2))**2 for t in range(2))
        lin = sum(u**(2*k+2)*v for k, v in enumerate(d))
        root = F((u+1)*sq + (u-1)*lin, 2)
        target = tree(i, j, u)
        if 10*abs(root-target) > target:
            return False
    # Repaired bounded-base quadratic/cubic difference root at M=64 (M^{1/2}=8, M^{1/3}=4), P=3.
    P = 3
    labels = [(r, w) for r in range(P) for w in range(1 << (P - 1))]
    f2 = {(r, w, a): [sum(8**(t+1) for t in range(r, 5, P)
                          if ((x >> t) & 1) == a and ((x >> (t+1)) & 3) == w)
                      for x in range(32)] for r, w in labels for a in (0, 1)}
    f3 = {(r, w, a): [sum(4**(t+1) for t in range(r, 5, P)
                          if ((x >> t) & 1) == a and ((x >> (t+1)) & 3) == w)
                      for x in range(32)] for r, w in labels for a in (0, 1)}
    H = []
    for i in range(32):
        row = []
        for j in range(32):
            val = F(0)
            for r, w in labels:
                d02 = f2[(r, w, 0)][j] - f2[(r, w, 0)][i]
                d12 = f2[(r, w, 1)][j] - f2[(r, w, 1)][i]
                d03 = f3[(r, w, 0)][j] - f3[(r, w, 0)][i]
                d13 = f3[(r, w, 1)][j] - f3[(r, w, 1)][i]
                val += F(-9, 2)*d02*d12 + F(7, 2)*d03*d03*d13
            goal = tree(i, j, 8)
            if (i == j and val != 0) or (i != j and 6*abs(val - goal) > goal):
                return False
            row.append(val)
        H.append(row)
    return rank(H) <= 2 + 6*P*(1 << (P - 1))

def stairs():
    base, h = 64, 4
    points = []
    def walk(level, x, g, f, X, G):
        if not level:
            points.append((x, g, f))
            return x, g, f
        x, g, f = walk(level-1, x, g, f, F(X, 8), F(G, 512))
        step = F(X, base+1)
        f += g*X + G*step
        return walk(level-1, x+X, g+G, f, F(X, 512), F(G, 8))
    walk(h, 0, 0, 0, (base+1)*base**h, base**h)
    S = [[f-u-v*(x-y) for y, v, u in points] for x, g, f in points]
    if rank(S) != 3:
        return False
    for i, j in product(range(16), repeat=2):
        a = tree(i, j, base)
        if not a <= S[i][j] <= F(3*a, 2):
            return False
    for i, j, k in combinations(range(16), 3):
        a = S[i][k]-S[i][j]-S[j][k]
        b = S[k][i]-S[k][j]-S[j][i]
        if a*b != (S[i][j]+S[j][i])*(S[j][k]+S[k][j]):
            return False
    u = F(1, 32)
    return 2*u + F(1+u, base**2) < (1-u)*F(65, 512)

def cheb(j, x):
    a, b = 1, x
    for _ in range(j):
        a, b = b, 2*x*b-a
    return a

def local_roots():
    for v in range(5):
        def pole(x):
            return cheb(5, F(5-2*x, 3))
        den = pole(-v**2)
        vals = [F(1-F(pole(t), den), t+v**2) for t in range(1, 7)]
        for _ in range(5):
            vals = [b-a for a, b in zip(vals, vals[1:])]
        if (vals, den >= 120) != ([0], True):
            return False
        for t in range(4, 17):
            if abs(pole(F(t, 4))) > 1:
                return False
    return cheb(5, F(5, 3)) == F(3**10+1, 2*3**5)

def hat(x):
    return max(0, 1-abs(x))

def nearby(x, y, s):
    u, v = F(x, s), F(y, s)
    return sum(hat(u-i)*hat(v-j) for i in (u//1, u//1+1)
               for j in (v//1, v//1+1) if abs(i-j) <= 3)

def partition():
    for x, y in product(range(-5, 9), repeat=2):
        total = 0
        for s in (F(1, 16), F(1, 8), F(1, 4), F(1, 2), 1, 2, 4, 8):
            step = nearby(x, y, 2*s)-nearby(x, y, s)
            u, v = F(x, s), F(y, s)
            fine = sum(hat(u-i)*hat(v-j)*nearby(i, j, 2)
                       for i in (u//1, u//1+1) for j in (v//1, v//1+1)
                       if 4 <= abs(i-j) <= 8)
            if step != fine:
                return False
            total += step
        if total != int(x != y):
            return False
    return True

def buffer():
    for x, y in product([F(i, 2) for i in range(-4, 13)], repeat=2):
        def plateau(t):
            return min(1, hat(abs(t)-1) if abs(t) > 1 else 1)
        z = plateau(x)-plateau(y)
        xy = (hat(x)-hat(y))*(hat(y-4)-hat(x-4))
        if xy*(z**4+z**5) != 2*hat(x)*hat(y-4):
            return False
    # Cross levels expanded in both orders, with distinct signs.
    factors = ((1, 2, 4), (3, -1, 1), (5, 1, -2))
    fold = sum(prod(sum(row[t::2]) for row in factors) for t in range(2))
    return (fold, sum(prod(col) for col in zip(*factors))) == (58, 5)

def graded():
    for n in (4, 7):
        t = F(1, 2**(2*n))
        A = [[(i-j-t)**2*(1+int(i == j)) for j in range(n)] for i in range(n)]
        cross = F(A[0][1]*A[1][0], A[0][0]*A[1][1])
        if any((rank(A) < n-3, 4*t**4*cross != (1-t**2)**2)):
            return False
        if min(A[i][i] for i in range(n)) != 2*t**2:
            return False
    return A[0][1] != A[1][0]

def curvature():
    # Density 3u^2, f(u)=u^4/4. Check directed integrals and gauge growth.
    for x, y in product(range(-5, 6), repeat=2):
        S = F(x**4-y**4, 4)-y**3*(x-y)
        if S != x*(x**3-y**3)-F(3*(x**4-y**4), 4):
            return False
        if x != y:
            r = 2**(abs(x-y).bit_length()-1)
            mass = (x+r)**3-(x-r)**3
            big = (x+2*r)**3-(x-2*r)**3
            if not 2*mass <= big <= 8*mass:
                return False
            if not F(r*mass, 2*8**4) <= S <= 16*r*mass:
                return False
    # Positive part has a single slope jump.
    return [max(x, 0)-max(y, 0)-int(y > 0)*(x-y)
            for x, y in [(-1, 17), (17, -1)]] == [1, 17]


def lookup():
    # Joint law of one lookup on the two by two square.
    def offsets(i):
        x, y = divmod(i, 2)
        return x, y, x ^ y
    def reveal(t, i, axis):
        line = tuple(j for j in range(4) if offsets(j)[axis] == offsets(i)[axis])
        return line, tuple(t[j] for j in line)
    data = []
    for t, i in product(bits(4), range(4)):
        a = F(1+i+t[i], 5)
        b = F(1+sum(t), 5)
        data.append((a, b, tuple(reveal(t, i, k) for k in range(3))))
    tests = []
    for a, b, ws in data:
        aa, bb = [], []
        for j, w in enumerate(ws):
            group = [(p, q) for p, q, u in data if u[j] == w]
            aa.append(mean(p for p, q in group))
            bb.append(mean(q for p, q in group))
            if mean(p*q for p, q in group) != aa[-1]*bb[-1]:
                return False
        q = a**3*prod(bb)
        ps = [F(a*b, c*d) for c, d in zip(aa, bb)]
        rs = [b**2*c*d for c, d in combinations(aa, 2)]
        if (q*prod(ps))**2 * prod(rs) != (a*b)**12:
            return False
        tests.append([q]+ps+rs)
    return max(map(mean, zip(*tests))) <= 1

def scaling():
    # Four equiprobable inputs in a single cell. Cap 2 is active at input 0.
    f = [12, 1, 1, 1]
    w = [F(1, 4), 1, 1, 1]
    g = [a*b for a, b in zip(f, w)]
    ratios = [F(x, mean(g)) for x in g]
    if ratios != [2, F(2, 3), F(2, 3), F(2, 3)]:
        return False
    for subset in bits(4):
        mass = mean(subset)
        val = mean(a*b for a, b in zip(g, subset))
        if val**12 > (4*mean(g))**12*mass:
            return False
    # Lexicographic score prefix survives in every completion of a term.
    scores = [3, 1, 5, 2]
    steep = [F(1, 256**i) for i in scores]
    for side in range(2):
        for i in range(2):
            low = min(steep[2*i], steep[2*i+1])
            extra = steep[2*i+side]-low
            if low+extra != steep[2*i+side]:
                return False
            if 2*low >= steep[2*i+side] and scores[2*i+1-side] > scores[2*i+side]:
                return False
    return True

def walsh(word, mask):
    return (-1)**sum(a*b for a, b in zip(word, mask))

def cells():
    words = bits(4)
    # Mark one bit in each of two rows. Average the two possible labels.
    for mask in words:
        def f(y):
            return int(sum(a*b for a, b in zip(y, mask)) == 0)
        marg = []
        diffs = []
        for marks, pads in product(bits(2), repeat=2):
            av = []
            for label in range(2):
                ys = [y for y in words if all(y[2*i+marks[i]] == pads[i]^label for i in range(2))]
                av.append(mean(f(y) for y in ys))
                for i in range(2):
                    for r in range(2):
                        if any((r ^ y[2*i+marks[i]]) != ((r ^ pads[i]) ^ label) for y in ys):
                            return False
            marg.extend(av)
            diffs.append((av[0]-av[1])**2)
            if sum(max(0, v-min(av)) for v in av) != abs(av[0]-av[1]):
                return False
        p = mean(f(y) for y in words)
        coeff = {s: mean(f(y)*walsh(y, s) for y in words) for s in words}
        rhs = sum(F(c**2, 2**sum(s)) for s, c in coeff.items())
        if any((mean(x**2 for x in marg) > rhs, rhs**3 > p**4, mean(diffs) > 2*p)):
            return False
    # Alice's signed block difference.
    values = ((1, 4), (7, 2), (5, 5), (0, 8))
    d = [mean(row[t]-row[1-t] for t, row in zip(pad, values)) for pad in words]
    return mean(x**2 for x in d) == F(98, 16)

GRID = [0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6]

def prefixes():
    vals = GRID
    if sum(vals) != 35:
        return False
    cuts = sorted(set(vals[2::3]))
    if cuts != [1, 2, 4, 6]:
        return False
    for t in set(vals):
        prior = max([-1]+[v for v in cuts if v <= t])
        if sum(prior < v <= t for v in vals) >= 3:
            return False
    return all((60*192 > (60+52+2)*100, 61+26 < 100))

def tseitin():
    # K5: deleting four incident edges isolates one vertex.
    vertices = set(range(5))
    edges = list(combinations(sorted(vertices), 2))
    def violations(z):
        return tuple(i for i in vertices if sum(bit for e, bit in zip(edges, z) if i in e)%2 != int(i == 0))
    sols = [[] for _ in vertices]
    for z in bits(10):
        v = violations(z)
        if len(v)%2 != 1:
            return False
        if len(v) == 1:
            sols[v[0]].append(z)
    if set(map(len, sols)) != {64}:
        return False
    laws = {}
    for width in range(5):
        for I in combinations(range(10), width):
            giant = max(({i} | {j for k, e in enumerate(edges) if k not in I and i in e
                                for j in e} for i in vertices), key=len)
            # Expand to the entire connected component.
            for _ in vertices:
                giant |= {j for k, e in enumerate(edges) if k not in I and giant.intersection(e) for j in e}
            projections = [Counter(tuple(z[k] for k in I) for z in sols[i]) for i in giant]
            laws[I] = projections[0]
            if any(p != laws[I] for p in projections):
                return False
            if min(laws[I].values())*2**width < 64:
                return False
            if width:
                for j in range(width):
                    smaller = Counter()
                    for pat, count in laws[I].items():
                        smaller[pat[:j]+pat[j+1:]] += count
                    if smaller != laws[I[:j]+I[j+1:]]:
                        return False
    return set(laws[(0, 1, 2, 3)]) == {z for z in bits(4) if sum(z)%2}

def correction():
    # Tiny signed law with a forbidden first bit and a high Fourier residue.
    # Project the full character onto span{1, w}, where w uses a spare bit.
    labels = bits(5)
    chi = [(-1)**sum(t[:4]) for t in labels]
    w = [4*(-1)**t[4]+z for z, t in zip(chi, labels)]
    projection = [F(z, 17) for z in w]
    resid = [z-p for z, p in zip(chi, projection)]
    if (sum(resid), sum(a*b for a, b in zip(resid, w))) != (0, 0):
        return False
    # Test an independent second example of correction with an actual bad set.
    good = [int(any(t)) for t in labels]
    # The space here is generated by good times each singleton character
    # and good itself. Its Gram matrix is I - 11^T/32.
    basis = [[a]+[a*(-1)**v for v in t] for a, t in zip(good, labels)]
    proj = [F(-sum(row), 26) for row in basis]
    res = [a-b for a, b in zip(chi, proj)]
    if any(sum(v*r for v, r in zip(col, res)) for col in zip(*basis)):
        return False
    D = [1+(-1)**t[0]+(-1)**sum(t[:4]) for t in labels]
    signed = [a*b*c*d for a, b, c, d in zip(good, chi, res, D)]
    if sum(v for v, t in zip(signed, labels) if t[0]) != 0:
        return False
    parts = Counter()
    for v, t in zip(signed, labels):
        parts[t[1], t[2]] += v
    return all((sum(parts.values()) == sum(signed), min(parts.values()) > 0))

def chains():
    pairs = [(0, 3), (1, 1), (1, 2), (2, 0), (2, 2), (4, 1)]
    idx = []
    for i, (a, b) in enumerate(pairs):
        idx.append(1+max([0]+[idx[j] for j in range(i) if pairs[j][1] > b]))
    if idx != [1, 2, 2, 3, 2, 3]:
        return False
    for a, b in product(range(6), repeat=2):
        for k in set(idx):
            pred = [int(a > s and b > t) for j, (s, t) in zip(idx, pairs) if j == k]
            if pred != sorted(pred, reverse=True):
                return False
    return all((2*x > 2*y-1 and -2*x > -2*y-1) == (x == y)
               for x, y in product(range(8), repeat=2))

def menu():
    for mark, val in product(range(4), range(2)):
        counts = Counter((a^b, c^d) for a, b, c, d in bits(4) if (a,b,c,d)[mark] == val)
        if counts != Counter({p: 2 for p in bits(2)}):
            return False
    for b in range(1, 5):
        best = min(max(Counter(x).values()) for x in product(range(b), repeat=4))
        if best != (4+b-1)//b:
            return False
    for rows, cols in product(bits(4), repeat=2):
        if sum(a*b for a, b in zip(rows, cols)) < sum(rows)+sum(cols)-4:
            return False
    return True


def gate_clauses():
    for charge, a, b, active in bits(4):
        clauses = [not active or a != p or b != q for p, q in bits(2) if p^q != charge]
        if all(clauses) != (not active or a^b == charge):
            return False
    for f, truth in zip((lambda u,v: u & v, lambda u,v: u ^ v, lambda u,v: u),
                        ('0001', '0110', '0011')):
        if ''.join(str(f(*z)) for z in bits(2)) != truth:
            return False
        forbidden = [z for z in bits(3) if f(*z[:2]) != z[2]]
        for x in bits(3):
            if all(any(a != b for a,b in zip(x,z)) for z in forbidden) != (x[2] == f(*x[:2])):
                return False
    return all((16*3**2*2 < 2**14, 67*48 < 10000))

def witness_suite():
    """Concrete records, predicates and single-field damage for mutate_witness."""
    baseline = {
        "directed sibling": (64, 16),
        "connector": (16, 1, 256),
        "refinement": (1, F(1, 2), 0),
        "single jump": (1, 17),
        "positive split": (2, 0, 5),
        "chain widths": (4, 2, 2, 1),
        "grid": (1, 2, 4, 6),
        "signed projection": (-1, 26),
    }
    def projection(z):
        a, b = z["signed projection"]
        return 32*a == 6*a-b
    def connector(z):
        left, right, rise = z["connector"]
        return (left*rise, right*rise) == (tree(0,1,16), tree(1,0,16))
    obligations = {
        "directed sibling": lambda z: z["directed sibling"] == (tree(0,1,4), tree(1,0,4)),
        "connector": connector,
        "refinement": lambda z: z["refinement"] == tuple(nearby(0,j,2) for j in range(6,9)),
        "single jump": lambda z: z["single jump"] == tuple(max(x,0)-max(y,0)-int(y>0)*(x-y)
                                                           for x,y in ((-1,17),(17,-1))),
        "positive split": lambda z: tuple(z["positive split"][0]+x for x in z["positive split"][1:]) == (2,7),
        "chain widths": lambda z: z["chain widths"] == tuple((4+b-1)//b for b in range(1,5)),
        "grid": lambda z: z["grid"] == tuple(GRID[2::3]),
        "signed projection": projection,
    }
    damaged = {}
    for name, row in baseline.items():
        change = dict(baseline)
        change[name] = row[:-1]+(row[-1]+1,)
        damaged[name] = name, change
    return baseline, obligations, damaged

def data_checks():
    return witness_suite()

def main():
    functions = (tree_ranks, tree_roots, stairs, local_roots, partition, buffer, graded,
                 curvature, lookup, scaling, cells, prefixes, tseitin, correction, chains, menu,
                 gate_clauses)
    checks = [(fn.__name__, fn) for fn in functions]
    baseline, obligations, damaged = data_checks()
    for name, predicate in obligations.items():
        checks.append((name, lambda p=predicate, z=damaged[name][1]:
                       (p(baseline), p(z)) == (True, False)))
    failures = []
    for name, fn in checks:
        ok = fn()
        print("PASS" if ok is True else "FAIL", name)
        if ok is not True:
            failures.append(name)
    return int(bool(failures))

if __name__ == "__main__":
    raise SystemExit(main())
