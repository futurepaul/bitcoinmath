"""Finite exact checks for 92N. No asymptotic inference from these tests."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, comb


def require(ok, name):
    if not ok:
        raise ValueError(name)


def bits(n):
    return product((0, 1), repeat=n)


def lagrange(nodes):
    return tuple(prod(Q(t, t - v) for t in nodes if t != v) for v in nodes)


def moments(nodes, weights):
    return tuple(sum(a * v ** i for a, v in zip(weights, nodes))
                 for i in range(len(nodes)))


def falling(x, j):
    return prod(x - i for i in range(j))


def gram_check():
    m = 7
    roots = (1, 3, 5, 7)
    weights = lagrange(tuple(a*a for a in roots))
    terms = [frozenset(c) for j in range(3) for c in combinations(range(m), j)]
    mu = []
    for j in range(5):
        val = sum(w * Q(falling((m + sign*r)//2, j), 2 * falling(m, j))
                  for w, r in zip(weights, roots) for sign in (-1, 1))
        require(val == Q(falling(Q(m, 2), j), falling(m, j)), "slice")
        mu.append(val)
    mat = [[mu[len(u | v)] for v in terms] for u in terms]
    pivots = 0
    for i, row in enumerate(mat):
        pivot = row[i]
        if pivot == 0:
            require(not any(row[i:]), "null direction")
            continue
        require(pivot > 0, "negative pivot")
        pivots += 1
        for other in mat[i+1:]:
            ratio = Q(other[i], pivot)
            for j in range(i, len(row)):
                other[j] -= ratio * row[j]
    require(pivots == comb(7, 2), "harmonic rank")
    return pivots


def robust():
    t, c, s = 1201, 128, 5
    nodes = (1, 9) + tuple((t*(2*i-1))**2 for i in range(1, s+1))
    weights = lagrange(nodes)
    vals = [1+c*((u-1)//4) for u in nodes]
    require(moments(nodes, weights) == (1,) + (0,)*(s+1), "interpolation")
    require(sum(map(abs, weights)) < 5, "variation")
    require(sum(w*v for w,v in zip(weights, vals)) == -31, "signed mean")
    upper = sum(w*v*(1 + (Q(1,2) if w > 0 else -Q(1,2)))
                for w,v in zip(weights, vals))
    require(-15 < upper < -14, "independent adverse errors")
    return upper.numerator.bit_length()


def transpose(a):
    return tuple(zip(*a))


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in transpose(b)) for row in a)


def difference(a, b):
    return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))


def norm2(a):
    return sum(x*x for row in a for x in row)


def merge():
    p = ((2,1),(1,1))
    q = ((1,-1),(-1,3))
    diff = difference(q,p)
    require(mm(p,q) != mm(q,p), "noncommuting")
    r = p + tuple(tuple(3*x for x in row) for row in diff)
    return mm(r, transpose(r)), p, q


def compress(w, i):
    h = Q(i,3)
    a = ((1,0,h,0),(0,1,0,h))
    return mm(mm(a,w), transpose(a))


def rank(rows):
    basis = {}
    for data in rows:
        row = list(map(Q, data))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j in basis:
                row = [x-row[j]*y for x,y in zip(row,basis[j])]
            else:
                basis[j] = [Q(x,row[j]) for x in row]
                break
    return len(basis)


def lift():
    w,p,q = merge()
    for i, a in enumerate((p,q)):
        require(compress(w,i) == mm(a,a), "root compression")
    delta = difference(q,p)
    require(norm2(mm(delta,delta)) <= norm2(difference(mm(q,q),mm(p,p))), "roots")
    matrix = []
    fibers = {}
    for x in bits(6):
        row = []
        for t in bits(3):
            z = tuple(x[2*i+j] for i,j in enumerate(t))
            f = 1 + 8*(sum(z)-1)*(sum(z)-2)
            row.append(f)
            err = Q((-1)**sum(x), 2) if x[0] else Q(1, 3)
            fibers.setdefault((t,z), []).append((1+err)*f)
        matrix.append(row)
    require(rank(matrix) == 7, "pair rank")
    for (address,z), values in fibers.items():
        f = 1 + 8*(sum(z)-1)*(sum(z)-2)
        require(len(values) == 8 and Q(f,2) <= Q(sum(values),8) <= Q(3*f,2), "fiber")
        ratio = Q(4,3) if z[0] == 0 else Q(1)
        if address[0] == 1:
            ratio = Q(7,6)
        require(Q(sum(values),8) == f*ratio, "conditional error mean")
    copies = [x + (x[0],) for x in product((-1,1),repeat=6) if sum(x) == 0]
    for i,j in combinations(range(7),2):
        corr = Q(sum(x[i]*x[j] for x in copies),len(copies))
        require(corr == (1 if (i,j) == (0,6) else -Q(1,5)), "missing pair")
    return len(fibers)


def tie_code(scores, slots):
    components = list(range(len(scores)))
    totals = [0]*len(scores)
    extras, minima = [], []
    for slot in slots:
        low = min(scores[j]+cost for j,cost in slot)
        tied = tuple(j for j,cost in slot if scores[j]+cost == low)
        minima.append(tied)
        center = tied[0]
        totals[center] += 1
        count = 0
        for j in tied[1:]:
            a,b = components[center], components[j]
            if a != b:
                components = [a if v == b else v for v in components]
                totals[j] += 1
                count += 1
        extras.append(count)
    return (tuple(extras),tuple(totals)),tuple(minima)


def ties():
    slots = (((0,0),(1,0),(2,0)), ((2,1),(3,0)), ((0,1),(3,0)),
             ((1,-1),(2,-1),(3,0)))
    seen = {}
    for scores in product(range(4), repeat=4):
        code, ans = tie_code(scores,slots)
        require(sum(code[0]) <= 3 and sum(code[1]) == 4+sum(code[0]), "forest")
        require(seen.setdefault(code,ans) == ans, "tie collision")
    return len(seen)


def dominance(pairs):
    return tuple(sum(u <= a and v <= b for u,v in pairs) for a,b in pairs)


def character(x, places):
    return (-1)**sum(x[i] for i in places)


def projection():
    # A toy signed density has an unsafe cylinder and a high Fourier tail.
    # Project the selected parity off one mixed test direction.
    rows = list(bits(5))
    both = (0,1,2)
    chi = [character(x,both) for x in rows]
    test = [int(x[0] == 1)*(1 + character(x,both) + character(x,(4,))) for x in rows]
    coef = Q(sum(a*b for a,b in zip(chi,test)),sum(b*b for b in test))
    gamma = [a*(a-coef*b) for a,b in zip(chi,test)]
    signed = [(1+character(x,(0,))+a)*b for x,a,b in zip(rows,chi,test)]
    require(sum(signed) == 16 and sum(v*g for v,g in zip(signed,gamma)) == 0, "projection")
    require(dominance([(i,-i) for i in range(8)]) == (1,)*8, "antichain")
    require(dominance([(i,i) for i in range(8)]) == tuple(range(1,9)), "chain")
    return coef


def ceildiv(x,d):
    return -((-x)//d)


def elimination():
    count = 0
    for b in range(1,7):
        for i in range(b):
            d = 1 << (b-i)
            for c in range(1,4):
                e = c if i else 0
                for a in range(e+1,3*c+1):
                    r = ceildiv(-e-(d-1)*a,d)
                    require(r >= 1-a and ceildiv(2*r-1,2) >= 1-a, "guard reduction")
                    count += 1
    for u,v in product(range(16),repeat=2):
        for gap in range(17):
            require((v+gap)+(31-u-gap) == v+(31-u), "complement carry")
        for pos in range(4):
            selected = (v>>pos) == (u>>pos)+1 and (u>>pos)%2 == 0
            require(selected == (u < v and pos == (u^v).bit_length()-1), "last selector")
    return count


def shift_classes(n, subset):
    classes = {}
    for x in product(range(n), repeat=3):
        delta = min(x[i] for i in subset)
        root = tuple(v-delta if i in subset else v for i,v in enumerate(x))
        classes.setdefault(root, []).append(x)
    return classes


def shift_check():
    sizes = []
    for j in range(1,4):
        classes = shift_classes(5,range(j))
        sizes.append(len(classes))
        require(len(classes) == 125 - 4**j * 5**(3-j), "class count")
        for root, points in classes.items():
            require(root in points and min(root[:j]) == 0, "class minimum")
    # Exact second moment of monochrome requests, one of two vertices.
    # Four possible copies per vertex, two entries, two colors.
    requests = [((u,i,p),) for u,i,p in product(range(2),range(4),range(2))]
    total = 0
    for (r,), (s,) in product(requests,repeat=2):
        if r == s:
            total += 4
        elif r[:2] != s[:2]:
            total += 1
    require(Q(total,len(requests)**2) == Q(9,8), "spread moment")
    return sizes


def data_checks():
    w,p,q = merge()
    nodes = (1,9,25,49)
    a = lagrange(nodes)
    good = dict(weights=a, matrix=w, gaps=(0,2,2,3), order=((0,2),(1,1),(2,0)),
                offset=(1,2,3), bucket=(3,4), cp=(2,2,1))
    obligations = {
        "mass": lambda x: sum(x["weights"]) == 1,
        "moments": lambda x: moments(nodes,x["weights"])[1:] == (0,0,0),
        "base": lambda x: compress(x["matrix"],0) == mm(p,p),
        "merge": lambda x: compress(x["matrix"],1) == mm(q,q),
        "safe": lambda x: x["gaps"][1] == x["gaps"][2],
        "rooted": lambda x: x["gaps"][0] == 0 and min(x["gaps"][1:]) > 0,
        "pareto": lambda x: dominance(x["order"]) == (1,1,1),
        "shift": lambda x: tuple(v-u for u,v in zip((3,4,5),x["offset"])) == (-2,-2,-2),
        "vector": lambda x: x["bucket"] == (3,4),
        "round": lambda x: ceildiv(2*x["cp"][1]-x["cp"][2],2) == x["cp"][0],
    }
    damage = {
        "lost mass": ("mass",dict(good, weights=a[1:])),
        "wrong slice": ("moments",dict(good, weights=a[::-1])),
        "wrong base": ("base",dict(good, matrix=w[::-1])),
        "wrong block": ("merge",dict(good, matrix=w[:2]+w[2:][::-1])),
        "broken arc": ("safe",dict(good,gaps=(0,2,1,3))),
        "stranded zeros": ("rooted",dict(good,gaps=(0,0,0,3))),
        "comparable": ("pareto",dict(good,order=((0,2),(1,1),(2,1)))),
        "uneven": ("shift",dict(good,offset=(1,3,3))),
        "lost second": ("vector",dict(good,bucket=(3,5))),
        "larger deficit": ("round",dict(good,cp=(2,2,2))),
    }
    return good, obligations, damage


def negative_controls():
    good, tests, damage = data_checks()
    require(all(test(good) for test in tests.values()), "original")
    for label, (expected, altered) in damage.items():
        require(next((name for name, predicate in tests.items()
                      if not predicate(altered)), None) == expected, label)


if __name__ == "__main__":
    negative_controls()
    print("signed slices", gram_check(), robust(), "fibers", lift())
    print("tie messages", ties(), "projection", projection())
    print("cut steps", elimination(), "shift classes", shift_check())
