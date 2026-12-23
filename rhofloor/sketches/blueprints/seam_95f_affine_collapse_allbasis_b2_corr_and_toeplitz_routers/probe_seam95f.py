"""Finite checks for 95F. The large-n statements use the report proofs."""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import comb, factorial
from operator import xor


def add(xs):
    return reduce(xor, xs, 0)


def bits(x):
    return x.bit_count() & 1


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pos = row.bit_length()
            if pos not in pivots:
                pivots[pos] = row
                break
            row ^= pivots[pos]
    return len(pivots)


def dot(x, y):
    return bits(x & y)


def polar(data):
    h, witness, target = data
    vs = range(1 << h)
    pairs = list(combinations(range(h), 2))
    coordinates = [sum(((x >> i) & (x >> j) & 1) << t
                       for t, (i, j) in enumerate(pairs)) for x in vs]
    planes = [(u, v) for u, v in combinations(vs, 2) if u]
    masks = [coordinates[u] ^ coordinates[v] ^ coordinates[u ^ v]
             for u, v in planes]
    forms = range(1 << len(pairs))
    allowed = [sum((1 - dot(f, m)) << j for j, m in enumerate(masks))
               for f in forms]
    if not all(a & b for a in allowed for b in allowed):
        return False
    q = [dot(witness, z) for z in coordinates]
    gradients = [sum((q[x ^ d] ^ q[x] ^ q[d]) << x for x in vs)
                 for d in vs]
    if rank(gradients) != target or 0 in gradients[1:]:
        return False
    if any(not (gradients[u] >> v & 1 or gradients[u] >> w & 1
                or gradients[v] >> w & 1)
           for u, v, w in combinations(vs, 3) if rank([u, v, w]) == 3):
        return False
    return all(q[x] == 0 for x in (0, 1, 4, 5)) and all(
        q[x] ^ q[x ^ u] ^ q[x ^ v] ^ q[x ^ u ^ v] == dot(witness, mask)
        for (u, v), mask in zip(planes, masks) for x in vs)


def triples(data):
    h, k = data
    if not ((k - 1)**2 < 16*h <= k*k and comb(k, 3) > h*k):
        return False
    def cubic(x):
        return (x & 7 == 7) ^ (x & 14 == 14)
    if [x for x in range(16) if cubic(x)] != [7,14]:
        return False
    for u, v, w in combinations(range(16), 3):
        det = add(int(rank([t & m for t in (u, v, w)]) == 3)
                  for m in (7, 14))
        for x in (0, 5, 11):
            if det != add(cubic(x ^ i ^ j ^ l)
                          for i, j, l in product((0,u), (0,v), (0,w))):
                return False
    return True


def rho(n, terms):
    return F(rank(add(1 << (x | m) for m in terms if not x & m)
                  for x in range(1 << n)), 1 << n)


def algebra(data):
    a, b, pair = data
    r = rho(4, a)
    t = rho(4, b)
    if r != pair or rho(8, [x | (y << 4) for x in a for y in b]) != r*t:
        return False
    if 1-2*rho(8, a + [y << 4 for y in b]) != (1-2*r)*(1-2*t):
        return False
    for mask in range(64):
        terms = [x for j, x in enumerate([3,5,6,9,10,12]) if mask >> j & 1]
        value = rho(4, terms)
        if rho(3, [x for x in terms if x < 8]) > value:
            return False
        for y in range(16):
            wt = sum(dot(y, x) ^ add(int(x & m == m) for m in terms)
                     for x in range(16))
            if abs(8-wt) > 8*(1-2*value):
                return False
    return True


def mul(x, y, poly=19):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x.bit_length() == poly.bit_length():
            x ^= poly
        y >>= 1
    return out


def power(x, k, poly=19):
    result = 1
    for _ in range(k):
        result = mul(result, x, poly)
    return result


def transpose(a):
    return list(map(list, zip(*a)))


def mm(a, b):
    return [[add(mul(x, y) for x, y in zip(row, col)) for col in transpose(b)]
            for row in a]


def eliminate(a, poly=19):
    a = [list(row) for row in a]
    i = 0
    for j in range(len(a[0])):
        for l in range(i, len(a)):
            if a[l][j]:
                a[i], a[l] = a[l], a[i]
                inv = power(a[i][j], (1 << (poly.bit_length()-1))-2, poly)
                a[i] = [mul(inv, x, poly) for x in a[i]]
                for u, row in enumerate(a):
                    if u != i and row[j]:
                        a[u] = [x ^ mul(row[j], y, poly)
                                for x, y in zip(row, a[i])]
                i += 1
                break
    return i, a


def solve(a, b):
    n = len(a)
    _, rows = eliminate([x + y for x, y in zip(a, b, strict=True)])
    if any(row[:n] != [int(i == j) for j in range(n)]
           for i, row in enumerate(rows)):
        raise ValueError("singular")
    return [row[n:] for row in rows]


def ports(data):
    pts, expected = data
    total = 0
    for flag in range(16):
        rows = [[1, x] for j, x in enumerate(pts) if flag >> j & 1]
        r = eliminate(rows)[0] if rows else 0
        if r != min(2, flag.bit_count()):
            return False
        total += r == 2
    # Joint product on four pairs. Its top monomials have coefficients
    # pts[i]+pts[j]. Compare its actual rank to the predicted free mass.
    terms = [(3 << (2*i) | 3 << (2*j), pts[i] ^ pts[j])
             for i, j in combinations(range(4), 2)]
    basis = {}
    for x in range(256):
        row = {x | m: c for m, c in terms if not x & m}
        while row:
            j = max(row)
            if j not in basis:
                inv = power(row[j], 14)
                basis[j] = {i: mul(inv, v) for i, v in row.items()}
                break
            coef = row[j]
            for i, v in basis[j].items():
                row[i] = row.get(i, 0) ^ mul(coef, v)
                if not row[i]:
                    del row[i]
    return total == expected and 4*len(basis) == 16*total


def tags(data):
    labels, shifts = data
    banks = [sum(1 << (2*i + (x >> i & 1)) for i in range(2))
             for x in labels]
    for j, keep in enumerate(banks):
        if [i for i, b in enumerate(banks) if b & keep == b] != [j]:
            return False
    lists = [(1,3), (1,5), (4,6)]
    choices = [v for v in product(*lists) if rank(v) == len(lists)]
    if len(choices) != shifts:
        return False
    return all(
        rank(sum(s, ())) >= len(s)
        for size in range(1,4) for s in combinations(lists, size))


def moore(data):
    poly, n = data
    if sorted(power(2, j, poly) for j in range(31)) != list(range(1,32)):
        return False
    for x in range(32):
        orbit = [power(x, 1 << i, poly) for i in range(n)]
        if add(orbit) not in (0,1):
            return False
        if mul(orbit[-1], orbit[-1], poly) != x:
            return False
    for space in ([1,2,4], [3,9,17], [5,7,12]):
        for u in range(1,n):
            for start in range(n):
                a = [[power(x, 1 << ((start + j*u) % n), poly)
                      for x in space] for j in range(3)]
                if eliminate(a, poly)[0] != 3:
                    return False
    return True


def rotations(data):
    g, rem, stride, marks = data
    r = 32
    d = (r+12)*g + rem
    if any(d % j == 0 for j in range(2,d)):
        return False
    edge = (r+5)*g
    kept = list(range(0, g-stride+1, stride))
    live = {i+j for i in kept for j in marks} | set(range(4*g, 5*g))
    for j in range(edge-d, edge):
        if j < 4*g-3:
            count = sum(j+x in live for x in marks)
            if count != 3 if j in kept else count > 1:
                return False
        else:
            actual = [i for i in range(5, 5+r)
                      if edge <= j+i*g and j+(i+1)*g <= d]
            lo = max(5, -((j-edge)//g))
            hi = min(5+r, (d-j)//g)
            if actual != list(range(lo,hi)) or len(actual) < 2:
                return False
    return len(kept) == 4 and kept[-1]+stride == g and all(
        min(min(i*t % d, -i*t % d) for t in range(1,5))*5 <= d
        for i in range(d))


def drift(data):
    den, params = data
    for m in range(1,17):
        for a in range(m+1):
            for x in range(a+1):
                z = [F(2*(m+j)+m-a, den) for j in (x, a-x)]
                if sum(z) != 2*m or max(z)-m > F(m,3):
                    return False
    for beta, c, exponent in params:
        if not (1-6*beta > exponent and beta >= F(7,5)*c):
            return False
    return sum(F(7**i, 10**i * factorial(i)) for i in range(5)) > 2 and (
        (1+F(1,3))*3 == 4)


def gates(data):
    size, limit = data
    patterns = set()
    for c,a,b,d in product(range(2), repeat=4):
        values = []
        for x,y in product(range(2), repeat=2):
            f = c ^ a*x ^ b*y ^ d*x*y
            g = (x ^ b)*(y ^ a) ^ c ^ a*b if d else c ^ a*x ^ b*y
            if f != g:
                return False
            values.append(g)
        patterns.add(tuple(values))
    if len(patterns) != size:
        return False
    # One ceiling band, with starting denominator 1/3.
    start = F(1,3)
    end = start
    for h in range(80,20,-1):
        if end >= 1+start:
            return False
        end *= F(h,h-1)
    return end == 1+start and end == limit*start


def trace_check(data):
    # Compare the Boolean derivative of Tr(x x^2 x^8) on GF(32)
    # with the degree-two formula obtained by deleting one factor.
    poly, powers = data
    def trace(v):
        return add(power(v,1 << j,poly) for j in range(5))
    def prod3(a,b,c):
        return mul(mul(a,b,poly),c,poly)
    def form(x):
        return trace(prod3(x,power(x,2,poly),power(x,8,poly)))
    f = [form(x) for x in range(32)]
    if set(f) != {0,1}:
        return False
    for d in range(1,32):
        diff = [y ^ f[x ^ d] for x,y in enumerate(f)]
        for x,y in combinations((1,2,4,8,16),2):
            terms = [prod3(power(t,powers[0],poly), power(u,powers[1],poly),
                           power(v,powers[2],poly))
                     for t,u,v in ((d,x,y),(d,y,x),(x,d,y),(y,d,x),(x,y,d),(y,x,d))]
            if diff[x^y] ^ diff[x] ^ diff[y] ^ diff[0] != trace(add(terms)):
                return False
    return True


def paths(data):
    masks, expected = data
    if sum(any(dot(x, m) for m in masks) for x in range(16)) != expected:
        return False
    for table in range(256):
        f = [table >> x & 1 for x in range(8)]
        for x in range(8):
            p = bits(x)
            if (f[x] ^ p ^ p) != f[x]:
                return False
            for y in (x ^ 1, x ^ 2, x ^ 4):
                if f[x] != f[y] and (f[x] ^ p) != (f[y] ^ bits(y)):
                    return False
    return True


def mixing(data):
    b, batch = data
    n = 5
    if {sum(dot(x,a)^z for x in range(1 << b))
        for a in range(1 << b) for z in (0,1)} != {0,4,8}:
        return False
    for mask in range(1 << 10):
        edges = [(i,j) for t,(i,j) in enumerate(combinations(range(n),2))
                 if mask >> t & 1]
        rectangles = []
        for start in range(0,n,batch):
            groups = {}
            for j in range(n):
                s = sum(1 << i for i,y in edges if j == y and start <= i < start+batch)
                if s:
                    groups[s] = groups.get(s,0) | (1 << j)
            rectangles.extend(groups.items())
        for x in range(1 << n):
            if add(dot(x,s)*dot(x,t) for s,t in rectangles) != add(
                    (x >> i) & (x >> j) & 1 for i,j in edges):
                return False
    return True


def local(p, root):
    v = [[power(root, i*j) for j in range(p)] for i in range(p)]
    h = (p+1)//2
    a = mm([row[:h] for row in v], solve([row[:h] for row in v[:h]], v[:h]))
    if any(a[i][j] != v[i][j] for i,j in product(range(p), repeat=2)
           if i < h or j < h):
        raise ValueError("interpolation")
    return v, a


def tensor(x, y):
    return [[mul(a,b) for a in u for b in v] for u in x for v in y]


def transform(data):
    root, support = data
    if len({power(root,j) for j in range(15)}) != 15:
        return False
    v, a = local(3, power(root,5))
    w, b = local(5, power(root,3))
    f = tensor(v,w)
    ab = tensor(a,b)
    ix = range(15)
    def marks(i):
        return 2*(i//5 == 2) + (i%5 >= 3)
    g = [[(f[i][j] ^ ab[i][j]) if marks(i) != 3 and marks(j) != 3 else 0
          for j in ix] for i in ix]
    err = [[f[i][j] ^ g[i][j] for j in ix] for i in ix]
    if eliminate(err)[0] > 10:
        return False
    try:
        solve([[0]], [[1]])
        return False
    except ValueError:
        pass
    eye = [[int(i == j) for j in ix] for i in ix]
    inv = solve(f, eye)
    if mm(f,inv) != eye:
        return False
    def spectral(t, k):
        return mm([[mul(cell,inv[j][k]) for j,cell in enumerate(row)]
                   for row in t], transpose(t))
    seen = set()
    for k in ix:
        full, sparse = spectral(f,k), spectral(g,k)
        diff = [[x ^ y for x,y in zip(u,v)] for u,v in zip(full,sparse)]
        if eliminate(diff)[0] > 2*eliminate(err)[0]:
            return False
        for i,j in product(ix, repeat=2):
            index = 5*((i//5+j//5)%3)+(i%5+j%5)%5
            if full[i][j] != (index == k):
                return False
            overlap = marks(i) & marks(j)
            shared = (i//5 == j//5 == 2) + 2*int(min(i%5,j%5) >= 3)
            if bool(overlap) != bool(shared):
                return False
            if sparse[i][j]:
                if not overlap:
                    return False
                seen.add((i,j))
    return len(seen) == support


def digits(data):
    base, mod, l = data
    if F(l,3200) <= 2*F(7,10)+1:
        return False
    def split(i):
        return i % base, i // base
    ids = set()
    for x,y in product(range(base**2), repeat=2):
        accum = 0
        for j,(u,v) in enumerate(zip(split(x), split(y))):
            s = (u+v) % mod
            ids.add((s%3,s%5))
            accum += s*base**j
        if accum != x+y:
            return False
    return len(ids) == mod


def toeplitz(data):
    offset, count = data
    matrices = [(s & 15, s >> offset & 15) for s in range(32)]
    for op in (1,2,3):
        values = [add(c for i,c in enumerate(a) if op >> i & 1)
                  for a in matrices]
        if any(values.count(i) != count for i in range(16)):
            return False
    for a,b in combinations(range(1,16),2):
        if not any(rank([dot(x,a) + 2*dot(x,b) for x in rows]) == 2
                   for rows in matrices):
            return False
    return True


def grid(data):
    alphabet, val = data
    words = list(product(range(alphabet),repeat=2))
    def color(x,y):
        return next((i for i in range(2) if x[i] != y[i]),2)
    tiles = [[sum((color(x,y)==i) << j for j,y in enumerate(words))
              for x in words] for i in range(3)]
    if [rank(t) for t in tiles] != val:
        return False
    # Grid determinant expansion, product rank, diagonal block additivity.
    for a,b,c,d in product(tiles, repeat=4):
        det = [(i & l) ^ (j & k) for i,j,k,l in zip(a,b,c,d)]
        if rank(det) > rank(a)*rank(d)+rank(b)*rank(c):
            return False
        if a is not tiles[0] and b is not tiles[0]:
            if rank(det) != sum(rank(det[j:j+alphabet])
                                for j in range(0,len(det),alphabet)):
                return False
    return True


def slots(data):
    pairs, size = data
    if len(pairs) != 8:
        return False
    for i,j in combinations(range(8),2):
        rows = pairs[i] + pairs[j]
        match = next((t for t in product(*rows)
                      if len(set(t)) == 4 and max(t) < size), None)
        if match is None:
            return False
        for x in range(16):
            slots_out = [0]*size
            for l,s in enumerate(match):
                slots_out[s] ^= x >> l & 1
            if any(slots_out[s] != (x >> l & 1) for l,s in enumerate(match)):
                return False
    return 4*3**2*2**8 < 2**14


def cases():
    params = [(F(7,50),F(1,10),F(15,100)), (F(3,40),F(1,19),F(54,100))]
    graph = [([(i+j)%6 for j in (0,1,2)], [(i+j)%6 for j in (2,3,4)])
             for i in range(8)]
    return [
        (polar, (4,33,4), (4,1,4)),
        (triples, (64,32), (64,31)),
        (algebra, ([3,12],[3],F(3,8)), ([3,12],[3],F(1,4))),
        (ports, ([1,2,3,4],11), ([1,2,2,4],11)),
        (tags, ([0,1,2,3],4), ([0,1,2,2],4)),
        (moore, (37,5), (33,5)),
        (rotations, (64,3,16,[0,1,3]), (64,3,16,[0,1,2])),
        (drift, (3,params), (4,params)),
        (gates, (16,4), (15,4)),
        (trace_check, (37,[1,2,8]), (37,[1,2,2])),
        (paths, ([1,2,4,8],15), ([1,2,4,7],15)),
        (mixing, (3,2), (2,2)),
        (transform, (2,25), (1,25)),
        (digits, (8,15,8000), (9,15,8000)),
        (toeplitz, (1,2), (0,2)),
        (grid, (3,[2,6,9]), (3,[2,6,8])),
        (slots, (graph,6), (graph,3)),
    ]


def data_checks():
    """Return (witness, obligations, changes) for mutate --data-checks."""
    tests = cases()
    witness = {fn.__name__: x for fn, x, _ in tests}
    obligations = {fn.__name__: (lambda w, f=fn: f(w[f.__name__]))
                   for fn, _, _ in tests}
    changes = {fn.__name__: (fn.__name__, {**witness, fn.__name__: y})
               for fn, _, y in tests}
    return witness, obligations, changes


def main():
    success = True
    for fn, original, damaged in cases():
        single_change = sum(x != y for x, y in zip(original, damaged, strict=True)) == 1
        ok = single_change and fn(original) is True and fn(damaged) is False
        print(fn.__name__, "PASS" if ok else "FAIL")
        success = success and ok
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
