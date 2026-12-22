"""Small exact independent checks for Seam 90X."""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def grid(n, q=2):
    return list(product(range(q), repeat=n))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(xs):
    v = 1
    for x in xs:
        v *= x
    return v


def rank(rows, p):
    piv = {}
    for v in rows:
        v = list(v)
        for i in range(len(v)):
            if v[i] % p:
                if i not in piv:
                    u = pow(v[i], -1, p)
                    piv[i] = [x*u % p for x in v]
                    break
                v = [(x-v[i]*y) % p for x, y in zip(v, piv[i])]
    return len(piv)


def sq(terms):
    # Squared magnitude of a sum of sixth roots with integer weights.
    z = [0]*6
    for w, j in terms:
        z[j % 6] += w
    a = z[0]-z[2]-z[3]+z[5]
    b = z[1]+z[2]-z[4]-z[5]
    return a*a+a*b+b*b


def upper():
    for m in range(1, 5):
        lines = [a for a in grid(m, 3) if next((i for i in a if i), 0) == 1]
        check(len(lines)*2+1 == 3**m, "projective line count")
        for v in grid(m, 3):
            count = sum(dot(a, v) % 3 != 0 for a in lines)
            check(count == 3**(m-1)*int(any(v)), "line incidence")
            check((count+1) % 2 == int(not any(v)), "monomial")
    for x, y, z, w in grid(4):
        check((x*y+z*w == 2) == bool(x*y*z*w), "quartic")
        for b in range(5):
            check(((4*x*y+3*b) % 6 == 1) == bool(x*y*(b % 2)), "slice CRT")
    for w in range(9):
        check(((4*w+3*(w*(w-1)//2)) % 6 == 0) == (w == 0), "eight")
    for a, b in grid(2, 6):
        check(any((a*w+b*w*(w-1)//2) % 6 == 0 for w in (3, 6, 9)), "nine")
    for n in range(1, 7):
        for x in range(1 << n):
            b = [(x >> j) & 1 for j in range(n)]
            y = sum((v ^ mul(b[:j])) << j for j, v in enumerate(b))
            check(y == (x+1) % (1 << n), "permutation")
    for b in grid(6):
        check(sum(sq((v, i*j) for i, v in enumerate(b)) for j in range(6))
              == 6*sum(b), "test Parseval")
    rows = [((-1)**((1-u)+(1-x)*(1-y)*(1-z)*(1-v)),
             (x*y*z+u*v, x*z*v, y*z*v+u, x*y*v+z))
            for x, y, z, v, u in grid(5)]
    peak = max(sq((t, dot(a, row)) for t, row in rows) for a in grid(4, 6))
    check(8*peak**4 <= 7*32**8, "three duplications")
    return peak


def optimum(a, d):
    return min(max(dot(b, d), dot([2-j for j in b], d)) for b in grid(len(a), 3)
               if all(x or j != 1 for x, j in zip(a, b)))


def algebra():
    trials = 0
    degree_sums = []
    for d in ((2,), (2, 2), (2, 2, 2), (1, 2, 1), (3, 1, 4)):
        X = grid(len(d), 3)
        degree_sums.append(sum(optimum(a, d) for a in X))
        for a in X:
            off = [x for x in X if (a.count(0)-x.count(0)) % 2]
            m = optimum(a, d)
            check(sum(d) <= m <= sum(d)+max(d), "two-sided budget")
            if min(d) == max(d) == 2:
                check(m == sum(d)+2*(len(d) % 2)*(not any(a)), "sharp split")
            for k in (m-1, m):
                mons = [b for b in X if dot(b, d) <= k]
                M = [[mul(t**j for t, j in zip(x, b)) % 3 for b in mons]
                     for x in off+[a]]
                check(rank(M, 3)-rank(M[:-1], 3) == k-m+1, "grid degree")
                trials += 1
    check(degree_sums == [8, 36, 164, 108, 216], "degree profile")
    check(trials == 186, "degree coverage")
    for k in range(1, 7):
        s = (k+1)//2
        nu = {}
        for x in grid(s, 3):
            if k % 2 == 0 or x[-1] != 2:
                nu[x] = (-1)**(x[-1]*(k % 2))
        check(len(nu) == 3**(k//2)*2**(k % 2), "minimum support")
        for b in grid(s, 3):
            moment = sum(c*mul(t**j for t, j in zip(x, b)) for x, c in nu.items())
            if sum(b) < k:
                check(moment % 3 == 0, "dual tensor")
        # Accumulate the actual pushforward on disjoint pair scores.
        mass = {}
        for x in grid(2*s):
            q = tuple(x[2*i]*x[2*i+1] for i in range(s))
            mass[q] = mass.get(q, 0)+(-1)**sum(x)
        check((mass[(1,)*s], len(mass)) == (1, 2**s), "image counts")
        check(all(c == (-1)**(s-sum(x)) for x, c in mass.items()), "image signs")
    return trials


def cuts():
    means = 0
    ranks = 0
    for q in grid(4, 3):
        B = grid(2)
        A = [[dot(q, (x*z, x*w, y*z, y*w)) % 3 for z, w in B] for x, y in B]
        means += sum(sq((1, 2*(x-y)) for x, y in zip(r, t)) for r in A for t in A)
        for j in range(3):
            rows = [[int(v == j) for v in row] for row in A]
            ranks += rank(rows, 5)
    check(means == 81*(4**3+12*4), "four corners")
    check(6*ranks >= 4*3*81, "real rank via minor")
    for d in range(7):
        m = 1 << d
        I = range(m)
        for a in range(3):
            top = []
            for j in range(3):
                g = [int((i.bit_count()+a) % 3 == j) for i in I]
                A = [[g[x ^ y] for y in I] for x in I]
                top.append(rank(A, 2))
                check([dot(g, row) % 2 for row in A] == [sum(g) % 2]+[0]*(m-1),
                      "XOR square")
            check(top.count(m) == 1+int(d != 0), "odd fibers")
        tests = [[[int((x & y).bit_count() % 3 == j) for y in I] for x in I]
                 for j in range(3)]
        check(tests[0][0] == [1]*m, "zero cut row")
        check(sum(rank(t, 2) for t in tests) >= m, "cut rank")
    return means, ranks


def first(a):
    return next(t for t in a if t)


def symbols(d, c, b):
    out = []
    r = 0
    for x in d:
        y = b*r+x
        out.append(int(y > c)-int(y < -c))
        r = (x+c) % b-c
        if r > c:
            r = 0
    return out+[1-2*(r < 0)]


def choose(n, k):
    return mul(range(n-k+1, n+1))//mul(range(1, k+1))


def kernel(l):
    m = 2*((isqrt(4*l)+1)//2)+1
    check((m-2)**2 < 4*l < m*m, "least odd")
    vals = []
    for t in range(l):
        z = F(t, l)
        u, v = -1, 1
        for _ in range(m//2):
            u, v = v, (2-4*z)*v-u
        r = sum((-1)**j*choose(m, 2*j+1)*z**j*(1-z)**(m//2-j)
                for j in range(m//2+1))
        check(v == r, "sine recurrence")
        vals.append(F(r, m)**4)
        check(16*t*t*vals[-1] <= 1, "tail")
    check(vals[0] == 1, "margin budget")
    check(sum(vals[1:]) <= F(1, 8), "margin budget")
    return vals


def carries():
    count = 0
    for c, b in ((1, 3), (2, 5), (3, 8)):
        H = c*(b-1)
        for d in product(range(-H, H+1), repeat=3):
            y = d[0]*b*b+d[1]*b+d[2]
            check(first(symbols(d, c, b)) == 1-2*(y < 0), "signed carry")
            count += 1
    for l in range(1, 33):
        k = kernel(l)
        if l <= 8:
            for a in grid(l, 3):
                v = [x-1 for x in a if x != 1]
                if v:
                    check(v[0]*dot(v, k) >= F(7, 8), "first symbol")
    for t in range(1, 7):
        w = [2 << j for j in range(t)]
        for j in range(t):
            check(w[j] == sum(w[:j])+2, "comparison witness")
        for x, y in grid(2, 1 << t):
            s = 1+dot(w, [((x >> j) & 1)-((y >> j) & 1) for j in range(t)])
            check(s == 1+2*(x-y), "comparison")
            check((s > 0) == (x >= y), "comparison")
    return count


def dist(x, m):
    return min(x % m, (-x) % m)


def enough(real, hits, L):
    return real == hits and 8*min(hits) >= L


def spread(n, R):
    return 16*n >= R


def residues(p):
    L = 16*(p-1).bit_length()
    hits = [0]*(p-1)
    row = [[int(4*dist(k*r, p) >= p) for k in range(1, p)] for r in range(p)]
    check(all(3*sum(v) >= p for v in zip(*row)), "hit density")
    a = []
    for _ in range(L):
        score = [1 << (L-h) for h in hits]
        gain = [dot(score, v) for v in row]
        r = gain.index(max(gain))
        a.append(r)
        hits = [h+i for h, i in zip(hits, row[r])]
        check(6*sum(1 << (L-h) for h in hits) <= 5*sum(score), "potential")
    real = [sum(4*dist(k*r, p) >= p for r in a) for k in range(1, p)]
    check(enough(real, hits, L), "simultaneous coverage")
    return a


def lengths(R, V):
    return 2**R >= V**16 and 2**R <= V**32


def dispersion():
    check([j for j in range(65) if lengths(j, 2)] == list(range(16, 33)), "length bounds")
    check([enough([2], [j], 16) for j in range(4)] == [False, False, True, False],
          "hit boundary")
    check(not enough([1], [1], 16), "too few hits")
    check([spread(j, 32) for j in range(4)] == [False, False, True, True], "spread boundary")
    ps = [p for p in range(2, 32) if all(p % v for v in range(2, isqrt(p)+1))]
    A = [(p, r) for p in ps for r in residues(p)]
    R = len(A)
    V = mul(ps)
    check(lengths(R, V), "prime lengths")
    check(5**16*8 < 6**16, "rate arithmetic")
    check(16*8*8*128 < 2**18, "rate arithmetic")
    for m in range(2, 32):
        v = mul(p for p in ps if p <= m)
        check(2**m <= (m+1)*choose(m, m//2) <= (m+1)*v**m.bit_length(),
              "prime supply")
    # Test the continuous distance claim, using larger W to exercise rounding.
    for W in (8, 16, 32):
        box = [1]*R+[W]*R+[(2*W*r+p)//(2*p) for p, r in A]
        hist = [(v, box.count(v)) for v in set(box)]
        cuts = {F(1, W), F(1, 2)}
        for v, _ in hist:
            if v:
                for k in range(1, 8*v+1):
                    if k % 16 in (1, 15) and k*W >= 16*v:
                        cuts.add(F(k, 16*v))
        Q = sorted(cuts)
        for t in Q+[F(a+b, 2) for a, b in zip(Q, Q[1:])]:
            x, y = t.numerator, t.denominator
            n = sum(c for v, c in hist if 16*dist(x*v, y) >= y)
            check(spread(n, R), "continuum intervals")
        for k in range(1, W+1):
            check(2*sum(k % p == 0 for p, r in A) <= R, "lost primes")
    return R, V


def levels():
    # A shorter integer list with a separate final unit.
    law = {0: 1}
    for w in (1, 4, 3, 2, 1):
        new = {}
        for x, c in law.items():
            for y, k in ((x, 226), (x-w, 15), (x+w, 15)):
                new[y] = new.get(y, 0)+c*k
        law = new
    check(law[1] == law[-1], "collision")
    check(256*11*law[1] >= 15*256**5, "collision")
    check(sum(law.values()) == 256**5, "level mass")
    # One pair, cubic phase. Invert on six frequencies at the two levels.
    data = [(a*b*c*d-e*f*g*h, a*b*d+e*c*f+b*g*h)
            for a, b, c, d, e, f, g, h in grid(8)]
    for l in range(6):
        lhs = [(s, l*q) for s, q in data if s]
        rhs = [(u, l*q+j*(s-u)) for s, q in data for j in range(6) for u in (-1, 1)]
        check(sq(rhs) == 36*sq(lhs), "level projection")
        for j in range(1, 6):
            g = sq((1, l*q+j*s) for s, q in data)
            check(g**4*1024 <= 1023*256**8, "dual cubic bound")
    check(sum(mul((a-b)**2 for a, b in zip(x, y)) for x in grid(3) for y in grid(3))
          == 8, "nonzero differences")
    return law[1]


def peeling():
    # Keep phases formally in the cyclic group ring for exact telescoping.
    n = 4
    X = grid(n)
    A = [tuple((j*j+i*j+i*i) % 12 for i in range(n)) for j in range(12)]
    check(A[1] == (1, 3, 7, 1), "linear frequency row")
    mode = tuple(max(range(12), key=v.count) for v in zip(*A))
    W = [(-1)**i*(i+1) for i in range(len(A))]
    B = [tuple((a-b) % 12 for a, b in zip(row, mode)) for row in A]

    def table(x, rows):
        t = [0]*12
        for row, w in zip(rows, W):
            t[dot(row, x) % 12] += w
        return t
    T = {x: table(x, B) for x in X}
    for i in range(n):
        check(12*sum(b[i] != 0 for b in B) <= 11*len(A), "mode removal")
    for x in X:
        t = table(x, A)
        check(T[x] == [t[(j+dot(mode, x)) % 12] for j in range(12)], "phase shift")
        for z in X:
            y = T[z][:]
            for j in range(n):
                a, b = [T[x[:j]+(i,)+z[j+1:]] for i in (0, 1)]
                y = [v+(x[j]-z[j])*(r-l) for v, l, r in zip(y, a, b)]
            check(y == T[x], "coordinate telescoping")
    # Real binary subcase, actual absolute costs, including cancellations.
    def peel(C):
        if not C:
            return 0
        m = len(C[0][0])
        X = grid(m)
        val = [sum(w*(-1)**dot(v, x) for v, w in C) for x in X]
        avg = F(sum(map(abs, val)), len(X))
        if len(C) == 1:
            return avg
        f = [int(2*sum(v) > len(v)) for v in zip(*(a for a, _ in C))]
        cost = abs(F(sum(u*(-1)**dot(f, x) for u, x in zip(val, X)), len(X)))
        for i in range(m):
            Y = [(tuple(b ^ t for j, (b, t) in enumerate(zip(v, f)) if j != i), -2*w)
                 for v, w in C if v[i] != f[i]]
            check(2*len(Y) <= len(C), "binary peel")
            cost += peel(Y)
        check(max(map(abs, val)) <= cost <= (2*n+1)**((len(C)-1).bit_length())*avg,
              "cost recurrence")
        return cost
    return peel(list(zip(X, range(-7, 9))))


def minor(A, p):
    n = len(A)
    for k in range(n//2, 0, -1):
        for I in combinations(range(n), k):
            for J in combinations([j for j in range(n) if j not in I], k):
                if rank([[A[i][j] for j in J] for i in I], p) == k:
                    return I, J
    return (), ()


def complete(A, p):
    I, J = minor(A, p)
    Z = [i for i in range(len(A)) if i not in I+J]
    t = len(I)
    Q = []
    for a in Z:
        v = next(x for x in grid(t, p) if all(
            (dot(x, [A[i][j] for i in I])-A[a][j]) % p == 0 for j in J))
        Q.append([dot(v, [A[i][b] for i in I]) % p for b in Z])
    check(rank(Q, p) <= t, "completion rank")
    check(all((Q[i][j]-A[a][b]) % p == 0 for i, a in enumerate(Z)
              for j, b in enumerate(Z) if i != j), "off diagonal")
    return t


def quadratic():
    seen = set()
    # Full four-coordinate off-diagonal arrays over either prime.
    for p in (2, 3):
        for v in grid(6, p):
            A = [[0]*4 for _ in range(4)]
            for (i, j), w in zip(combinations(range(4), 2), v):
                A[i][j] = A[j][i] = w
            seen.add((p, complete(A, p)))
        for v in grid(4, p):
            for x in grid(4):
                mixed = sum(v[i]*v[j]*x[i]*x[j] for i, j in combinations(range(4), 2))
                t = dot(v, x)
                if p == 2:
                    check((mixed-choose(t % 4, 2)) % 2 == 0, "mod four")
                else:
                    check((t*t-dot([j*j for j in v], x)-2*mixed) % 3 == 0, "mod three")
    check(seen == set(product((2, 3), range(3))), "rank coverage")
    for p in (2, 3):
        for v in grid(3, p):
            for w in grid(3, p):
                for i, j in grid(2, 3):
                    check((v[i]+w[i])*(v[j]+w[j])-v[i]*v[j]-w[i]*w[j]
                          == v[i]*w[j]+w[i]*v[j], "outer products")
    hist = [0]*3
    U = [(a*c, a*d, b*c, b*d) for a, b, c, d in grid(4)]
    for a, b, c, d in grid(4, 6):
        A = ((a, b), (c, d))
        r = max(rank(A, p) for p in (2, 3))
        hist[r] += 1
        vals = [dot((a, b, c, d), v) for v in U]
        for j in range(6):
            y = sq((1, x+j*sum(z)) for x, z in zip(vals, grid(4)))
            check(y*16**r <= 256*15**r, "mixed difference bias")
    check(3*4**3 <= 2**8, "cluster constants")
    check(2*15**32 < 16**32, "cluster constants")
    # Orthogonal centers with nonconstant real linear amplitudes.
    X = grid(5)
    f = [2*a-b for a, b, c, d, e in X]
    g = [(-1)**(c*d+e)*(1+a) for a, b, c, d, e in X]
    h = [x+y for x, y in zip(f, g)]
    M = sum(map(abs, f+g))
    check(dot(f, g) == 0, "cluster norm")
    gap = 2*len(X)*dot(h, h)-M*M
    check(gap >= 0, "cluster norm")
    check(gap == 1792, "energy surplus")
    check(dot(h, h) <= max(map(abs, h))*sum(map(abs, h)), "mean magnitude")
    return hist


def extra():
    for x in grid(5):
        check(sum((-1)**sum(y)*mul(a*b+1-b for a, b in zip(y, x))
                  for y in grid(5)) == -mul(x), "five-bit difference")
    for p in (2, 3):
        V = [(1, 0), (0, 1), (1, 0), (0, 1), (1, 1), (1, 2)]
        A = [[dot(x, y) % p for x in V] for y in V]
        check(complete(A, p) == 2, "border with two pivots")
    # Compress a long empty run, including zero and negative prefixes.
    for d in (1, 2, 4):
        c = d+1
        width = (2*c).bit_length()
        for x, y, z in product(range(-c, c+1), repeat=3):
            a = (x << (width+6))+2*y+z
            b = (x << (width+2))+2*y+z
            check((a >= 0) == (b >= 0), "empty run")
    for t in range(16):
        logv = 2**20*t+111
        W = 1 << (logv//2**20)
        for R in (16*logv, 32*logv):
            check(R-2**25 <= (W.bit_length()-1)*2**25, "weight floor")
            check((W.bit_length()-1)*2**24 <= R, "weight ceiling")


def data_checks():
    good, tests, edits = {}, {}, {}
    def add(name, a, b, pred):
        good[name] = a
        edits[name] = b
        tests[name] = lambda v: pred(v[name])
    add("lines", (3, 13), (3, 12), lambda v: 3**v[0] == 2*v[1]+1)
    add("six", (4, 3), (4, 2), lambda v: all((w*v[0]+w*(w-1)//2*v[1]) % 6 != 0
                                             for w in range(1, 9)))
    add("slice", (4, 3), (4, 4), lambda v: sum(v) % 6 == 1)
    add("survival", (7, 8), (6, 8), lambda v: sum(not mul(x) for x in grid(3))*v[1] == 8*v[0])
    add("split", (0, 0, 0), (0, 1, 0), lambda a: optimum(a, (2, 2, 2)) == 8)
    add("moments", (1, 1, 1), (1, 1, 2), lambda a: sum(a) % 3 == dot(a, range(3)) % 3 == 0)
    add("xor", (1, 0, 0, 0), (1, 1, 0, 0), lambda a: rank(
        [[a[x ^ y] for y in range(4)] for x in range(4)], 2) == 4)
    add("gram", (4, 4, 112), (4, 4, 111),
        lambda a: a[0]*a[1]*(sum(a[:2])-1) == a[2])
    add("carry", (1, -3, -7), (1, -4, -7), lambda a: first(symbols(a, 2, 5)) == 1)
    add("kernel", (3, -4), (3, -3), lambda v: dot(v, [1, F(1, 4)]) == 2)
    add("comparison", (2, 4, 8), (2, 4, 7), lambda a: a[2]-sum(a[:2]) >= 2)
    add("coverage", (1, 2), (1, 1), lambda a: all(max(dist(r*k, 5) for r in a) == 2
                                                 for k in range(1, 5)))
    add("collision", (15, 226, 15), (15, 227, 15), lambda a: sum(a) == 16**2)
    add("pairing", (1, -1), (1, 0), lambda a: sq((u, u) for u in a) == 3)
    add("peel", (12, 11), (12, 12), lambda a: 12*a[1] <= 11*a[0])
    add("border", (1, 2, 2, 1), (1, 2, 2, 2),
        lambda a: rank([a[:2], a[2:]], 3) == 1)
    add("bias", (15, 16), (16, 16), lambda a: 2*a[0]**32 < a[1]**32)
    add("energy", (1, -1, -1, 1), (1, -1, 0, 1), lambda a: sum(a) == 0)
    return good, tests, {k: (k, {**good, k: y}) for k, y in edits.items()}


def main():
    extra()
    print("upper bounds and peak", upper())
    print("degree trials", algebra())
    print("cut statistics", cuts())
    print("carry triples", carries())
    print("dispersion and level mass", dispersion(), levels())
    print("peeling cost and mixed ranks", peeling(), quadratic())
    good, tests, samples = data_checks()
    check(all(f(good) is True for f in tests.values()), "good data")
    for name, sample in samples.values():
        check(sum(abs(a-b) for a, b in zip(good[name], sample[name])) == 1,
              "one unit perturbation")
        check([k for k, f in tests.items() if f(sample) is False] == [name], name)
    print("data controls", len(samples))


if __name__ == "__main__":
    main()
