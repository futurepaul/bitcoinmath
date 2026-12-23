"""Exact finite checks for the six sections. No numerical sampling."""
from collections import Counter
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from math import factorial, gcd, prod
from sys import exit


def bits(n):
    return product((0, 1), repeat=n)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def rank(rows):
    m = [list(map(F, r)) for r in rows]
    k = 0
    for j in range(len(m[0])):
        i = next((i for i in range(k, len(m)) if m[i][j]), None)
        if i is None:
            continue
        m[k], m[i] = m[i], m[k]
        for i in range(k + 1, len(m)):
            c = F(m[i][j], m[k][j])
            m[i] = [a - c * b for a, b in zip(m[i], m[k], strict=True)]
        k += 1
    return k


def reductions(data):
    h = data["h"]
    for a, b in product(range(1 << h), repeat=2):
        terms = [int(a == b)]
        for j in range(h):
            prefix = (a >> (j + 1)) == (b >> (j + 1))
            terms.append(int(prefix and (a >> j) & 1 and not (b >> j) & 1))
        if sum(terms) != int(a >= b):
            return False
    def sign(x, y):
        return (-1) ** (x & y).bit_count()
    for x, y, u, v in product(range(1 << h), repeat=4):
        if sign(x ^ u, y ^ v) != sign(x, y) * sign(u, y) * sign(x, v) * sign(u, v):
            return False
    for x in range(1, 65):
        a, b = (prod((s + 2**i)**4 for i in range(7)) for s in (x, -x))
        if F(b, a) >= F(1, 81):
            return False
        u = 1 << (x.bit_length()-1)
        if 3*(x-u) > x+u:
            return False
    return h == 3


def triangle(data):
    z = F(1, 32)
    for b in range(3, 9):
        for f in range(1, b + 2):
            m = [[F(f, z)**(i-j) * F(1, f) for j in range(b)] for i in range(b)]
            if rank(m) != 1:
                return False
            for i, j in product(range(b), repeat=2):
                poly = f**(i-j-1) * z**(j-i) if i > j else 0
                diff = m[i][j] - poly - F(int(i == j), f)
                if abs(diff) > (z if i < j else 0):
                    return False
        # Divided differences annihilate all competing degrees.
        nodes = range(1, b)
        weights = [F(1, prod(i-j for j in nodes if i != j)) for i in nodes]
        if any(dot(weights, (i**d for i in nodes)) for d in range(b-2)):
            return False
        if dot(weights, (F(1, i) for i in nodes)) != F((-1)**(b-2), factorial(b-1)):
            return False
    return data["degree"] == tuple(b-2 for b in range(3, 9))


def filtration(data):
    sizes = data["sizes"]
    t, r = 16, 5
    base = r + 2*t + 4
    costs = [base**(9 + 2*i) for i in range(t)]
    for b, d in sizes:
        parents = [c * base**(2*b*(d-1)+2) for c in costs]
        for i in range(t):
            needed = costs[i]
            for j in range(i-i%b, i):
                needed += 2*costs[j]*(r+1)**(2*d*(i-j-1))
            if needed > parents[i]:
                return False
        costs = parents
    eps = F(1, 2**260)
    q = F(15, 16)
    if q**8 <= F(1, 2) or F(1, 64)*(1 + sum(q**i for i in range(1, 129))) >= F(1, 4):
        return False
    m = 3
    err = sum(eps * q**i * F(1, 128*m) for i in range(129)) * m
    return (err < eps * F(1, 8) and costs[-1] == base**69
            and 64*27 < 2**15 and len(sizes) == 5)


def gaussian(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[1]*b[0] + a[0]*b[1])


def power(z, n):
    p = (1, 0)
    for _ in range(n):
        p = gaussian(p, z)
    return p


def margins(data):
    u, b = data["power"], 5
    for a, d in product(range(-10, 11, 2), (1, 2, 7, 12)):
        w = gaussian((a, b), (a+d, -b))
        norm = dot(w, w)
        # Geometric sum of the realified slot inner products.
        z = (w[0], -w[1])
        ip = sum(gaussian(power(w, u-j), power(z, j))[0] for j in range(u+1))
        if ip*w[1] != power(w, u+1)[1]:
            return False
        if 4*ip**2 > (u+1)**2 * norm**u:
            return False
    for a in range(1, 50):
        ratio = F(a**2, a**2+b**2)
        if a == 2*b and ratio != F(4, 5):
            return False
        if a > 2*b and ratio <= F(4, 5):
            return False
        if 2*a <= b and ratio > F(1, 5):
            return False
    # Exact cube energy on a quadratic with constant and linear parts.
    def f(x):
        a, c, e = (2*i-1 for i in x)
        return 2 + 3*a - c*e
    energy = sum((f(x)-f(tuple(v ^ int(j==i) for j, v in enumerate(x))))**2
                 for x in bits(3) for i in range(3))
    return energy == 4*8*(9+2) and u == 20*b


def heads(data):
    k, b = 3, 4
    cols = list(product(*(range(i*b, (i+1)*b) for i in range(k))))
    scores = []
    for d in range(1, k*b+1):
        support = set(range(d))
        head = set(range(0, d, 2))
        head = set(sorted(head)[:b])
        values = [(len(support.intersection(x)), 2**len(head.intersection(x))) for x in cols]
        mass = sum(t*w for t, w in values)
        if sum(w for t, w in values) > 3*len(cols) or mass*b > 6*d*len(cols):
            return False
        scores.append(mass)
    return sum(scores) == data["headsum"]


def restriction(data):
    # All restrictions of a small intersecting hypergraph of supports.
    fam = ({0, 1, 2}, {2, 3}, {3, 4, 5}, {5, 6})
    deleted = 0
    for x in bits(7):
        live = {i for i, v in enumerate(x) if v}
        kill = set().union(*(live & s for s in fam if len(live & s) >= 2))
        if any(len((live-kill) & s) > 1 for s in fam):
            return False
        deleted += len(kill)
        charge = sum(len(s & live)*(len(s & live)-1) for s in fam)
        if charge != 2*sum(x[i]*x[j] for s in fam for i, j in combinations(s, 2)):
            return False
        if len(kill) > charge:
            return False
    return deleted == data["deleted"] and 4*deleted <= 128*sum(map(len, fam))*3


def hierarchy(data):
    a, b, c, d = 1, 1, 0, 0
    out = []
    for _ in range(5):
        out.append((a+b-1, c+d+10))
        a, b, c, d = a+b, 2*a+b, c+d+2, 2*c+d+2
    for A, L in product((1, 2, 31), (3, 17, 128)):
        B = A+1
        d0 = 2**30*A*L**2
        p = F(1, 4096*A*d0)
        D = 1001*L*A*(F(L, d0)+p)
        if (D >= F(1, 10000) or 256*d0*B != 2**38*A*B*L**2
                or p*2**46*A**2*B*L**2 != 16*B):
            return False
    return tuple(out) == data["rec"]


def gates(data):
    for b in range(1, 7):
        for a, c in product(range(b+1), repeat=2):
            def alt(x):
                return sum((-1)**i for i in range(x))
            if alt(a)+alt(c)-alt(a+c) != 2*(a%2)*(c%2):
                return False
    rows = ((1, 2, 1, 2, -1), (2, 1, 2, 1, 0))
    words = list(bits(5))
    twins = [(x, y) for x, y in combinations(words, 2)
             if all(dot(x, v) == dot(y, v) for v in rows)]
    for x, y in twins:
        i = next(j for j in range(5) if x[j] != y[j])
        if sorted((x[i], y[i])) != [0, 1]:
            return False
    return len(twins) == data["twins"] and rank(rows) == 2


def projection(data):
    # Kill x0+y0+y1 and x2+y1+y3 with two right free coordinates.
    for x, y in product(bits(2), repeat=2):
        a, b = y
        v = (b, b, a, b)
        if (x[0] ^ v[0] ^ v[1], x[1] ^ v[1] ^ v[3]) != x:
            return False
        if (v[2], v[3]) != y or dot(x, (v[2], v[3])) % 2 != dot(x, y) % 2:
            return False
    return data["local"] == tuple(sum(not a or not b for a, b in
        product(range(2**k), repeat=2)) for k in range(2, 6))


K_WEIGHTS = (1, 1, 2, 8, 10, 11)
J_WEIGHTS = (1, 1, 3, 4, 4, 6)


def distribution(w):
    return Counter(dot(w, x) for x in bits(len(w)))


def switch(data):
    K, J = map(distribution, (data["kw"], J_WEIGHTS))
    def bins(c, t):
        return sum(c[i] for i in range(t)), c[t], c[t+1]
    if bins(K, 10) != (11, 3, 5) or bins(J, 5) != (9, 5, 3):
        return False
    p = F(50, 64)
    for T in range(-5, 8, 2):
        law = Counter()
        for k, j, r in product(K, J, range(2)):
            a, b = 16*(k-10-r)+T, 16*(j-5-r)-T
            if max(a, b) >= 2048 or min(a, b) <= -2048:
                return False
            law[int(a > 0), int(b > 0)] += K[k]*J[j]
        delta = F(8*int(T>0)-5, 128)
        for x, y in bits(2):
            base = (p if x else 1-p)*(p if y else 1-p)
            if F(law[x, y], 8192) != base+(x-y)*delta:
                return False
    return True


def accepts(score):
    return int(score >= 0)


def cycle(data):
    if accepts(0) != 1:
        return False
    n = 4
    law = Counter()
    cond = Counter()
    for seq in product((-1, 1), repeat=3*n):
        s, t, z = seq[:n], seq[n:2*n], seq[2*n:]
        h = tuple(x*y for x, y in zip(s, t, strict=True))
        y = tuple(accepts(1+2*z[i]+s[i]+t[i]+s[(i+1)%n]-t[(i+1)%n])
                  for i in range(n))
        law[y] += 1
        cond[h, y] += 1
    for y in bits(n):
        base = prod(5 if a else 3 for a in y)
        if law[y] != base + (-1)**sum(y):
            return False
        for h in product((-1, 1), repeat=n):
            p = [5+h[i]*h[(i+1)%n] for i in range(n)]
            mass = prod(x if a else 8-x for x, a in zip(p, y, strict=True))
            if 16*cond[h, y] != mass:
                return False
    return law[1, 1, 1, 1] == data["all"]


def product_identity(data):
    g = 4
    p = F(25, 32)
    for outcomes in product(tuple(bits(2)), repeat=g):
        u = [(p if x else 1-p)*(p if y else 1-p) for x, y in outcomes]
        v = [F(x-y, data["den"]) for x, y in outcomes]
        count = sum(prod(u[i]+h[i]*h[(i+1)%g]*v[i] for i in range(g))
                    for h in product((-1, 1), repeat=g))
        if F(count, 16) != prod(u) + prod(v):
            return False
    return F(8*F(6, 8)-5, 128) == F(1, data["den"])


def probes(data):
    # Signed measure supported on complementary pair outcomes.
    widths = data["widths"]
    g = len(widths)
    m = Counter()
    for choice in bits(g):
        vec = tuple(x for v in choice for x in (v, 1-v))
        m[vec] = dot(vec, sum(widths, ())), (-1)**sum(choice)
    gap = Counter()
    for w, sign in m.values():
        gap[w] += sign
    if sum(abs(x) for x in gap.values()) != 16:
        return False
    for j in (1, 2, 3, 4, 6, 12):
        for mask in combinations(range(2*g), 3):
            totals = Counter()
            for v, (w, sign) in m.items():
                totals[tuple(v[i] for i in mask), w%j] += sign
            if any(totals.values()):
                return False
    return True


def lengths(data):
    # Scaled arithmetic instance for the covering and avoidance rules.
    k, R = 5, 6
    P = factorial(k*R)
    n, q = 4096, 4
    for j in range(1, n+1):
        d = j // gcd(P, j)
        if P*d % j or (d*k > n and gcd(d, factorial(R)) != 1):
            return False
    used = {("R", v) for v in range(1, 65)}
    for d in (1, 3, 8, 11, 125, 4096):
        pairs = [(v+d, v) for v in range(1, n+1)
                 if v%(q*q)<q and (v+d)%q == 0]
        if len(pairs) != n//(q*q):
            return False
        fresh = [(u, v) for u, v in pairs if ("L", u) not in used and ("R", v) not in used]
        for u, v in fresh[:4]:
            used.update((("L", u), ("R", v)))
    return (len(used) == data["used"] and 24*64**2*4 < 2**22
            and F(24, 64)+F(16*12, 2**22) < 1)


def residues(data):
    sig = data["sig"]
    for j in (1, 2, 3):
        if any(sum(sig[i::j]) for i in range(j)):
            return False
    delta = Counter()
    for a, s in enumerate(sig):
        for bit in range(2):
            delta[a+bit] += s*(2*bit-1)
            votes = [int(2048*(a-u)+2*bit-1 > 0) for u in range(len(sig))]
            if sum(votes) != a+bit:
                return False
    return ([delta[i] for i in range(len(sig)+1)] == [-1, 1, 1, 0, -1, -1, 1]
            and all(sum(delta[i] for i in range(r, len(sig)+1, j)) == 0
                    for j in (1, 2, 3) for r in range(j)))


def support(data):
    for n in range(2, 18):
        roots = {F(a, b) for b in range(1, n+1) for a in range(1, b+1)}
        if len(roots) != sum(gcd(a, b)==1 for a in range(1, n+1) for b in range(a, n+1)):
            return False
        if 8*len(roots) < n**2:
            return False
        cols = min(20, len(roots))
        matrix = [[int(i % j == r) for i in range(cols)]
                  for j in range(1, n+1) for r in range(j)]
        if rank(matrix) != cols:
            return False
    return len(roots) == data["roots"]


def lex_rows(n):
    return [tuple((3*i)**(n-j) for j in range(1, n+1)) for i in range(1, n+1)]


def geometry(data):
    rows = lex_rows(8)
    if any(v[j] <= sum(v[j+1:]) for v in rows for j in range(7)):
        return False
    if rank([rows[0], rows[0]]) != 1:
        return False
    return sum(rank([v[j:j+4] for v in chunk]) == 4
               for chunk in combinations(rows, 4) for j in (0, 4)) == data["minors"]


def dp(n, rows, weights):
    final = Counter()
    merged = 0
    for guess in range(n+1):
        start = tuple((i, c+t*guess) for i, (_, c, t) in enumerate(rows))
        states = Counter({(0, 0, start): 1})
        for j in range(n):
            out = Counter()
            for (total, score, pending), count in states.items():
                for bit in (0, 1):
                    live = []
                    score2 = score
                    for i, old in pending:
                        v = rows[i][0]
                        value = old+v[j]*bit
                        lo = value+sum(min(x, 0) for x in v[j+1:])
                        hi = value+sum(max(x, 0) for x in v[j+1:])
                        if lo >= 0:
                            score2 += weights[i]
                        elif hi >= 0:
                            live.append((i, value))
                    key = (total+bit, score2, tuple(live))
                    merged += int(key in out)
                    out[key] += count
            states = out
        for (total, score, pending), count in states.items():
            if total == guess and not pending:
                final[score] += count
    return final, merged


def counting(data):
    n = 7
    words = list(bits(n))
    rows = [(v, -dot(v, words[17*i]), 0) for i, v in enumerate(lex_rows(n))]
    rows.extend([((1, -1, 0, 0, 0, 0, 0), -4, 1),
                 ((0, 0, 0, 0, 0, 2, 1), 1, -1)])
    for weights in ([1]*len(rows), list(range(-4, 5))):
        actual, merged = dp(n, rows, weights)
        exact = Counter()
        for x in words:
            exact[sum(weights[i] for i, (v, c, t) in enumerate(rows)
                      if dot(v, x)+c+t*sum(x) >= 0)] += 1
        if actual != exact or not merged:
            return False
    return sum(w for s, w in actual.items() if s >= 0) == data["count"]


def shift(data):
    n = 8
    left = {1, 3, 5, 7}
    pivots = {1, 2}
    counts = [sum((i+s)%n not in pivots for i in left) for s in range(n)]
    if sum(counts) != len(left)*(n-len(pivots)):
        return False
    for s in range(n):
        chosen = [i for i in left if (i+s)%n not in pivots]
        for x, y in product(bits(len(chosen)), repeat=2):
            a, b = [0]*n, [0]*n
            for i, u, v in zip(chosen, x, y, strict=True):
                a[i] = u
                b[(i+s)%n] = v
            b[1], b[2] = b[0] ^ b[5], b[4] ^ b[7]
            if sum(a[i]*b[(i+s)%n] for i in range(n)) != dot(x, y):
                return False
            if (b[0] ^ b[1] ^ b[5]) or (b[2] ^ b[4] ^ b[7]):
                return False
    return tuple(counts) == data["shifts"]


def leaves(data):
    m = data["voters"]
    def majority(xs):
        return 1 if sum(xs) > 0 else -1
    if majority((-1, 1)) != -1:
        return False
    for xs in product((-7, 3, 5), repeat=m):
        terms = []
        for x in xs:
            a, b = (prod((v+2**i)**4 for i in range(4)) for v in (x, -x))
            terms.append(F(a-b, a+b))
        mean = sum(majority(ys)*prod(F(1+y*r, 2) for y, r in zip(ys, terms, strict=True))
                   for ys in product((-1, 1), repeat=m))
        target = majority([1 if x > 0 else -1 for x in xs])
        if abs(mean-target) > F(2*m, 81):
            return False
    return m == 3


# One independent perturbation per finite obligation, in test order.
CASES = [
    (reductions, "h", 3, 2),
    (triangle, "degree", (1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 5)),
    (filtration, "sizes", ((16, 1), (8, 1), (4, 2), (2, 4), (4, 1)),
     ((16, 1), (8, 1), (4, 2), (2, 3), (4, 1))),
    (leaves, "voters", 3, 2),
    (margins, "power", 100, 99),
    (heads, "headsum", 2680, 2681),
    (restriction, "deleted", 344, 0),
    (hierarchy, "rec", ((1, 10), (4, 14), (11, 24), (28, 48), (69, 106)),
     ((1, 10), (4, 14), (10, 24), (28, 48), (69, 106))),
    (gates, "twins", 20, 19),
    (projection, "local", (7, 15, 31, 63), (8, 15, 31, 63)),
    (shift, "shifts", (3,)*8, (4,)*8),
    (cycle, "all", 626, 625),
    (switch, "kw", K_WEIGHTS, (1, 1, 2, 8, 9, 11)),
    (product_identity, "den", 128, 127),
    (probes, "widths", ((13, 1), (15, 3), (19, 7), (26, 14)),
     ((13, 1), (15, 3), (19, 7), (25, 14))),
    (lengths, "used", 112, 111),
    (residues, "sig", (1, 0, -1, -1, 0, 1), (1, 0, -1, -1, 1, 0)),
    (support, "roots", 96, 97),
    (geometry, "minors", 140, 139),
    (counting, "count", 17, 16),
]


def data_mutations():
    """Triple for mutate.mutate_witness, separate from the list API."""
    witness = {key: value for _, key, value, _ in CASES}
    obligations = {fn.__name__: fn for fn, _, _, _ in CASES}
    changes = {key: (fn.__name__, dict(witness, **{key: other}))
               for fn, key, _, other in CASES}
    return witness, obligations, changes


def data_checks():
    return data_mutations()


def main():
    failed = []
    witness, obligations, changes = data_checks()
    for name, fn in obligations.items():
        ok = fn(witness)
        print(name, "OK" if ok is True else "FAIL")
        if ok is not True:
            failed.append(name)
    for name, changed in changes.values():
        if obligations[name](changed) is not False:
            failed.append(name)
    print("negative controls", len(changes), "failures", len(failed))
    return int(bool(failed))


if __name__ == "__main__":
    exit(main())
