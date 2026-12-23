"""Finite exact witnesses for 93W. All controls run under optimization too."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import prod, comb
from collections import Counter

count = bad = 0


def check(ok, label):
    global count
    if not ok:
        raise ArithmeticError(label)
    count += 1


def reject(ok, label):
    global bad
    check(not ok, "missed negative: " + label)
    bad += 1


def tr(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in tr(b)] for r in a]


def rank(a, p=0):
    a = [list(row) if p else list(map(F, row)) for row in a]
    n = 0
    for j in range(len(a[0])):
        k = next((k for k in range(n, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[n], a[k] = a[k], a[n]
        v = a[n]
        t = pow(v[j], -1, p) if p else F(1, v[j])
        for row in a[n+1:]:
            r = row[j]*t
            for i in range(j, len(v)):
                u = row[i]-r*v[i]
                row[i] = u % p if p else u
        n += 1
    return n


def lagrange(xs, x):
    return [prod(F(x-z, y-z) for z in xs if z != y) for y in xs]


def dial():
    space = list(product(range(2), repeat=6))
    weights = [(9, 5, 3, 2, 1, 1), (1, 2, 1, 2, 3, 1)]
    scores = [[2*sum(x*y for x, y in zip(row, w))-t for w, t in
               zip(weights, (21, -501))] for row in space]
    u = 40

    def size(i, j):
        return 0 if j < 0 else (u//20)*2*weights[i][j]

    def mass(b):
        return [prod((v*v+z*z)**u for v, z in zip(row, b)) for row in scores]

    choices = {}
    for i, j in product(range(-1, 6), repeat=2):
        if i == j >= 0:
            continue
        b = (size(0, i), size(1, j))
        choices[i, j] = F(sum(mass(b)), 1 << (u*((i >= 0)+(j >= 0))))
    i, j = max(choices, key=choices.get)
    check(i == 0 and j == -1, "one active dial")
    b = size(0, i)
    w = mass((b, 0))
    for k, (a, c) in enumerate(scores):
        check(abs(a) <= 2*b and 2*abs(c) > size(1, 4), "toggle margins")
        d = scores[k ^ 32][0]
        m = (a*a+b*b)*(d*d+b*b)
        x = a*d+b*b
        v, z = 1, 2*x
        for _ in range(1, u):
            v, z = z, 2*x*z-m*v
        check(4*z*z <= (u+1)**2*m**u, "sine kernel")
    check(sum(w) >= (1 << u)*sum(mass((0, 0))), "off")
    check(sum(mass((b, size(1, 4)))) <= sum(w)*(1 << u), "on")
    reject(choices[-1, -1] >= choices[i, j], "nonoptimal dials")
    v = [row[0] for row in scores]
    check(sum((a-v[i ^ (1 << t)])**2 for i, a in enumerate(v)
              for t in range(6)) <= 4*sum(a*a for a in v), "degree energy")
    reject(4*len(space)*6 <= 4*len(space), "parity as linear")

    # n=5, shift 2, free x0,x3,y2,y0. Frozen x1=y3=1 contributes one.
    omitted = []
    for a, b, c, d in product(range(2), repeat=4):
        x, y = [a, 1, 0, b, 0], [d, 0, c, 1, 0]
        ip = sum(x[i]*y[(i+2) % 5] for i in range(5)) % 2
        uni = int(2*x[0]+x[1] >= 3)
        inv = int(x[1]-y[2] >= 1)
        check((uni, inv) == (a, 1-c), "unary skips")
        # exact string witnesses, with both kinds of skip at the output
        score = uni-a+inv+c-1
        for r in product(range(2), repeat=4):
            if not (r[0]*r[2]+r[1]*r[3]) % 2:
                score += int((uni, b, 1-inv, d) == r)
        check((score >= 1) == bool(ip), "restricted IP")
        omitted.append((score-uni >= 1) == bool(ip))
    reject(all(omitted), "skip erased")
    reject(all(a*b == a for a, b in product(range(2), repeat=2)), "second live bit")


def blocks():
    for r in (1, 2, 4):
        t = 3*r
        for s in (-7, -1, 2, 9):
            f, z = 1+s**4, F(1, 1024)
            err = [[F(0)]*t for _ in range(t)]
            poly = [[F(0)]*t for _ in range(t)]
            for i, j in product(range(t), repeat=2):
                if i//3 == j//3:
                    err[i][j] = (f*1024)**(i-j)*F(1, f) if i >= j else (
                        z**(j-i)*F(1, f**(j-i+1)))
                    if i > j:
                        poly[i][j] = -err[i][j]
            check(rank(err) == r and rank(poly) == 2*r, "leaf replication")
            rem = [[err[i][j]+poly[i][j]-F(i == j, f) for j in range(t)]
                   for i in range(t)]
            check(max(sum(map(abs, row)) for row in rem) < z, "residual")
            reject(all(not any(row) for row in rem), "exact reciprocal")
            reject(rank([[F(i == j, f)-poly[i][j] for j in range(t)]
                         for i in range(t)]) <= r, "rank without residual")
    for a in range(1, 129):
        q = lambda s: prod((s+(1 << i))**4 for i in range(8))
        check(F(2*q(-a), q(a)+q(-a)) <= F(2, 81), "Newman")
    reject(F(2*q(-65536), q(65536)+q(-65536)) <= F(2, 81), "wrong leaf")
    for m in range(2, 12):
        x = [16**i for i in range(m)]
        y = [s*s for s in x]
        c = lagrange(y[1:], 1)
        check(sum(map(abs, c)) < 2, "basis")
        reject(sum(abs(b)*F(3, 2*a) for b, a in zip(c, x[1:])) >= F(1, 2),
               "one lower odd degree")
        for a in x:
            check(a*sum(F(v, s) for v, s in zip(lagrange(y, a*a), x)) == 1,
                  "sharp sign")
    def compare(a, b, mod):
        a, b = a+16, b+16
        return int(a % mod == b % mod)+sum(
            ((a >> i) & 1)*(1-((b >> i) & 1))
            for i in range(4) if (a >> (i+1)) % mod == (b >> (i+1)) % mod)
    check(all(compare(i, j, 32) == int(i >= j)
              for i, j in product(range(16), repeat=2)), "hash comparison")
    reject(compare(0, 8, 1) == 0, "label collision")


def certificate():
    for n in (1, 2, 4):
        q = 1 << n
        u = [[int(i & j == j) for j in range(q)] for i in range(q)]
        h = [[(-1)**((i & j).bit_count()) for j in range(q)] for i in range(q)]
        diag = [(-2)**i.bit_count() for i in range(q)]
        check(mul([[x*y for x, y in zip(row, diag)] for row in u], tr(u)) == h,
              "integer Fourier")
        for a in range(q):
            b = mul([[x*y for x, y in zip(row, h[a])] for row in h], h)
            check(all(b[i][j] == q*(i ^ a == j)
                      for i, j in product(range(q), repeat=2)), "XOR")
    for i, j in product(range(8), repeat=2):
        y = j ^ i
        x = i ^ y
        check((x, y ^ x) == (j, i), "swap")
    reject((x, y) == (j, i), "two XORs")
    # Rank multiplicity via exact determinants on the perturbation line.
    def det3(x):
        return sum(sign*prod(x[i][j] for i, j in enumerate(order))
                   for sign, order in ((1, (0, 1, 2)), (1, (1, 2, 0)),
                       (1, (2, 0, 1)), (-1, (2, 1, 0)), (-1, (1, 0, 2)),
                       (-1, (0, 2, 1))))
    a = [[(i+1)*(j+2) for j in range(3)] for i in range(3)]
    d = lambda t: det3([[a[i][j]+t*(i == j) for j in range(3)] for i in range(3)])
    check(d(0) == 0 and d(1)-d(-1) == 2, "multiplicity two")
    a[0][0] += 1
    reject(d(1)-d(-1) == 2, "extra rank")
    z = [17, 8, 4, 2, 1, 0]
    check(sum((a-2*b)*(1 << i) for i, (a, b) in enumerate(zip(z, z[1:]))) == z[0],
          "digit telescope")
    reject(sum(a-2*b for a, b in zip(z, z[1:])) == z[0], "missing exponent")

def crossing():
    # Single-hook weight three, labels (i,2-i), order a,d,c,b.
    p, m = 1009, 12
    points = list(range(1, m+2))
    ys = [x*x for x in points]
    basis = []
    for y in ys:
        v = [1]
        for t in ys:
            if y != t:
                inv = pow(y-t, -1, p)
                v = [((a-t*b)*inv) % p for a, b in zip([0]+v, v+[0])]
        basis.append(v)
    orders = []
    for order in permutations(range(4)):
        sign = (-1)**sum(order[i] > order[j] for i, j in combinations(range(4), 2))
        orders.append((order, sign))

    def det(x, key):
        y = x*x
        a = [[0]*4 for _ in range(4)]
        for i, j in permutations(range(4), 2):
            r, s = key[i], 2-key[j]
            u, v = i, j
            if u > v:
                u, v, r, s = v, u, s, r

            def b(r, s, rev=False):
                return sum(comb(r, k)*comb(r+s-k, r)*(-1)**(s-k)*
                           y**(k if rev else s-k) for k in range(min(r, s)+1))
            z = x**(2*r+1)
            w = {(0, 1): b(r, s, True), (0, 2): (r == s)*z,
                 (0, 3): (y-1)*z*b(r, s), (2, 3): (1-y)*b(r, s, True),
                 (1, 3): -(r == s)*z, (1, 2): x**(2*s+1)*b(s, r)}
            a[i][j] = (1 if i < j else -1)*w[u, v] % p
        return sum(sign*prod(a[i][j] for i, j in enumerate(perm))
                   for perm, sign in orders) % p

    coeff = {}
    for key in product(range(3), repeat=4):
        a, d, c, b = key
        values = [det(t, key) for t in points]
        row = [sum(x*y for x, y in zip(values, col)) % p for col in tr(basis)]
        coeff[key] = row
        check(sum(row) % p == (a+c == 2 and d+b == 2), "hook identity")
        for t in (-3, 14, 15):
            check(sum(v*t**(2*i) for i, v in enumerate(row)) % p == det(t, key),
                  "degree and evenness")
    sep = []
    for j in range(m+1):
        mat = [[coeff[a, d, c, b][j] for c, b in product(range(3), repeat=2)]
               for a, d in product(range(3), repeat=2)]
        sep.append(rank(mat, p))
    for a, d, c, b in coeff:
        check(coeff[a, d, c, b] == coeff[a, b, c, d][::-1], "reversal")
    check(all(x <= y for x, y in zip(sep, [1, 3, 7])), "graded cut")
    reject(all(v == v[::-1] for v in coeff.values()), "unexchanged labels")
    reject(sep[1] <= 1, "drop rank summands")
    return sep


def grids():
    # Feedforward 2x2 grid, four switches, Z(x)=x-1 so Z(2)=1.
    z = [1, -4, 6, -4, 1]
    for k in range(1, 9):
        truncated = sum(v << i for i, v in enumerate(z[:k]))
        check((truncated-1) % (1 << k) == 0, "integer drop")
    reject((sum(z[:4])-1) % 16 == 0, "incorrect weights")
    for scale in (1, 3, 5, 11):
        for a in range(-3, 4):
            for d in range(min(scale, 2)+1):
                def pos(x, s):
                    return (x+scale-s)//scale
                check(sum(pos(a+d, s) != pos(a, s) for s in range(scale)) == d, "half-site cuts")
    reject(5*(pos(0, 0) != pos(2, 0)) == 2, "fixed shift")
    for p in range(1, 8):
        for q in range(1, 8):
            check(2*((p+q)**2 + (p-q)**2) == 4*(p*p+q*q), "parallelogram")
    tree = [0, 1, 4, 7]
    for a, b, c, d in permutations(tree):
        check(abs(a-c)+abs(b-d) <= max(abs(a-b)+abs(c-d), abs(a-d)+abs(b-c)),
              "tree inequality")
    cycle = lambda i, j: min((i-j) % 4, (j-i) % 4)
    reject(cycle(0, 2)+cycle(1, 3) <= 2*cycle(0, 1), "cycle is tree")
    for m in range(4, 16):
        w = lambda i, j: (j-i)*(m-j+i)
        for a, b, c, d in combinations(range(m), 4):
            cost = w(a, c)+w(b, d)
            check(cost-w(a, b)-w(c, d) == 2*(c-b)*(m-d+a), "uncross 1")
            check(cost-w(a, d)-w(b, c) == 2*(b-a)*(d-c), "uncross 2")


def routing():
    # h=3 in one orbit. Left multiplication on coordinates (01,12,02).
    group = list(product(range(2), repeat=3))
    def step(g, i):
        a, b, c = g
        return (a ^ 1, b, c ^ b) if i == 0 else (a, b ^ 1, c)
    for a, b, c in group:
        y = a, b, c
        for i in (0, 1, 0, 1):
            y = step(y, i)
        check(y == (a, b, 1-c), "commutator")
    for bits in product(range(2), repeat=8):
        f = dict(zip(group, bits))
        e = sum((f[g]-f[step(g, i)])**2 for i in range(2) for g in group)
        check(sum(bits)*(8-sum(bits)) <= 16*e, "orbit gap")
    reject(step((0, 1, 0), 0) == (1, 1, 0), "ignore corner")
    load = lambda a, b: (3*a+b+2*a*b) % 7
    bins = Counter()
    for a, b in permutations(range(8), 2):
        bins[tuple(sorted((a, b)))] += load(a, b)
    bound = 2*sum(load(a, b)**2 for a, b in permutations(range(8), 2))
    check(sum(v*v for v in bins.values()) <= bound, "two preimages")
    reject(sum(v*v for v in bins.values()) <= bound//2, "one preimage")
    # Agreement check on two dependent regions.
    histories = [(i, j) for i in range(3) for j in range(i+1)]
    local = [(i, i2, j) for i in range(3) for i2, j in histories]
    check([(i, j) for i, k, j in local if i == k] == histories, "tags")
    reject(len(local) == len(histories), "independent views")


def diagonal():
    # Indexed local coefficient tables, split counter and digit convolution.
    a, b = [-13, 4, 3], [9, 1, -2]
    def digits(x):
        return [(i, 1 if x > 0 else -1) for i in range(abs(x).bit_length())
                if (abs(x) >> i) & 1]
    total = 0
    for t in range(5):
        exact = sum(x*y for i, x in enumerate(a) for j, y in enumerate(b) if i+j == t)
        table = Counter()
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                if i+j == t:
                    for r, s in digits(x):
                        for u, v in digits(y):
                            table[r+u] += s*v
        check(sum(v*(1 << k) for k, v in table.items()) == exact, "successor")
        total += F(exact, 1 << (t+3))
    check(total == F(sum(x << (2-i) for i, x in enumerate(a))*
                     sum(x << (2-i) for i, x in enumerate(b)), 128), "split counters")
    dist = lambda x: min(x % 1, (-x) % 1)
    check(dist(total-(total+1+F(1, 16))) < F(1, 4), "tiny terms")
    reject(dist(total-(total+F(1, 2))) <= F(1, 4), "diagonal half")
    reject(dist(total-(total+F(1, 2)+F(1, 16))) <= F(1, 4), "diagonal margin")

def pgl(p):
    # Images of infinity,0,1 determine homogeneous columns.
    pts = [(i, 1) for i in range(p)]+[(1, 0)]
    inv = [0]+[pow(i, -1, p) for i in range(1, p)]
    for (a, c), (b, d), (e, f) in permutations(pts, 3):
        t, u = e*d-b*f, a*f-e*c
        row = []
        for x, y in pts:
            v = (t*c*x+u*d*y) % p
            row.append((t*a*x+u*b*y)*inv[v] % p if v else p)
        yield row


def feedback():
    # Triple transitivity at each nested size, including infinity.
    for p in (31, 37, 43):
        seen = set()
        for g in pgl(p):
            if len(set(g)) != p+1:
                raise ArithmeticError("singular map")
            seen.add((g[0], g[3], g[-2]))
        check(len(seen) == (p+1)*p*(p-1), "PGL triple")
    left, right = [[2*i+1 for i in range(16) if i.bit_count() % 2 == parity]
                   for parity in range(2)]

    def moments(w, mod, k):
        return [[sum(x**j for x in w if x % mod == i) for j in range(k+1)]
                for i in range(mod)]

    for m in (1, 2):
        check(moments(left, m, 3) == moments(right, m, 3), "third moments")
    reject(moments(left, 2, 4) == moments(right, 2, 4), "one more raw bit")
    reject(moments(left, 3, 3) == moments(right, 3, 3), "extra modulus")

    # Conditional marginal counts for each raw pattern on a fixed triple.
    def orbit_counts(w):
        hist = Counter()
        for g in pgl(31):
            a, b, c = [g.index(j) for j in (1, 5, 7)]
            for x in w:
                hist[(a < x, b < x, c < x)] += 1
        return hist

    hist = orbit_counts(left)
    check(hist == orbit_counts(right), "leaf marginal")
    for bits in product(range(2), repeat=3):
        t = sum(bits)
        falling = lambda x, k: prod(range(x-k+1, x+1))
        check(hist[bits] == sum(falling(w, t)*falling(32-w, 3-t) for w in left),
              "all cube patterns")

    # Adversarial identity branch after two transcript-dependent probes.
    live = set(range(44))
    exposed = set()
    rows = len(left)
    for i, size in enumerate((44, 38, 32)):
        rows *= falling(size, 3)
        check(len(live) == size and not live & exposed, "nested unexposed block")
        if size > 32:
            start = (sum(live)+hist[(0, i, 0)]) % 44
            mask = {(start+5*j) % 44 for j in range(6)}
            exposed.update(mask)
            live = set(sorted(live-mask)[:size-6])
    gap = F(falling(32, 3), 1 << (rows-1).bit_length())
    check(0 < gap <= 1 and not live & exposed, "dyadic distinguishing mass")
    reject(Counter(left) == Counter(right), "actual count histogram")

    # Two marker-selected banks. One mask after seeing the marker succeeds,
    # every fixed one-slot probe fails on some bank. Pair duplication hides mod 2.
    def data(bank, parity):
        ans = []
        for w in product(range(2), repeat=4):
            if sum(w) % 2 == parity:
                row = [bank, bank]+[0]*16
                row[2+8*bank:10+8*bank] = [v for v in w for _ in range(2)]
                ans.append(row)
        return ans

    def distinguish(bank, mask):
        a, b = data(bank, 0), data(bank, 1)
        for t in combinations(range(18), 3):
            def hist(rows):
                return Counter((sum(row) % 2, tuple(row[i] for i in t+mask))
                               for row in rows)
            if hist(a) != hist(b):
                return True
        return False

    for i in range(2):
        reject(distinguish(i, ()), "parity before query")
        check(distinguish(i, (2+8*i,)), "adaptive read")
    for j in range(18):
        reject(all(distinguish(i, (j,)) for i in range(2)), "fixed single probe")


def scalar_controls():
    # A small real OR product from independent masks, exact failure probabilities.
    def fail(w, rates):
        return prod(1-w*p*(1-p)**(w-1) for p in rates)
    rates = [F(1, 1 << i) for i in range(5)]*6
    check(max(fail(w, rates) for w in range(1, 17)) < F(1, 8), "OR thinning")
    reject(fail(16, [F(1, 2)]*len(rates)) < F(1, 8), "one OR scale")
    # Absolute coefficients pay for contraction even if values cancel.
    x = [8, -8, 0, 0]
    reject(abs(sum(x)) == sum(map(abs, x)), "unsigned coefficient budget")
    for k in range(1, 6):
        check(sum(comb(k, j)*2**j for j in range(k+1)) == 3**k, "failure MGF")


def budgets():
    # g~sqrt(n), l~n^(1/10). Replication pays the full width only inside
    # the magnitude queries. Compare exponent scalings without logarithms.
    for u in (2, 4, 8, 16, 32):
        n, g, l = u**20, u**10, u**2
        w, d = u**8, u**4
        check(w*w == g*l**3 and w*d == g*l, "balanced leaf")
        check((l*(w+l*l*d))**2 == 4*n, "tenth exponent")
        reject(l*(l*w+l*l*d) <= 2*g, "full leaf budget")
    # Drop terms with many small errors in a tensor product.
    for n in (4, 8, 16):
        tail = lambda e: sum(comb(n, j)*e**j*(1-e)**(n-j)
                             for j in range(n//2, n+1))
        check(tail(F(1, 64)) <= F(1, 1 << n), "precision sum")
        reject(tail(F(1, 2)) <= F(1, 1 << n), "large residual")



def data_checks():
    w = dict(lhs=(2**8)**2, rhs=(2**10)*(2**2)**3, pgl=sum(1 for _ in pgl(5)), lag=lagrange([1, 2, 3], 0), rk=rank([[1, 2], [3, 4]]))
    obs = {
        "bal": lambda x: x["lhs"] == x["rhs"],
        "pgl": lambda x: x["pgl"] == 120,
        "lag": lambda x: sum(x["lag"]) == 1,
        "rk": lambda x: x["rk"] == 2,
    }
    dmg = {
        "bad_u": ("bal", dict(w, lhs=0)),
        "bad_pgl": ("pgl", dict(w, pgl=119)),
        "bad_lag": ("lag", dict(w, lag=w["lag"][1:])),
        "bad_rk": ("rk", dict(w, rk=1)),
    }
    return w, obs, dmg


if __name__ == "__main__":
    budgets()
    dial()
    blocks()
    certificate()
    print("crossing ranks", *crossing())
    grids()
    routing()
    diagonal()
    feedback()
    scalar_controls()
    print("feedback collision: 3 raw bits, moduli 1 and 2")
    print("passed", count, "including", bad, "negative controls")

