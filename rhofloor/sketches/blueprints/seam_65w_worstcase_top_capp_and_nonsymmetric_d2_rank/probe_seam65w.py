"""Exact finite checks for Seam 65W. No external modules or random seeds."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def check(label, got, want):
    if got != want:
        raise ArithmeticError(f"{label}: expected {want!r}, got {got!r}")


def sign(mask):
    return (-1) ** mask.bit_count()


def bit(x, i):
    return (x >> i) & 1


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mean(xs):
    xs = tuple(xs)
    return F(sum(xs), len(xs))


def record(log, label, actual, oracle, corrupted):
    check(label, actual, oracle)
    check("real corruption " + label, corrupted != oracle, True)
    check("unique name " + label, label in log, False)
    log[label] = actual, oracle, corrupted


def anchor(log):
    # Rate one half. Shared masks for both components.
    rows = [(3, 1), (-2, 2), (1, -3), (4, 2)]
    samples = list(product((-1, 1), repeat=4))
    for eta in product((-1, 1), repeat=2):
        v = [dot(eta, x) for x in rows]
        values = [dot(v, xi) for xi in samples]
        check(("variance", eta), mean(z*z for z in values), dot(v, v))
        check(("centered", eta), sum(values), 0)
        check(("raw", eta), mean((sum(v)+z)**2 for z in values), dot(v, v)+sum(v)**2)
    totals = []
    for nslots in (2, 3):
        colors = list(product(range(nslots), repeat=4))
        for xi in samples:
            # One common choice of section, made after observing xi.
            cols = [[xi[i] * rows[i][(j + int(sum(xi) > 0)) % 2]
                     for i in range(4)] for j in range(nslots)]
            inj = sum(prod(cols[j][i] for j, i in enumerate(p))
                      for p in permutations(range(4), nslots))
            colored = sum(prod(sum(row[i] for i in range(4) if paint[i] == j)
                               for j, row in enumerate(cols)) for paint in colors)
            check(("injections", xi, nslots), colored * nslots**nslots,
                  inj * len(colors))
            totals.append(inj)
    check("genuine signed contraction", min(totals) < 0 < max(totals), True)
    raw = mean((4 + sum(s))**2 for s in samples)
    record(log, "uncentered-second-moment", raw, 20, 4)
    record(log, "zero-displacement", sum((1, 1, -1, -1))**2, 0, 4)
    check("singleton with prescribed signs", [int(w >= 0) for w in (1, -1)], [1, 0])


def cost(x, y, weights):
    return sum(w*w for i, w in enumerate(weights) if bit(x, i) != bit(y, i))


def masks():
    # Affine masks over F_2^2, polynomial x^2+x+1, taking all four columns.
    def mul(a, b):
        raw = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return raw ^ (7 if raw & 4 else 0)
    table = [tuple(mul(a, i) ^ b for i in range(4)) for a, b in product(range(4), repeat=2)]
    for i, j in combinations(range(4), 2):
        check(("pairwise", i, j), set((r[i], r[j]) for r in table),
              set(product(range(4), repeat=2)))
    return table


def partition(log):
    weights = (1, 2, 4, 1)
    pts = (0, 0, 0, 1, 2, 3, 3, 4, 5, 7, 9, 10, 11, 14, 15, 15)
    dist = [[cost(x, y, weights) for x in range(16)] for y in range(16)]
    for x, y in product(range(16), repeat=2):
        z = x ^ y
        check(("metric", x, y), dist[x][y],
              (z & 1) + 2*(z & 2) + 4*(z & 4) + (z >> 3))
    record(log, "weighted-distance", dist[1][14], 22, 8)
    masks4 = masks()
    for radius in (2, 4, 8):
        rates = [min(4, (4*w*w + radius**2 - 1)//radius**2) for w in weights]
        labels = [sum(1 << i for i in range(4) if row[i] < rates[i]) for row in masks4]
        extra = sum(max(F(0), F(r, 4)-F(w*w, radius**2)) for r, w in zip(rates, weights))
        check("rate excess", extra, {2: F(0), 4: F(3, 8), 8: F(21, 32)}[radius])
        for x in range(16):
            prob = mean(int((x & mask) == 0) for mask in labels)
            check(("collision", radius, x), dist[x][0]*prob <= radius**2, True)
            check(("separate", radius, x), 1-prob <= F(dist[x][0], radius**2)+extra, True)
        if radius == 4:
            record(log, "upward-rate-rounding", tuple(rates), (1, 1, 4, 1), (0, 1, 4, 0))
    # Bucket membership and empirical center via input prefixes (duplicates matter).
    bucket = [i for i, x in enumerate(pts) if not x & 4]
    check("bucket indices", bucket, [0, 1, 2, 3, 4, 5, 6, 10, 11, 12])
    def price(ids):
        ps = [mean(bit(pts[t], j) for t in ids) for j in range(4)]
        qs = [mean(bit(pts[t], j) for t in bucket) for j in range(4)]
        ans = sum(w*w*(p+q-2*p*q) for w, p, q in zip(weights, ps, qs, strict=True))
        check(("conditional price", ids), ans,
              mean(dist[pts[i]][pts[j]] for i in ids for j in bucket))
        return ans
    ids = bucket
    pair = price(bucket)
    for j in reversed(range(4)):
        choices = [[i for i in ids if bit(i, j) == v] for v in (0, 1)]
        ids = min(filter(bool, choices), key=price)
        check("center descent", price(ids) <= pair, True)
    center, = (pts[i] for i in ids)
    record(log, "prefix-center-cost", price(ids),
           F(sum(dist[center][pts[i]] for i in bucket), len(bucket)), pair)
    check("actual center", center in pts, True)
    # Exhaustive clipped children with intersecting raw predicates, at two radii.
    raw = []
    for ref, queries in [(center, (1, 3, 9)), (3, (4, 6, 2)), (15, (3, 6, 12))]:
        raw.append({i for i, x in enumerate(pts) if
                    sum(((x ^ ref) & mask) == 0 for mask in queries) >= 2})
    cells = [r.difference(*raw[:i]) for i, r in enumerate(raw)]
    residual = set(range(16)).difference(*raw)
    order = tuple(next((j for j, r in enumerate(raw) if i in r), 3) for i in range(16))
    check("flattened", cells + [residual],
          [{i for i, v in enumerate(order) if v == j} for j in range(4)])
    record(log, "first-removal", tuple(map(len, cells)), tuple(order.count(j) for j in range(3)),
           tuple(map(len, raw)))
    moment = mean(dist[pts[i]][center]**6 for i in cells[0])
    record(log, "verified-4k-moment", moment,
           mean(cost(pts[i], center, weights)**(2*3) for i in raw[0]),
           mean(dist[pts[i]][center] for i in cells[0])**6)
    check("outlier", mean(x**12 for x in (0, 0, 0, 2)), 4**5)
    # Gap skipping, multiple scales, heavy-pattern overflow and exact terminals.
    scales = [1, 2, 4, 2**41, 2**42]
    R, live, path = 8*max(scales), tuple(range(5)), []
    while live:
        R = min(R, 8*max(scales[i] for i in live))
        fixed = tuple(i for i in live if 4*scales[i] >= R)
        path.append((R, fixed))
        live = tuple(i for i in live if i not in fixed)
        R //= 2
    expected = [(2**45, ()), (2**44, (4,)), (2**43, (3,)), (32, ()), (16, (2,)),
                (8, (1,)), (4, (0,))]
    record(log, "scale-gap", path, expected, expected[:3]+expected[4:])
    check("heavy overflow", all(cost(x, 0, [2]*18) > 4*4**2
                                for x in (2**17-1, 2**18-1)), True)


def gram(log):
    # Distances to affine lines through the other two points, all binary triangles.
    weights = (1, 2, 3)
    pts = [tuple(w*bit(i, j) for j, w in enumerate(weights)) for i in range(8)]
    counts = Counter()
    for a, b, c in permutations(pts, 3):
        v, w = (tuple(y-x for y, x in zip(p, a)) for p in (b, c))
        d = dot(v, v)*dot(w, w)-dot(v, w)**2
        minors = sum((v[i]*w[j]-v[j]*w[i])**2 for i, j in combinations(range(3), 2))
        check(("minor", a, b, c), d, minors)
        residuals = []
        for r, t in ((v, w), (w, v)):
            proj = F(dot(r, t), dot(t, t))
            residuals.append(sum((x-proj*y)**2 for x, y in zip(r, t)))
        check("inverse trace", sum(1/z for z in residuals), F(dot(v, v)+dot(w, w), d))
        check("volume", d >= min(residuals)**2, True)
        counts[d] += 1
    record(log, "gram-volume", sum(counts.values()), 8*7*6, sum(counts))
    # A one-dimensional affine tube with a nonzero rounding loss.
    rounded = set()
    for t in (F(i, 12) for i in range(-6, 19)):
        y = (t, 2*t, 3-3*t)
        label = sum((1 << j) for j, w in enumerate(weights) if 2*y[j] >= w)
        rounded.add(label)
        for i, p in enumerate(pts):
            check("tube rounded", cost(i, label, weights) <=
                  4*sum((x-z)**2 for x, z in zip(y, p)), True)
    record(log, "rounding-tie", sorted(rounded), [3, 4, 7], [3, 4])
    # Two independent score displacements from the same vector, translated box.
    vectors = list(product((-1, 1), repeat=6))
    scores = [(sum(x[:3])+1, sum(x[3:])-1) for x in vectors]
    box = sum(abs(a) <= 2 and abs(b) <= 2 for a, b in scores)
    record(log, "translated-box", box, 7*7, 3*3)
    even = [v for v in vectors if prod(v) == 1]
    for j in range(6):
        check(("matched moment", j), mean(dot(v, (1, 2, -1, 0, 3, 1))**j for v in even),
              mean(dot(v, (1, 2, -1, 0, 3, 1))**j for v in vectors))


def adaptive(log):
    # Correlated bottom bank, two freely scaled groups, one exceptional output.
    rows = [(a, b, int(a+b+c >= 2), int(2*a-b+c >= 1), c)
            for a, b, c in product((0, 1), repeat=3)]
    drift = (1, -1, 0, 1)
    witness = Counter()
    for xi in product((-1, 1), repeat=4):
        for z, r in [((1, -2), (1, -1)), ((F(3, 2), -1), (0, 1))]:
            w = [(1, 2, 8, 12)[i]*(z[i//2]*xi[i]+r[i//2]*drift[i]) for i in range(4)]
            scores = [dot(row[:4], w) for row in rows]
            pieces = [[s for row, s in zip(rows, scores) if row[4] == j] for j in range(2)]
            opt = sum(max(sum(abs(s-t) <= 1 for s in seg) for t in range(-64, 65))
                      for seg in pieces)
            exact = sum(max(sum(t <= s <= t+2 for s in seg) for t in seg) for seg in pieces)
            # Scores on these fixtures are half-integral. Check the full grid too.
            grid = sum(max(sum(abs(2*s-t) <= 2 for s in seg) for t in range(-128, 129))
                       for seg in pieces)
            check("grid band", grid, exact)
            witness["round"] += grid-opt
            witness["moving"] += exact
            witness["common"] += max(sum(t <= s <= t+2 for s in scores) for t in scores)
            for ts in product(*[sorted(set(seg)) for seg in pieces]):
                bits = tuple(int(s >= ts[row[4]]) for row, s in zip(rows, scores))
                direct = []
                for a, b, g, j, c in rows:
                    value = z[0]*(xi[0]*a+2*xi[1]*b)+r[0]*(a-2*b)
                    value += z[1]*(8*xi[2]*g+12*xi[3]*j)+12*r[1]*j
                    direct.append(int(value - (ts[1]-ts[0])*c >= ts[0]))
                check(("cut vector", xi, ts), bits, tuple(direct))
                witness["accepted"] += sum(bits)
                witness["strict"] += sum(s > ts[row[4]] for row, s in zip(rows, scores))
    record(log, "moving-band", witness["moving"], 100, witness["common"])
    record(log, "moving-ties", witness["accepted"], 2266, witness["strict"])
    check("strict cuts", witness["strict"], 1314)
    check("shared band", witness["common"], 85)
    for y in rows:
        # Convex interpolation inside one multiplier box, two variable axes.
        def f(a, b):
            return (a*(y[0]-2*y[1])+b*(8*y[2]+12*y[3])-2)**12
        corners = [f(a, b) for a, b in product((1, 2), (-2, -1))]
        check("moment vertex", f(F(5, 4), F(-3, 2)) <= max(corners), True)


def step():
    # C5 from recurrence, then integrate its squared quotient as in the report.
    a, b = [1], [0, 1]
    for _ in range(4):
        c = [0] + [2*x for x in b]
        for i, x in enumerate(a):
            c[i] -= x
        a, b = b, c
    check("C5", b, [0, 5, 0, -20, 0, 16])
    integ = defaultdict(F)
    for i, x in enumerate(b[1:]):
        for j, y in enumerate(b[1:]):
            integ[i+j+1] += F(x*y, i+j+1)
    def primitive(x):
        return sum(v*x**j for j, v in integ.items())
    def H(x):
        return (primitive(x)-primitive(-1))/(primitive(1)-primitive(-1))
    return H


def reference(x):
    # Independent coefficient oracle for C5(v)^2 / v^2.
    def integral(v):
        return 25*v-F(200, 3)*v**3+112*v**5-F(640, 7)*v**7+F(256, 9)*v**9
    return F(1, 2)+integral(x)/(2*integral(1))


def charge(z, t, B, h, k, H):
    if abs(t) > B/2:
        return int(t < 0), (2*z/B)**(2*k), None
    delta = 8*B/(k*h)
    def Q(shift):
        return H((z+shift-t)/(2*B))
    return (Q(0), Q(2*h)-Q(-2*h)+delta+(16*z/B)**(2*k),
            Q(8*h)-Q(-8*h)+2*delta)


def large_step(log):
    # At k=513 the majorant really is below 1 away from the band.
    # Integrate (1+C_{2k})/(2*x*x) by the closed coefficient formula.
    k = 513
    terms = [F((-1)**(k-i)*k*comb(k+i, k-i)*4**i, 2*(k+i)*(2*i-1))
             for i in range(1, k+1)]
    def primitive(x):
        y = 0
        for c in reversed(terms):
            y = y*x*x+c
        return y*x
    den = 2*primitive(F(1))
    check("integral bound", den >= F(k, 4), True)
    def H(x):
        return F(1, 2)+primitive(x)/den
    v = []
    for z in (-16, -6, 0, 6, 16):
        q, e, b = charge(F(z), F(0), F(16), F(1), k, H)
        check(("nontrivial band", z), b >= 1, abs(z) <= 6)
        check(("nontrivial error", z), abs(int(z >= 0)-q) <= e, True)
        v.append(int(b >= 1))
    record(log, "separating-majorant", v, [0, 1, 1, 1, 0], [1]*5)


def polynomials(log):
    H = step()
    B, h, k = F(8), F(1, 4), 5
    vals = {}
    for z, t in product(map(F, (-10, -8, -4, -1, 0, 1, 2, 4, 8, 10)),
                        map(F, (-6, -4, -1, 0, 1, 4, 6))):
        q, e, b = charge(z, t, B, h, k, H)
        if abs(t) <= 4:
            u = (z-t)/16
            ref = (reference(u), reference(u+F(1, 32))-reference(u-F(1, 32))
                   + F(256, 5)+(2*z)**10, reference(u+F(1, 8))-reference(u-F(1, 8))+F(512, 5))
            inside = abs(z) <= 8 and abs(z-t) <= 6*h
            check(("domain", z, t), inside, int(-8 <= z <= 8)*int(2*t-3 <= 2*z <= 2*t+3))
            check(("band majorant", z, t), b >= int(inside), True)
        else:
            ref = (int(t < 0), (z/4)**10, None)
        check(("exact charges", z, t), (q, e, b), ref)
        check("absolute error", abs(q-int(z >= t)) <= e, True)
        vals[z, t] = (q, e, b)
    record(log, "interior-scaling", vals[1, 1][1], 2*reference(F(1, 32))-1+F(256, 5)+1024,
           vals[1, 1][1]-1024+32)
    record(log, "exterior-power", vals[-8, 6][1], 1024, 32)
    record(log, "grid-majorant", vals[0, 0][2], 2*reference(F(1, 8))-1+F(512, 5),
           vals[0, 0][2]-F(256, 5))
    check("weak tie charge", vals[4, 4][0], F(1, 2))
    # A nonidentical correlated pair, kept in input order and filtered by a parity.
    pairs = [(vals[x-1, 0][0], vals[(x ^ 1)-1, 1][0]) for x in range(4)]
    mixed = mean(p*q for p, q in pairs)
    witness = mean(reference(F(x-1, 16))*reference(F((x ^ 1)-2, 16)) for x in range(4))
    record(log, "joint-moment", mixed, witness,
           mean(p for p, _ in pairs)*mean(q for _, q in pairs))
    for mask in range(16):
        a, b, c, d = (bit(mask, j) for j in range(4))
        for parity in (0, 1):
            sub = [(p, q) for x, (p, q) in enumerate(pairs) if x.bit_count() % 2 == parity]
            v = mean(a+(b-a)*p+(c-a)*q+(a-b-c+d)*p*q for p, q in sub)
            direct = mean(a*(1-p)*(1-q)+b*p*(1-q)+c*q*(1-p)+d*p*q for p, q in sub)
            check(("shared parity", mask, parity), v, direct)
    def xor(q, r):
        return q+r-2*q*r
    check("identical xor", mean(xor(x, x) for x in (0, 1)), 0)
    check("surrogate xor", xor(F(1, 2), F(1, 2)), F(1, 2))


def walsh(seq):
    v = list(seq)
    h = 1
    while h < len(v):
        for base in range(0, len(v), 2*h):
            for i in range(base, base+h):
                a, b = v[i], v[i+h]
                v[i], v[i+h] = a+b, a-b
        h *= 2
    check("power of two", h, len(v))
    return v


def cycle(u, m, d):
    mask = (1 << (d-1))-1
    return u ^ sum(1 << (d*i+d-1) for i in range(m)
                   if ((u >> (d*((i+1) % m))) & mask) == 0)


def reference_cycle(u, m, d):
    v = [(u // (2**d)**i) % (2**d) for i in range(m)]
    half = 2**(d-1)
    return sum(((x+half*(v[(i+1) % m] % half == 0)) % (2**d)) * (2**d)**i
               for i, x in enumerate(v))


def signed_diagonal(log):
    # Full signed matrices, including off-diagonal entries, not just norms.
    n = 4
    J = [[0]*(2*n) for _ in range(2*n)]
    G = [[0]*(2*n) for _ in range(2*n)]
    for u in range(n):
        ell = [int(i == 2*u)-int(i == 2*u+1) for i in range(2*n)]
        for i, j in product(range(2*n), repeat=2):
            J[i][j] += sign(u)*ell[i]*ell[j]
            for h in range(n):
                G[i][j] += sign(u)*ell[i]*int(j == 2*(u ^ h)+1)
    jref = [[sign(i)*(-1)**(j % 2)*int(i//2 == j//2) for j in range(8)] for i in range(8)]
    gref = [[sign(i)*(j % 2) for j in range(8)] for i in range(8)]
    record(log, "signed-null-diagonal", J, jref,
           [[abs(x) for x in row] for row in J])
    record(log, "signed-null-translation", G, gref, [r[::-1] for r in G])
    check("G mass", list(map(sum, G)), [4*sign(i) for i in range(8)])
    check("G columns", list(map(sum, zip(*G))), [0]*8)
    check("J mass", list(map(sum, J)), [0]*8)


def rank(matrix):
    basis = {}
    for r in matrix:
        row = list(map(F, r))
        for i in range(len(row)):
            x = row[i]
            if x:
                if i not in basis:
                    basis[i] = [t/x for t in row]
                    break
                row = [t-x*y for t, y in zip(row, basis[i], strict=True)]
    return len(basis)


def cyclic(log):
    for m, d in ((3, 2), (2, 3)):
        N = 2**(m*d)
        perm = tuple(cycle(u, m, d) for u in range(N))
        ref = tuple(reference_cycle(u, m, d) for u in range(N))
        record(log, f"permutation-{m}", perm, ref, tuple(range(N)))
        check("involution", tuple(perm[p] for p in perm), tuple(range(N)))
        phase = [[sign(p & v) for v in range(N)] for p in perm]
        for u, row in enumerate(phase):
            check("Hadamard spectrum", walsh(row), [N*int(t == perm[u]) for t in range(N)])
        check("orthogonal rows", [dot(phase[i], phase[j]) for i, j in combinations(range(N), 2)],
              [0]*comb(N, 2))
        if m == 3:
            check("cyclic direction", perm[1] != 1 ^ 2 ^ 32, True)
            # Selector between singleton windows. Keep tag positions separate.
            table = []
            for u, v in product(range(N), repeat=2):
                x = perm[u] & v
                ys = [sign((x >> (2*i)) & 3) for i in range(3)]
                table.append(ys[1] if ys[0] == 1 else ys[2])
            matrix = [table[i:i+N] for i in range(0, len(table), N)]
            # At label zero there are 4 rows of the second block. Each
            # nonzero selector adds 3 independent contrasts per window.
            rr = rank(matrix)
            record(log, "selector-rank", rr, 4+3*6, 4)
            for u, v in [(0, 1), (17, 30), (43, 57), (62, 61)]:
                base = [sign((ref[u] & v) & (3*4**i)) for i in range(3)]
                independent = [prod((-1)**(bit(perm[u], j)*bit(v, j)) for j in (2*i, 2*i+1))
                               for i in range(3)]
                check(("unshifted letters", u, v), base, independent)
                tagged = []
                for b in range(8):
                    for a in range(8):
                        ys = [base[i]*(-1)**(bit(a, i)+bit(b, i)) for i in range(3)]
                        tagged.append(ys[1] if ys[0] == 1 else ys[2])
                expected = {18: 32*base[1], 36: 32*base[2], 27: 32*base[0]*base[1],
                            45: -32*base[0]*base[2]}
                check(("tag Fourier", u, v), {i: x for i, x in enumerate(walsh(tagged)) if x},
                      expected)
            record(log, "tag-signs", tuple(walsh(tagged)[i] for i in (18, 36, 27, 45)),
                   tuple(expected.values()), tuple(-x for x in expected.values()))
        else:
            # Real score has only sets {0,1}, {0}, and the empty set.
            # Evaluate (14) at every full-support label, without tags.
            vals = []
            for u in range(N):
                row = []
                for v in range(N):
                    x = ref[u] & v
                    a, b = sign(x & 7), sign(x >> 3)
                    row.append(3*a*b-2*a+5)
                    vals.append(a)
                coeff = walsh(row)
                for t in range(N):
                    if (t & 7) and (t >> 3):
                        check(("maximal fiber", u, t), coeff[t], 3*N*int(perm[u] == t))
                check("restricted singleton", row[:8], [5+sign(perm[u] & v) for v in range(8)])
            record(log, "boundary-cost", sum(bool(x) for x in walsh(vals)), 160, 64)
            check("single block labels", Counter(p & 7 for p in perm), Counter({i: 8 for i in range(8)}))
            check("single block rank", rank([vals[i:i+N] for i in range(0, N*N, N)]), 8)


def hidden(log):
    def shift(u):
        return u ^ int((u & 12) == 0 and (u >> 4) == 3)
    check("hidden bijection", sorted(map(shift, range(64))), list(range(64)))
    changes, diff = 0, 0
    for u, v in product(range(64), range(16)):
        x = sign((u & v) & 3)
        y = sign((shift(u) & v) & 3)
        z = sign((u & v) & 12)
        changes += int(x != y)
        diff += abs((1-x)*(1-z)-(1-y)*(1-z))
    record(log, "invisible-fiber", (changes, diff), (32, 0), (0, 0))
    check("pinned control", walsh([sign(shift(i*16) & 1) for i in range(4)]), [2, 2, 2, -2])


def biased(log):
    # No tag, one tag, no tag. Compare the full joint law to (17).
    mus = (F(1, 4), F(0), F(1, 4))
    def f(x):
        a, b, c = x
        return 1 if 2*a*b+c-a >= 0 else -1
    support = list(product((-1, 1), repeat=3))
    probs = {x: prod((1+mu*t)/2 for t, mu in zip(x, mus)) for x in support}
    spectral = []
    for mask in range(8):
        active = [i for i in range(3) if bit(mask, i)]
        numerator = sum(probs[x]*f(x)*prod(x[i]-mus[i] for i in active) for x in support)
        spectral.append(numerator**2/prod(1-mus[i]**2 for i in active))
    check("biased Parseval", sum(spectral), 1)
    check("nonuniform", probs[(1, 1, 1)], F(25, 128))
    for a in (2, 3, 5):
        def pair(i, x, y):
            return mus[i]*int(x == y == 1)+(1-mus[i])*F(a-1 if x == y else 1, 2*a)
        mismatch = sum(prod(pair(i, x[i], y[i]) for i in range(3))
                       for x, y in product(support, repeat=2) if f(x) != f(y))
        def ns(mu):
            return sum(v*(1-prod(1-F(2, a)/(1+mu[i]) for i in range(3) if bit(mask, i)))
                       for mask, v in enumerate(spectral))/2
        check(("frozen coupling", a), mismatch, ns(mus))
    record(log, "biased-tail", mismatch, ns(mus), ns((0, 0, 0)))
    # Exhaustively compare the bin-color construction with the fair flip law.
    counts = Counter()
    for colors in product(range(3), repeat=3):
        for original, labels, j in product(support, support, range(3)):
            start = tuple(original[i]*labels[c] for i, c in enumerate(colors))
            end = tuple(start[i]*(-1 if c == j else 1) for i, c in enumerate(colors))
            counts[start, end] += 1
    for x, y in product(support, repeat=2):
        check("color coupling", counts[x, y], 24*2**sum(u == v for u, v in zip(x, y)))


def g(j):
    return (-1)**(j//2)


def even(mask):
    return mask | (((mask & 32767).bit_count() % 2) << 15)


def lift(mask):
    return even(mask & 32767) | (even(mask >> 16) << 16)


def physical_score(x, coeffs, jumps):
    # Compare signed majorities using the actual affine offsets.
    score = 0
    for b, weight in coeffs.items():
        hamming = b.bit_count()
        signed_sum = x.bit_count()-2*(x & b).bit_count()
        stair = 1+sum(v for j, v in jumps if signed_sum >= j-hamming)
        score += weight*g(hamming)*stair
    return score


def letter(i):
    # Local seven-bit truth table, exact Walsh integers over denominator 128.
    indices = [2*i, 2*i+1, 2*((i+1) % 5), 10+i, 16+2*i, 17+2*i, 26+i]
    table = []
    for x in range(128):
        low, high, control, a, v, w, b = (bit(x, j) for j in range(7))
        table.append((-1)**(a+b+v*low+w*(high ^ (1-control))))
    return {sum(bit(s, j) << ix for j, ix in enumerate(indices)): v
            for s, v in enumerate(walsh(table)) if v}


def weak_sign(value):
    return 1 if value >= 0 else -1


def compile_score(log):
    check("weak threshold", list(map(weak_sign, (-1, 0, 1))), [-1, 1, 1])
    check("twisted tie", weak_sign(-1*0) != -weak_sign(0), True)
    # m=2 per window. The exact quadratic P(t) is 1+2Y_iY_j.
    L = 2**(1+8*3)
    letters = [letter(i) for i in range(5)]
    raw = defaultdict(int)
    raw[0] = L
    for indices, factor in [((1, 2), 1), ((3, 4), 1), ((0, 1, 2), 1), ((0, 3, 4), -1)]:
        for terms in product(*(letters[i].items() for i in indices)):
            mask, coeff = 0, factor*(L//128**len(indices))
            for b, value in terms:
                mask ^= b
                coeff *= value
            raw[lift(mask)] += coeff
    coeffs = {b: c for b, c in raw.items() if c}
    for b in coeffs:
        check(("both even", b), ((b & 65535).bit_count() % 2, (b >> 16).bit_count() % 2), (0, 0))
        check("idempotent", lift(b), b)
        check("already padded", even(b & 65535), b & 65535)
    jumps = [(i, g(i)-g(i-1)) for i in range(1, 33) if g(i) != g(i-1)]
    check("jump positions", jumps, [(2*i, 2*(-1)**i) for i in range(1, 17)])
    for i, j in product(range(17), repeat=2):
        check("twist rank", g(i+j), g(i)*g(j)*(-1)**((i % 2)*(j % 2)))
    def decode(pool):
        return (pool & 32767) ^ (32767*bit(pool, 15))
    observed, oracle = [], []
    cases = [0, 1, 3, 2049, 1 << 10, 1 << 11, 1 << 13, 0x17298153, 0xDEAD2BAD, 0x87549128,
             0x81531729, 0x2BADDEAD, 0x91288754, 0xFFFFFFFF]
    for x in cases:
        u, v = decode(x & 65535), decode(x >> 16)
        y = reference_cycle(u & 1023, 5, 2) & v
        tags = (u ^ v) >> 10
        neg = [(bit(tags, i) + (y & (3 << (2*i))).bit_count()) % 2 for i in range(5)]
        t = sum(neg[3:]) if neg[0] else sum(neg[1:3])
        truth = L*(2*t-1)*(2*t-3)
        plain = sum(c*sign(b & x) for b, c in coeffs.items())
        check(("compiled Walsh", x), plain, truth)
        observed.append(physical_score(x, coeffs, jumps))
        oracle.append(truth*g(x.bit_count()))
    record(log, "integer-top-score", tuple(observed), tuple(oracle),
           tuple((x > 0)-(x < 0) for x in oracle))
    record(log, "exact-support", len(coeffs), 1+2*16**2+2*16**3, 1+2*16**2)
    check("both signs and magnitudes", set(observed), {-L, L, 3*L, -3*L})
    # Inspect every letter pattern at a larger central interval with actual tails.
    loss = 0
    for t in range(9):
        value = prod(2*t-2*j-1 for j in range(2, 6))
        check("integer oscillator", (value > 0)-(value < 0), (-1)**min(6, max(2, t)))
        if weak_sign(value) != (-1)**t:
            loss += comb(8, t)
    record(log, "window-tail", loss, 16, 18)


def splits(log):
    # Linear array with two features, every binary column repeated twice.
    cols = (0, 0, 1, 1, 2, 2, 3, 3)
    codes = [sum(((v & c).bit_count() % 2) << i for i, c in enumerate(cols))
             for v in range(4)]
    check("onto", len(set(codes)), 4)
    for v in range(1, 4):
        check(("bias", v), codes[v].bit_count(), 4)
    hist = Counter()
    for mask in range(256):
        kernel = [v for v in range(4) if not (codes[v] & mask)]
        fibers = Counter(x & mask for x in codes)
        check("fiber size", set(fibers.values()), {len(kernel)})
        check("kernel bound", mask.bit_count()*len(kernel) <= 8, True)
        hist[len(kernel)] += 1
    record(log, "pin-fibers", (hist[1], hist[2], hist[4]), (216, 36, 4), (256, 0, 0))
    # A signed fold into a restricted Walsh table, checked in both orientations.
    for left, right in [(15, 240), (240, 15), (85, 51), (51, 85)]:
        pins = (255 ^ left, 255 ^ right)
        folded = defaultdict(int)
        for i, j in product(range(4), repeat=2):
            a, b = codes[i], codes[j]
            folded[a & left, b & right] += sign(i & j)*sign(a & pins[0])*sign(b & pins[1])
        for x, y in product([i for i in range(256) if (i & left) == i],
                            [i for i in range(256) if (i & right) == i]):
            def feature(z):
                return sum(((z & codes[1 << j]).bit_count() % 2) << j for j in range(2))
            check(("pin", x, y), sum(c*sign(a & x)*sign(b & y) for (a, b), c in folded.items()),
                  4*sign(feature(x | pins[0]) & feature(y | pins[1])))


def data_checks():
    log = {}
    for run in (anchor, partition, gram, adaptive, polynomials, large_step, signed_diagonal,
                cyclic, hidden, biased, compile_score, splits):
        run(log)
    witness = {label: row[0] for label, row in log.items()}
    obligations = {label: (lambda candidate, key=label, want=expected: candidate[key] == want)
                   for label, (_, expected, _) in log.items()}
    mutations = {"damage-"+key: (key, {**witness, key: altered})
                 for key, (_, _, altered) in log.items()}
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for key, predicate in obligations.items():
        check(key, predicate(witness), True)
    for label, (expected, specimen) in mutations.items():
        check(label, [k for k, pred in obligations.items() if not pred(specimen)], [expected])
    for name in ("uncentered-second-moment", "prefix-center-cost", "first-removal",
                 "gram-volume", "moving-band", "moving-ties", "joint-moment",
                 "selector-rank", "boundary-cost", "invisible-fiber", "biased-tail",
                 "exact-support", "pin-fibers"):
        print(name, witness[name])
    print("PASS", len(mutations), "targeted exact checks")


if __name__ == "__main__":
    main()
