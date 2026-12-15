"""Small exact checks for the 17C report. Python standard library only."""
import ast
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from pathlib import Path
from random import Random

P = F(55, 100)
T0 = F(174, 1000)
L = F(9513, 1000)
H = F(25691, 10000)
EPS = F(1, 100000)
CUT = F(735, 1000)
LO, HI = F(17, 100), F(24, 100)
FAST, MID, LAST = F(804, 1000), F(68, 100), F(545, 1000)


def price(t):
    b = P * ((1 + T0) * t - 2 * T0) / (t * (1 - t))
    r = 2 * (P + b) / (2 - t)
    c = 1 + P * T0**2 + b * t**2 - 2 * r * t
    for w, sigma in ((-2, -1), (0, 1), (2, 1)):
        assert c == 1 + P * (w + T0)**2 + b * (w + t)**2 - 2 * r * sigma * (w + t)
    return c, r, b


def check_prices():
    # lo <= q <= hi, g <= X q, P f <= Y q
    regions = [(FAST, F(0), LO, 1, 1), (FAST, F(0), None, CUT, 1),
               (MID, LO, HI, 1, 1 - CUT), (LAST, HI, None, 1, 1 - CUT)]
    margins = []
    for t, lo, hi, x, y in regions:
        c, r, b = price(t)
        d = -H - c
        assert L * lo + d > 0
        for aa, bb, cc in [(L * x, x * (d - r*r / b), F(1)),
                           (L * b * y, L * P + y * (d * b - r*r), d * P)]:
            q = max(lo, -bb / (2 * aa))
            if hi is not None:
                q = min(q, hi)
            margins.append(((aa * q + bb) * q + cc) * 10**6 // 1)
    assert margins == [58165, 108334, 10485, 87, 16348, 296837, 24, 4478]
    bound = (L + EPS) / (H - EPS)
    assert bound < F(37029, 10000)
    print("price regions", len(regions), "exact ratio", bound, float(bound))


def outer(x, y):
    return [[a*b for b in y] for a in x]


def combine(*terms):
    return [[sum(c * mat[i][j] for c, mat in terms) for j in range(len(terms[0][1]))]
            for i in range(len(terms[0][1]))]


def pair(x, mat, y):
    return sum(a * b * v for a, row in zip(x, mat) for v, b in zip(row, y))


def inv_pd(mat):
    n = len(mat)
    rows = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(mat)]
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [u - rows[j][i]*v for u, v in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def state(s, d):
    inv = inv_pd([row[1:] for row in s[1:]])
    h = s[0][1:]
    mu = s[0][0] - pair(h, inv, h)
    trace = sum(a*b for row, vec in zip(inv, d[1:]) for a, b in zip(row, vec[1:]))
    return inv, mu, L * trace - mu


def signing(m, gates):
    def unit(i):
        return [F(j == abs(i)) * (-1 if i < 0 else 1) for j in range(m+1)]

    def shifted(w, t):
        return [w[0]+t] + w[1:]

    ident = [[F(i == j and i > 0) for j in range(m+1)] for i in range(m+1)]
    rows = []
    for pin, i, j in gates:
        u = unit(pin)
        w = [x+y for x, y in zip(unit(i), unit(j))]
        v = shifted(w, T0)
        rows.append((u, w, combine((1, outer(u, u)), (P, outer(v, v)))))
    d = combine(*[(1, mat) for _, _, mat in rows])
    s = combine((1, d), (EPS, ident))
    inv, mu, phi = state(s, d)
    assert mu >= 0 and phi <= L * m
    used = set()
    target = []
    spent = F(0)
    cost = F(0)
    for u, w, mat in rows:
        g = pair(u[1:], inv, u[1:])
        f = pair(w[1:], inv, w[1:])
        q = g + P * f
        t = FAST if q <= LO or g <= CUT*q else MID if q <= HI else LAST
        used.add(t)
        c, r, b = price(t)
        a = r*r*f/(1+b*f)
        if g:
            a = max(a, r*r/b - 1/g)
        a = ceil(a/EPS)*EPS
        spent += q
        cost += c + a
        assert c + a <= L*q - H + EPS
        v = shifted(w, t)
        d = combine((1, d), (-1, mat))
        choices = []
        for sign in (-1, 1):
            new = combine((1, s), (a, outer(u, u)), (b, outer(v, v)),
                          (-sign*r, outer(u, v)), (-sign*r, outer(v, u)))
            inv1, mu1, phi1 = state(new, d)
            choices.append((phi1, sign, new, inv1, mu1))
        old = phi
        phi, sign, s, inv, mu = min(choices)
        assert phi <= old - L*q
        target.append(sign)
    assert phi == -mu and mu >= L*(spent-m)
    assert mu > cost + EPS*m
    for spin in product((-1, 1), repeat=m):
        z = (1,) + spin
        hits = []
        for (u, w, _), sign in zip(rows, target):
            pin = sum(x*y for x, y in zip(u, z))
            tail = sum(x*y for x, y in zip(w, z))
            hits.append(sign * pin == (1 if tail >= 0 else -1))
        assert not all(hits)
    return used


def trials():
    rng = Random(1703)
    used = set()
    for m in (0, 1, 3, 5, 6, 7):
        n = max(1, ceil(F(37029, 10000)*m))
        for case in range(5):
            gates = []
            for i in range(n):
                a, b, c = (rng.randint(-m, m) for _ in range(3))
                if case == 0 and m >= 3:
                    a, b, c = rng.sample(range(1, m+1), 3)
                elif case == 1 and m:
                    a, b, c = 1+i % m, 1, -1
                gates.append((a, b, c))
            used |= signing(m, gates)
    assert used == {FAST, MID, LAST}
    print("signed sweeps 30, all three branches, no hits")

def gf_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def mixed():
    # Matching k contains leaf (i, i+k) in the complete bipartite graph.
    n = 31
    triples = [(i, j, i ^ j) for i in range(1, n+1) for j in range(i+1, n+1) if j < i ^ j]
    basis = [(i & -i, i ^ (i & -i), i) for i in range(1, n+1) if i.bit_count() > 1]
    assert len(basis) == n - 5
    assert gf_rank(sum(1 << x for x in t) for t in basis) == len(basis)
    assert gf_rank(sum(1 << x for x in t) for t in triples) == len(basis)
    m = n*n+2*n
    assert len(set(tuple(sorted(pair)) for t in triples for pair in combinations(t, 2))) == 3*len(triples)
    # Directly check all overlapping prescriptions in a representative matching.
    # The other matchings follow by a cyclic column translation.
    sources = [frozenset([i]) for i in range(2*n)]
    sources.extend(frozenset([i, n+j]) for i in range(n) for j in range(n))
    wires = [2*n+(n+1)*i for i in range(n)]
    prescribed = {}
    for t in triples:
        leaves = [wires[i-1] for i in t]
        for a, b, c in [(leaves[i], leaves[i-2], leaves[i-1]) for i in range(3)]:
            assert not sources[a] & sources[b]
            for w in range(m):
                if w in (a, b):
                    continue
                key = tuple(sorted((a, b, w)))
                active = bool(sources[c] & sources[w])
                if active:
                    assert not (sources[w] & sources[a] and sources[w] & sources[b])
                    if w < 2*n:
                        assert not (sources[w] & (sources[a] | sources[b]))
                value = (t, c, w) if active and w != c else (t,) if active else ()
                assert prescribed.setdefault(key, value) == value
    assert n*len(triples) >= 4*m-n*n
    # Four checks on seven pins per matching, five consecutive cyclic shifts.
    masks = [sum(1 << (i-1) for i in t) for t in basis if max(t) <= 7]
    local = [sum(((x & mask).bit_count() % 2) << j for j, mask in enumerate(masks))
             for x in range(128)]
    words = {sum(local[a & (b >> j)] << (4*j) for j in range(5))
             for a in range(128) for b in range(2048)}
    assert len(masks) == 4 and len(words) < 1 << 20
    hole = next(i for i in range(1 << 20) if i not in words)
    print("projected rectangle words", len(words), "first hole", hex(hole))
    print("mixed dimensions", m, n*n+n*len(basis), (2*m, 3*m, 4*m),
          "matching triple keys", len(prescribed))


def trees():
    # Edge incidence rows at internal vertices. Vertex order is immaterial.
    for q in range(2, 10):
        if q == 2:
            masks = [1, 1]
            constraints = []
        else:
            masks = [1 << i for i in range(q)]
            prefix = masks[0] ^ masks[1]
            for i in range(2, q-1):
                masks.append(prefix)
                prefix ^= masks[i]
            masks = [x if x != 1 << (q-1) else (1 << (q-1))-1 for x in masks]
            constraints = []
            state = 1
            for i in range(1, q-1):
                new = 1 << (q+i-1) if i < q-2 else 1 << (q-1)
                constraints.append(state ^ (1 << i) ^ new)
                state = new
        assert len(constraints) == gf_rank(constraints) == q-2
        assert gf_rank(masks) == q-1
        assert len(set(masks)) == 2*q-3 and 0 not in masks
        for equation in constraints:
            bits = [x for i, x in enumerate(masks) if equation >> i & 1]
            assert len(bits) == 3 and bits[0] ^ bits[1] ^ bits[2] == 0
    # The 4096 example uses the same prefix chain forms in 64 blocks per row.
    n, d = 4096, 1024
    cells = n*n
    t = cells*d - n*d*(d-1)//2
    p = 2*t-cells
    b = h = n*64
    c = b*63
    m = 2*n*d+b+h+c+p
    qout, lout = t+cells, c+t-cells
    eff = 2*n*d+b+h+p+n*63
    assert (m, qout+lout) == (30077616128, 30085480448)
    assert m-lout < eff and qout < eff
    print("16D m,Q,L,dim,distinct", m, qout, lout, m-lout, eff)


def residual(rows, n, decode=False):
    # Evolving ordered column basis. Record only the coordinates of each row.
    basis = [1 << i for i in range(n)]
    ans = []
    r = 0
    for row in rows:
        if decode:
            y = row
            x = 0
            for i, v in enumerate(basis):
                if y >> i & 1:
                    x ^= v
            ans.append(x)
        else:
            y = 0
            x = row
            # Tiny replay by exhaustive inversion of the current basis.
            for z in range(1 << n):
                w = x
                for i, v in enumerate(basis):
                    if z >> i & 1:
                        w ^= v
                if not w:
                    y = z
                    break
            else:
                raise AssertionError("not a basis")
            ans.append(y)
        tail = y >> r
        if tail:
            i = r + (tail & -tail).bit_length() - 1
            basis[r], basis[i] = basis[i], basis[r]
            basis[r] = x
            r += 1
    return tuple(ans)


def rank_chart():
    n, d = 4, 1
    good = 0
    for rows in product(range(1 << n), repeat=n):
        y = residual(rows, n)
        assert residual(y, n, True) == rows
        if gf_rank(rows) <= d:
            assert sum(bool(row >> d) for row in y) <= d
            good += 1
    assert good == 226
    n, d = 16, 4
    assert n+d*(n-d)+n*d <= 2*n*d
    assert (1 << (n*d))*((1 << (n-d))-1)**n > 1 << (2*n*d)
    # The extra unit row arrives at a fresh basis position.
    bad = tuple(1 << (i+d) if i <= d else 0 for i in range(n))
    assert gf_rank(bad) == d+1
    assert sum(bool(v >> d) for v in residual(bad, n)) == d+1
    print("rank chart 65536 round trips, low rank", good)


def cuts():
    # Complete binary tree: ordered placements of the centroid's three pieces.
    for gate in (0, 1):
        for word in range(1 << 8):
            left, right = word & 3, (word >> 2) & 3
            context = word >> 4
            for x, y, z in product((0, 1), repeat=3):
                u, v = (left >> x) & 1, (right >> y) & 1
                w = u ^ v if gate else u & v
                a = (context >> (2*z)) & 1
                b = (context >> (2*z+1)) & 1
                assert (a ^ ((a ^ b) & w)) == (context >> (2*z+w)) & 1
    for k in range(1, 40):
        # At most four essential bits in each residual equation.
        pads = max(0, (k-3)//2)
        assert k <= 4 + 2*pads
        if pads:
            assert k > 4 + 2*(pads-1)
    print("centroid contexts, affine pad slot counts ok")


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    names = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    calls = {c.func.id for c in ast.walk(tree) if isinstance(c, ast.Call) and isinstance(c.func, ast.Name)}
    assert not names - calls, names - calls
    print("unused top-level functions", len(names - calls), "of", len(names))


if __name__ == "__main__":
    check_prices()
    trials()
    mixed()
    trees()
    rank_chart()
    cuts()
    audit()
