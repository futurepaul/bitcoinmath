"""Independent exact small-instance checks. No imports from Stage 1 or Lean."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, prod


def det(a):
    """Bareiss elimination, with exact division at every step."""
    a = [list(r) for r in a]
    sign = previous = 1
    for j in range(len(a) - 1):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                x = pivot*a[i][k] - a[i][j]*a[j][k]
                assert x % previous == 0
                a[i][k] = x // previous
        previous = pivot
    return sign*a[-1][-1]


def pivots(rows, p=0):
    """Independent rows and columns over Q or F_p, without approximate arithmetic."""
    base, ids = {}, []
    for t, row in enumerate(rows):
        v = list(row)
        for j, u in base.items():
            if v[j]:
                v = [u[j]*x - v[j]*y for x, y in zip(v, u)]
                if p:
                    v = [x % p for x in v]
                else:
                    d = gcd(*v) or 1
                    v = [x // d for x in v]
        if p:
            v = [x % p for x in v]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            base[j] = v
            ids.append(t)
    return ids, list(base)


def rank(a):
    return len(pivots(a)[0])


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def invert(a, p):
    n = len(a)
    m = [r+s for r, s in zip(a, eye(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if m[i][j] % p)
        m[j], m[k] = m[k], m[j]
        m[j] = [v*pow(m[j][j], -1, p) % p for v in m[j]]
        for i in range(n):
            if i != j:
                m[i] = [(x-m[i][j]*y) % p for x, y in zip(m[i], m[j])]
    return [r[n:] for r in m]


def perm(a):
    return sum(prod(a[i][j] for i, j in enumerate(s)) for s in permutations(range(len(a))))


def slice5(x):
    a, b, c, d, e = x
    return [[-a, e-d, -c-d], [a+b, -b, a+d], [c-b, -d-e, -e]]


def jac_row(f, x):
    grad = []
    for e in eye(5):
        u = f(slice5([a+b for a, b in zip(x, e)]))
        v = f(slice5([a-b for a, b in zip(x, e)]))
        d = u-v-2*f(slice5(e))
        assert d % 2 == 0
        grad.append(d // 2)
    return [g*x[i]*x[j] for g in grad for i, j in combinations_with_replacement(range(5), 2)]


def jacobian():
    assert sum(abs(a) for x in eye(5) for r in slice5(x) for a in r) == 15
    pts = sorted(product(range(4), repeat=5), key=sum)
    a = [jac_row(perm, x) for x in pts]
    ids, cols = pivots(a, 5)
    assert len(ids) == rank(a) == 65
    b = [[a[i][j] for j in cols] for i in ids]
    c = invert(b, 5)
    assert all((x-y) % 5 == 0 for r, s in zip(matmul(b, c), eye(65)) for x, y in zip(r, s))
    assert det(b) % 5 != 0
    c[0][0] += 1
    assert any((x-y) % 5 for r, s in zip(matmul(b, c), eye(65)) for x, y in zip(r, s))
    d = rank(jac_row(det, x) for x in pts)
    assert d <= 64
    points = eye(5) + [[1]*5]
    mons = list(combinations_with_replacement(range(5), 4))
    ev = [[prod(x[i] for i in m) for m in mons] for x in points]
    assert len(mons) == 70 and rank(ev) == 6 and rank(ev[:-1]+ev[:1]) == 5
    assert all(rank(t) == 3 for t in combinations(points, 3))
    # The factored cubic (x_0 - x_3)(x_1 - x_2)x_4 vanishes to order >= 2 at all
    # six singular points (not isolated ordinary double points; sufficient for
    # the quartic-evaluation rank bound).
    terms = [(1, (0, 1, 4)), (-1, (0, 2, 4)), (-1, (1, 3, 4)), (1, (2, 3, 4))]
    assert all(sum(c*prod(x[j] for j in m if j != i) for c, m in terms if i in m) == 0
               for x in points for i in range(5))
    print(f"A2a  Jac4 ranks over Q: permanent 65, determinant {d}; 65x65 inverse mod 5; 6 singular points, independent quartics 6/70")


def pfaffian(a):
    @cache
    def expand(idx):
        if not idx:
            return 1
        return sum((-1)**(j+1)*a[idx[0]][idx[j]]*expand(idx[1:j]+idx[j+1:])
                   for j in range(1, len(idx)) if a[idx[0]][idx[j]])
    return expand(tuple(range(len(a))))


def koszul(sign):
    projection = [[1, 0, 0, -1, 0, 1, 1, 0, 1],
                  [0, 1, 1, 1, 0, 0, 1, 0, 0],
                  [0, 0, 1, 0, 0, 0, 0, 1, 0]]
    a = [[0]*27 for _ in range(27)]
    for s in permutations(range(3)):
        parity = sum(i > j for i, j in combinations(s, 2))
        for i, j, k in permutations([3*r+c for r, c in enumerate(s)]):
            for b in range(3):
                l, r = (b+1) % 3 * 9 + i, (b+2) % 3 * 9 + j
                v = sign**parity*projection[b][k]
                a[l][r] += v
                a[r][l] -= v
    return a


def commutator_test():
    def trace(a):
        return sum(a[i][i] for i in range(3))

    def lin(*terms):
        return [[sum(s*m[i][j] for s, m in terms) for j in range(3)] for i in range(3)]

    def adj(x, y):
        xy = matmul(x, y)
        return lin((1, xy), (1, matmul(y, x)), (-trace(x), y), (-trace(y), x),
                   (trace(x)*trace(y)-trace(xy), eye(3)))

    a = [[2, -1, 1], [0, 2, 3], [1, 0, 1]]
    b = [[1, 0, 2], [0, -2, 1], [3, -1, 1]]
    c = lin((1, matmul(a, b)), (-1, matmul(b, a)))
    assert rank(c) and trace(c) == trace(matmul(a, c)) == trace(matmul(b, c)) == 0
    x, y = [lin((trace(z), c), (-1, matmul(z, c)), (-1, matmul(c, z))) for z in (a, b)]
    assert adj(eye(3), x) == adj(a, c) and adj(eye(3), y) == adj(b, c)
    assert adj(a, y) == adj(b, x)
    x[0][0] += 1
    assert adj(eye(3), x) != adj(a, c)


def skew_check():
    commutator_test()
    p, d = koszul(1), koszul(-1)
    assert all(p[i][j] == -p[j][i] for i in range(27) for j in range(27))
    assert rank(d) <= 24 and rank(p) == 26
    a, b = [r[1:] for r in p[1:]], [r[1:] for r in d[1:]]
    pf = pfaffian(a)
    assert det(a) == pf*pf == 4 and abs(pf) == 2
    assert det(b) == pfaffian(b) == 0 and not det(a) % 2
    assert det(a[:-1] + [a[0]]) == 0
    print(f"A2b  skew ranks: det3 {rank(d)}, perm3 26; principal determinant 4; Pfaffian {pf}")


def geometry():
    block = [[2, -1, 3], [0, 1, 2], [1, 0, -1]]
    assert det(block)
    for k in range(1, 5):
        for t in (-2, 0, 3):
            a = [[t*x for x in row]+[0]*3 for row in eye(k)] + [[0]*k+r for r in block]
            assert det(a) == t**k*det(block)
            a[0][0] += 1
            if t:
                assert det(a) != t**k*det(block)
    # A coordinate variation in just one matrix entry is affine in
    # its parameter. A unit step gives the exact directional derivative.
    for degenerate in (False, True):
        jac = []
        for x in product(range(4), repeat=4):
            if sum(x) != 3:
                continue
            a, b, c, d = x
            pencil = [[a, c, d], [b, d, a], [0, 0, 0] if degenerate else [c, 0, b]]
            row = []
            for i, j, u in product(range(3), range(3), x):
                changed = [r[:] for r in pencil]
                changed[i][j] += u
                row.append(det(changed)-det(pencil))
            jac.append(row)
        assert len(jac) == 20 and len(jac[0]) == 36
        assert rank(jac) < 20 if degenerate else rank(jac) == 20
    print("A1b  block padding sizes 4..7; four-variable cubic tangent rank 20/20")
    # Converging quadrics x*y-(z-1/k)^2 = det([[x, z-1/k], [z-1/k, y]]).
    # At p_k=(1,0,1/k), the pencil kills e_2, and its kernel directions are span(e_1).
    for k in (1, 2, 4, 8):
        for t in (-4, 0, 3):
            x, y, z = 1+t, 0, Q(1, k)
            assert x*y-(z-Q(1, k))**2 == 0
            assert x*y-z*z == -Q(1, k*k)
            assert x*(y+1)-(z-Q(1, k))**2 != 0
    # Matrix of the linear map v -> L(v) * e_2 for L(x,y,z) = [[x, z], [z, y]].
    e2 = [[0], [1]]
    ker_cols = [[row[0] for row in matmul([[v[0], v[2]], [v[2], v[1]]], e2)] for v in eye(3)]
    ker_mat = [list(row) for row in zip(*ker_cols)]
    r_ker = rank(ker_mat)
    nullity = len(ker_mat[0]) - r_ker
    assert r_ker == 2 and nullity == 1
    assert matmul(ker_mat, [[1], [0], [0]]) == [[0], [0]]
    assert matmul(ker_mat, [[0], [1], [0]]) != [[0], [0]]
    assert matmul(ker_mat, [[0], [0], [1]]) != [[0], [0]]
    print(f"A3a  exact moving smooth zeros and kernel directions, rank {r_ker}, nullity {nullity}")
    for n in range(3, 11):
        x = list(range(1, n))
        for t in (0, -2, 3):
            m = [[t]+x]+[[v]+[t*int(i == j) for j in range(n-1)] for i, v in enumerate(x)]
            assert det(m) == t**(n-2)*(t*t-sum(v*v for v in x))
            affine = [[x[0]-t, 1]+[0]*(n-2), [0, x[0]+t]+x[1:]]
            affine.extend([[v, 0]+e for v, e in zip(x[1:], eye(n-2))])
            assert det(affine) == sum(v*v for v in x)-t*t
            if t:
                m[0][1] += 1
                assert det(m) != t**(n-2)*(t*t-sum(v*v for v in x))
        # Evaluate the even-power Lorentz form F_{2k}(u) = sum_{i<n-1} u_i^(2k) - u_{n-1}^(2k)
        # and its directional derivative at the smooth zero p = (1, 0, ..., 0, 1).
        p_zero = [1] + [0]*(n-2) + [1]
        t_vec = [0] + x[1:] + [0]
        for k in (1, 2, 3):
            def f2k(u):
                return sum(v**(2*k) for v in u[:-1]) - u[-1]**(2*k)
            def df2k(u, dvec):
                return 2*k*(sum(v**(2*k-1)*dv for v, dv in zip(u[:-1], dvec[:-1]))
                            - u[-1]**(2*k-1)*dvec[-1])
            assert f2k(p_zero) == 0 and df2k(p_zero, eye(n)[0]) == 2*k != 0
            assert df2k(p_zero, t_vec) == 0 and f2k(t_vec) > 0
            assert sum(v**(2*k) for v in x) > 0
    print("A3b  Schur identity N=3..10 and positive even powers k=1..3")
    for n in range(5, 11):
        w = [2**i for i in range(n-1)] + [1-2**(n-1)]
        assert sum(w) == 0 and all(sum(s) for k in range(1, n) for s in combinations(w, k))
        bad = [1, -1]+[2]*(n-3)+[-2*(n-3)]
        assert sum(bad) == 0 and sum(bad[:2]) == 0
        for d in (3, 4, 7):
            ms = [m for m in range(1, n+1) if (m < 2 or 2*m+1 <= n)
                  and (m < 3 or 2*m+2 <= n)
                  and (d < 4 or (m < 2 or 2*m+2 <= n) and (m < 3 or 2*m+4 <= n))]
            if n >= 6 or d >= 4:
                assert n-max(ms) >= (n+3)//2
            if d >= 4 and n in (8, 10):
                assert n-max(ms) >= n//2+2
    for v in [[(2, 3), (4, 1), (5, 2)], [(1, 2), (2, 4), (3, 1)]]:
        assert det([[x*x, x*y, y*y] for x, y in v]) == prod(
            a*d-b*c for (a, b), (c, d) in combinations(v, 2))
    print("A3c  binary weights N=5..10; Vandermonde and quartic bounds 6, 7")
    for n in (3, 4):
        a = [[1, -1]+[0]*(n-2)] + [[1]*n for _ in range(n-1)]
        assert not perm(a) and perm([[1]*n]+a[1:])
        basis = []
        for i in range(1, n):
            v = [0]*(n*n)
            v[0], v[i] = 1, -1
            basis.append(v)
            basis.append([int(j//n == i) for j in range(n*n)])
        assert rank(basis) == 2*n-2
        for v in basis:
            assert not perm([v[i*n:i*n+n] for i in range(n)])
        assert rank(basis+[sum(a, [])]) == len(basis)
        v = [sum((i+1)*x for i, x in enumerate(col)) for col in zip(*basis)]
        assert not perm([v[i*n:i*n+n] for i in range(n)])
        bad = [[1, 0, 0]]*3
        assert not any(perm([e]+bad[1:]) for e in eye(3))
    print("A3d  row spaces of dimensions 4 and 6; zero first-row functional detected")


def binary_rank(v):
    piv = {}
    for a in v:
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
    return len(piv)


def coords(n):
    return [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]


def translate(f, a, n):
    return sum(((f >> (x ^ a)) & 1) << x for x in range(1 << n))


def anf(f, n):
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                f ^= ((f >> (x ^ (1 << i))) & 1) << x
    return f


def excess(f, d, n):
    return anf(f, n) & sum(1 << a for a in range(1 << n) if a.bit_count() > d)


@cache
def bias(f, d, n):
    """Average of (-1)^D over all ordered directions, with base point 0."""
    m = 1 << n
    if d == 1:
        return Q((1-2*(f & 1))*(m-2*f.bit_count()), m)
    return sum(bias(f ^ translate(f, a, n), d-1, n) for a in range(m))/m


def circuit_checks():
    ones = (1 << 64)-1
    vars6 = coords(6)
    x, y, z, w, u, v = vars6

    def in_span(vec, basis):
        return binary_rank(basis + [vec]) == binary_rank(basis)

    def check_circuit(gate_list, targets):
        span = [ones] + list(vars6)
        for l, r in gate_list:
            assert in_span(l, span) and in_span(r, span)
            span.append(l & r)
        for out in targets:
            assert in_span(out, span)
        return span

    def wild_indices(gate_list):
        return [i for i, (l, r) in enumerate(gate_list)
                if any(excess(t, 3, 6) for t in (l, r, l & r))]

    a, b = x & y, z & w
    g, h = a & b, a & (b ^ u)
    c, e = (x ^ z) & (w ^ v), (y ^ w) & v
    gates = [(x, y), (z, w), (a, b), (a, b ^ u), (x ^ z, w ^ v), (c, u),
             (y ^ w, v), (e, x)]
    outs = [g ^ h, c & u, e & x]
    check_circuit(gates, outs)
    # Negative controls: unreachable output and forward reference both fail legality.
    bad_unreach_span = check_circuit(gates[:5] + [(x, x)] + gates[6:], [])
    assert not in_span(outs[1], bad_unreach_span)
    pref5_span = check_circuit(gates[:5], [])
    assert not in_span(e, pref5_span)

    wild = wild_indices(gates)
    rho = binary_rank(excess(gates[i][0] & gates[i][1], 3, 6) for i in wild)
    assert wild == [2, 3] and rho == 1 and len(wild) < len(outs)+rho
    assert binary_rank([excess(t, 2, 6) for t in outs]) == 3
    combos = [i*outs[0] ^ j*outs[1] ^ k*outs[2] for i, j, k in product((0, 1), repeat=3)]
    assert all(not excess(t, 3, 6) for t in combos)
    bs = [bias(t, 3, 6) for t in combos[1:]]
    assert max(bs) <= Q(1, 2) and max(bs) >= Q(1, 2)**(8*(len(gates)-3-rho+1))
    assert bias(outs[0] ^ outs[0], 3, 6) == 1 and not len(wild) < 1+rho
    for l, r in combinations(outs, 2):
        assert bias(l ^ r, 3, 6) >= bias(l, 3, 6)*bias(r, 3, 6)
    print(f"B1a  middle wild gates 2, excess rank 1, output dimension 3; max bias {max(bs)}")

    # Explicit chronological clean base [0, 1, 4, 5] followed by 0-gate and 2-gate suffixes.
    base_gates = [gates[0], gates[1], gates[4], gates[5]]
    base_span = check_circuit(base_gates, [outs[1]])
    assert not wild_indices(base_gates)

    f = g ^ h ^ outs[1]
    suffix_cases = [([], outs[1]), ([gates[2], gates[3]], f)]
    suffix_report = []
    cell = 0
    for suf, target in suffix_cases:
        circ = base_gates + suf
        check_circuit(circ, [target])
        assert wild_indices(circ) == list(range(len(base_gates), len(circ)))
        if not suf:
            assert in_span(target, base_span)
            corr = max(abs(Q(32-(target ^ g0).bit_count(), 32)) for g0 in base_span)
            assert corr == Q(1, 1)
        else:
            assert not in_span(target, base_span)
            cells = {}
            for t in range(64):
                key = ((a >> t) & 1, ((b ^ u) >> t) & 1)
                cells[key] = cells.get(key, 0) | (1 << t)
            i, j = max(cells, key=lambda key: cells[key].bit_count())
            cell = cells[i, j]
            guess = i*b ^ j*a ^ outs[1]
            assert in_span(guess, base_span)
            assert cell.bit_count() >= 16 and not (cell & (guess ^ target))
            assert cell & (guess ^ target ^ ones)
            corr = max(abs(Q(32-(target ^ guess ^ s*a ^ t*(b ^ u)).bit_count(), 32))
                       for s, t in product((0, 1), repeat=2))
            assert corr == Q(3, 4)
        assert corr >= Q(1, 2)**len(suf)
        assert bias(target, 3, 6) >= Q(1, 2)**(8*len(circ))
        suffix_report.append((len(suf), corr))
    assert [h for h, _ in suffix_report] == [0, 2]
    assert excess(g, 3, 6) and not excess(f, 3, 6)
    print(f"B1b  suffix lengths {suffix_report[0][0]} and {suffix_report[1][0]}; largest cell {cell.bit_count()}/64; correlations {suffix_report[0][1]}, {suffix_report[1][1]}")

    quad = a ^ b ^ (u & v)
    quad_gates = [(x, y), (z, w), (u, v)]
    check_circuit(quad_gates, [quad])
    assert bias(quad, 2, 6) == Q(1, 64) < Q(1, 2)**(2*2)
    assert bias(f, 3, 6) >= Q(1, 2)**(3*(len(base_gates)+suffix_report[1][0]))
    assert bias(x, 2, 6) == 1 and excess(g, 3, 6)
    print("B1c  unrestricted cancellation and exact S(2,3) bias 1/64; MC 3")


def parity():
    for f in range(256):
        m = [translate(f, a, 3) for a in range(8)]
        assert all((m[i] & m[j]).bit_count() % 2 == (i == j)*(f.bit_count() % 2)
                   for i in range(8) for j in range(8))
        r = binary_rank(u ^ f for u in m)
        assert r == 7 if f.bit_count() % 2 else r <= 3
        assert r == max(0, binary_rank(m)-1)
    assert binary_rank(translate(3, a, 3) ^ 3 for a in range(8)) == 3
    assert binary_rank(translate(1, a, 3) ^ 1 for a in range(8)) > 3
    print("B2b  all 256 three-bit functions; tight derivative dimensions 3 and 7")


def teleport():
    v = coords(6)
    f = v[0] & v[1]
    ones = (1 << 64)-1
    zeros = [i for i in range(64) if not (f >> i & 1)]
    for k in range(1, 5):
        ps, qs = zeros[:k], zeros[k:2*k]
        off = ones ^ sum(1 << a for a in ps+qs)
        assert binary_rank(x & off for x in [ones]+v+[f]) == 8
        masks = [ones ^ (1 << a) ^ (1 << b) for a, b in zip(ps, qs)]
        z = f ^ sum(1 << a for a in ps)
        base = [ones]+v+masks+[z]
        for j, m in enumerate(masks):
            t = z & m
            assert t == f ^ sum(1 << a for a in ps[j+1:])
            assert t & z == t == t & m and binary_rank([ones, z, m]) == 3
            assert binary_rank(base+[t]) == len(base)+1
            base.append(t)
            z = t
        assert z == f
    bad = ones ^ 1 ^ 2
    assert (bad ^ 1) & bad == bad and binary_rank([ones, bad, bad ^ 1, bad]) == 3
    assert ((f ^ 1) & (ones ^ (1 << 3))) != f
    print("B3   k=1..4; exact states, absorption, strict growth; redundant mask control")


if __name__ == "__main__":
    geometry()
    jacobian()
    skew_check()
    circuit_checks()
    parity()
    teleport()
    print("Track 58 independent checks passed.")
