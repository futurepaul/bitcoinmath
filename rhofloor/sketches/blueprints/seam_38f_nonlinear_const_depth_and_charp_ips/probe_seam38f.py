"""Exact finite tests for the two polynomial systems and the rank reduction."""
if not __debug__:
    raise RuntimeError("assertions must be enabled")

from fractions import Fraction
from itertools import product, permutations
from math import prod

# A monomial is a sorted tuple of names, including multiplicities. p=0 means Q.
p = 0


def red(x):
    return x % p if p else x


def inv(x):
    assert red(x)
    return pow(x, -1, p) if p else Fraction(1, x)


def rank(rows):
    a = [list(map(red, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        b = inv(a[r][j])
        a[r] = [red(x * b) for x in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                a[i] = [red(x - a[i][j] * y) for x, y in zip(a[i], a[r])]
        r += 1
    return r


class P:
    def __init__(self, data=0):
        if isinstance(data, str):
            data = {(data,): 1}
        elif not isinstance(data, dict):
            data = {(): data}
        self.terms = {k: red(v) for k, v in data.items() if red(v)}

    def __eq__(self, other):
        return self.terms == poly(other).terms

    def __add__(self, other):
        a = self.terms.copy()
        for m, c in poly(other).terms.items():
            a[m] = a.get(m, 0) + c
        return P(a)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        a = {}
        b = poly(other).terms
        for m, c in self.terms.items():
            for n, d in b.items():
                k = tuple(sorted(m + n))
                a[k] = a.get(k, 0) + c*d
        return P(a)

    __rmul__ = __mul__

    def __pow__(self, k):
        assert k >= 0
        return prod([self]*k, start=P(1))

    def sub(self, values):
        out = {}
        for m, c in self.terms.items():
            term = P(c)
            for x in m:
                term = term * values[x] if x in values else term * P(x)
            for n, d in term.terms.items():
                out[n] = out.get(n, 0) + d
        return P(out)

    def coeff(self, x, k):
        return P({tuple(y for y in m if y != x): c
                  for m, c in self.terms.items() if m.count(x) == k})

    def min_exp(self, names, threshold):
        return P({m: c for m, c in self.terms.items()
                  if all(m.count(x) >= threshold for x in names)})


def poly(x):
    return x if isinstance(x, P) else P(x)


def B(x):
    return x*x - x


def boolean_lift(residual, xs):
    """Replace residual by a polynomial in placeholders w_x with no constant part."""
    ans = P()
    for x in xs:
        for k in range(max((m.count(x) for m in residual.terms), default=0), 1, -1):
            term = residual.coeff(x, k) * P(x)**(k-2)
            residual -= B(P(x))*term
            ans += P("w"+x)*term
    assert residual == 0
    return ans


def divmod_univ(a, b):
    def degree(q):
        assert all(set(m) <= {"u"} for m in q.terms)
        return max(map(len, q.terms), default=-1)
    s = degree(b)
    assert s >= 0
    q = P()
    while degree(a) >= s:
        d = degree(a)
        c = a.terms[("u",)*d] * inv(b.terms[("u",)*s])
        mon = P({("u",)*(d-s): c})
        q += mon
        a -= mon*b
    return q, a


def bezout(a, b):
    r, s, v, w = P(1), P(), P(), P(1)
    while b != 0:
        q, rem = divmod_univ(a, b)
        a, b, r, s, v, w = b, rem, s, r-q*s, w, v-q*w
    assert set(a.terms) == {()}
    z = inv(a.terms[()])
    return r*z, v*z


def interpolate_flags(data, A, B0):
    return sum(data[i, j]*(A if i else 1-A)*(B0 if j else 1-B0)
               for i, j in product(range(2), repeat=2))


def lift_cubic(Q, ts):
    # For a single t, t^2 = t+z and t^3 = t+z+tz after z=B(t).
    for x in ts:
        t, z = P(x), P("z"+x)
        assert Q.min_exp([x], 4) == 0
        Q = sum(Q.coeff(x, k)*b for k, b in enumerate((1, t, t+z, t+z+t*z)))
    return Q


def tail(Q, ts, k):
    return Q.min_exp(ts, k).sub({x: 1 for x in ts})


def low_part_inclusion(Q, names, k):
    # Independent inclusion-exclusion using tiny ordinary coefficient slices.
    if not names:
        return Q
    x, *rest = names
    a = Q.sub({x: 1}) - sum(Q.coeff(x, j) for j in range(k))
    return low_part_inclusion(a, rest, k)


def table(u):
    a, b, c = (1+B(u)*z for z in (1, u, u+1))
    return {(0, 0): b, (0, 1): b, (1, 0): a, (1, 1): c}


def formal_test(odd, overlap):
    ts = ("s", "t")
    T = prod(map(P, ts))
    xs = ("x", "v", "r") if overlap else ("x", "v")
    X, V = P("x"), P("v")
    A, D = (X*P("r"), V*P("r")) if overlap else (X, V)
    u = P("u")
    y, e = P("y"), P("e")
    tab = table(u)
    target, weights = {}, {}
    for i, j in product(range(2), repeat=2):
        if odd:
            g, h = 1+i, 1+j
            f = g + (h-2*g)*u + g*u*u
            q = inv(g)*(1-u) + inv(h)*u
            weights[i, j] = y*q
            target[i, j] = f*q
            assert tail(target[i, j], ["u"], 3) == red(g*inv(h)-1)
        else:
            a, b = tab[i, 1-j], tab[1-i, j]
            v, w = bezout(a, b)
            assert v*a+w*b == 1
            weights[i, j] = y*v + e*w
            target[i, j] = tab[i, j]
            assert tail(target[i, j], ["u"], 3) == int((i, j) != (1, 0))
        assert target[i, j].sub({"u": 0}) == target[i, j].sub({"u": 1}) == 1
    K = interpolate_flags(target, A, D).sub({"u": T})
    L = interpolate_flags(weights, A, D).sub({"u": T})
    if odd:
        g, h = 1+A, 1+D
        rules = {"y": g + (h-2*g)*T + g*T*T}
    else:
        rows = [tab[i, 0]*tab[i, 1] for i in range(2)]
        cols = [tab[0, j]*tab[1, j] for j in range(2)]
        rules = {"y": ((1-A)*rows[0]+A*rows[1]).sub({"u": T}),
                 "e": ((1-D)*cols[0]+D*cols[1]).sub({"u": T})}
    # Nonlinear zero on the graph, with nonzero y^2 coefficient before substitution.
    L += y*(y-rules["y"])
    correction = lift_cubic(1-K, ts)
    assert correction.sub({"zs": 0, "zt": 0}) == 0
    pivot_rules = {"z"+x: B(P(x)) for x in ts}
    assert correction.sub(pivot_rules) == 1-K
    residual = K-L.sub(rules)
    repair = boolean_lift(residual, xs)
    C = L + correction + repair
    all_rules = {**rules, **pivot_rules, **{"w"+x: B(P(x)) for x in xs}}
    assert C.coeff("y", 2) == 1 and C.sub(dict.fromkeys(all_rules, 0)) == 0
    assert C.sub(all_rules) == 1
    off = C.sub({v: 0 for v in all_rules if v not in pivot_rules})
    assert 1-off.sub(pivot_rules) == K and K.min_exp(ts, 4) == 0
    assert tail(K, ts, 3) == low_part_inclusion(K, ts, 3)
    assert any(m.count("r") == 2 for m in tail(K, ts, 3).terms) == overlap
    if not overlap:
        assert all(len(m) == len(set(m)) for m in off.terms)
    # Drop the fourth-power test. The first equation alone works in the table case.
    if not odd:
        K0 = rules["y"]
        easy = y + boolean_lift(1-K0, ts)
        assert easy.sub({"y": K0, **{"w"+x: B(P(x)) for x in ts}}) == 1
        assert easy.sub({"y": 0, "ws": 0, "wt": 0}) == 0
        assert K0.min_exp(ts, 4) != 0
        assert tail(K0, ts, 3).coeff("v", 1) == 0
    return len(C.terms)


def quotient_test():
    ts = ("s", "t", "l")
    T = prod(map(P, ts))
    s, t, l = map(P, ts)
    # Legal very high individual degree on a proper subset of the pivots.
    factors = list(table(T).values())
    factors += [1+T*T*(1-T)]
    for f in factors:
        k = max(m.count("s") for m in f.terms)
        assert k in (2, 3)
        Q = 1+B(s)*s**41*t**9+B(t)*l**12
        if k == 2:
            Q += T*(s-1)*t**7
        K = f*Q
        assert K.min_exp(ts, 4) == 0
        assert tail(K, ts, 3) == tail(f, ts, 3)
        assert tail(K, ts, 3) == low_part_inclusion(K, ts, 3)
        for point in product(range(2), repeat=3):
            assert K.sub(dict(zip(ts, point))) == 1
        bad = f*(Q + T**(4-k)*B(t))
        assert bad.min_exp(ts, 4) != 0
    # The general threshold implication even for cancellation between adjacent powers.
    for k in (1, 2, 3):
        f = 1+T**k
        for a, b, c in product(range(5), repeat=3):
            q = (s**a*t**b*l**c)*(1-T+T**2) + B(l)*s
            assert ((q*f).min_exp(ts, 4) == 0) == (q.min_exp(ts, 4-k) == 0)


def error_tests():
    ts = ("s", "t")
    s, t = map(P, ts)
    T = s*t
    # Force errors both at threshold 2 and at threshold 3 while preserving every
    # pivot-cube value. Check the equations for the *nonzero* error, too.
    extras = [B(s)*t**4, s*B(s)*t**5, s**2*B(s)*t**4]
    nonzero = set()
    for (i, j), f in table(T).items():
        for extra in extras:
            q = 1+extra
            err = tail(q, ts, 3)+f.coeff("s", 1).sub({"t": 1})*tail(q, ts, 2)
            assert tail(f*q, ts, 3) == int(not i or j)+err
            if err != 0:
                nonzero.add("table")
            if p != 2:
                g, h = 1+i, 1+j
                q = (1-T)*inv(g)+T*inv(h)+extra
                k = (g+(h-2*g)*T+g*T*T)*q
                err = (h-2*g)*tail(q, ts, 2)+g*tail(q, ts, 3)
                assert tail(k, ts, 3) == red(g*inv(h)-1)+err
                if err != 0:
                    nonzero.add("odd")
    assert nonzero == ({"table"} if p == 2 else {"table", "odd"})
    if p:
        # On the two-equation instance f_1=1+B(T)*R. This is a formal
        # Frobenius certificate using only powers of the main placeholder.
        a, y, zs, zt = map(P, ("a", "y", "zs", "zt"))
        tab = table(P("u"))
        F = (1-a)*tab[0, 0]*tab[0, 1] + a*tab[1, 0]*tab[1, 1]
        R, rem = divmod_univ(F.sub({"a": 0})-1, B(P("u")))
        J, rem2 = divmod_univ(F.sub({"a": 1})-1, B(P("u")))
        assert rem == rem2 == 0
        R = ((1-a)*R+a*J).sub({"u": T})
        C = y**p-((zs*t+s*s*zt)*R)**p
        assert C.sub({"y": F.sub({"u": T}), "zs": B(s), "zt": B(t)}) == 1
        assert C.sub({"y": 0, "zs": 0, "zt": 0}) == 0 and C.coeff("y", 1) == 0


def affine_controls():
    x, y, z = map(P, ("x", "y", "z"))
    # Frobenius on a field where p is fixed, f=1+x for p odd.
    if p and p != 2:
        f = 1+x
        h = boolean_lift(1-f**(p-1), ["x"])
        cert = y**(p-1)+h
        assert cert.coeff("y", 1) == 0 and cert.sub({"y": 0, "wx": 0}) == 0
        assert cert.sub({"y": f, "wx": B(x)}) == 1
    # Conflicting units. No functional argument can bound the correction via y alone.
    C = y + z - y*z - P("wx")
    assert C.sub({"y": x, "z": 1-x, "wx": B(x)}) == 1
    assert C.sub({"y": 0, "z": 0, "wx": 0}) == 0


def multilinear_control():
    if p in (2, 3):
        return
    values = {}
    ts = ("s", "t")
    T = prod(map(P, ts))
    for i, j in product(range(2), repeat=2):
        g = 1+i
        h = 3+j*(2 if p == 7 else 1)
        f = (1-T)*g+T*h
        Q = inv(g)*(1-T)+inv(h)*T
        K = f*Q
        v = red((h-g)*(inv(h)-inv(g)))
        assert tail(K, ts, 2) == v and K.min_exp(ts, 3) == 0
        assert K == 1+B(T)*v
        assert lift_cubic(1-K, ts).sub({"zs": B(P("s")), "zt": B(P("t"))}) == 1-K
        values[i, j] = v
    assert red(values[0, 0]-values[0, 1]-values[1, 0]+values[1, 1])


def blocks(a, b):
    return ([set(range(i*a, (i+1)*a)) for i in range(b)],
            [set(range(i*b, (i+1)*b)) for i in range(a)])


def rank_tests():
    a, b = 2, 3
    positive, negative = blocks(a, b)
    all_blocks = positive + negative
    stars = [[b+j]+[i for i, r in enumerate(positive) if r & c]
             for j, c in enumerate(negative)]
    assert set(stars[0]) & set(stars[1]) == {1}
    full = (1 << (a+b))-1
    masks = [sum(1 << x for x in s) for s in stars]
    pairs = list(product(range(2), repeat=2))
    fns = [{(i, j): int(not i or j) for i, j in pairs}]
    if p != 2:
        fns.append({(i, j): red((1+i)*inv(1+j)-1) for i, j in pairs})
    matrices = []
    for fn in fns:
        mat = []
        delta = red(fn[1, 1]-fn[1, 0]-fn[0, 1]+fn[0, 0])
        assert delta
        for x in range(1 << (a*b)):
            row = []
            for y in range(1 << (a*b)):
                agree = [all(((x ^ y) >> i) & 1 == 0 for i in z) for z in negative]
                mu = 0
                for s in range(full+1):
                    u, v = (int(t and (m & s) == m) for t, m in zip(agree, masks))
                    mu += (-1)**(len(all_blocks)-s.bit_count())*fn[u, v]
                assert red(mu) == (delta if x == y else 0)
                row.append(red(mu))
            mat.append(row)
        assert rank(mat) == 64
        matrices.append(len(mat))
    # Actual formal product with the shared block read twice, unbounded powers allowed.
    # Use distinct names per block, one-hot inputs for bit positions 0 through 5.
    def variable(k, x):
        label = sum(((x >> j) & 1) << i for i, j in enumerate(sorted(all_blocks[k])))
        return "x%d_%d" % (k, label)
    factors = []
    for st in stars:
        positions = sorted(set.union(*(all_blocks[k] for k in st)))
        terms = {}
        for word in product((0, 1), repeat=len(positions)):
            x = sum(t << h for t, h in zip(word, positions))
            terms[tuple(sorted(variable(k, x) for k in st))] = 1
        factors.append(P(terms))
    H = prod(factors)
    assert len(H.terms) == 256
    pure = [m for m in H.terms if len(set(m)) == 5]
    assert len(pure) == 64 and all(len(m) == 6 for m in pure)
    mat = [[0]*64 for _ in range(64)]
    for m in pure:
        assert sum(m.count(x) >= 2 for x in set(m)) == 1
        labels = tuple(sorted(set(m)))
        x = next(i for i in range(64) if all(variable(j, i) in labels for j in range(b)))
        y = next(i for i in range(64) if all(variable(j, i) in labels for j in range(b, b+a)))
        mat[x][y] += H.terms[m]
    assert rank(mat) == 64 and all(mat[i][i] == 1 for i in range(64))
    return matrices


def component_tests():
    # On each variable compare the Boolean finite difference with the linear and
    # higher-power parts. Check the subsets of repeated coordinates separately.
    names = ("a", "b", "c", "d")
    a, b, c, d = map(P, names)
    f = (1+a+b**4)*(a**17+c+d)*(1+b+c**3+d)**3*(1+d+c*b)
    for mask in range(16):
        g = f
        for i, x in enumerate(names):
            linear = g.coeff(x, 1)
            if (mask >> i) & 1:
                g = g.sub({x: 1})-g.coeff(x, 0)-linear
            else:
                g = linear
        expected = sum(v for m, v in f.terms.items()
                       if all(m.count(x) >= 1 and (m.count(x) > 1) == bool(mask & 1 << i)
                              for i, x in enumerate(names)))
        assert g == expected
    # Interpolate low coefficients by a total-degree extraction first.
    # Check over Q so a tiny base field does not limit the interpolation nodes.
    if p:
        return
    u = P("u")
    target = f.coeff("a", 1).coeff("b", 2).coeff("c", 1).coeff("d", 1)
    assert target != 0
    es = (1, 2, 1, 1)
    def weights(n, degree):
        ans = []
        for i in range(n+1):
            base = prod((u-j)*inv(i-j) for j in range(n+1) if i != j)
            ans.append(base.terms.get(("u",)*degree, 0))
        return ans
    ws = [weights(z, z) for z in es]
    result = 0
    # Common scale interpolates the total homogeneous slice.
    D = max(map(len, f.terms))
    scale = weights(D, sum(es))
    for point in product(*(range(z+1) for z in es)):
        h = f.sub({x: point[i]*u for i, x in enumerate(names)})
        values = [sum(v*j**len(m) for m, v in h.terms.items()) for j in range(D+1)]
        result += prod(ws[i][j] for i, j in enumerate(point))*sum(
            v*w for v, w in zip(values, scale))
    assert target == result


def partitions(items):
    if not items:
        yield ()
        return
    a, *rest = items
    for z in partitions(rest):
        yield ((a,),)+z
        for j in range(len(z)):
            yield z[:j]+((a,)+z[j],)+z[j+1:]


def injection_tests():
    # General constant terms, including zeros. Use nonsymmetric and sometimes
    # rectangular data. Compare partition inversion to exhaustive injections.
    from math import factorial
    for n in range(1, 6):
        m = n+2
        v = [[(i+2)*(j+1)+(i == j)+int(i+1 == j) for j in range(m)] for i in range(n)]
        for k in range(n+2):
            constants = [0]*k + [1+(i % (p-1 if p else 4)) for i in range(m-k)]
            direct = sum(prod(v[i][j] for i, j in enumerate(s)) *
                         prod(constants[j] for j in range(m) if j not in s)
                         for s in permutations(range(m), n))
            def bm(rows):
                return sum(prod((-1)**(len(r)-1)*factorial(len(r)-1) *
                                sum(prod(v[i][j]*inv(constants[j]) for i in r)
                                    for j in range(k, m)) for r in z)
                           for z in partitions(rows))
            total = sum(prod(v[i][j] for j, i in enumerate(s)) *
                        bm([i for i in range(n) if i not in s])
                        for s in permutations(range(n), k))
            assert red(total*prod(constants[k:])) == red(direct)


def fibonacci_tests():
    a, b = 2, 3
    count = 0
    for _ in range(11):
        assert abs(a*a+a*b-b*b) == 1
        left, right = blocks(a, b)
        for z in left:
            hits = [j for j, q in enumerate(right) if z & q]
            assert len(hits) <= 2 and len(hits) == len(set(i % 2 for i in hits))
        assert all(sum(bool(z & r) for z in left) <= 3 for r in right)
        for k in range(1, b//2+1):
            for i in range(k+1):
                assert 4*k*abs(i*a-(k-i)*b) >= b
                count += 1
        a, b = b, a+b
    return count


def main():
    global p
    print("Fibonacci subword checks", fibonacci_tests())
    for p in (2, 3, 5, 7, 0):
        affine_controls()
        multilinear_control()
        sizes = [formal_test(odd, overlap) for odd in ([False] if p == 2 else [False, True])
                 for overlap in (False, True)]
        quotient_test()
        error_tests()
        component_tests()
        injection_tests()
        print("F_"+str(p) if p else "Q", "certificate term counts", sizes,
              "mixed difference ranks", rank_tests())
    print("Seam 38F PASS")


if __name__ == "__main__":
    main()
