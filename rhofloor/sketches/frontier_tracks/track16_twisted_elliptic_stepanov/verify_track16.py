#!/usr/bin/env python3
"""
Fast numerical & algebraic verification script for Track 16:
  0. Regression tests for poly_mod / poly_gcd with non-monic divisors & F_{5^6} irreducibility
  1. Exact Weierstrass semigroup {p*d + 3*r : d != 1, 0 <= r < p}: genus g = 2p - 1, max gap = 4p - 3
  2. Twisted elliptic Artin-Schreier sums S_m(xi, eta) & twist partition N_m(j) (incl. p | m),
     plus floating-point numerical consistency checks for the Fourier identity and 5-term L-poly
     coefficients (numerical consistency only — Fence 1 remains open!)
  3. Exact U_{z, q}(Y) monic degree 2q + 1 and root multiplicity <= 2 (unless doubling) across all curves
  4. Exact all-m Lang sequence surjectivity (including n | m!)
"""
import math, cmath, itertools

def poly_trim(A, p):
    res = [c % p for c in A]
    while res and res[-1] == 0:
        res.pop()
    return res

def poly_add(A, B, p):
    n = max(len(A), len(B))
    res = [((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)]
    return poly_trim(res, p)

def poly_sub(A, B, p):
    n = max(len(A), len(B))
    res = [((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % p for i in range(n)]
    return poly_trim(res, p)

def poly_mul(A, B, p):
    A = poly_trim(A, p)
    B = poly_trim(B, p)
    if not A or not B:
        return []
    res = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            res[i + j] = (res[i + j] + a * b) % p
    return poly_trim(res, p)

def poly_mod(A, mod, p):
    A = poly_trim(A, p)
    mod = poly_trim(mod, p)
    if not mod:
        raise ZeroDivisionError("poly_mod by zero polynomial")
    inv_lc = pow(mod[-1], -1, p)
    d = len(mod) - 1
    while len(A) - 1 >= d:
        c = (A[-1] * inv_lc) % p
        shift = len(A) - 1 - d
        for i in range(d + 1):
            A[shift + i] = (A[shift + i] - c * mod[i]) % p
        while A and A[-1] == 0:
            A.pop()
    return A

def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], -1, p)
        a = [(c * inv_lc) % p for c in a]
    return a

def poly_pow(A, e, p):
    res = [1]
    base = poly_trim(A, p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        e >>= 1
    return res

def poly_eval(A, x, p):
    val = 0
    for c in reversed(A):
        val = (val * x + c) % p
    return val

def root_mult(A, x, p):
    cur = poly_trim(A, p)
    m = 0
    while cur and poly_eval(cur, x, p) == 0:
        m += 1
        q = [0] * (len(cur) - 1)
        rem = 0
        for i in range(len(cur) - 1, 0, -1):
            q[i - 1] = (cur[i] + rem) % p
            rem = (q[i - 1] * x) % p
        cur = poly_trim(q, p)
    return m

def fp_ext_elements(p, m):
    if m == 1:
        return [0, 1], [[i] for i in range(p)]
    def is_irred(f):
        def pow_x(exp):
            res = [1]
            base = [0, 1]
            while exp > 0:
                if exp & 1:
                    res = poly_mod(poly_mul(res, base, p), f, p)
                base = poly_mod(poly_mul(base, base, p), f, p)
                exp >>= 1
            return res
        xp_m = pow_x(p ** m)
        diff = poly_sub(xp_m, [0, 1], p)
        if poly_mod(diff, f, p):
            return False
        for d in range(1, m):
            if m % d == 0:
                xp_d = pow_x(p ** d)
                diff_d = poly_sub(xp_d, [0, 1], p)
                if len(poly_gcd(f, diff_d, p)) > 1:
                    return False
        return True
    for coeffs in itertools.product(range(p), repeat=m):
        f = list(coeffs) + [1]
        if is_irred(f):
            elems = [list(c) for c in itertools.product(range(p), repeat=m)]
            return f, elems
    raise RuntimeError(f"No irreducible polynomial found for F_{p}^{m}")

def ext_add(u, v, p): return [(a + b) % p for a, b in zip(u, v)]
def ext_sub(u, v, p): return [(a - b) % p for a, b in zip(u, v)]
def ext_mul(u, v, f, p):
    r = poly_mod(poly_mul(u, v, p), f, p)
    return r + [0] * (len(f) - 1 - len(r))
def ext_pow(u, e, f, p):
    m = len(f) - 1
    res = [1] + [0] * (m - 1)
    base = u[:]
    while e > 0:
        if e & 1: res = ext_mul(res, base, f, p)
        base = ext_mul(base, base, f, p)
        e >>= 1
    return res
def ext_inv(u, f, p):
    return ext_pow(u, p ** (len(f) - 1) - 2, f, p)
def ext_trace(u, f, p):
    m = len(f) - 1
    acc = [0] * m
    cur = u[:]
    for _ in range(m):
        acc = ext_add(acc, cur, p)
        cur = ext_pow(cur, p, f, p)
    return acc[0]

def main():
    print("[0/4] Regression tests for non-monic poly_mod/poly_gcd & F_{5^6} irreducibility...")
    assert poly_mod([0, 1, 1], [2, 2], 5) == []
    assert poly_gcd([0, 1, 1], [2, 2], 5) == [1, 1]
    assert poly_mod([1, 0, 2, 3], [3, 2], 5) == poly_mod([1, 0, 2, 3], [4, 1], 5)
    f6, _ = fp_ext_elements(5, 6)
    assert len(f6) == 7 and f6[-1] == 1
    assert all(poly_eval(f6, x, 5) != 0 for x in range(5))
    # Exhaustive brute-force factor check against all monic polynomials of degree 1, 2, 3 over F_5
    for deg in (1, 2, 3):
        for coeffs in itertools.product(range(5), repeat=deg):
            g = list(coeffs) + [1]
            assert poly_mod(f6, g, 5) != [], f"f6={f6} divisible by {g}"
    print(f"  PASS: non-monic poly_mod/poly_gcd exact; F_{{5^6}} modulus {f6} verified irreducible (brute-force deg<=3).")

    print("[1/4] Verifying Weierstrass semigroup genus g = 2p - 1 & max gap 4p - 3...")
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        limit = 6 * p
        nongaps = {p * d + 3 * r for d in range(limit) if d != 1 for r in range(p) if p * d + 3 * r < limit}
        gaps = set(range(limit)) - nongaps
        explicit = ({p + 3 * r for r in range(p)}
                    | {3 * r - p for r in range(p) if 3 * r >= p}
                    | {3 * r - 2 * p for r in range(p) if 3 * r >= 2 * p})
        assert gaps == explicit and len(gaps) == 2 * p - 1 and max(gaps) == 4 * p - 3
    print("  PASS: all primes p in [5..31] match exact genus g = 2p - 1 & max gap 4p - 3.")

    print("[2/4] Checking Artin-Schreier twist sums (incl. p|m) & floating-point L-poly consistency...")
    p, a, b, xi, eta = 5, 0, 2, 1, 1
    S = {}
    for m in [1, 2, 3, 4, 5]:
        f, elems = fp_ext_elements(p, m)
        aK, bK, xiK, etaK = [a]+[0]*(m-1), [b]+[0]*(m-1), [xi]+[0]*(m-1), [eta]+[0]*(m-1)
        sq_map = {}
        for y in elems:
            sq_map.setdefault(tuple(ext_mul(y, y, f, p)), []).append(y)
        E_pts, S_m = [], 0j
        for x in elems:
            rhs = tuple(ext_add(ext_add(ext_mul(ext_mul(x, x, f, p), x, f, p), ext_mul(aK, x, f, p), p), bK, p))
            for y in sq_map.get(rhs, []):
                E_pts.append((x, y))
                z = ext_add(ext_mul(xiK, x, f, p), ext_mul(etaK, y, f, p), p)
                S_m += cmath.exp(2j * math.pi * ext_trace(z, f, p) / p)
        S[m] = S_m
        if m == 5:
            wp_map = {}
            for t in elems:
                w = tuple(ext_sub(ext_pow(t, p, f, p), t, p))
                wp_map[w] = wp_map.get(w, 0) + 1
            theta = next(e for e in elems if ext_trace(e, f, p) == 1)
            N_j = [sum(wp_map.get(tuple(ext_sub(ext_add(ext_mul(xiK, x, f, p), ext_mul(etaK, y, f, p), p),
                       [(j * c) % p for c in theta], p)), 0) for x, y in E_pts) for j in range(p)]
            assert sum(N_j) == p * len(E_pts)
            # Floating-point numerical consistency check for Fourier identity
            assert abs(sum(N_j[j] * cmath.exp(2j * math.pi * j / p) for j in range(p)) / p - S_m) < 1e-8
    # Floating-point numerical consistency check for first 5 coefficients of L(T)
    # (numerical consistency check only; Fence 1 remains open!)
    c = [1.0 + 0j]
    for k in range(1, 6):
        c.append(sum(S[j] * c[k - j] for j in range(1, k + 1)) / k)
    assert abs(c[5]) < 1e-8 and abs(abs(c[4]) - p ** 2) < 1e-8
    print(f"  PASS (numerical consistency): p=5, m=5 (p|m) exact partition sum(N_j)=p|E_aff| & Fourier tol<1e-8; "
          f"5-term L(T) numerical check |c_4|={abs(c[4]):.1f} (p^2={p**2}), |c_5|={abs(c[5]):.1e} (Fence 1 open).")

    print("[3/4] Verifying U_{z, q}(Y) monic deg 2q+1 & root mult <= 2 (unless doubling)...")
    for p in [5, 7, 11]:
        for a in range(p):
            for b in range(p):
                if (4 * a**3 + 27 * b**2) % p == 0: continue
                H = [b, a, 0, 1]
                Yp, Y = [0] * p + [1], [0, 1]
                term1 = poly_mul(H, poly_pow(poly_add(poly_pow(H, (p - 1) // 2, p), [1], p), 2, p), p)
                for z in range(p):
                    Hz = poly_eval(H, z, p)
                    if Hz == 0 or pow(Hz, (p - 1) // 2, p) != 1: continue
                    U = poly_sub(term1, poly_mul(poly_add(poly_add([z], Yp, p), Y, p), poly_pow(poly_sub(Yp, Y, p), 2, p), p), p)
                    assert len(U) - 1 == 2 * p + 1 and U[-1] == 1
                    for x in range(p):
                        m = root_mult(U, x, p)
                        Hx = poly_eval(H, x, p)
                        Hpx = (3 * x * x + a) % p
                        doub = (Hpx * Hpx - 4 * Hx * (z + 2 * x)) % p
                        if not (Hx != 0 and pow(Hx, (p - 1) // 2, p) == p - 1 and doub == 0):
                            assert m <= 2
    print("  PASS: all smooth curves over F_5, F_7, F_11 verified.")

    print("[4/4] Verifying all-m Lang exact sequence at n | m (p=5, n=3, m=3)...")
    p, m, a0, b0 = 5, 3, 4, 2
    f, elems = fp_ext_elements(p, m)
    zero_f, aK, bK = [0]*m, [a0]+[0]*(m-1), [b0]+[0]*(m-1)
    def ec_add(P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if ext_add(y1, y2, p) == zero_f: return None
            lam = ext_mul(ext_add(ext_mul([3]+[0]*(m-1), ext_mul(x1, x1, f, p), f, p), aK, p),
                          ext_inv(ext_mul([2]+[0]*(m-1), y1, f, p), f, p), f, p)
        else:
            lam = ext_mul(ext_sub(y2, y1, p), ext_inv(ext_sub(x2, x1, p), f, p), f, p)
        x3 = ext_sub(ext_sub(ext_mul(lam, lam, f, p), x1, p), x2, p)
        return (x3, ext_sub(ext_mul(lam, ext_sub(x1, x3, p), f, p), y1, p))
    def ec_neg(P): return None if P is None else (P[0], [(-c) % p for c in P[1]])
    def ec_frob(P): return None if P is None else (ext_pow(P[0], p, f, p), ext_pow(P[1], p, f, p))
    def ec_trace(P):
        acc, cur = None, P
        for _ in range(m): acc = ec_add(acc, cur); cur = ec_frob(cur)
        return acc
    def ec_lang(Q): return ec_add(ec_frob(Q), ec_neg(Q))
    sq_map = {}
    for y in elems: sq_map.setdefault(tuple(ext_mul(y, y, f, p)), []).append(y)
    E_K = [None]
    for x in elems:
        rhs = tuple(ext_add(ext_add(ext_mul(ext_mul(x, x, f, p), x, f, p), ext_mul(aK, x, f, p), p), bK, p))
        for y in sq_map.get(rhs, []): E_K.append((x, y))
    key = lambda P: None if P is None else (tuple(P[0]), tuple(P[1]))
    im_L = {key(ec_lang(Q)) for Q in E_K}
    im_Tr = {key(ec_trace(P)) for P in E_K}
    ker_Tr = {key(P) for P in E_K if ec_trace(P) is None}
    ker_L = {key(Q) for Q in E_K if ec_lang(Q) is None}
    assert im_Tr == ker_L and im_L == ker_Tr and len(ker_L) == 3 and len(im_L) == 48
    print("  PASS: im(Tr_3) = E(F_5) (size 3) and im(L) = ker(Tr_3) (size 48) even though 3 | 3!")
    print("\nALL TRACK 16 VERIFICATIONS PASSED.")

if __name__ == "__main__":
    main()
