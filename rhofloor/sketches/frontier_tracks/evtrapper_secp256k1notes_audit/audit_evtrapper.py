#!/usr/bin/env python3
"""
Standalone skeptical mathematical & cryptographic audit script for:
  - https://evtrapper.com/secp256k1notes
    * secp256k1_cubic_exclusion.pdf (12 Dec 2026)
    * secp256k1_ECDLP_cubic_exclusion.pdf (12 Dec 2026)
  - https://evtrapper.com/secp256k1
    * secp256k1: Mathematical Constraints on Transformer-Based Cryptanalysis (8 Dec 2026)

Tests all key concrete algebraic, analytic, and combinatorial claims on:
  1. Toy secp256k1-like curves y^2 = x^3 + 7 over primes p == 1 (mod 3) with prime order n.
  2. Exact finite-field extension arithmetic over F_{p^2} for Note 2's B_z(Y) and U_z(Y) polynomials.
  3. Exact F_2 Boolean degree of all scalar-bit masks + negation reduction on toy curves.
  4. Exact mixed & scalar-only character sums on the multiquadratic shifted curve C_r vs D_r*sqrt(p).
  5. Exact sign-preserving Jackson kernel R_q(t), Fourier norms S_L, Q_L, c_L, pointwise minorants,
     and independent recomputation of the Sec 57/58/59 numerical bounds.
  6. Exact GLV lattice basis & carry-inversion theorem (Sec 68.1).
"""

import cmath
import itertools
import math
from fractions import Fraction


# =============================================================================
# Helper: Prime & Elliptic Curve y^2 = x^3 + 7 over F_p
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points(p, b=7):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks or brute force for small p
            y = next(y for y in range(1, p) if (y * y) % p == rhs)
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def find_toy_secp_curves(limit=300):
    curves = []
    for p in range(13, limit):
        if not is_prime(p) or p % 3 != 1:
            continue
        pts = ec_points(p, 7)
        n = len(pts)
        if is_prime(n):
            # pick smallest x generator
            G = next(P for P in pts if P is not None)
            curves.append((p, n, G, pts))
    return curves


# =============================================================================
# Helper: Polynomial arithmetic over F_p and F_{p^2}
# =============================================================================

def poly_trim(a, p):
    a = [c % p for c in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res, p)


def poly_sub(a, b, p):
    m = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(res, p)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] = (res[i + j] + ca * cb) % p
    return poly_trim(res, p)


def poly_pow(a, e, p):
    res = [1]
    base = a[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        e >>= 1
    return res


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    rem = a[:]
    if len(rem) - 1 < db:
        return [0], rem
    quot = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i] * inv_lb % p
        quot[i - db] = c
        if c:
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - c * b[j]) % p
    return poly_trim(quot, p), poly_trim(rem, p)


def poly_eval_fp2(poly, y, p, nonres):
    # Elements of F_{p^2} = F_p[u]/(u^2 - nonres) represented as (a, b)
    res = (0, 0)
    for c in reversed(poly):
        # res = res * y + (c, 0)
        r0, r1 = res
        y0, y1 = y
        res = ((r0 * y0 + r1 * y1 * nonres + c) % p, (r0 * y1 + r1 * y0) % p)
    return res


def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_mul(a, b, p, nr):
    return ((a[0] * b[0] + a[1] * b[1] * nr) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_pow(a, e, p, nr):
    res = (1, 0)
    base = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p, nr)
        base = fp2_mul(base, base, p, nr)
        e >>= 1
    return res


def fp2_inv(a, p, nr):
    denom = (a[0] * a[0] - a[1] * a[1] * nr) % p
    invd = pow(denom, -1, p)
    return (a[0] * invd % p, (-a[1] * invd) % p)


def fp2_frob(a, p, nr):
    return fp2_pow(a, p, p, nr)


def ec_add_fp2(P, Q, p, nr):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1, p, nr), p, nr)
        den = fp2_mul((2, 0), y1, p, nr)
        lam = fp2_mul(num, fp2_inv(den, p, nr), p, nr)
    else:
        num = fp2_sub(y2, y1, p)
        den = fp2_sub(x2, x1, p)
        lam = fp2_mul(num, fp2_inv(den, p, nr), p, nr)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, nr), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p, nr), y1, p)
    return (x3, y3)


# =============================================================================
# TEST 1: Note 2 Section 2.2 — B_z(Y) and U_z(Y) Lang-isogeny algebra over F_p and F_{p^2}
# =============================================================================

def test_note2_lang_algebra():
    print("=" * 78)
    print("TEST 1: Note 2 Sec 2.2 — Exact algebra of B_z(Y) and U_z(Y) on toy y^2=x^3+7")
    print("=" * 78)
    curves = find_toy_secp_curves(400)
    print("Small prime-order y^2 = x^3 + 7 curves (p == 1 mod 3):")
    for p, n, G, _ in curves[:14]:
        anom = " [ANOMALOUS n=p]" if n == p else ""
        print(f"  p={p:3d}, n={n:3d} (n mod 4 = {n % 4}, n mod 8 = {n % 8}), G={G}{anom}")

    # Pick p=13 (n=7), p=43 (n=31), and smallest non-anomalous n==1 mod 4 curve for F_{p^2} check!
    test_pairs = [(13, 7), (43, 31)]
    for p, n, _, _ in curves:
        if p != n and n % 4 == 1:
            test_pairs.append((p, n))
            break

    for p, n in test_pairs:
        # Verify n
        pts_fp = ec_points(p, 7)
        assert len(pts_fp) == n
        print(f"\n--- Checking p={p}, n={n} ---")
        # Construct D(Y) = Y^p - Y, H(Y) = Y^3 + 7
        D = [0] * (p + 1)
        D[p] = 1
        D[1] = p - 1
        D2 = poly_mul(D, D, p)
        H = [7 % p, 0, 0, 1]
        H_half = poly_pow(H, (p - 1) // 2, p)
        H_half_p1 = poly_add(H_half, [1], p)
        lhs = poly_mul(poly_mul(H_half_p1, H_half_p1, p), H, p)

        # Build z-independent factor over F_p:
        #   - every y in F_p with H(y) non-square is a double root
        #   - every y in F_p with H(y) == 0 is a simple root
        z_indep = [1]
        for y in range(p):
            hy = (y * y * y + 7) % p
            if hy == 0:
                z_indep = poly_mul(z_indep, [(-y) % p, 1], p)
            elif pow(hy, (p - 1) // 2, p) == p - 1:
                lin = [(-y) % p, 1]
                z_indep = poly_mul(z_indep, poly_mul(lin, lin, p), p)
        assert len(z_indep) - 1 == 2 * p - n + 1

        # Test across sample z in F_p (all z if p <= 43, else first 15): degree, monicity, factorization
        sample_zs = list(range(p)) if p <= 43 else list(range(15))
        all_monic_deg_2p1 = True
        all_divisible = True
        for z in sample_zs:
            yp_y_z = [0] * (p + 1)
            yp_y_z[p] = 1
            yp_y_z[1] = 1
            yp_y_z[0] = z
            Uz = poly_sub(lhs, poly_mul(yp_y_z, D2, p), p)
            if len(Uz) - 1 != 2 * p + 1 or Uz[-1] != 1:
                all_monic_deg_2p1 = False
            q_poly, r_poly = poly_divmod(Uz, z_indep, p)
            if r_poly != [0] or len(q_poly) - 1 != n:
                all_divisible = False
        print(f"  deg(U_z) == 2p+1 ({2*p+1}) & monic for tested z in F_p: {all_monic_deg_2p1}")
        print(f"  z-indep F_p factor deg = {len(z_indep)-1} == 2p-n+1 ({2*p-n+1}), divides U_z leaving deg n={n}: {all_divisible}")

        if p > 60:
            continue

        # Now verify OVER F_{p^2} (m = 2) in O(p^2) time!
        nonres = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        fp2_elems = [(a, b) for a in range(p) for b in range(p)]

        # Precompute squares and traces in F_{p^2}
        sq_map = {}
        for el in fp2_elems:
            sq = fp2_mul(el, el, p, nonres)
            sq_map.setdefault(sq, []).append(el)
        as_image = {fp2_sub(fp2_frob(Y, p, nonres), Y, p) for Y in fp2_elems}
        tr0 = {w for w in fp2_elems if fp2_add(w, fp2_frob(w, p, nonres), p) == (0, 0)}
        assert as_image == tr0 and len(as_image) == p
        as_squares = {fp2_mul(w, w, p, nonres) for w in as_image}

        # Enumerate all points of E(F_{p^2}) and check Lang isogeny L(P) = Frob(P) - P
        E_fp2 = [None]
        for x in fp2_elems:
            rhs = fp2_add(fp2_pow(x, 3, p, nonres), (7 % p, 0), p)
            if rhs in sq_map:
                for y in sq_map[rhs]:
                    E_fp2.append((x, y))
        lang_image_pts = set()
        lang_x_from_E = {}
        for P in E_fp2:
            if P is None:
                continue
            fP = (fp2_frob(P[0], p, nonres), fp2_frob(P[1], p, nonres))
            negP = (P[0], ((-P[1][0]) % p, (-P[1][1]) % p))
            LP = ec_add_fp2(fP, negP, p, nonres)
            lang_image_pts.add(LP)
            if LP is not None:
                lang_x_from_E.setdefault(LP[0], set()).add(P[0])

        ec_tr0 = {None}
        for Q in E_fp2:
            if Q is None:
                continue
            fQ = (fp2_frob(Q[0], p, nonres), fp2_frob(Q[1], p, nonres))
            if ec_add_fp2(Q, fQ, p, nonres) is None:
                ec_tr0.add(Q)
        assert lang_image_pts == ec_tr0

        # Solve U_z(Y) = 0 for z in terms of each Y in F_{p^2} \ F_p (O(p^2)!)
        uz_roots_by_z = {}
        for Y in fp2_elems:
            if Y[1] == 0:
                continue
            fY = fp2_frob(Y, p, nonres)
            DY = fp2_sub(fY, Y, p)
            DY2 = fp2_mul(DY, DY, p, nonres)
            HY = fp2_add(fp2_pow(Y, 3, p, nonres), (7 % p, 0), p)
            Hp = fp2_add(fp2_pow(HY, (p - 1) // 2, p, nonres), (1, 0), p)
            t1 = fp2_mul(fp2_mul(Hp, Hp, p, nonres), HY, p, nonres)
            # z = t1 / DY2 - (Y^p + Y)
            z_sol = fp2_sub(fp2_mul(t1, fp2_inv(DY2, p, nonres), p, nonres), fp2_add(fY, Y, p), p)
            uz_roots_by_z.setdefault(z_sol, set()).add(Y)

        bz_exact_match = 0
        uz_square_exact_match = 0
        uz_nonsquare_twist_leaks = 0
        uz_joint_exact_match = 0
        total_sq_z = 0
        total_nonsq_z = 0

        for z in fp2_elems:
            rhs = fp2_add(fp2_pow(z, 3, p, nonres), (7 % p, 0), p)
            is_sq = rhs in sq_map and rhs != (0, 0)
            bz_has_root = rhs in as_squares
            bz_expected = (rhs in sq_map) and any(y in tr0 for y in sq_map[rhs])
            if bz_has_root == bz_expected:
                bz_exact_match += 1

            uz_nonfp_roots = uz_roots_by_z.get(z, set())
            if is_sq:
                total_sq_z += 1
                expected_roots = lang_x_from_E.get(z, set())
                if uz_nonfp_roots == expected_roots:
                    uz_square_exact_match += 1
            elif rhs != (0, 0):
                total_nonsq_z += 1
                if uz_nonfp_roots:
                    uz_nonsquare_twist_leaks += 1

            joint_poly = bz_has_root and (len(uz_nonfp_roots) > 0)
            joint_expected = is_sq and any((y in tr0) and ((z, y) in ec_tr0) for y in sq_map[rhs])
            if joint_poly == joint_expected:
                uz_joint_exact_match += 1

        print(f"  Over F_{{p^2}} ({len(fp2_elems)} elements):")
        print(f"    B_z(Y) root iff z^3+7=y^2 & Tr(y)=0:             {bz_exact_match}/{len(fp2_elems)}")
        print(f"    U_z(Y) non-F_p roots == x(L^-1(z,+-y)) [sq z]:   {uz_square_exact_match}/{total_sq_z}")
        print(f"    U_z(Y) non-F_p roots on NON-square z (twist!):   {uz_nonsquare_twist_leaks}/{total_nonsq_z} (B_z kills ALL of these!)")
        print(f"    JOINT (B_z & U_z non-F_p) == (Tr(y)=0 & Tr_E=O): {uz_joint_exact_match}/{len(fp2_elems)}")

        if p == 13:
            G = next(P for P in pts_fp if P is not None)
            dlog_fp = {None: 0}
            cur = None
            for k in range(1, n):
                cur = ec_add(cur, G, p)
                dlog_fp[cur] = k

            split_count = 0
            C2_pts = []
            for x in fp2_elems:
                z0 = x
                z1 = fp2_add(x, (1, 0), p)
                r0 = fp2_add(fp2_pow(z0, 3, p, nonres), (7 % p, 0), p)
                r1 = fp2_add(fp2_pow(z1, 3, p, nonres), (7 % p, 0), p)
                if r0 in sq_map and r1 in sq_map:
                    for y0 in sq_map[r0]:
                        for y1 in sq_map[r1]:
                            tx = fp2_add(x, fp2_frob(x, p, nonres), p)[0]
                            ty0 = fp2_add(y0, fp2_frob(y0, p, nonres), p)[0]
                            ty1 = fp2_add(y1, fp2_frob(y1, p, nonres), p)[0]
                            P0 = (z0, y0)
                            fP0 = (fp2_frob(z0, p, nonres), fp2_frob(y0, p, nonres))
                            T0 = ec_add_fp2(P0, fP0, p, nonres)
                            T0_fp = None if T0 is None else (T0[0][0], T0[1][0])
                            P1 = (z1, y1)
                            fP1 = (fp2_frob(z1, p, nonres), fp2_frob(y1, p, nonres))
                            T1 = ec_add_fp2(P1, fP1, p, nonres)
                            T1_fp = None if T1 is None else (T1[0][0], T1[1][0])
                            k0 = dlog_fp[T0_fp]
                            k1 = dlog_fp[T1_fp]
                            C2_pts.append((tx, ty0, ty1, k0, k1))
                            if tx == 0 and ty0 == 0 and ty1 == 0 and k0 == 0 and k1 == 0:
                                split_count += 1
            print(f"    C_2(F_{{13^2}}) total affine points = {len(C2_pts)}, fully splitting (Tr=0, Tr_E=O) = {split_count}")
            max_char = 0.0
            for a in range(p):
                for v0 in [0, 1]:
                    for v1 in [0, 1]:
                        for c0 in [0, 1]:
                            for c1 in [0, 1]:
                                if (a, v0, v1, c0, c1) == (0, 0, 0, 0, 0):
                                    continue
                                s = sum(
                                    cmath.exp(2j * math.pi * ((a * tx + v0 * ty0 + v1 * ty1) / p + (c0 * k0 + c1 * k1) / n))
                                    for (tx, ty0, ty1, k0, k1) in C2_pts
                                )
                                max_char = max(max_char, abs(s))
            print(f"    Max tested nontrivial joint character sum on C_2(F_{{13^2}}): {max_char:.2f} vs D_2*sqrt(p^2)={14*p}")


# =============================================================================
# TEST 2: Negation Reduction, Carry Identity, and Exact Boolean Degree on Toy Curves
# =============================================================================

def gf2_rank(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def test_negation_and_boolean_degree():
    print("\n" + "=" * 78)
    print("TEST 2: Negation Reduction, Carry Identity & Exact F_2 Degree on Toy Curves")
    print("=" * 78)
    curves = find_toy_secp_curves(400)
    # Pick curves with both n == 3 mod 4 and n == 1 mod 4 (like secp256k1!)
    chosen = [c for c in curves if c[0] in (43, 67, 79, 97, 211)]
    for c in curves:
        if c[0] != c[1] and c[1] % 4 == 1:
            chosen.append(c)
            break
    for p, n, G, _ in chosen:
        bits_x = p.bit_length()
        bits_d = n.bit_length()
        # Generate all (d, xd, yd) for 1 <= d < n
        table = []
        cur = None
        for d in range(1, n):
            cur = ec_add(cur, G, p)
            table.append((d, cur[0], cur[1]))

        # 1) Verify exact carry identity:
        #    D_j(d) = bit_j(d XOR (n-d)) == bit_j(n) XOR [ (d mod 2^j) > (n mod 2^j) ]
        carry_ok = True
        for d in range(1, n):
            for j in range(bits_d):
                lhs = ((d ^ (n - d)) >> j) & 1
                rhs = ((n >> j) & 1) ^ (1 if (d & ((1 << j) - 1)) > (n & ((1 << j) - 1)) else 0)
                if lhs != rhs:
                    carry_ok = False
        # Check D_0 and D_1 constancy
        D0_vals = {((d ^ (n - d)) >> 0) & 1 for d in range(1, n)}
        D1_vals = {((d ^ (n - d)) >> 1) & 1 for d in range(1, n)}
        D2_vals = {((d ^ (n - d)) >> 2) & 1 for d in range(1, n)}

        print(f"\n  Curve p={p}, n={n} (n mod 4 = {n%4}, bits_x={bits_x}, bits_d={bits_d}):")
        print(f"    Exact carry identity holds for all d, j: {carry_ok}")
        print(f"    Values of D_0={D0_vals}, D_1={D1_vals}, D_2={D2_vals}")

        # 2) Compute exact minimum F_2 degree for EVERY single bit b_j(d) and ALL masks on p=67, 79, 103
        if p <= 103:
            # Build monomial evaluation matrix over F_2 for degrees k=0,1,2,3,4,5,6
            n_vars = bits_x + 1  # (bits(x), y mod 2)
            # Represent each column (over the n-1 rows) as an int bitmask of length n-1
            inp_cols = []
            for b in range(bits_x):
                col = 0
                for idx, (d, xd, yd) in enumerate(table):
                    if (xd >> b) & 1:
                        col |= (1 << idx)
                inp_cols.append(col)
            s_col = 0
            for idx, (d, xd, yd) in enumerate(table):
                if yd & 1:
                    s_col |= (1 << idx)
            inp_cols.append(s_col)

            all_ones = (1 << (n - 1)) - 1
            monomials_by_deg = {0: [all_ones]}
            for deg in range(1, n_vars + 1):
                cols = []
                for comb in itertools.combinations(range(n_vars), deg):
                    col = all_ones
                    for v in comb:
                        col &= inp_cols[v]
                    cols.append(col)
                monomials_by_deg[deg] = cols

            # Target bit columns
            target_cols = []
            for j in range(bits_d):
                col = 0
                for idx, (d, xd, yd) in enumerate(table):
                    if (d >> j) & 1:
                        col |= (1 << idx)
                target_cols.append(col)

            # For each degree k, build basis of P_k and find how many of the 2^bits_d - 1 masks lie in P_k
            cum_cols = []
            basis_by_deg = {}
            for deg in range(n_vars + 1):
                cum_cols.extend(monomials_by_deg[deg])
                # compute basis
                basis = {}
                for c in cum_cols:
                    x = c
                    while x:
                        b = x.bit_length() - 1
                        if b in basis:
                            x ^= basis[b]
                        else:
                            basis[b] = x
                            break
                basis_by_deg[deg] = basis
                # check how many masks are in span(basis)
                in_span = 0
                for mask in range(1, 1 << bits_d):
                    v = 0
                    for j in range(bits_d):
                        if (mask >> j) & 1:
                            v ^= target_cols[j]
                    x = v
                    while x:
                        b = x.bit_length() - 1
                        if b in basis:
                            x ^= basis[b]
                        else:
                            break
                    if x == 0:
                        in_span += 1
                print(f"    deg <= {deg}: rank(P_{deg})={len(basis):3d}/{n-1}, nonzero scalar masks represented = {in_span}/{ (1<<bits_d)-1 }")
                if len(basis) == n - 1:
                    break

            # Also check single-bit exact minimum degrees
            bit_degs = []
            for j in range(bits_d):
                for deg in range(n_vars + 1):
                    basis = basis_by_deg.get(deg)
                    if basis is None:
                        continue
                    x = target_cols[j]
                    while x:
                        b = x.bit_length() - 1
                        if b in basis:
                            x ^= basis[b]
                        else:
                            break
                    if x == 0:
                        bit_degs.append(deg)
                        break
            print(f"    Exact min F_2 degrees of individual bits b_0..b_{bits_d-1}: {bit_degs}")


# =============================================================================
# TEST 3: Multiquadratic Shifted Curve C_r Mixed & Scalar-Only Character Sums vs D_r*sqrt(p)
# =============================================================================

def test_multiquadratic_char_sums():
    print("\n" + "=" * 78)
    print("TEST 3: Multiquadratic Curve C_r: y_i^2=(x+a_i)^3+7 Character Sums vs D_r*sqrt(p)")
    print("=" * 78)
    # Test on p=79 (n=67), p=199 (n=181? check), p=211 (n=199)
    for p in [79, 211]:
        pts = ec_points(p, 7)
        n = len(pts)
        assert is_prime(n)
        G = next(P for P in pts if P is not None)
        dlog = {}
        cur = None
        for d in range(1, n):
            cur = ec_add(cur, G, p)
            dlog[cur] = d
        # Map x -> list of y with (x, y) in E(F_p)
        ys_by_x = {}
        for P in pts:
            if P is not None:
                ys_by_x.setdefault(P[0], []).append(P[1])

        for r, shifts in [(2, (0, 1)), (3, (0, 1, 2)), (4, (0, 1, 2, 3))]:
            D_r = (1 << (r - 1)) * (3 * r + 1)
            bound = D_r * math.sqrt(p)
            # Enumerate all rational lifts on U_r(F_p)
            lifts = []
            for x in range(p):
                y_lists = [ys_by_x.get((x + a) % p, []) for a in shifts]
                if all(y_lists):
                    for y_tup in itertools.product(*y_lists):
                        d_tup = tuple(dlog[((x + shifts[i]) % p, y_tup[i])] for i in range(r))
                        lifts.append((x, y_tup, d_tup))
            # Check trivial count vs p
            triv_err = abs(len(lifts) - p)
            # Test scalar-only nonzero characters (Sec 59.2 / 66.6 involution proof!)
            max_scalar_only = 0.0
            scalar_test_vecs = []
            for i in range(r):
                v = [0] * r
                v[i] = 1
                scalar_test_vecs.append(tuple(v))
            scalar_test_vecs.append(tuple([1] * r))
            scalar_test_vecs.append(tuple([1 if i % 2 == 0 else n - 1 for i in range(r)]))
            scalar_test_vecs.append(tuple([(i + 1) % n for i in range(r)]))
            for c_vec in scalar_test_vecs:
                s = sum(
                    cmath.exp(2j * math.pi * sum(c_vec[i] * d_tup[i] for i in range(r)) / n)
                    for (_, _, d_tup) in lifts
                )
                max_scalar_only = max(max_scalar_only, abs(s))

            # Test mixed additive + scalar characters
            max_mixed = 0.0
            for a_freq in [0, 1]:
                for v0 in [0, 1]:
                    for c0 in [0, 1]:
                        if (a_freq, v0, c0) == (0, 0, 0):
                            continue
                        s = sum(
                            cmath.exp(2j * math.pi * ((a_freq * x + v0 * y_tup[0]) / p + c0 * d_tup[0] / n))
                            for (x, y_tup, d_tup) in lifts
                        )
                        max_mixed = max(max_mixed, abs(s))

            print(
                f"  p={p:3d}, n={n:3d}, r={r}: |U(F_p)|={len(lifts):4d}, "
                f"|#U-p|={triv_err:4d}, max_scalar={max_scalar_only:6.2f}, "
                f"max_mixed={max_mixed:6.2f} <= D_r*sqrt(p)={bound:7.2f} "
                f"(OK={max(triv_err, max_scalar_only, max_mixed) <= bound})"
            )


# =============================================================================
# TEST 4: Sign-Preserving Jackson Kernel R_q(t), Minorants, and Sec 57/58/59 Constants
# =============================================================================

def test_jackson_minorant_and_constants():
    print("\n" + "=" * 78)
    print("TEST 4: Sign-Preserving Jackson Kernel R_q(t), Minorants & Sec 58/59 Bounds")
    print("=" * 78)

    # 4A) Direct pointwise check of R_q(t) on small odd q=199, L=4 (so 42*L <= q)
    for q, L in [(199, 4), (1009, 20)]:
        # Build J_L on Z_q: K_L(t) = (sin(pi L t / q) / sin(pi t / q))^2 / L
        # Better: J_L(s) has Fourier multipliers m_j = c_j / d where c_j = [z^{j+2L-2}](1+...+z^{L-1})^4
        # and d = (2L^3 + L)/3. By inverse DFT, J_L(s) = sum_{j=-2L+2}^{2L-2} m_j exp(2 pi i j s / q).
        # Let's compute c_j exactly!
        poly1 = [1] * L
        def mul_int(a, b):
            res = [0] * (len(a) + len(b) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    res[i + j] += x * y
            return res
        poly2 = mul_int(poly1, poly1)
        poly4 = mul_int(poly2, poly2)
        d_norm = (2 * L**3 + L) // 3
        assert poly4[2 * L - 2] == d_norm, "Central coeff of (1+...+z^{L-1})^4 should be (2L^3+L)/3!"

        # Check J_L(s) >= 0 and even
        JL = []
        for s in range(q):
            val = sum(poly4[j + 2 * L - 2] * math.cos(2 * math.pi * j * s / q) for j in range(-2 * L + 2, 2 * L - 1)) / d_norm
            JL.append(val)
        min_JL = min(JL)
        assert min_JL >= -1e-12

        # Compute R(t) directly via convolution of modulated parity m(t) = exp(pi i t / q)
        c = (q - 1) // 2
        min_bR = 10.0
        max_bR = -10.0
        max_formula_diff = 0.0
        for t in range(q):
            b_t = 1 if t % 2 == 0 else -1
            # B(t) = exp(2 pi i c t / q) * (1/q) sum_{u=0}^{q-1} JL[(t-u)%q] * exp(pi i u / q)
            B_t = cmath.exp(2j * math.pi * c * t / q) * sum(
                JL[(t - u) % q] * cmath.exp(1j * math.pi * u / q) for u in range(q)
            ) / q
            R_t = B_t.real
            prod = b_t * R_t
            min_bR = min(min_bR, prod)
            max_bR = max(max_bR, prod)
            # Compare against Sec 58.2 closed formula
            m_lim = min(t, q - 1 - t)
            formula = (JL[0] + 2.0 * sum(JL[s] * math.cos(math.pi * s / q) for s in range(1, m_lim + 1))) / q
            max_formula_diff = max(max_formula_diff, abs(prod - formula))

        print(f"  q={q:4d}, L={L:2d}: min(b*R)={min_bR:.6e} (>0!), max(b*R)={max_bR:.6f} (<=1!), max_formula_diff={max_formula_diff:.2e}")

    # 4B) Independent check of Sec 58.2 Fourier norms at L=256 (large q = secp256k1 p, n):
    #     Verify S_256 < 4.495560, Q_256 < 1.995347, c_256 > 0.9976313
    L = 256
    poly1 = [1] * L
    def mul_int(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                res[i + j] += x * y
        return res
    poly2 = mul_int(poly1, poly1)
    poly4 = mul_int(poly2, poly2)
    d_norm = (2 * L**3 + L) // 3
    m = {}
    for j in range(-2 * L + 2, 2 * L - 1):
        m[j] = poly4[j + 2 * L - 2] / d_norm
    # Symmetrized multiplier: (m_j + m_{1-j}) / 2 for -2L+2 <= j <= 2L-1
    # Asymptotic (huge q) Fourier coefficient of R at c+j:
    #   b_hat(c+j) ~ -i / (pi * (j - 1/2))
    #   so R_hat(c+j) ~ -i * (m_j + m_{1-j}) / (2 * pi * (j - 1/2))
    a_coeff = {}
    for j in range(-2 * L + 2, 2 * L):
        sym_m = 0.5 * (m.get(j, 0.0) + m.get(1 - j, 0.0))
        a_coeff[j] = sym_m / (math.pi * (j - 0.5))
    S_256 = sum(abs(v) for v in a_coeff.values())
    # R^2 Fourier coeffs: since R_hat(c+j) = -i a_j, convolution of (-i a_j) with (-i a_{j'}) gives -(a * a)
    # Wait: 2c + j + j' = q - 1 + j + j' == j + j' - 1 (mod q), so constant term is j + j' = 1!
    conv = {}
    for j1, v1 in a_coeff.items():
        for j2, v2 in a_coeff.items():
            k = j1 + j2 - 1
            conv[k] = conv.get(k, 0.0) - v1 * v2
    c_256 = conv[0]  # should be positive! Wait: check sign!
    # For j2 = 1 - j1: a_{1-j1} = -a_{j1} because (1-j1)-0.5 = -(j1-0.5) and sym_m is symmetric!
    # So -a_{j1} * a_{1-j1} = +a_{j1}^2 > 0!
    Q_256 = sum(abs(v) for v in conv.values())
    print(f"\n  L=256 asymptotic (secp256k1) Fourier norms of sign-preserving R:")
    print(f"    S_256 = ||R||_A   = {S_256:.6f}  (paper claims < 4.495560: {S_256 < 4.495560})")
    print(f"    Q_256 = ||R^2||_A = {Q_256:.6f}  (paper claims < 1.995347: {Q_256 < 1.995347})")
    print(f"    c_256 = E[R^2]    = {c_256:.7f} (paper claims > 0.9976313: {c_256 > 0.9976313})")

    # 4C) Check Sec 58.4 (AI_S(g) >= 5, r=16, m=4, L=256) inequality independently!
    p_secp = (1 << 256) - (1 << 32) - 977
    M = 1 << 256
    tau = (M - p_secp) / p_secp
    D_16 = (1 << 15) * (3 * 16 + 1)  # 1,605,632
    D_bit4 = (0.88 + 256 * 0.33 / 4) ** 4  # Sec 58.1 D(4)
    W_cell = 116 * D_bit4
    T_val = (1 + S_256**2) / 2
    U_val = (1 + Q_256**2) / 2
    s = 16
    r = 16
    m_bits = 4
    main_term = (2**(-m_bits) - tau) * (2**(-s)) * (1 - s * (1 - c_256**2))
    err_term = (D_16 * W_cell / ((1 << 128) - 1)) * (T_val**s + s * U_val * (T_val**(s - 1)))
    wrap_term = (2**r) * r * tau
    lower_count_over_p = (main_term - err_term - wrap_term) / (2**r)
    print(f"\n  Sec 58.4 (r=16, m=4, L=256) independent recomputation:")
    print(f"    main_term = {main_term:.6e}, err_term = {err_term:.6e}, wrap_term = {wrap_term:.6e}")
    print(f"    lower_count/p = {lower_count_over_p:.6e} (paper claims > 1.32e-11: {lower_count_over_p > 1.32e-11})")

    # 4D) Check Sec 64.4 higher-order minorant h(u) >= 1 - sqrt(u) on [0, 1]
    min_gap = min(
        ((0.5 * (1 - u) + 0.125 * (1 - u)**2 + (1 / 16) * (1 - u)**3
          + (5 / 128) * (1 - u)**4 + (35 / 128) * (1 - u)**5) - (1 - math.sqrt(u)))
        for u in [k / 10000 for k in range(10001)]
    )
    print(f"\n  Sec 64.4 minorant h(u) - (1 - sqrt(u)) min on [0,1]: {min_gap:.3e} (>=0: {min_gap >= -1e-15})")

    # 4E) Check Sec 57.6 / 58.5 accuracy bound ceiling (even for an IDEAL random function!)
    #     With L_t = mu_0 / (2 * 2^t) and ideal Var(D_t), what is the best e this method can ever prove?
    for t in [3, 4]:
        mu0 = 2.0 ** (-(2**t - 1))
        # Exact sum_s w_s * 2^{-(2(2^t-1)-(2^s-1))} - mu0^2
        total_pairs = math.comb(256, t) ** 2
        var_ideal = 0.0
        for s_int in range(t + 1):
            # number of pairs (T1, T2) with |T1 cap T2| = s_int
            cnt = math.comb(256, t) * math.comb(t, s_int) * math.comb(256 - t, t - s_int)
            w_s = cnt / total_pairs
            var_ideal += w_s * (2.0 ** (-(2 * (2**t - 1) - (2**s_int - 1))))
        var_ideal -= mu0 * mu0
        L_ideal = mu0 / (2 * (2**t))  # exact ideal opposite-parity cube density
        # Solve L_ideal = e*mu0 + sqrt(e*(1-e)*var_ideal) by bisection
        lo, hi = 0.0, 0.5
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if mid * mu0 + math.sqrt(mid * (1 - mid) * var_ideal) < L_ideal:
                lo = mid
            else:
                hi = mid
        print(f"  Sec 57/58 Cauchy-Schwarz incidence method ceiling for deg<={t}: Var_ideal={var_ideal:.4e}, max provable error e <= {lo:.5f} (accuracy ceiling >= {(1-lo)*100:.2f}%)")


# =============================================================================
# TEST 5: Sec 68.1 Canonical GLV Lattice Basis & Carry-Inversion Theorem
# =============================================================================

def test_glv_lattice_law():
    print("\n" + "=" * 78)
    print("TEST 5: Sec 68.1 Canonical GLV Lattice Basis & Pair-Word Uniformity")
    print("=" * 78)
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    # Standard secp256k1 GLV lambda (order-3 endomorphism)
    lam1 = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    lam2 = (lam1 * lam1) % n_secp
    assert (1 + lam1 + lam2) % n_secp == 0

    u = (303414439467246543595250775667605759171, 64502973549206556628585045361533709077)
    v = (-64502973549206556628585045361533709077, 367917413016453100223835821029139468248)
    det = u[0] * v[1] - u[1] * v[0]
    u_ok_1 = (u[1] - lam1 * u[0]) % n_secp == 0
    v_ok_1 = (v[1] - lam1 * v[0]) % n_secp == 0
    u_ok_2 = (u[1] - lam2 * u[0]) % n_secp == 0
    v_ok_2 = (v[1] - lam2 * v[0]) % n_secp == 0
    print(f"  secp256k1 GLV lattice basis check:")
    print(f"    det(u, v) == n_secp: {det == n_secp}")
    print(f"    b == lam1*a (mod n): u={u_ok_1}, v={v_ok_1}")
    print(f"    b == lam2*a (mod n): u={u_ok_2}, v={v_ok_2}")
    dx = (abs(u[0]) + abs(v[0])) / (2 * n_secp)
    dy = (abs(u[1]) + abs(v[1])) / (2 * n_secp)
    print(f"    dx = {dx:.4e}, dy = {dy:.4e}, 4*(dx+dy) = {4*(dx+dy):.4e} (~ 2^{math.log2(4*(dx+dy)):.2f})")

    # Check carry-inversion bijection: for r=1..6, every (x, y, k) in [0,2^r)^2 x {1,2}
    # has a UNIQUE a in [0, 2^r) with a + (a^x) + (a^y) + k == 0 (mod 2^r)
    bijection_ok = True
    for r in range(1, 7):
        m = 1 << r
        for x in range(m):
            for y in range(m):
                for k in (1, 2):
                    # Reconstruct a bit-by-bit as claimed in Sec 68.1
                    a = 0
                    carry = k
                    for i in range(r):
                        xi = (x >> i) & 1
                        yi = (y >> i) & 1
                        ai = (carry ^ xi ^ yi) & 1
                        a |= (ai << i)
                        carry = (carry + ai + (ai ^ xi) + (ai ^ yi)) >> 1
                    if (a + (a ^ x) + (a ^ y) + k) % m != 0:
                        bijection_ok = False
                    # Verify uniqueness
                    sols = [aa for aa in range(m) if (aa + (aa ^ x) + (aa ^ y) + k) % m == 0]
                    if sols != [a]:
                        bijection_ok = False
    print(f"  Sec 68.1 exact carry-inversion uniqueness theorem (r=1..6): {bijection_ok}")


# =============================================================================
# TEST 6: Sec 15.2 Counterexample (linear Walsh != cubic immunity) & 258-AND bound check
# =============================================================================

def test_sec15_counterexample():
    print("\n" + "=" * 78)
    print("TEST 6: Sec 15.2 Counterexample (Small Walsh != Cubic Immunity) on 12 bits")
    print("=" * 78)
    # 12-bit analog: a=(a0..a5), b=(b0..b5)
    # m(a) = a5 ^ (a0&a1) ^ (a2&a3)  [Wait: bent+lin -> balanced!]
    # g*(b) = b5 ^ (b2&b3&b4) ^ (b0&b1)  [degree 3, balanced!]
    N = 1 << 12
    supp = []
    g_vals = []
    for x in range(N):
        a = x & 0x3F
        b = (x >> 6) & 0x3F
        m_a = ((a >> 5) & 1) ^ (((a >> 0) & 1) & ((a >> 1) & 1)) ^ (((a >> 2) & 1) & ((a >> 3) & 1))
        g_b = ((b >> 5) & 1) ^ (((b >> 2) & 1) & ((b >> 3) & 1) & ((b >> 4) & 1)) ^ (((b >> 0) & 1) & ((b >> 1) & 1))
        if m_a == 0:
            supp.append(x)
            g_vals.append(g_b)
    # Check g* annihilates its zero class (tautologically!) and has small signed Walsh coeffs
    # Compute signed Walsh max via FWHT
    f = [0.0] * N
    for x, gv in zip(supp, g_vals):
        f[x] = 1.0 if gv == 0 else -1.0
    # FWHT
    h = 1
    while h < N:
        for i in range(0, N, h * 2):
            for j in range(i, i + h):
                u, v = f[j], f[j + h]
                f[j], f[j + h] = u + v, u - v
        h *= 2
    max_walsh = max(abs(v) for v in f) / len(supp)
    print(f"  12-bit analog: |supp|={len(supp)}/{N}, max signed Walsh coeff = {max_walsh:.4f}, yet g* is an exact cubic annihilator!")


# =============================================================================
# TEST 7: Toy secp256k1-like curve (p=349, n=313, n==1 mod 8) full negation rank & Sec 59.3 check
# =============================================================================

def test_sec59_negation_rank_and_r8_bound():
    print("\n" + "=" * 78)
    print("TEST 7: Toy n==1 (mod 8) Negation-Rank Reduction & Sec 59.3 r=8 Numerical Check")
    print("=" * 78)
    # p=349, n=313 (n==1 mod 8, non-anomalous, y^2 = x^3 + 7, p==1 mod 3!)
    p, n = 349, 313
    pts = ec_points(p, 7)
    assert len(pts) == n
    G = next(P for P in pts if P is not None)
    bits_x = p.bit_length()  # 9
    bits_d = n.bit_length()  # 9
    table = []
    cur = None
    for d in range(1, n):
        cur = ec_add(cur, G, p)
        table.append((d, cur[0], cur[1]))

    # Unique x-coordinates (one representative per {d, n-d}, total J = (n-1)/2 = 156)
    seen_x = set()
    x_rows = []
    for d, xd, yd in table:
        if xd not in seen_x:
            seen_x.add(xd)
            x_rows.append((d, xd, yd))
    J = len(x_rows)
    assert J == (n - 1) // 2

    # Build all degree <= 2 monomials in X (1 + 9 + 36 = 46 columns) + D_2..D_8 (7 columns) = 53 columns
    all_ones = (1 << J) - 1
    x_cols = []
    for b in range(bits_x):
        col = 0
        for idx, (d, xd, yd) in enumerate(x_rows):
            if (xd >> b) & 1:
                col |= (1 << idx)
        x_cols.append(col)
    quad_cols = [all_ones] + x_cols[:]
    for i in range(bits_x):
        for j in range(i + 1, bits_x):
            quad_cols.append(x_cols[i] & x_cols[j])
    D_cols = []
    for j in range(2, bits_d):
        col = 0
        for idx, (d, xd, yd) in enumerate(x_rows):
            if ((d ^ (n - d)) >> j) & 1:
                col |= (1 << idx)
        D_cols.append(col)

    r_quad = gf2_rank(quad_cols)
    r_comb = gf2_rank(quad_cols + D_cols)
    print(f"  p=349, n=313 (J={J}, n mod 8 = 1):")
    print(f"    deg<=2 x-monomials: {len(quad_cols)} cols, rank={r_quad}")
    print(f"    deg<=2 + D_2..D_8:  {len(quad_cols)+len(D_cols)} cols, rank={r_comb} (full rank = {r_comb == len(quad_cols)+len(D_cols)})")

    # Check exact minimum F_2 degree of all 9 individual scalar bits on p=349, n=313 (n-1=312 rows, 10 input vars)
    all_ones_full = (1 << (n - 1)) - 1
    inp_cols = []
    for b in range(bits_x):
        col = 0
        for idx, (d, xd, yd) in enumerate(table):
            if (xd >> b) & 1:
                col |= (1 << idx)
        inp_cols.append(col)
    s_col = 0
    for idx, (d, xd, yd) in enumerate(table):
        if yd & 1:
            s_col |= (1 << idx)
    inp_cols.append(s_col)

    target_cols = []
    for j in range(bits_d):
        col = 0
        for idx, (d, xd, yd) in enumerate(table):
            if (d >> j) & 1:
                col |= (1 << idx)
        target_cols.append(col)

    basis = {}
    bit_degs = [None] * bits_d
    for deg in range(bits_x + 2):
        for comb in itertools.combinations(range(bits_x + 1), deg):
            col = all_ones_full
            for v in comb:
                col &= inp_cols[v]
            x = col
            while x:
                b = x.bit_length() - 1
                if b in basis:
                    x ^= basis[b]
                else:
                    basis[b] = x
                    break
        # check which target bits are in span
        for j in range(bits_d):
            if bit_degs[j] is None:
                x = target_cols[j]
                while x:
                    b = x.bit_length() - 1
                    if b in basis:
                        x ^= basis[b]
                    else:
                        break
                if x == 0:
                    bit_degs[j] = deg
        print(f"    deg <= {deg}: rank(P_{deg})={len(basis):3d}/{n-1}")
        if all(d is not None for d in bit_degs):
            break
    print(f"    Exact min F_2 degrees of b_0..b_8 on p=349, n=313: {bit_degs}")

    # Independent check of Sec 59.3 r=8 low-two-bit bound (< 0.008906)
    p_secp = (1 << 256) - (1 << 32) - 977
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    M = 1 << 256
    r = 8
    t = 3
    k = 32
    L = 1 << k
    D_r = (1 << (r - 1)) * (3 * r + 1)  # 3200
    # Sec 58.1 D(3) = (0.88 + 256*0.33/3)^3
    D_t = (0.88 + 256 * 0.33 / t) ** t
    W_t = 116 * D_t
    C_r = D_r * W_t / ((1 << 128) - 1)
    tau = (M - p_secp) / p_secp
    R_wrap = (2**r) * r * tau
    mu = 2.0 ** (-t)
    c_amp = 1.415
    S_L = 1.0 + (2.0 / 3.0) * (2.0 + math.log(2.0 * L))
    E_smooth = 6.0 * ((1.0 + k * math.log(2.0) / 2.0) / L + 1.0 / n_secp)
    num = C_r * ((c_amp * S_L * S_L) ** r) + r * (c_amp**r) * (2**(r - 1)) * (n_secp + 3 * p_secp) * E_smooth / p_secp + R_wrap
    den = mu - tau - C_r - R_wrap
    bound_59_3 = num / den
    print(f"\n  Sec 59.3 independent recomputation (r=8, t=3, k=32):")
    print(f"    S_L={S_L:.4f}, E={E_smooth:.4e}, C_r={C_r:.4e}")
    print(f"    |cond signed 8-pt product| <= {bound_59_3:.6f} (paper claims < 0.008906: {bound_59_3 < 0.008906})")


if __name__ == "__main__":
    test_note2_lang_algebra()
    test_negation_and_boolean_degree()
    test_multiquadratic_char_sums()
    test_jackson_minorant_and_constants()
    test_glv_lattice_law()
    test_sec15_counterexample()
    test_sec59_negation_rank_and_r8_bound()
