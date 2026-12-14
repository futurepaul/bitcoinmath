#!/usr/bin/env python3
"""
Track 23 Empirical Discovery Script:
Part A: Check ALL pairs (U, V) with deg(U) <= 3, deg(V) <= 3, deg(U*V) <= 3:
  1) For f1 = (y0 y1 + y2)(y0 y3 + y1 y5 + y4) [n=6], find ALL V (deg <= 3) with deg(f1 * V) <= 3!
  2) Check if f1 * V is EVER outside span({0, f1}) mod deg <= 2!
  3) Check for U = f1(y0..y5) + f1(y6..y11) or overlapping cubics!
  4) Check the exact bi-degree-(1,1) separable rank of f1(A, B) and (2,2) cubics!
Part B: Test General Linear Projection pi(A1(X) B2(Y) + A2(Y) B1(X)) = X * Y
  on V_D, diagonal A = B, skew-transpose B = -A^T, and random subspaces!
"""

import itertools
import numpy as np


def anf_table(vals: np.ndarray, n: int) -> np.ndarray:
    anf = vals.copy() & 1
    for i in range(n):
        step = 1 << i
        anf = anf.reshape(-1, 2 * step)
        anf[:, step:] ^= anf[:, :step]
        anf = anf.reshape(-1)
    return anf


def poly_deg(vals: np.ndarray, n: int) -> int:
    anf = anf_table(vals, n)
    nz = np.flatnonzero(anf)
    if len(nz) == 0:
        return -1
    return max(int(idx).bit_count() for idx in nz)


def make_vars(n: int):
    idx = np.arange(1 << n, dtype=np.int64)
    return [(idx >> i) & 1 for i in range(n)]


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
    """Return basis of right nullspace of binary matrix M (rows x cols) over GF(2)."""
    A = M.copy() & 1
    rows, cols = A.shape
    pivots = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = np.zeros(cols, dtype=np.uint8)
        v[fc] = 1
        for row_idx, pc in enumerate(pivots):
            if A[row_idx, fc]:
                v[pc] = 1
        basis.append(v)
    return np.array(basis, dtype=np.uint8) if basis else np.zeros((0, cols), dtype=np.uint8)


def gf2_rank(M: np.ndarray) -> int:
    A = M.copy() & 1
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(r + 1, rows):
            if A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r


def test_part_a_multipliers():
    print("================================================================")
    print("PART A: Ideal { V (deg <= 3) : deg(U * V) <= 3 } over F_2")
    print("================================================================")
    n = 6
    y = make_vars(n)
    # List all monomials of degree <= 3 on 6 vars: 1 + 6 + 15 + 20 = 42 monomials!
    monoms_le3 = [m for m in range(1 << n) if m.bit_count() <= 3]
    monoms_gt3 = [m for m in range(1 << n) if m.bit_count() > 3]
    monoms_eq3 = [m for m in range(1 << n) if m.bit_count() == 3]

    # Truth table of each monomial of degree <= 3
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])  # (42, 64)

    cases = [
        ("f1 = (y0y1+y2)(y0y3+y1y5+y4) [(1,2)]",
         ((y[0] & y[1]) ^ y[2]) & ((y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4])),
        ("f2 = (y0y1+y2y3+y4)(y0y2+y1y3+y5) [(2,2) rk2]",
         ((y[0] & y[1]) ^ (y[2] & y[3]) ^ y[4]) & ((y[0] & y[2]) ^ (y[1] & y[3]) ^ y[5])),
        ("f_sum = y0y1y2 + y3y4y5 [disjoint sum of 2 cubics]",
         (y[0] & y[1] & y[2]) ^ (y[3] & y[4] & y[5])),
        ("f_share1 = y0(y1y2 + y3y4)",
         y[0] & ((y[1] & y[2]) ^ (y[3] & y[4]))),
        ("f_overlap = y0y1y2 + y0y3y4 + y1y3y5",
         (y[0] & y[1] & y[2]) ^ (y[0] & y[3] & y[4]) ^ (y[1] & y[3] & y[5])),
    ]

    for name, U in cases:
        U = U.astype(np.uint8)
        # Build linear system: for each basis monomial m_j (deg <= 3), compute ANF(U * m_j) at deg > 3
        M_rows = []
        prod_anf_deg3 = []
        for j in range(len(monoms_le3)):
            prod = U & mon_tt[j]
            anf = anf_table(prod, n)
            M_rows.append(anf[monoms_gt3])
            prod_anf_deg3.append(anf[monoms_eq3])
        M = np.array(M_rows, dtype=np.uint8).T  # (|gt3|, 42)
        P3 = np.array(prod_anf_deg3, dtype=np.uint8).T  # (|eq3|, 42)
        ns = gf2_nullspace(M)
        # Compute dim of { deg3(U * V) : V in nullspace }!
        if ns.shape[0] > 0:
            img_deg3 = (P3 @ ns.T) & 1  # (|eq3|, dim_ns)
            img_rk = gf2_rank(img_deg3)
        else:
            img_rk = 0
        # Also restrict V to deg <= 2!
        le2_idx = [j for j, m in enumerate(monoms_le3) if m.bit_count() <= 2]
        M2 = M[:, le2_idx]
        P3_2 = P3[:, le2_idx]
        ns2 = gf2_nullspace(M2)
        img_rk2 = gf2_rank((P3_2 @ ns2.T) & 1) if ns2.shape[0] > 0 else 0
        print(f"\n[{name}]")
        print(f"  dim {{V (deg<=3) : deg(U*V)<=3}} = {ns.shape[0]},  dim {{deg3(U*V)}} = {img_rk}")
        print(f"  dim {{V (deg<=2) : deg(U*V)<=3}} = {ns2.shape[0]},  dim {{deg3(U*V) for V deg<=2}} = {img_rk2}")
        # Print the actual V's of deg <= 2!
        for k in range(ns2.shape[0]):
            terms = [monoms_le3[le2_idx[j]] for j in np.flatnonzero(ns2[k])]
            deg_v = max((t.bit_count() for t in terms), default=0)
            out3 = (P3_2 @ ns2[k]) & 1
            same_as_U = np.array_equal(out3, anf_table(U, n)[monoms_eq3])
            is_zero = not np.any(out3)
            print(f"    V_deg2[{k}] (deg={deg_v}): deg3(U*V) is {'0' if is_zero else ('U_3' if same_as_U else 'NEW CUBIC!!')}")


def test_part_b_bideg11_rank():
    print("\n================================================================")
    print("PART B: Exact bi-degree-(1,1) rank of f1(A, B) and (2,2) cubics!")
    print("================================================================")
    # Let y_i = a_i + b_i where a_0..a_5 are X-vars and b_0..b_5 are Y-vars!
    # The bi-degree-(1,1) part of f(a + b) is a 6 x 6 matrix M over F_2 where M_{i,j} = coeff of a_i b_j!
    # Notice: coeff of a_i b_j in f(a + b) is simply f(e_i + e_j) ^ f(e_i) ^ f(e_j) ^ f(0)!!
    # Wait: for a_i = x_i, b_j = y_j, x_i y_j = (1 at e_i for x, 1 at e_j for y):
    # Eval f(e_i ^ e_j) ^ f(e_i) ^ f(e_j) ^ f(0)! (For i = j: e_i ^ e_i = 0, so f(0)^f(e_i)^f(e_i)^f(0) = 0, wait!)
    # CAREFUL! On a + b, when a = e_i and b = e_i, a + b = 0, whereas a_i b_i = 1!!
    # So coeff of a_i b_j in f(a + b) IS:
    #   f(e_i + e_j) + f(e_i) + f(e_j) + f(0)  for ALL i, j (including i=j, where e_i+e_i = 0 so it's f(0)+f(e_i)+f(e_i)+f(0)=0?
    #   WAIT: for f(z) = z_0, f(a_0 + b_0) = a_0 + b_0 -> coeff of a_0 b_0 is 0!
    #   For f(z) = z_0 z_1, f(a + b) = (a_0 + b_0)(a_1 + b_1) = a_0 a_1 + a_0 b_1 + a_1 b_0 + b_0 b_1 -> coeff of a_0 b_0 is 0!
    #   For f(z) = z_0 z_1 z_2, f(a + b) has ONLY distinct-index a_i b_j? NO, (a_0+b_0) is linear, a_0 b_0 NEVER appears in (a_0+b_0)^1!!
    #   Wait: over F_2, (a + b) is linear in each coordinate, so each z_k = a_k + b_k appears AT MOST ONCE in any monomial of f(z)!
    #   Therefore a_k b_k NEVER APPEARS in f(a + b)!!
    #   AND for i != j, coeff of a_i b_j in f(a + b) IS LITERALLY the degree-2 coeff of z_i z_j in f(z)!!
    #   WAIT A SECOND!! STOP!! CHECK THAT!!
    #   In f(z) = sum_S c_S prod_{k in S} z_k:
    #   Substitute z_k = a_k + b_k!
    #   A monomial prod_{k in S} (a_k + b_k) expands to sum_{T subset S} (prod_{k in T} a_k)(prod_{k in S\T} b_k)!
    #   It contributes to bi-degree (1, 1) IF AND ONLY IF |T| = 1 and |S \ T| = 1, i.e., |S| = 2!!
    #   WAIT A SECOND!! WHAT IF z_k = L_k(X) + R_k(Y) WHERE L_k(X) AND R_k(Y) ARE ARBITRARY LINEAR FORMS?!
    #   AHAHAHA!! Then z_0 z_1 z_2 = (L_0(X) + R_0(Y))(L_1(X) + R_1(Y))(L_2(X) + R_2(Y))!
    #   In X-variables, L_0(X) L_1(X) CAN REDUCE to a LINEAR form in X because X_a^2 = X_a!!
    #   OH!! GOOD CATCH!! Let's test WITH general linear L_k(X) and R_k(Y)!

    rng = np.random.default_rng(42)
    # Let X in F_2^d, Y in F_2^d (d = 8), random linear maps L: F_2^d -> F_2^6, R: F_2^d -> F_2^6
    # Evaluate f1(L(X) + R(Y)) at X = e_p, Y = e_q to get the exact d x d bi-degree-(1,1) matrix M_{p,q}!
    # Because coeff of X_p Y_q in F(X, Y) IS F(e_p, e_q) ^ F(e_p, 0) ^ F(0, e_q) ^ F(0, 0)!!
    d = 12
    y = make_vars(6)
    f1 = (((y[0] & y[1]) ^ y[2]) & ((y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4])).astype(np.uint8)
    f2 = (((y[0] & y[1]) ^ (y[2] & y[3]) ^ y[4]) & ((y[0] & y[2]) ^ (y[1] & y[3]) ^ y[5])).astype(np.uint8)

    for fname, f_tt in [("f1 (1,2)", f1), ("f2 (2,2)", f2)]:
        max_rk = 0
        for trial in range(50):
            L = rng.integers(0, 2, size=(d, 6), dtype=np.uint8)
            R = rng.integers(0, 2, size=(d, 6), dtype=np.uint8)
            # Pack each row of L, R into a 6-bit integer
            L_int = sum((L[:, k].astype(np.int64) << k) for k in range(6))
            R_int = sum((R[:, k].astype(np.int64) << k) for k in range(6))
            f00 = f_tt[0]
            M = np.zeros((d, d), dtype=np.uint8)
            for p in range(d):
                for q in range(d):
                    M[p, q] = f_tt[L_int[p] ^ R_int[q]] ^ f_tt[L_int[p]] ^ f_tt[R_int[q]] ^ f00
            rk = gf2_rank(M)
            if rk > max_rk:
                max_rk = rk
        print(f"  [{fname}] max bi-degree-(1,1) matrix rank over 50 random L,R (d={d}): {max_rk} (theoretical upper bound <= 6! Wait: why <= 6?!)")


def test_part_c_coupled_stepb():
    print("\n================================================================")
    print("PART C: Coupled / General-Projection MM_c extraction checks")
    print("================================================================")
    # Verify our n=4, codim=12 (h = 3/4 n^2) MM_2 extraction on V = {rows 1,2,3 of A = 0}!
    # A(X) has row 0 = [X00, X01, X10, X11], other rows 0.
    # B(Y) = I_2 kron Y (4x4).
    ok = True
    for X_bits in range(16):
        X = np.array([[(X_bits >> 0) & 1, (X_bits >> 1) & 1],
                      [(X_bits >> 2) & 1, (X_bits >> 3) & 1]], dtype=np.uint8)
        A = np.zeros((4, 4), dtype=np.uint8)
        A[0] = X.reshape(4)
        for Y_bits in range(16):
            Y = np.array([[(Y_bits >> 0) & 1, (Y_bits >> 1) & 1],
                          [(Y_bits >> 2) & 1, (Y_bits >> 3) & 1]], dtype=np.uint8)
            B = np.zeros((4, 4), dtype=np.uint8)
            B[0:2, 0:2] = Y
            B[2:4, 2:4] = Y
            AB = (A @ B) & 1
            XY = (X @ Y) & 1
            if not np.array_equal(AB[0].reshape(2, 2), XY):
                ok = False
    print(f"  [n=4, codim=12 (3/4 n^2), A has only 1 free row] Exact MM_2 extraction via pi: {ok}")

    # Verify B = -A^T (over F_2, B = A^T) on n=4 (codim = 16 = n^2!) embeds MM_1 (and for n=8 embeds MM_2)!
    # Take n=8, W = {(A, A^T)}, A1(X) = block(0, [[0, X], [0, 0]]), A2(Y) = block(0, [[0, 0], [Y^T, 0]])
    # Wait: test directly for n=4: X, Y are 1x1? Even better, for n=4, let A1(X) = [[X, 0], [0, 0]]?
    # Wait: if B = A^T, cross term is A1(X) A2(Y)^T + A2(Y) A1(X)^T.
    # For n=4, put X (2x2) in A1 top-right [[0, X], [0, 0]] and Y^T (2x2) in A2 bottom-right [[0, 0], [0, Y^T]]?
    # Check: A1 * A2^T = [[0, X], [0, 0]] * [[0, 0], [0, Y]] = [[0, X*Y], [0, 0]]!
    # And A2 * A1^T = [[0, 0], [0, Y^T]] * [[0, 0], [X^T, 0]] = [[0, 0], [Y^T X^T, 0]] = [[0, 0], [(X*Y)^T, 0]]!
    # THEY ARE IN DISJOINT BLOCKS!! Top-right block of (A1 A2^T + A2 A1^T) IS EXACTLY X * Y (MM_2 at n=4, codim=16=n^2)!!
    ok_sym = True
    for X_bits in range(16):
        X = np.array([[(X_bits >> 0) & 1, (X_bits >> 1) & 1],
                      [(X_bits >> 2) & 1, (X_bits >> 3) & 1]], dtype=np.uint8)
        A1 = np.zeros((4, 4), dtype=np.uint8)
        A1[0:2, 2:4] = X
        for Y_bits in range(16):
            Y = np.array([[(Y_bits >> 0) & 1, (Y_bits >> 1) & 1],
                          [(Y_bits >> 2) & 1, (Y_bits >> 3) & 1]], dtype=np.uint8)
            A2 = np.zeros((4, 4), dtype=np.uint8)
            A2[2:4, 2:4] = Y.T
            cross = ((A1 @ A2.T) ^ (A2 @ A1.T)) & 1
            XY = (X @ Y) & 1
            if not np.array_equal(cross[0:2, 2:4], XY):
                ok_sym = False
    print(f"  [n=4, W={{(A, A^T)}}, codim=16=n^2] Exact MM_2 (= MM_{{n/2}}) extraction: {ok_sym}")


if __name__ == "__main__":
    test_part_a_multipliers()
    test_part_b_bideg11_rank()
    test_part_c_coupled_stepb()
