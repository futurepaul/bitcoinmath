#!/usr/bin/env python3
"""
RUTHLESS STRESS TEST of the Track 23 Master Conjecture:
Let U, V : F_2^n -> F_2 satisfy deg(U) <= 3, deg(V) <= 3, deg(U * V) <= 3.
Question: Can U * V simultaneously:
  (i) have deg3(U * V) NOT in span(deg3(U), deg3(V)), AND
  (ii) resist EVERY 1-cut affine hyperplane L(x) = c for dropping (U*V) into span(U, V) + deg<=2, AND
  (iii) have HIGH bi-degree-(1,1) / shift-polar rank (not small support)?

Also test: for U = y0*Q1 + y1*Q2 + R (on n=8 or n=10 vars, high-rank Q1, Q2),
what is the ENTIRE space { V (deg<=3) : deg(U*V) <= 3 }?
"""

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


def eval_on_hyperplane(f_vals: np.ndarray, n: int, mask: int, const: int) -> np.ndarray:
    p = (mask & -mask).bit_length() - 1
    other_mask = mask ^ (1 << p)
    N_sub = 1 << (n - 1)
    z = np.arange(N_sub, dtype=np.int64)
    low = z & ((1 << p) - 1)
    high = (z >> p) << (p + 1)
    x_no_p = low | high
    par = np.zeros(N_sub, dtype=np.int64)
    tmp = x_no_p & other_mask
    for b in range(n):
        par ^= (tmp >> b) & 1
    bit_p = par ^ const
    x = x_no_p | (bit_p << p)
    return f_vals[x]


def resists_1cut_deg2(f_vals: np.ndarray, n: int) -> bool:
    for mask in range(1, 1 << n):
        for c in (0, 1):
            sub = eval_on_hyperplane(f_vals, n, mask, c)
            if poly_deg(sub, n - 1) <= 2:
                return False
    return True


def resists_1cut_mod_UV(f_vals: np.ndarray, U_vals: np.ndarray, V_vals: np.ndarray, n: int) -> bool:
    """Check if f resists ALL 1-cuts for dropping into span(U, V) + deg<=2."""
    for mask in range(1, 1 << n):
        for c in (0, 1):
            sf = eval_on_hyperplane(f_vals, n, mask, c)
            sU = eval_on_hyperplane(U_vals, n, mask, c)
            sV = eval_on_hyperplane(V_vals, n, mask, c)
            # Check all 4 linear combos sf ^ a*sU ^ b*sV
            for a in (0, 1):
                for b in (0, 1):
                    comb = sf ^ (a * sU) ^ (b * sV)
                    if poly_deg(comb, n - 1) <= 2:
                        return False
    return True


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


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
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


def make_vars(n: int):
    idx = np.arange(1 << n, dtype=np.int64)
    return [(idx >> i) & 1 for i in range(n)]


def test_structured_high_rank(n: int = 8):
    print(f"=== TEST 1: Structured 1-cut-resistant cubics on n={n} vars ===")
    y = make_vars(n)
    monoms_le3 = [m for m in range(1 << n) if m.bit_count() <= 3]
    monoms_gt3 = [m for m in range(1 << n) if m.bit_count() > 3]
    monoms_eq3 = [m for m in range(1 << n) if m.bit_count() == 3]
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])
    print(f"  n={n}: |monoms<=3|={len(monoms_le3)}, |monoms>3|={len(monoms_gt3)}")

    # Candidate U's on 8 vars (all 1-cut resistant!):
    # 1. y0*(y2*y3 + y4*y5) + y1*(y2*y4 + y3*y5) + y6*y7
    U_a = ((y[0] & ((y[2] & y[3]) ^ (y[4] & y[5]))) ^
           (y[1] & ((y[2] & y[4]) ^ (y[3] & y[5]))) ^
           (y[6] & y[7])).astype(np.uint8)
    # 2. y0*(y2*y3 + y4*y5) + y1*(y4*y6 + y5*y7)
    U_b = ((y[0] & ((y[2] & y[3]) ^ (y[4] & y[5]))) ^
           (y[1] & ((y[4] & y[6]) ^ (y[5] & y[7])))).astype(np.uint8)
    # 3. (y0*y1 + y2*y3)*(y0*y4 + y2*y5) + y6*y7  (wait: check deg!)
    U_c = (((y[0] & y[1]) ^ y[2]) & ((y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4]) ^ (y[6] & y[7])).astype(np.uint8)
    # 4. Sum of two overlapping cubics with shared pair + quadratic noise
    U_d = ((y[0] & y[2] & y[3]) ^ (y[0] & y[4] & y[5]) ^ (y[1] & y[6] & y[7]) ^ (y[2] & y[6])).astype(np.uint8)
    # 5. y0*y1*y2 + y3*y4*y5 + y0*y6*y7
    U_e = ((y[0] & y[1] & y[2]) ^ (y[3] & y[4] & y[5]) ^ (y[0] & y[6] & y[7])).astype(np.uint8)

    for name, U in [("U_a (y0Q1+y1Q2+y6y7)", U_a), ("U_b (y0Q1+y1Q2 disjoint)", U_b),
                    ("U_c (f1+y6y7)", U_c), ("U_d (y0Q+y1y6y7+y2y6)", U_d), ("U_e", U_e)]:
        dU = poly_deg(U, n)
        r1 = resists_1cut_deg2(U, n)
        U3 = anf_table(U, n)[monoms_eq3]
        M_rows = []
        P3_rows = []
        for j in range(len(monoms_le3)):
            anf = anf_table(U & mon_tt[j], n)
            M_rows.append(anf[monoms_gt3])
            P3_rows.append(anf[monoms_eq3])
        M = np.array(M_rows, dtype=np.uint8).T
        P3 = np.array(P3_rows, dtype=np.uint8).T
        ns = gf2_nullspace(M)
        # Check every basis V in nullspace
        outside_count = 0
        hard_count = 0
        for k in range(ns.shape[0]):
            v_vec = ns[k]
            V3 = np.array([v_vec[j] for j, m in enumerate(monoms_le3) if m.bit_count() == 3], dtype=np.uint8)
            UV3 = (P3 @ v_vec) & 1
            mat = np.vstack([U3, V3])
            if gf2_rank(np.vstack([mat, UV3])) > gf2_rank(mat):
                outside_count += 1
                V_tt = ((v_vec @ mon_tt) & 1).astype(np.uint8)
                UV_tt = (U & V_tt).astype(np.uint8)
                if resists_1cut_mod_UV(UV_tt, U, V_tt, n):
                    hard_count += 1
        print(f"  [{name}] deg={dU}, resists1cut={r1}, dim(ns)={ns.shape[0]}, #basis_outside_span={outside_count}, #ALSO_resists_1cut_mod_UV={hard_count}")


def test_random_search_n6_n7(n: int = 7, trials: int = 80):
    print(f"\n=== TEST 2: Random & adversarial search for HARD (U, V) on n={n} vars ===")
    monoms_le3 = [m for m in range(1 << n) if m.bit_count() <= 3]
    monoms_gt3 = [m for m in range(1 << n) if m.bit_count() > 3]
    monoms_eq3 = [m for m in range(1 << n) if m.bit_count() == 3]
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])
    rng = np.random.default_rng(777)

    found_hard = 0
    found_outside = 0
    for t in range(trials):
        # Mix sparse and dense U
        if t < 40:
            k = int(rng.integers(2, 12))
            chosen = rng.choice(len(monoms_le3), size=k, replace=False)
            U = np.zeros(N, dtype=np.uint8)
            for j in chosen:
                U ^= mon_tt[j]
        else:
            coeffs = rng.integers(0, 2, size=len(monoms_le3), dtype=np.uint8)
            U = ((coeffs @ mon_tt) & 1).astype(np.uint8)
        U3 = anf_table(U, n)[monoms_eq3]
        if not np.any(U3):
            continue
        M_rows = []
        P3_rows = []
        for j in range(len(monoms_le3)):
            anf = anf_table(U & mon_tt[j], n)
            M_rows.append(anf[monoms_gt3])
            P3_rows.append(anf[monoms_eq3])
        M = np.array(M_rows, dtype=np.uint8).T
        P3 = np.array(P3_rows, dtype=np.uint8).T
        ns = gf2_nullspace(M)
        # Test basis vectors AND random linear combinations of basis vectors!
        test_vecs = list(ns)
        if ns.shape[0] >= 2:
            for _ in range(15):
                w = rng.integers(0, 2, size=ns.shape[0], dtype=np.uint8)
                if np.any(w):
                    test_vecs.append(((w @ ns) & 1).astype(np.uint8))
        for v_vec in test_vecs:
            V3 = np.array([v_vec[j] for j, m in enumerate(monoms_le3) if m.bit_count() == 3], dtype=np.uint8)
            UV3 = (P3 @ v_vec) & 1
            mat = np.vstack([U3, V3])
            if gf2_rank(np.vstack([mat, UV3])) > gf2_rank(mat):
                found_outside += 1
                V_tt = ((v_vec @ mon_tt) & 1).astype(np.uint8)
                UV_tt = (U & V_tt).astype(np.uint8)
                if resists_1cut_deg2(UV_tt, n):
                    # Also check if resists 1-cut mod span(U, V)
                    r_mod = resists_1cut_mod_UV(UV_tt, U, V_tt, n)
                    if r_mod:
                        found_hard += 1
                        if found_hard <= 5:
                            print(f"  HARD HIT #{found_hard} (trial {t}): deg(U)={poly_deg(U,n)}, deg(V)={poly_deg(V_tt,n)}, deg(UV)={poly_deg(UV_tt,n)}, resists1cut(U)={resists_1cut_deg2(U,n)}, resists1cut(V)={resists_1cut_deg2(V_tt,n)}")
                            # Compute exact shift-polar rank of UV!
                            T = np.zeros((N, N), dtype=np.uint8)
                            f0 = UV_tt[0]
                            for a in range(N):
                                for b in range(N):
                                    T[a, b] = UV_tt[a ^ b] ^ UV_tt[a] ^ UV_tt[b] ^ f0
                            print(f"    shift-polar rank of UV = {gf2_rank(T)}")
                            # Print monomials of U, V, UV
                            u_m = [bin(m) for m in np.flatnonzero(anf_table(U, n))]
                            v_m = [bin(m) for m in np.flatnonzero(anf_table(V_tt, n))]
                            uv_m = [bin(m) for m in np.flatnonzero(anf_table(UV_tt, n))]
                            print(f"    U ({len(u_m)} terms): {u_m[:10]}")
                            print(f"    V ({len(v_m)} terms): {v_m[:10]}")
                            print(f"    UV ({len(uv_m)} terms): {uv_m[:10]}")
                        break
    print(f"  n={n} summary: trials={trials}, #outside_span={found_outside}, #HARD(resists 1-cut mod U,V)={found_hard}")


if __name__ == "__main__":
    test_structured_high_rank(8)
    test_random_search_n6_n7(6, trials=80)
    test_random_search_n6_n7(7, trials=60)
