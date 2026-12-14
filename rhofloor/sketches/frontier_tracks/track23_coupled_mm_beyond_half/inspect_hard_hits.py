#!/usr/bin/env python3
"""
Inspect HARD (U, V) pairs (deg U, V, UV <= 3, UV resists 1-cut mod (U, V)):
1. On n = 7, check if ALL hard hits have essential variable count (linearly independent derivatives) <= 6!
2. On n = 8, search specifically for ANY (U, V) with deg U, V, UV <= 3, UV resists 1-cut mod (U, V),
   and shift-polar rank(UV) > 12!
3. Also test: what is the MAXIMUM possible shift-polar rank of ANY U*V (deg U, V, UV <= 3)
   that resists 1-cut (either raw or mod U, V)?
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
            if poly_deg(eval_on_hyperplane(f_vals, n, mask, c), n - 1) <= 2:
                return False
    return True


def resists_1cut_mod_UV(f_vals: np.ndarray, U_vals: np.ndarray, V_vals: np.ndarray, n: int) -> bool:
    for mask in range(1, 1 << n):
        for c in (0, 1):
            sf = eval_on_hyperplane(f_vals, n, mask, c)
            sU = eval_on_hyperplane(U_vals, n, mask, c)
            sV = eval_on_hyperplane(V_vals, n, mask, c)
            for a in (0, 1):
                for b in (0, 1):
                    if poly_deg(sf ^ (a * sU) ^ (b * sV), n - 1) <= 2:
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


def essential_deg3_vars(f_vals: np.ndarray, n: int) -> int:
    """Dimension of linear space spanned by 1st directional derivatives of deg3 part of f (= # essential linear forms of f mod deg<=2)."""
    N = 1 << n
    anf = anf_table(f_vals, n)
    # Keep only deg 3 terms
    deg3_anf = np.zeros_like(anf)
    for m in range(N):
        if m.bit_count() == 3:
            deg3_anf[m] = anf[m]
    # For each e_i, derivative D_{e_i}(f_3) is a deg-2 polynomial (indexed by pairs of vars)
    pairs = [m for m in range(N) if m.bit_count() == 2]
    pair_idx = {m: idx for idx, m in enumerate(pairs)}
    M = np.zeros((n, len(pairs)), dtype=np.uint8)
    for i in range(n):
        bit = 1 << i
        for m in np.flatnonzero(deg3_anf):
            if m & bit:
                M[i, pair_idx[m ^ bit]] = 1
    return gf2_rank(M)


def shift_polar_rank(f_vals: np.ndarray, n: int) -> int:
    N = 1 << n
    # Vectorized: T[a, b] = f[a ^ b] ^ f[a] ^ f[b] ^ f[0]
    a = np.arange(N, dtype=np.int64)[:, None]
    b = np.arange(N, dtype=np.int64)[None, :]
    T = f_vals[a ^ b] ^ f_vals[a] ^ f_vals[b] ^ f_vals[0]
    return gf2_rank(T.astype(np.uint8))


def main():
    # First check: can we build a 1-cut-resistant deg-3 product U*V on n=7 or n=8 with essential_deg3_vars > 6?!
    # Wait: what about U = f1(y0..y5) + f1(y6..y11)? No, that's a SUM, not a product!
    # Wait: what if U = (f1(y0..y5) + ...) * V?
    # Let's test! Take U = f1(y0..y5) + L6*Q6 or U = U1 * (1 + something)
    # Wait: in n=7 earlier, check essential_deg3_vars of the 4 hard hits!
    for n, trials in [(7, 120), (8, 30)]:
        print(f"\n=== Scanning n={n} ({trials} trials) for max shift-polar rank & max essential_deg3_vars of HARD U*V ===")
        monoms_le3 = [m for m in range(1 << n) if m.bit_count() <= 3]
        monoms_gt3 = [m for m in range(1 << n) if m.bit_count() > 3]
        monoms_eq3 = [m for m in range(1 << n) if m.bit_count() == 3]
        N = 1 << n
        idx = np.arange(N, dtype=np.int64)
        mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])
        rng = np.random.default_rng(777)

        max_rk_hard = 0
        max_ess_hard = 0
        max_rk_any_uv = 0
        hard_count = 0

        for t in range(trials):
            if t < trials // 2:
                k = int(rng.integers(3, 18))
                chosen = rng.choice(len(monoms_le3), size=k, replace=False)
                U = np.zeros(N, dtype=np.uint8)
                for j in chosen:
                    U ^= mon_tt[j]
            else:
                # Build U with lots of deg 3 terms OR structured y0*Q1 + y1*Q2 + noise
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
            test_vecs = list(ns)
            if ns.shape[0] >= 2:
                for _ in range(20):
                    w = rng.integers(0, 2, size=ns.shape[0], dtype=np.uint8)
                    if np.any(w):
                        test_vecs.append(((w @ ns) & 1).astype(np.uint8))
            for v_vec in test_vecs:
                V3 = np.array([v_vec[j] for j, m in enumerate(monoms_le3) if m.bit_count() == 3], dtype=np.uint8)
                UV3 = (P3 @ v_vec) & 1
                mat = np.vstack([U3, V3])
                if gf2_rank(np.vstack([mat, UV3])) > gf2_rank(mat):
                    V_tt = ((v_vec @ mon_tt) & 1).astype(np.uint8)
                    UV_tt = (U & V_tt).astype(np.uint8)
                    ess = essential_deg3_vars(UV_tt, n)
                    if resists_1cut_mod_UV(UV_tt, U, V_tt, n):
                        rk = shift_polar_rank(UV_tt, n)
                        hard_count += 1
                        if rk > max_rk_hard or ess > max_ess_hard:
                            print(f"  [n={n} trial={t}] NEW MAX HARD: ess_deg3_vars={ess}, shift_polar_rk={rk}, ess(U)={essential_deg3_vars(U, n)}, ess(V)={essential_deg3_vars(V_tt, n)}, deg(U)={poly_deg(U,n)}, deg(V)={poly_deg(V_tt,n)}")
                        max_rk_hard = max(max_rk_hard, rk)
                        max_ess_hard = max(max_ess_hard, ess)
                        break
        print(f"  n={n} DONE: hard_count={hard_count}, max_ess_deg3_vars={max_ess_hard}, max_shift_polar_rk={max_rk_hard}")


if __name__ == "__main__":
    main()
