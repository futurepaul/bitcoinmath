#!/usr/bin/env python3
"""
Track 23 Deep Algebraic Probe:
1. Verify exact constant upper bound on bi-degree-(1,1) rank of f1 (1,2) and f2 (2,2) at d = 60!
2. Search for ANY pair (U, V) with deg(U) <= 3, deg(V) <= 3, deg(U * V) <= 3 over F_2^n (n = 5, 6, 7)
   where deg3(U * V) is NOT in span(deg3(U), deg3(V))!
3. Also check if U * V can have HUGE bi-degree-(1,1) rank when U, V are deg <= 3 and deg(U*V) <= 3!
4. Check if U = f1(x) + f1(y) or arbitrary cubic circuit wires can EVER blow up bi-deg-(1,1) rank!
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


def check_bideg11_rank_exact():
    print("=== 1. Exact rank of 64x64 shift matrix T_{a,b} = f(a^b) + f(a) + f(b) + f(0) ===")
    y = make_vars(6)
    f1 = (((y[0] & y[1]) ^ y[2]) & ((y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4])).astype(np.uint8)
    f2 = (((y[0] & y[1]) ^ (y[2] & y[3]) ^ y[4]) & ((y[0] & y[2]) ^ (y[1] & y[3]) ^ y[5])).astype(np.uint8)
    f_mon = (y[0] & y[1] & y[2]).astype(np.uint8)

    for name, f in [("y0*y1*y2", f_mon), ("f1 (1,2)", f1), ("f2 (2,2)", f2)]:
        N = 64
        T = np.zeros((N, N), dtype=np.uint8)
        f0 = f[0]
        for a in range(N):
            for b in range(N):
                T[a, b] = f[a ^ b] ^ f[a] ^ f[b] ^ f0
        rk = gf2_rank(T)
        # Also test random L, R with d = 80
        rng = np.random.default_rng(123)
        d = 80
        max_lr_rk = 0
        for _ in range(10):
            L = rng.integers(0, 64, size=d)
            R = rng.integers(0, 64, size=d)
            M = T[np.ix_(L, R)]
            max_lr_rk = max(max_lr_rk, gf2_rank(M))
        print(f"  [{name}] EXACT shift-polar rank over ALL 64x64 = {rk}, max random d=80 rank = {max_lr_rk}")


def check_cubic_product_closure(n: int = 6, trials: int = 200):
    print(f"\n=== 2. Search for U (deg=3), V (deg<=3) with deg(U*V)<=3 on n={n} vars ===")
    monoms_le3 = [m for m in range(1 << n) if m.bit_count() <= 3]
    monoms_gt3 = [m for m in range(1 << n) if m.bit_count() > 3]
    monoms_eq3 = [m for m in range(1 << n) if m.bit_count() == 3]
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])

    rng = np.random.default_rng(2026)
    counterexamples = 0
    max_extra_dim = 0

    # Test structured + random sparse + random dense cubics U
    test_Us = []
    # 1. All single monomials + sums of 2, 3, 4 monomials
    for k in [1, 2, 3, 4, 5, 8]:
        for _ in range(30):
            chosen = rng.choice(len(monoms_le3), size=k, replace=False)
            U = np.zeros(N, dtype=np.uint8)
            for j in chosen:
                U ^= mon_tt[j]
            # Ensure deg 3
            if np.any(anf_table(U, n)[monoms_eq3]):
                test_Us.append(U)
    # 2. Random dense deg<=3
    for _ in range(trials):
        coeffs = rng.integers(0, 2, size=len(monoms_le3), dtype=np.uint8)
        U = ((coeffs @ mon_tt) & 1).astype(np.uint8)
        if np.any(anf_table(U, n)[monoms_eq3]):
            test_Us.append(U)
    # 3. Special structured: y0*y1*(y2+y3) + y0*y2*y3, symmetric deg 3, products of deg<=2
    y = make_vars(n)
    test_Us.append(((y[0] & y[1] & y[2]) ^ (y[0] & y[1] & y[3]) ^ (y[0] & y[2] & y[3])).astype(np.uint8))
    test_Us.append((((y[0] & y[1]) ^ (y[2] & y[3])) & (y[4] ^ y[5])).astype(np.uint8))
    # Degree-3 polynomial with degree-2 annihilators: (1+y0)(1+y1)(y2+y3+y4)
    test_Us.append((((1 ^ y[0]) & (1 ^ y[1]) & y[2]) ^ ((1 ^ y[0]) & (1 ^ y[2]) & y[3])).astype(np.uint8))

    for t_idx, U in enumerate(test_Us):
        U3 = anf_table(U, n)[monoms_eq3]
        M_rows = []
        P3_rows = []
        for j in range(len(monoms_le3)):
            prod = U & mon_tt[j]
            anf = anf_table(prod, n)
            M_rows.append(anf[monoms_gt3])
            P3_rows.append(anf[monoms_eq3])
        M = np.array(M_rows, dtype=np.uint8).T
        P3 = np.array(P3_rows, dtype=np.uint8).T
        ns = gf2_nullspace(M)
        # Check for each V in nullspace whether deg3(U*V) is in span(U3, V3)!
        found_new = False
        for k in range(ns.shape[0]):
            v_vec = ns[k]
            # V3 is the deg=3 part of V
            V3 = np.array([v_vec[j] for j, m in enumerate(monoms_le3) if m.bit_count() == 3], dtype=np.uint8)
            UV3 = (P3 @ v_vec) & 1
            # Check if UV3 in span(U3, V3)
            mat = np.vstack([U3, V3])
            rk_base = gf2_rank(mat)
            rk_ext = gf2_rank(np.vstack([mat, UV3]))
            if rk_ext > rk_base:
                found_new = True
                counterexamples += 1
                if counterexamples <= 5:
                    U_monoms = [bin(m) for m in np.flatnonzero(anf_table(U, n)) if int(m).bit_count() == 3]
                    V_tt = ((v_vec @ mon_tt) & 1).astype(np.uint8)
                    V_anf = anf_table(V_tt, n)
                    V_deg = max(int(m).bit_count() for m in np.flatnonzero(V_anf))
                    UV_monoms = [bin(monoms_eq3[i]) for i in np.flatnonzero(UV3)]
                    print(f"  COUNTEREXAMPLE #{counterexamples}: deg(V)={V_deg}")
                    print(f"    U3 = {U_monoms[:8]} (total {len(U_monoms)})")
                    print(f"    V_monoms (deg<=3) = {[bin(m) for m in np.flatnonzero(V_anf)][:8]}")
                    print(f"    (U*V)_3 = {UV_monoms[:8]} (total {len(UV_monoms)})")
                break
        # Also compute dim {deg3(U*V)}
        if ns.shape[0] > 0:
            img3 = (P3 @ ns.T) & 1
            rk_img = gf2_rank(img3)
            if rk_img > max_extra_dim:
                max_extra_dim = rk_img
    print(f"  Tested {len(test_Us)} cubics U: # with (U*V)_3 outside span(U_3, V_3) = {counterexamples}, max dim{{(U*V)_3}} = {max_extra_dim}")


if __name__ == "__main__":
    check_bideg11_rank_exact()
    check_cubic_product_closure(n=6, trials=100)
