import numpy as np
import math

def f2_rref(mat):
    A = mat.copy().astype(np.uint8) & 1
    m, n = A.shape
    pivs = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(m):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivs.append(c)
        r += 1
    return A, pivs

def f2_rank(mat):
    if mat.size == 0:
        return 0
    _, pivs = f2_rref(mat)
    return len(pivs)

def f2_nullspace(mat):
    m, n = mat.shape
    if m == 0:
        return np.eye(n, dtype=np.uint8)
    A, pivs = f2_rref(mat)
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    basis = []
    for f in free:
        v = np.zeros(n, dtype=np.uint8)
        v[f] = 1
        for idx, p in enumerate(pivs):
            if A[idx, f]:
                v[p] = 1
        basis.append(v)
    if not basis:
        return np.zeros((0, n), dtype=np.uint8)
    return np.array(basis, dtype=np.uint8)

def f2_solve_right(A, b):
    """Solve A x = b over F2 (A is m x n, b is m)."""
    m, n = A.shape
    aug = np.hstack([A & 1, (b & 1).reshape(m, 1)])
    R, pivs = f2_rref(aug)
    assert n not in pivs, "Inconsistent linear system!"
    x = np.zeros(n, dtype=np.uint8)
    for idx, p in enumerate(pivs):
        x[p] = R[idx, n]
    assert np.all(((A @ x) & 1) == (b & 1))
    return x

def random_gl(n):
    while True:
        M = np.random.randint(0, 2, size=(n, n), dtype=np.uint8)
        if f2_rank(M) == n:
            return M

def f2_inv(M):
    n = M.shape[0]
    aug = np.hstack([M.copy() & 1, np.eye(n, dtype=np.uint8)])
    R, pivs = f2_rref(aug)
    assert len(pivs) == n
    return R[:, n:]

def ceil_sqrt(x):
    if x == 0:
        return 0
    return math.isqrt(x - 1) + 1

def verify_polarized_stepB(n, h, mode="coupled_random"):
    """
    FULL END-TO-END VERIFICATION of Track 12's Polarized Orthogonal-Pair Step B:
      Given h arbitrary linear constraints f_s(A, B) = <MA_s, A> + <MB_s, B> = 0,
      let M = ceilSqrt(2h), k = n - M.
      1. Rank-Nullity split: V_A = {A : (A,0) in V} (codim hA),
         pi_B(V) = {B : exists A, (A,B) in V} (codim hB), with hA + hB = dim(span f_s) <= h,
         and linear section Lambda : pi_B(V) -> F2^{n x n} with (Lambda(B), B) in V.
      2. Orthogonal-pair double-counting: b = hA // M, b' = hB // M,
         a2 = b, a2' = b', a1 = M - b, a1' = M - b'.
         Find g in GL_n(F2), U1 (a1), UB1 (a1') so H'_A has max rank <= b and H'_B has max rank <= b'.
      3. Build one-sided+inner correction maps PhiA : F2^{k x k} -> V_A, PhiB : F2^{k x k} -> pi_B(V),
         and outer projections P (k x n), Q (n x k) such that:
           - Phi(X, Y) = (PhiA(X) + Lambda(PhiB(Y)), PhiB(Y)) in V for all X, Y
           - Polar form of F(X, Y) = P * (A(X, Y) * B(X, Y)) * Q satisfies:
             F(X, Y) ^ F(X, 0) ^ F(0, Y) ^ F(0, 0) == X * Y for ALL X, Y!
    """
    M = ceil_sqrt(2 * h)
    k = n - M
    assert k >= 1, f"Need n > ceilSqrt(2h): n={n}, h={h}, M={M}"

    # Build h x (2*n^2) constraint matrix F = [FA | FB]
    if mode == "coupled_random":
        F = np.random.randint(0, 2, size=(h, 2 * n * n), dtype=np.uint8)
    elif mode == "coupled_identical":
        # f_s(A, B) = <M_s, A + B> = 0 (worst case for Track 8!)
        FA = np.random.randint(0, 2, size=(h, n * n), dtype=np.uint8)
        F = np.hstack([FA, FA])
    elif mode == "coupled_adv_block":
        # Half constraints on A's left columns coupled with B's top rows!
        FA = np.zeros((h, n * n), dtype=np.uint8)
        FB = np.zeros((h, n * n), dtype=np.uint8)
        idx = 0
        for j in range(n):
            for i in range(n):
                if idx < h:
                    FA[idx, i * n + j] = 1
                    FB[idx, j * n + i] = 1
                    idx += 1
        F = np.hstack([FA, FB])
    elif mode == "uncoupled_split":
        h1 = h // 2
        h2 = h - h1
        FA = np.zeros((h, n * n), dtype=np.uint8)
        FB = np.zeros((h, n * n), dtype=np.uint8)
        FA[:h1] = np.random.randint(0, 2, size=(h1, n * n), dtype=np.uint8)
        FB[h1:] = np.random.randint(0, 2, size=(h2, n * n), dtype=np.uint8)
        F = np.hstack([FA, FB])
    elif mode == "pure_A_anti_tri":
        FA = np.zeros((h, n * n), dtype=np.uint8)
        FB = np.zeros((h, n * n), dtype=np.uint8)
        idx = 0
        for s in range(2 * n):
            for i in range(n):
                j = s - i
                if 0 <= j < n and idx < h:
                    FA[idx, i * n + j] = 1
                    idx += 1
        F = np.hstack([FA, FB])
    else:
        raise ValueError(mode)

    # Step 1: RREF of F = [FA | FB] to split into hA (pivot in A) and hB (pivot in B)!
    R, pivs = f2_rref(F)
    piv_A = [i for i, p in enumerate(pivs) if p < n * n]
    piv_B = [i for i, p in enumerate(pivs) if p >= n * n]
    hA = len(piv_A)
    hB = len(piv_B)
    assert hA + hB <= h

    # HA_basis: rows of R[piv_A, :n^2] reshaped to n x n
    HA = [R[r, :n*n].reshape(n, n) for r in piv_A]
    # HBT_basis: transpose of R[piv_B, n^2:] reshaped to n x n
    HBT = [R[r, n*n:].reshape(n, n).T for r in piv_B]

    # Build linear section Lambda: given B in pi_B(V), solve FA_piv @ A = FB_piv @ B!
    FA_piv = R[piv_A, :n*n] if hA > 0 else np.zeros((0, n*n), dtype=np.uint8)
    FB_piv = R[piv_A, n*n:] if hA > 0 else np.zeros((0, n*n), dtype=np.uint8)
    def Lambda(B_mat):
        if hA == 0:
            return np.zeros((n, n), dtype=np.uint8)
        rhs = (FB_piv @ B_mat.flatten()) & 1
        # Since FA_piv is in RREF with pivot columns [pivs[i] for i in piv_A],
        # setting A[pivs[i]] = rhs[i] and all non-pivot entries 0 is an EXACT linear section!
        a_vec = np.zeros(n * n, dtype=np.uint8)
        for idx_row, r in enumerate(piv_A):
            a_vec[pivs[r]] = rhs[idx_row]
        assert np.all(((FA_piv @ a_vec) & 1) == rhs)
        return a_vec.reshape(n, n)

    # Step 2: Exact integer parameters (ZERO off-by-one!)
    bA = hA // M
    bB = hB // M
    a2A = bA
    a2B = bB
    a1A = M - bA
    a1B = M - bB
    assert a1A + bA == M and a1B + bB == M
    assert 2 * (bA + bB) <= M
    assert (a1A + a2A) * (bA + 1) >= hA + 1
    assert (a1B + a2B) * (bB + 1) >= hB + 1
    assert a2A + a2B <= n

    def get_H_prime(H_basis, U_rows, V_rows):
        if len(H_basis) == 0:
            return []
        eqs = []
        for u in U_rows:
            for col in range(n):
                eqs.append([(u @ mat[:, col]) & 1 for mat in H_basis])
        for v in V_rows:
            for row in range(n):
                eqs.append([(mat[row, :] @ v) & 1 for mat in H_basis])
        if not eqs:
            return H_basis
        ns = f2_nullspace(np.array(eqs, dtype=np.uint8))
        res = []
        for coeff in ns:
            mat = np.zeros((n, n), dtype=np.uint8)
            for idx_m, bit in enumerate(coeff):
                if bit:
                    mat ^= H_basis[idx_m]
            res.append(mat)
        return res

    def max_rank_in_span(basis_mats):
        d = len(basis_mats)
        if d == 0:
            return 0, np.zeros((n, n), dtype=np.uint8)
        best_r = 0
        best_M = np.zeros((n, n), dtype=np.uint8)
        for mask in range(1, 1 << d):
            mat = np.zeros((n, n), dtype=np.uint8)
            for i in range(d):
                if (mask >> i) & 1:
                    mat ^= basis_mats[i]
            rk = f2_rank(mat)
            if rk > best_r:
                best_r = rk
                best_M = mat
        return best_r, best_M

    E1 = np.eye(n, dtype=np.uint8)[:a2A]
    E2 = np.eye(n, dtype=np.uint8)[a2A:a2A + a2B]

    found = False
    for attempt in range(200):
        g = random_gl(n)
        gT_inv = f2_inv(g.T)
        V1 = (E1 @ g.T) & 1 if a2A > 0 else np.zeros((0, n), dtype=np.uint8)
        VB1 = (E2 @ gT_inv.T) & 1 if a2B > 0 else np.zeros((0, n), dtype=np.uint8)
        U1 = np.random.randint(0, 2, size=(a1A, n), dtype=np.uint8) if a1A > 0 else np.zeros((0, n), dtype=np.uint8)
        UB1 = np.random.randint(0, 2, size=(a1B, n), dtype=np.uint8) if a1B > 0 else np.zeros((0, n), dtype=np.uint8)

        HpA = get_H_prime(HA, U1, V1)
        HpB = get_H_prime(HBT, UB1, VB1)
        if len(HpA) > 13 or len(HpB) > 13:
            continue
        rA, MstarA = max_rank_in_span(HpA)
        rB, MstarB = max_rank_in_span(HpB)
        if rA <= bA and rB <= bB:
            found = True
            break
    assert found, f"Failed to find good (g, U1, UB1) for {mode} n={n} h={h}!"

    # Step 3: Build U2, W for A and B
    def stepB2_aug(U1_rows, Mstar):
        # Rowspace W of Mstar, and v_i with Mstar^T v_i = basis of W
        R_M, piv_cols = f2_rref(Mstar)
        r = len(piv_cols)
        W_basis = R_M[:r] if r > 0 else np.zeros((0, n), dtype=np.uint8)
        U2_rows = []
        for i in range(r):
            # Solve Mstar^T v = W_basis[i]
            v = f2_solve_right(Mstar.T, W_basis[i])
            U2_rows.append(v)
        U2 = np.array(U2_rows, dtype=np.uint8) if r > 0 else np.zeros((0, n), dtype=np.uint8)
        U_all = np.vstack([U1_rows, U2]) if (U1_rows.shape[0] + U2.shape[0]) > 0 else np.zeros((0, n), dtype=np.uint8)
        return U_all, W_basis

    UA, WA = stepB2_aug(U1, MstarA)
    UB, WB = stepB2_aug(UB1, MstarB)

    # Outer projections P (k x n, rows in UA^perp) and L (n x k) with P L = I_k
    def outer_proj(U_rows):
        perp = f2_nullspace(U_rows)
        assert perp.shape[0] >= k, f"perp dim {perp.shape[0]} < k={k}"
        P = perp[:k]
        L_cols = [f2_solve_right(P, np.eye(k, dtype=np.uint8)[j]) for j in range(k)]
        L = np.column_stack(L_cols)
        assert np.all(((P @ L) & 1) == np.eye(k, dtype=np.uint8))
        return P, L

    P, L = outer_proj(UA)
    QT, RT = outer_proj(UB)
    Q = QT.T
    Rmat = RT.T

    # Inner dual lists S (k x n, rows in (WA + VB1)^perp) and T (n x k, cols in (WB + V1)^perp) with S T = I_k
    WA_forb = np.vstack([WA, VB1]) if (WA.shape[0] + VB1.shape[0]) > 0 else np.zeros((0, n), dtype=np.uint8)
    WB_forb = np.vstack([WB, V1]) if (WB.shape[0] + V1.shape[0]) > 0 else np.zeros((0, n), dtype=np.uint8)
    S_space = f2_nullspace(WA_forb) # basis of (WA + VB1)^perp
    T_space = f2_nullspace(WB_forb) # basis of (WB + V1)^perp
    # Pairing matrix G = S_space @ T_space.T; extract rank >= k!
    G = (S_space @ T_space.T) & 1
    assert f2_rank(G) >= k, f"Inner pairing rank {f2_rank(G)} < k={k}!"
    # Pick k linearly independent rows of G -> rows of S
    _, piv_rows = f2_rref(G.T)
    S = S_space[piv_rows[:k]]
    # Solve (S @ T_space.T) @ coeff = e_j for each j in 0..k-1
    ST_mat = (S @ T_space.T) & 1
    T_cols = []
    for j in range(k):
        coeff = f2_solve_right(ST_mat, np.eye(k, dtype=np.uint8)[j])
        T_cols.append((T_space.T @ coeff) & 1)
    T = np.column_stack(T_cols)
    assert np.all(((S @ T) & 1) == np.eye(k, dtype=np.uint8))

    # Build linear correction maps GammaA (from A0 in F^n x WA^perp to C1 in UA x F^n, C2 in F^n x V1)
    # Specifically, given A0, solve <M, C1 + C2> = <M, A0> for all M in HA!
    def make_corr_map(H_basis, U_rows, V_rows):
        # Basis of corr1 = U_rows x e_j, corr2 = e_i x V_rows
        corr_mats = []
        for u in U_rows:
            for j in range(n):
                C = np.zeros((n, n), dtype=np.uint8)
                C[:, j] = u
                corr_mats.append(C)
        for v in V_rows:
            for i in range(n):
                C = np.zeros((n, n), dtype=np.uint8)
                C[i, :] = v
                corr_mats.append(C)
        h_d = len(H_basis)
        if h_d == 0:
            return lambda A0: np.zeros((n, n), dtype=np.uint8)
        # System matrix: entry (s, t) = <H_basis[s], corr_mats[t]>
        sys_mat = np.zeros((h_d, len(corr_mats)), dtype=np.uint8)
        for s, Hm in enumerate(H_basis):
            for t, Cm in enumerate(corr_mats):
                sys_mat[s, t] = int(np.sum(Hm * Cm)) & 1
        def gamma(A0):
            rhs = np.array([int(np.sum(Hm * A0)) & 1 for Hm in H_basis], dtype=np.uint8)
            coeff = f2_solve_right(sys_mat, rhs)
            C = np.zeros((n, n), dtype=np.uint8)
            for t, bit in enumerate(coeff):
                if bit:
                    C ^= corr_mats[t]
            return C
        return gamma

    gammaA = make_corr_map(HA, UA, V1)
    gammaB = make_corr_map(HBT, UB, VB1)

    def PhiA(X):
        A0 = (L @ X @ S) & 1
        return (A0 ^ gammaA(A0)) & 1

    def PhiB(Y):
        BT0 = ((T @ Y @ Rmat) & 1).T
        return ((BT0 ^ gammaB(BT0)) & 1).T

    # TEST 20 RANDOM PAIRS (X, Y) FOR EXACT CONSTRAINT SATISFACTION AND EXACT POLAR FORM = X * Y!
    def eval_F(X, Y):
        A_mat = (PhiA(X) ^ Lambda(PhiB(Y))) & 1
        B_mat = PhiB(Y)
        # Check ALL h constraints in F!
        vec = np.concatenate([A_mat.flatten(), B_mat.flatten()])
        assert np.all(((F @ vec) & 1) == 0), "Constraint violated!"
        return (P @ ((A_mat @ B_mat) & 1) @ Q) & 1

    Z0 = np.zeros((k, k), dtype=np.uint8)
    for _ in range(20):
        X = np.random.randint(0, 2, size=(k, k), dtype=np.uint8)
        Y = np.random.randint(0, 2, size=(k, k), dtype=np.uint8)
        polar = (eval_F(X, Y) ^ eval_F(X, Z0) ^ eval_F(Z0, Y) ^ eval_F(Z0, Z0)) & 1
        expected = (X @ Y) & 1
        assert np.all(polar == expected), "Polar form != X * Y!"

    print(f"PASS [{mode:18s}]: n={n:2d}, h={h:2d} ({h/n**2:.3f} n^2), hA={hA:2d}, hB={hB:2d}, M={M:2d} -> EXACT MM_{k} (Track 8 gave k={max(0, n - 2*ceil_sqrt(h))})!")

np.random.seed(42)
# Test regimes where Track 8 ALREADY DIED (k_Track8 = 0, h >= n^2/4)!!
for mode in ["coupled_random", "coupled_identical", "coupled_adv_block", "uncoupled_split", "pure_A_anti_tri"]:
    verify_polarized_stepB(n=6, h=10, mode=mode)   # n^2/4 = 9! Track 8 gives k = 0; Track 12 gives k = 1!
    verify_polarized_stepB(n=8, h=18, mode=mode)   # n^2/4 = 16! Track 8 gives k = 0; Track 12 gives k = 2!
    verify_polarized_stepB(n=8, h=24, mode=mode)   # 0.375 n^2! Track 8 gives k = 0; Track 12 gives k = 1!
    verify_polarized_stepB(n=10, h=32, mode=mode)  # 0.320 n^2! Track 8 gives k = 0; Track 12 gives k = 2!
    verify_polarized_stepB(n=10, h=40, mode=mode)  # 0.400 n^2! Track 8 gives k = 0; Track 12 gives k = 1!
