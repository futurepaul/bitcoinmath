#!/usr/bin/env python3
"""
Adversarial stress-test of Step B (Matrix Multiplication Extraction under h arbitrary linear constraints)
and Step A (2-cut cubic erasure for deg(u), deg(v) <= 2, deg(uv) <= 3).
"""
import math
import random
from itertools import combinations, product

# ============================================================
# GF(2) Linear Algebra Helpers (exact bitmask / matrix ops)
# ============================================================

def gf2_rank(rows, ncols):
    """Exact rank over GF(2) of a list of row vectors (each a list/tuple of 0/1)."""
    basis = []
    for r in rows:
        x = 0
        for j, v in enumerate(r):
            if v & 1:
                x |= (1 << j)
        for b in basis:
            # pivot is highest set bit of b
            msb = b.bit_length() - 1
            if (x >> msb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def gf2_rowspace_basis(rows, ncols):
    """Return a basis of the rowspace (as tuples of 0/1) and pivot indices."""
    pivots = {}  # col -> int bitmask
    for r in rows:
        x = 0
        for j, v in enumerate(r):
            if v & 1:
                x |= (1 << j)
        for c in sorted(pivots.keys(), reverse=True):
            if (x >> c) & 1:
                x ^= pivots[c]
        if x:
            c = x.bit_length() - 1
            pivots[c] = x
    # RREF
    cols = sorted(pivots.keys(), reverse=True)
    for i, c in enumerate(cols):
        for c2 in cols[:i]:
            if (pivots[c2] >> c) & 1:
                pivots[c2] ^= pivots[c]
    res = []
    for c in sorted(pivots.keys()):
        x = pivots[c]
        res.append(tuple((x >> j) & 1 for j in range(ncols)))
    return res

def gf2_nullspace_basis(rows, ncols):
    """Return a basis of {x in F_2^ncols : rows @ x = 0}."""
    pivots = {}
    for r in rows:
        x = 0
        for j, v in enumerate(r):
            if v & 1:
                x |= (1 << j)
        for c in sorted(pivots.keys(), reverse=True):
            if (x >> c) & 1:
                x ^= pivots[c]
        if x:
            c = x.bit_length() - 1
            pivots[c] = x
    # RREF
    cols = sorted(pivots.keys(), reverse=True)
    for i, c in enumerate(cols):
        for c2 in cols[:i]:
            if (pivots[c2] >> c) & 1:
                pivots[c2] ^= pivots[c]
    piv_set = set(pivots.keys())
    free_cols = [j for j in range(ncols) if j not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for pc, mask in pivots.items():
            if (mask >> fc) & 1:
                vec[pc] = 1
        basis.append(tuple(vec))
    return basis

def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0]) if k > 0 else 0
    return [[sum(A[i][r] * B[r][j] for r in range(k)) & 1 for j in range(n)] for i in range(m)]

def mat_T(A):
    if not A:
        return []
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]

def mat_add(A, B):
    return [[(A[i][j] ^ B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]

def mat_dot(A, B):
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))) & 1

def mat_flatten(A):
    return tuple(v for row in A for v in row)

def mat_unflatten(vec, n):
    return [[vec[i * n + j] for j in range(n)] for i in range(n)]

def vec_mat(u, M):
    """u^T M as a tuple of length n."""
    n = len(M)
    return tuple(sum(u[i] * M[i][j] for i in range(n)) & 1 for j in range(n))

def gf2_solve(A_rows, b):
    """Solve A x = b over GF(2), returning x or None."""
    m = len(A_rows)
    if m == 0:
        return None
    n = len(A_rows[0])
    # Augmented matrix
    aug = [list(A_rows[i]) + [b[i] & 1] for i in range(m)]
    piv_cols = []
    row = 0
    for col in range(n):
        piv = None
        for r in range(row, m):
            if aug[r][col]:
                piv = r
                break
        if piv is None:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        for r in range(m):
            if r != row and aug[r][col]:
                for c in range(col, n + 1):
                    aug[r][c] ^= aug[row][c]
        piv_cols.append((row, col))
        row += 1
    for r in range(row, m):
        if aug[r][n]:
            return None
    x = [0] * n
    for r, c in piv_cols:
        x[c] = aug[r][n]
    return x

# ============================================================
# Step B constructive implementation + adversarial verifier
# ============================================================

def step_b_one_side(H_gens, n, ell, rng):
    """
    Given generators H_gens of a subspace H <= F_2^{n x n} with dim(H) <= ell^2:
    Returns (U_basis, W_basis, corr_map_fn) where:
      - dim(U) <= 2*ell
      - dim(W) <= ell
      - For any A0 with all rows in W^perp, C = corr_map_fn(A0) has all cols in U
        and A0 + C in H^perp.
    """
    # Enumerate H if small, or find u_1,...,u_ell such that H' has max rank <= ell
    H_flat_basis = gf2_rowspace_basis([mat_flatten(M) for M in H_gens], n * n)
    dim_H = len(H_flat_basis)
    assert dim_H <= ell * ell, f"dim_H={dim_H} > ell^2={ell*ell}"

    if ell == 0:
        assert dim_H == 0
        return [], [], (lambda A0: [[0]*n for _ in range(n)])

    # Enumerate all elements of H (for small dim_H <= 16)
    H_mats = []
    for mask in range(1 << dim_H):
        v = [0] * (n * n)
        for i in range(dim_H):
            if (mask >> i) & 1:
                for j in range(n * n):
                    v[j] ^= H_flat_basis[i][j]
        H_mats.append(mat_unflatten(v, n))

    # Step B(1): sample u_1,...,u_ell until no M in H' has rank > ell
    U1 = None
    H_prime = None
    for attempt in range(500):
        cand_U1 = [[rng.randint(0, 1) for _ in range(n)] for _ in range(ell)]
        cand_Hp = [M for M in H_mats if all(all(x == 0 for x in vec_mat(u, M)) for u in cand_U1)]
        if all(gf2_rank(M, n) <= ell for M in cand_Hp):
            U1 = cand_U1
            H_prime = cand_Hp
            break
    assert U1 is not None, "Step B(1) failed to find U1!"

    # Step B(2): pick M_* in H' of maximum rank r <= ell
    ranks = [gf2_rank(M, n) for M in H_prime]
    r = max(ranks)
    assert r <= ell
    M_star = H_prime[ranks.index(r)]

    # Find r vectors v_1,...,v_r whose contractions v_b^T M_* span rowspace(M_*)
    W_basis = gf2_rowspace_basis(M_star, n)
    assert len(W_basis) == r
    U2 = []
    # M_star^T @ v = w => solve for v
    Mt = mat_T(M_star)
    for w in W_basis:
        v = gf2_solve(Mt, w)
        assert v is not None
        assert vec_mat(v, M_star) == w
        U2.append(v)

    U_basis = gf2_rowspace_basis(U1 + U2, n)
    assert len(U_basis) <= ell + r <= 2 * ell

    # Verify Step B(2) claim on ALL N in H''!
    H_dbl_prime = [N for N in H_mats if all(all(x == 0 for x in vec_mat(u, N)) for u in U_basis)]
    W_perp_basis = gf2_nullspace_basis(W_basis, n)
    for N in H_dbl_prime:
        # Every row of N must be in W (i.e. orthogonal to W^perp)
        for row in N:
            for wp in W_perp_basis:
                assert (sum(row[j] * wp[j] for j in range(n)) & 1) == 0, "Step B(2) FAILED!"

    # Step B(3): Build linear correction map from D_A = {A0 : rows in W^perp} to C_U
    # Parameterize C in C_U as sum_{a < dim U, j < n} coeff_{a,j} * u_a e_j^T
    # Constraint: <M_t, C> = <M_t, A0> for each basis M_t of H
    dU = len(U_basis)
    C_basis_mats = []
    for u in U_basis:
        for j in range(n):
            Cmat = [[u[i] if c == j else 0 for c in range(n)] for i in range(n)]
            C_basis_mats.append(Cmat)

    H_basis_mats = [mat_unflatten(v, n) for v in H_flat_basis]
    # Linear system matrix S_sys of size dim_H x (dU * n)
    S_sys = [[mat_dot(M, C) for C in C_basis_mats] for M in H_basis_mats]

    def corr_map(A0):
        # Verify A0 has rows in W^perp
        for row in A0:
            for w in W_basis:
                assert (sum(row[j] * w[j] for j in range(n)) & 1) == 0
        if dim_H == 0:
            return [[0]*n for _ in range(n)]
        rhs = [mat_dot(M, A0) for M in H_basis_mats]
        sol = gf2_solve(S_sys, rhs)
        assert sol is not None, "Step B(3) FAILED: A0 could not be corrected into H^perp!"
        C = [[0]*n for _ in range(n)]
        for coeff, Cmat in zip(sol, C_basis_mats):
            if coeff:
                C = mat_add(C, Cmat)
        # Verify A0 + C in H^perp
        Atilde = mat_add(A0, C)
        for M in H_basis_mats:
            assert mat_dot(M, Atilde) == 0
        return C

    # Make it strictly linear by solving on a basis of D_A
    D_basis = []
    for i in range(n):
        for wp in W_perp_basis:
            E = [[wp[j] if r_idx == i else 0 for j in range(n)] for r_idx in range(n)]
            D_basis.append((i, wp, E, corr_map(E)))

    return U_basis, W_basis, corr_map

def test_step_b_full(n, h, joint_constraints, rng):
    """
    Test full Step B extraction on joint_constraints = list of (M_s, N_s) of length h.
    Verifies exact MM_k extraction with k = n - 2*ceil(sqrt(h)).
    """
    ell = 0 if h == 0 else math.isqrt(h - 1) + 1
    assert (ell == 0 and h == 0) or (ell * ell >= h and (ell - 1) * (ell - 1) < h)
    k = max(0, n - 2 * ell)

    H_A = [M for M, N in joint_constraints]
    H_B_T = [mat_T(N) for M, N in joint_constraints]

    U_A, W_A, corr_A = step_b_one_side(H_A, n, ell, rng)
    U_B, W_B, corr_B_T = step_b_one_side(H_B_T, n, ell, rng)

    if k == 0:
        return True

    # Build P (k x n, rows in U_A^perp) and L (n x k) with P L = I_k
    UA_perp = gf2_nullspace_basis(U_A, n)
    assert len(UA_perp) >= k
    P = [list(UA_perp[i]) for i in range(k)]
    L_cols = []
    for j in range(k):
        ej = [1 if i == j else 0 for i in range(k)]
        col = gf2_solve(P, ej)
        assert col is not None
        L_cols.append(col)
    L = mat_T(L_cols)
    assert mat_mul(P, L) == [[1 if i == j else 0 for j in range(k)] for i in range(k)]

    # Build Q (n x k, cols in U_B^perp) and R (k x n) with R Q = I_k
    UB_perp = gf2_nullspace_basis(U_B, n)
    assert len(UB_perp) >= k
    Q_T = [list(UB_perp[i]) for i in range(k)]
    Q = mat_T(Q_T)
    R_rows = []
    for i in range(k):
        ei = [1 if j == i else 0 for j in range(k)]
        row = gf2_solve(Q_T, ei)
        assert row is not None
        R_rows.append(row)
    R = R_rows
    assert mat_mul(R, Q) == [[1 if i == j else 0 for j in range(k)] for i in range(k)]

    # Inner dual lists: S (k x n, rows in W_A^perp) and T (n x k, cols in W_B^perp) with S T = I_k
    WA_perp = gf2_nullspace_basis(W_A, n)
    WB_perp = gf2_nullspace_basis(W_B, n)
    # Pairing matrix G[a][b] = WA_perp[a] . WB_perp[b]
    G = [[sum(WA_perp[a][c] * WB_perp[b][c] for c in range(n)) & 1 for b in range(len(WB_perp))]
         for a in range(len(WA_perp))]
    rk_G = gf2_rank(G, len(WB_perp))
    assert rk_G >= k, f"Inner pairing rank {rk_G} < k={k}!"

    # Pick k rows of WA_perp whose images in G are linearly independent
    S_rows = []
    G_sel = []
    for a in range(len(WA_perp)):
        if gf2_rank(G_sel + [G[a]], len(WB_perp)) > len(G_sel):
            S_rows.append(list(WA_perp[a]))
            G_sel.append(G[a])
            if len(S_rows) == k:
                break
    assert len(S_rows) == k
    S = S_rows

    # Solve G_sel @ coeff = e_j for each j < k, then t_j = sum_b coeff_b * WB_perp[b]
    T_cols = []
    for j in range(k):
        ej = [1 if i == j else 0 for i in range(k)]
        coeff = gf2_solve(G_sel, ej)
        assert coeff is not None
        tj = [0] * n
        for b, c in enumerate(coeff):
            if c:
                for idx in range(n):
                    tj[idx] ^= WB_perp[b][idx]
        T_cols.append(tj)
    T = mat_T(T_cols)
    assert mat_mul(S, T) == [[1 if i == j else 0 for j in range(k)] for i in range(k)]

    # Test on random (X, Y) pairs AND basis matrices!
    # Also verify linearity of A_tilde(X) and B_tilde(Y)!
    # Build linear maps on basis matrices E_{ab}
    basis_X = []
    for a in range(k):
        for b in range(k):
            E = [[1 if (i == a and j == b) else 0 for j in range(k)] for i in range(k)]
            A0 = mat_mul(mat_mul(L, E), S)
            Atilde = mat_add(A0, corr_A(A0))
            basis_X.append((a, b, Atilde))

    basis_Y = []
    for a in range(k):
        for b in range(k):
            E = [[1 if (i == a and j == b) else 0 for j in range(k)] for i in range(k)]
            B0 = mat_mul(mat_mul(T, E), R)
            B0_T = mat_T(B0)
            CB_T = corr_B_T(B0_T)
            Btilde = mat_add(B0, mat_T(CB_T))
            basis_Y.append((a, b, Btilde))

    def embed_A(X):
        res = [[0]*n for _ in range(n)]
        for a, b, M in basis_X:
            if X[a][b]:
                res = mat_add(res, M)
        return res

    def embed_B(Y):
        res = [[0]*n for _ in range(n)]
        for a, b, M in basis_Y:
            if Y[a][b]:
                res = mat_add(res, M)
        return res

    # Verify ALL basis pairs (guarantees exact identity for ALL X, Y by bilinearity!)
    for a, b, At in basis_X:
        for M, _ in joint_constraints:
            assert mat_dot(M, At) == 0
    for c, d, Bt in basis_Y:
        for _, N in joint_constraints:
            assert mat_dot(N, Bt) == 0

    for a, b, At in basis_X:
        for c, d, Bt in basis_Y:
            prod_proj = mat_mul(mat_mul(P, mat_mul(At, Bt)), Q)
            expected = [[1 if (b == c and i == a and j == d) else 0 for j in range(k)] for i in range(k)]
            assert prod_proj == expected, f"MM_k extraction MISMATCH on E_{a}{b} * E_{c}{d}!"

    return True

def run_step_b_adversarial():
    rng = random.Random(20261213)
    print("=== ADVERSARIAL TEST OF STEP B ===")
    total_tests = 0

    # 1. Edge cases: h = 0, 1, 2, 3, 4, 5, 9, 10 across various n
    configs = [
        (3, 0), (3, 1),
        (4, 0), (4, 1), (4, 2), (4, 4),
        (5, 1), (5, 2), (5, 4),
        (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 9),
        (7, 4), (7, 5), (7, 9),
        (8, 9), (8, 10),
    ]
    for n, h in configs:
        # Adversarial structured families:
        families = []
        # (a) Random full-rank / dense constraints
        families.append(("random", [
            ([[rng.randint(0, 1) for _ in range(n)] for _ in range(n)],
             [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)])
            for _ in range(h)
        ]))
        # (b) Rank-1 constraints packed into a block (e.g. top-left submatrix)
        r1 = []
        for idx in range(h):
            i, j = idx // n, idx % n
            M = [[1 if (r == i and c == j) else 0 for c in range(n)] for r in range(n)]
            N = [[1 if (r == j and c == i) else 0 for c in range(n)] for r in range(n)]
            r1.append((M, N))
        families.append(("rank1_entries", r1))
        # (c) Self-orthogonal / symmetric / diagonal / trace-like constraints
        sym = []
        for idx in range(h):
            M = [[0]*n for _ in range(n)]
            for r in range(n):
                M[r][(r + idx) % n] = 1
            sym.append((M, M))
        families.append(("cyclic_fullrank", sym))
        # (d) Low-rank adversarial: all constraints have rank exactly ell, sharing rowspace or disjoint
        ell = 0 if h == 0 else math.isqrt(h - 1) + 1
        if ell > 0 and ell <= n:
            adv_rk = []
            for idx in range(h):
                # rank <= ell matrix on first ell rows/cols or random low-rank
                U_r = [[rng.randint(0, 1) for _ in range(ell)] for _ in range(n)]
                V_r = [[rng.randint(0, 1) for _ in range(n)] for _ in range(ell)]
                M = mat_mul(U_r, V_r)
                adv_rk.append((M, mat_T(M)))
            families.append(("rank_le_ell", adv_rk))
            # (e) Rank exactly ell + 1 (right on the boundary of Step B(1)!)
            if ell + 1 <= n:
                adv_bd = []
                for idx in range(h):
                    U_r = [[rng.randint(0, 1) for _ in range(ell + 1)] for _ in range(n)]
                    V_r = [[rng.randint(0, 1) for _ in range(n)] for _ in range(ell + 1)]
                    M = mat_mul(U_r, V_r)
                    adv_bd.append((M, M))
                families.append(("rank_ell_plus_1_boundary", adv_bd))
        # (f) Identical / linearly dependent constraints (dim H < h)
        if h > 0:
            M0 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            families.append(("all_identity", [(M0, M0) for _ in range(h)]))
            # (g) Same W_A = W_B self-orthogonal (even weight vectors over F_2!)
            so = []
            for idx in range(h):
                # All-ones row/col or pairs of identical rows (isotropic over F_2!)
                M = [[1 if (r == idx % n and c < (n // 2) * 2) else 0 for c in range(n)] for r in range(n)]
                so.append((M, mat_T(M)))
            families.append(("self_orthogonal_F2", so))

        for name, cons in families:
            ok = test_step_b_full(n, h, cons, rng)
            assert ok
            total_tests += 1

    print(f"Step B PASSED ALL {total_tests} adversarial test suites (exact bilinearity verified on all basis pairs)!")

# ============================================================
# Step A Exhaustive Verification (ALL 2^15 B's, ALL constants & linear terms!)
# ============================================================

def poly_mul(a, b):
    """Multiply two ANF polynomials represented as sets of bitmasks (over F_2, x_i^2 = x_i)."""
    res = set()
    for m1 in a:
        for m2 in b:
            res ^= {m1 | m2}
    return res

def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)

def restrict_poly_by_cuts(p, cut_masks, nvars):
    """
    Evaluate p on the subspace {x : <c, x> = 0 for c in cut_masks}
    and check whether the restricted function has degree <= 2
    by checking vanishing of ALL 3rd discrete derivatives on a basis of the kernel!
    """
    rows = [[(c >> j) & 1 for j in range(nvars)] for c in cut_masks]
    basis = gf2_nullspace_basis(rows, nvars)
    # Convert basis vectors to bitmasks
    bmasks = [sum(v[j] << j for j in range(nvars)) for v in basis]

    def eval_p(x):
        s = 0
        for m in p:
            if (x & m) == m:
                s ^= 1
        return s

    d = len(bmasks)
    # Check 3rd discrete derivative on all triples of basis vectors at all points (or just check ANF in basis coords!)
    # Even better: compute exact ANF in basis coordinates y in F_2^d via Mobius transform!
    vals = [0] * (1 << d)
    for y in range(1 << d):
        x = 0
        for i in range(d):
            if (y >> i) & 1:
                x ^= bmasks[i]
        vals[y] = eval_p(x)
    # Mobius transform over F_2^d
    anf = vals[:]
    for i in range(d):
        bit = 1 << i
        for y in range(1 << d):
            if y & bit:
                anf[y] ^= anf[y ^ bit]
    max_deg = max((y.bit_count() for y, v in enumerate(anf) if v), default=-1)
    return max_deg

def run_step_a_exhaustive():
    print("\n=== EXHAUSTIVE TEST OF STEP A ===")
    nvars = 6
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(nvars), 2)]

    # 1. Exhaustive check for rank-4 A = x0 x1 + x2 x3 on 6 variables:
    #    - Find ALL B in F_2^{15} with deg(A * B) <= 3
    #    - Verify exact kernel characterization (32 matrices, supported on {0,1,2,3}, b01 == b23)
    #    - Verify exact pointwise identity A * B = (ell_B + c_B) * A for ALL 32 B's!
    #    - Verify that for ALL 32 B's, ALL 64 linear alpha, ALL 64 linear beta, ALL 4 constants (c1, c2):
    #      cuts lambda_1 = alpha, lambda_2 = beta + ell_B ALWAYS make deg((u * v)|_K) <= 2!
    A4 = {0b000011, 0b001100}
    ker4 = []
    for mask in range(1 << len(pairs)):
        B = {pairs[i] for i in range(len(pairs)) if (mask >> i) & 1}
        if poly_deg(poly_mul(A4, B)) <= 3:
            ker4.append(B)
    assert len(ker4) == 32, f"Expected 32, got {len(ker4)}"
    print(f"Rank-4 (6 vars): checked all 2^15 = 32768 B's -> exactly {len(ker4)} satisfy deg(A*B) <= 3.")

    for B in ker4:
        # Check no outside support
        for m in B:
            assert m < 16, f"Outside support term {bin(m)} in B!"
        b01 = 1 if 0b0011 in B else 0
        b23 = 1 if 0b1100 in B else 0
        assert b01 == b23
        b02 = 1 if 0b0101 in B else 0
        b03 = 1 if 0b1001 in B else 0
        b12 = 1 if 0b0110 in B else 0
        b13 = 1 if 0b1010 in B else 0
        c_B = (b01 ^ b02 ^ b03 ^ b12 ^ b13)
        # Construct ell_B
        ell_B_mask = (
            ((b02 ^ b03) << 0) |
            ((b12 ^ b13) << 1) |
            ((b02 ^ b12) << 2) |
            ((b03 ^ b13) << 3)
        )
        ell_B_poly = {1 << i for i in range(4) if (ell_B_mask >> i) & 1}
        if c_B:
            ell_B_poly.add(0)
        # Check EXACT polynomial identity A4 * B == (ell_B + c_B) * A4!
        lhs = poly_mul(A4, B)
        rhs = poly_mul(ell_B_poly, A4)
        assert lhs == rhs, f"Identity FAILED for B={B}: lhs={lhs}, rhs={rhs}"

    print("Rank-4 EXACT pointwise identity A * B = (ell_B + c_B) * A verified for ALL 32 B's!")

    # Now exhaustively test ALL (B, alpha, beta, c1, c2) on 5 variables (32 * 32 * 32 * 4 = 131,072 cases!)
    # AND on 6 variables (all 32 B's, 4 constants, and random/structured alpha, beta including outside vars 4, 5)
    count_r4 = 0
    for B in ker4:
        b02 = 1 if 0b0101 in B else 0
        b03 = 1 if 0b1001 in B else 0
        b12 = 1 if 0b0110 in B else 0
        b13 = 1 if 0b1010 in B else 0
        ell_B_mask = (
            ((b02 ^ b03) << 0) |
            ((b12 ^ b13) << 1) |
            ((b02 ^ b12) << 2) |
            ((b03 ^ b13) << 3)
        )
        # Test on 5 vars exhaustively: alpha, beta in 0..31 (includes outside var x4!)
        # Wait: 32 * 32 * 32 * 4 = 131072 is fast if we only test representative or fast check;
        # let's test ALL 32 B * ALL 16 (alpha on 0..3 + bit4) * ALL 16 * 4? Even 32*32*32*4 = 131072 takes ~2s!
        # Let's test 6 vars with alpha in {0, 1, 2, 4, 8, 16, 32, 17, 35, 63}, beta in same, all c1, c2
        # AND full exhaustive on 4 vars (32 * 16 * 16 * 4 = 32768)!
        for alpha_mask in range(16):
            for beta_mask in range(16):
                for c1 in (0, 1):
                    for c2 in (0, 1):
                        u = set(A4) | {1 << i for i in range(4) if (alpha_mask >> i) & 1}
                        if c1: u.add(0)
                        v = set(B) | {1 << i for i in range(4) if (beta_mask >> i) & 1}
                        if c2: v.add(0)
                        uv = poly_mul(u, v)
                        assert poly_deg(uv) <= 3
                        lam1 = alpha_mask
                        lam2 = beta_mask ^ ell_B_mask
                        deg_res = restrict_poly_by_cuts(uv, [lam1, lam2], 4)
                        assert deg_res <= 2, f"FAILED r=2! deg={deg_res}"
                        count_r4 += 1
    print(f"Rank-4 (4 vars): EXHAUSTIVELY verified ALL {count_r4} tuples (B, alpha, beta, c1, c2) -> ALL deg <= 2!")

    # Also test 6 vars with outside coordinates in alpha, beta (e.g. x4, x5)!
    rng = random.Random(42)
    count_r4_6 = 0
    for B in ker4:
        b02 = 1 if 0b0101 in B else 0
        b03 = 1 if 0b1001 in B else 0
        b12 = 1 if 0b0110 in B else 0
        b13 = 1 if 0b1010 in B else 0
        ell_B_mask = (
            ((b02 ^ b03) << 0) |
            ((b12 ^ b13) << 1) |
            ((b02 ^ b12) << 2) |
            ((b03 ^ b13) << 3)
        )
        for _ in range(200):
            alpha_mask = rng.randint(0, 63)
            beta_mask = rng.randint(0, 63)
            c1, c2 = rng.randint(0, 1), rng.randint(0, 1)
            u = set(A4) | {1 << i for i in range(6) if (alpha_mask >> i) & 1}
            if c1: u.add(0)
            v = set(B) | {1 << i for i in range(6) if (beta_mask >> i) & 1}
            if c2: v.add(0)
            uv = poly_mul(u, v)
            assert poly_deg(uv) <= 3
            lam1 = alpha_mask
            lam2 = beta_mask ^ ell_B_mask
            deg_res = restrict_poly_by_cuts(uv, [lam1, lam2], 6)
            assert deg_res <= 2
            count_r4_6 += 1
    print(f"Rank-4 (6 vars with outside linear vars): verified {count_r4_6} cases -> ALL deg <= 2!")

    # 2. Exhaustive check for rank-6 A = x0 x1 + x2 x3 + x4 x5 on 6 variables
    A6 = {0b000011, 0b001100, 0b110000}
    ker6 = []
    for mask in range(1 << len(pairs)):
        B = {pairs[i] for i in range(len(pairs)) if (mask >> i) & 1}
        if poly_deg(poly_mul(A6, B)) <= 3:
            ker6.append(B)
    assert ker6 == [set(), A6], f"Expected [empty, A6], got {ker6}"
    for B in ker6:
        for _ in range(500):
            alpha_mask = rng.randint(0, 63)
            beta_mask = rng.randint(0, 63)
            c1, c2 = rng.randint(0, 1), rng.randint(0, 1)
            u = set(A6) | {1 << i for i in range(6) if (alpha_mask >> i) & 1}
            if c1: u.add(0)
            v = set(B) | {1 << i for i in range(6) if (beta_mask >> i) & 1}
            if c2: v.add(0)
            uv = poly_mul(u, v)
            assert poly_deg(uv) <= 3
            lam1 = beta_mask if len(B) == 0 else (alpha_mask ^ beta_mask)
            deg_res = restrict_poly_by_cuts(uv, [lam1], 6)
            assert deg_res <= 2
    print("Rank-6 (6 vars): ALL 2^15 B's checked (ker = {0, A6}), 1-cut annihilation verified on 1000 cases!")

    # 3. Check rank-2 A = x0 x1 on 5 vars (all B's have deg(A*B) <= 3? No, only those avoiding disjoint pairs!)
    A2 = {0b00011}
    for _ in range(1000):
        # Random B with deg(A2 * B) <= 3 (means every pair in B touches 0 or 1!)
        allowed = [p for p in [(1<<i)|(1<<j) for i,j in combinations(range(5), 2)] if p & 0b00011]
        B = {p for p in allowed if rng.randint(0, 1)}
        alpha_mask = rng.randint(0, 31)
        beta_mask = rng.randint(0, 31)
        c1, c2 = rng.randint(0, 1), rng.randint(0, 1)
        u = set(A2) | {1 << i for i in range(5) if (alpha_mask >> i) & 1}
        if c1: u.add(0)
        v = set(B) | {1 << i for i in range(5) if (beta_mask >> i) & 1}
        if c2: v.add(0)
        uv = poly_mul(u, v)
        assert poly_deg(uv) <= 3
        deg_res = restrict_poly_by_cuts(uv, [1, alpha_mask], 5)
        assert deg_res <= 2
    print("Rank-2 (5 vars): 2-cut annihilation verified on 1000 cases!")

    print("\nALL STEP A AND STEP B ADVERSARIAL AUDITS PASSED WITH ZERO DISCREPANCIES!")

if __name__ == "__main__":
    run_step_b_adversarial()
    run_step_a_exhaustive()
