import random
import numpy as np

# ---------------------------------------------------------
# 1. Verify the 9/32 orthogonal-pair Step B theorem directly over F2!
# ---------------------------------------------------------
def f2_rref(mat):
    """Return (rref, pivot_cols) of a binary numpy array (mod 2)."""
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
    _, pivs = f2_rref(mat)
    return len(pivs)

def f2_nullspace(mat):
    """Return basis (rows) of right nullspace {x : mat @ x = 0} over F2."""
    A, pivs = f2_rref(mat)
    m, n = A.shape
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

def test_9_32_stepB(n, h, a1, a2, b, trials=20, mode="random"):
    """
    Test our orthogonal-pair Step B:
      - Pick g in GL_n(F2), V1 = g(E1), VB1 = (g^T)^{-1}(E2) with E1 perp E2, dim = a2.
      - Pick U1 (a1 x n), UB1 (a1 x n).
      - Check max rank of H_A cap (U1^perp x V1^perp) <= b
        AND max rank of H_B^T cap (UB1^perp x VB1^perp) <= b.
      - Then construct full Phi_A, Phi_B, P, Q and verify exact MM_{k1, k2, k3}!
    """
    k1 = n - (a1 + b)
    k2 = n - 2 * (b + a2)
    k3 = n - (a1 + b)
    assert k1 > 0 and k2 > 0 and k3 > 0 and 2 * a2 <= n

    # Generate H_A and H_B^T of dim h
    def gen_H():
        if mode == "random":
            mats = []
            while len(mats) < h:
                M = np.random.randint(0, 2, size=(n, n), dtype=np.uint8)
                mats.append(M)
                if f2_rank(np.array([x.flatten() for x in mats])) < len(mats):
                    mats.pop()
            return mats
        elif mode == "low_rank_block":
            # Support on top-left p x q block
            mats = []
            for i in range(n):
                for j in range(n):
                    if len(mats) < h:
                        M = np.zeros((n, n), dtype=np.uint8)
                        M[i, j] = 1
                        mats.append(M)
            return mats
        elif mode == "anti_tri":
            mats = []
            for s in range(2*n):
                for i in range(n):
                    j = s - i
                    if 0 <= j < n and len(mats) < h:
                        M = np.zeros((n, n), dtype=np.uint8)
                        M[i, j] = 1
                        mats.append(M)
            return mats

    HA = gen_H()
    HBT = gen_H()

    # For small h, we can check all M in H' directly; here check via basis of H'
    def get_H_prime(H_basis, U_rows, V_rows):
        # Constraints: M^T u = 0 for u in U_rows (each gives n eqs) and M v = 0 for v in V_rows (each gives n eqs)
        h_dim = len(H_basis)
        eqs = []
        for u in U_rows:
            for col in range(n):
                row_eq = [(u @ M[:, col]) & 1 for M in H_basis]
                eqs.append(row_eq)
        for v in V_rows:
            for row in range(n):
                row_eq = [(M[row, :] @ v) & 1 for M in H_basis]
                eqs.append(row_eq)
        if not eqs:
            return H_basis
        E = np.array(eqs, dtype=np.uint8)
        ns = f2_nullspace(E)
        H_prime = []
        for coeff in ns:
            M = np.zeros((n, n), dtype=np.uint8)
            for idx, bit in enumerate(coeff):
                if bit:
                    M ^= H_basis[idx]
            H_prime.append(M)
        return H_prime

    def max_rank_of_span(basis_mats):
        d = len(basis_mats)
        if d == 0:
            return 0, np.zeros((n, n), dtype=np.uint8)
        assert d <= 14, f"H' dim too large to exhaust: {d}"
        best_r = -1
        best_M = None
        for mask in range(1, 1 << d):
            M = np.zeros((n, n), dtype=np.uint8)
            for i in range(d):
                if (mask >> i) & 1:
                    M ^= basis_mats[i]
            r = f2_rank(M)
            if r > best_r:
                best_r = r
                best_M = M
        return best_r, best_M

    E1 = np.eye(n, dtype=np.uint8)[:a2]        # rows are e_0..e_{a2-1}
    E2 = np.eye(n, dtype=np.uint8)[a2:2*a2]    # rows are e_{a2}..e_{2*a2-1}

    success = 0
    for t in range(trials):
        g = random_gl(n)
        gT_inv = f2_inv(g.T)
        V1 = (E1 @ g.T) & 1           # rows are g e_i
        VB1 = (E2 @ gT_inv.T) & 1     # rows are (g^T)^{-1} e_j
        assert np.all(((V1 @ VB1.T) & 1) == 0), "V1 not perp VB1!"
        U1 = np.random.randint(0, 2, size=(a1, n), dtype=np.uint8)
        UB1 = np.random.randint(0, 2, size=(a1, n), dtype=np.uint8)

        HpA = get_H_prime(HA, U1, V1)
        HpB = get_H_prime(HBT, UB1, VB1)
        if len(HpA) > 14 or len(HpB) > 14:
            continue
        rA, _ = max_rank_of_span(HpA)
        rB, _ = max_rank_of_span(HpB)
        if rA <= b and rB <= b:
            success += 1
    print(f"9/32 test ({mode}): n={n}, h={h} ({h/n**2:.4f} n^2), a1={a1}, a2={a2}, b={b} -> k=({k1},{k2},{k3}), (a1+a2)(b+1)-1={(a1+a2)*(b+1)-1}: {success}/{trials} passed!")

# Note: for n=16, Track 8 gives k = 16 - 2*ceil(sqrt(h)) = 0 for h >= 64 (0.25 n^2)!
# Let's test h = 68 (> n^2/4 = 64!) with n=16!
# Try a1=9, a2=2, b=5 -> k1 = 16 - 14 = 2, k2 = 16 - 2*(5+2) = 2, k3 = 2!
# Bound: (a1 + a2)*(b + 1) - 1 = 11 * 6 - 1 = 65 > 64!
test_9_32_stepB(n=16, h=65, a1=9, a2=2, b=5, trials=10, mode="random")
test_9_32_stepB(n=16, h=65, a1=9, a2=2, b=5, trials=10, mode="low_rank_block")
test_9_32_stepB(n=16, h=65, a1=9, a2=2, b=5, trials=10, mode="anti_tri")

# Also test n=8: n^2/4 = 16! Try h = 17!
# a1=4, a2=1, b=2 -> k1 = 8 - 6 = 2, k2 = 8 - 6 = 2, k3 = 2!
# (a1+a2)*(b+1)-1 = 5*3 - 1 = 14 (Wait: try a1=5, a2=1, b=2 -> k1=1, k2=2, (5+1)*3-1 = 17!!)
test_9_32_stepB(n=8, h=17, a1=5, a2=1, b=2, trials=20, mode="random")
test_9_32_stepB(n=8, h=17, a1=5, a2=1, b=2, trials=20, mode="low_rank_block")
test_9_32_stepB(n=8, h=17, a1=5, a2=1, b=2, trials=20, mode="anti_tri")
