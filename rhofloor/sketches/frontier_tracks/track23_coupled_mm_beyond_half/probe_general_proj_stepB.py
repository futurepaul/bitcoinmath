#!/usr/bin/env python3
"""
Track 23 Probe:
Test General Linear Projection pi(A1(X) B2(Y) + A2(Y) B1(X)) = X * Y
on subspaces V <= Mat_n(K) x Mat_n(K) of codimension h, especially:
  1. Pure-A subspaces V_A x Mat_n(K) where dim(V_A) = d (codim h = n^2 - d).
     Can EVERY d-dim subspace V_A <= Mat_n(K) embed MM_c for c = floor(sqrt(d))? Or is there an obstruction?
  2. Coupled subspaces V of codimension h = n^2 (e.g. diagonal A=B, skew B=-A^T, generic random codim n^2)!
     WAIT A SECOND: What happens on a GENERIC random codim-n^2 subspace V <= Mat_n(K)^2?!
"""

import numpy as np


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


def test_VA_outer_product(n: int = 4, d: int = 4):
    """
    Suppose V_A <= Mat_n(K) has dim d, V_B = Mat_n(K).
    Check if we can ALWAYS pick a single nonzero vector v in K^n such that
    the linear map A |-> A * v (from V_A to K^n) has rank >= min(d, ...)?
    NO! If V_A = {matrices supported in row 0} (dim n), then A * v has dim <= 1 for EVERY v!
    HOWEVER, if V_A = {matrices supported in row 0}, then for EVERY A in V_A and B in Mat_n(K),
    (A * B)_{0, :} = A_{0, :} * B, which IS exact MM_{1, n, n} -> embeds MM_{floor(sqrt(n))}!
    WHAT ABOUT GENERAL V_A of dim d?
    Consider the bilinear map F : V_A x Mat_n -> Mat_n, F(A, B) = A * B.
    Compute its flattening ranks / check if ANY V_A of dim d = c^2 fails to embed MM_c!
    """
    # Let's check for n=4, d=4 (c=2):
    # What is the image dimension of F(A, B) = A * B for different 4-dim V_A?
    # For MM_2, we need output dim >= 4, X-dim >= 4, Y-dim >= 4, and tensor rank >= 7!
    # Check V_A = 4-dim space of 4x4 matrices!
    # Wait: what if V_A = { [[a, b, 0, 0], [c, d, 0, 0], [0,0,0,0], [0,0,0,0]] }?
    # That's 2x2 top-left block! F(A, B) embeds MM_2 directly!
    # What if V_A = { diag(a, b, c, d) }? Embeds MM_2!
    # What if V_A = { [[a, b, c, d], 0, 0, 0] } (row 0)? Embeds MM_2 via B = I_2 kron Y!
    # What if V_A = { [[a, 0, 0, 0], [b, 0, 0, 0], [c, 0, 0, 0], [d, 0, 0, 0]] } (col 0)?
    #   B has row 0 = [Y00, Y01, Y10, Y11] -> A*B = vec(X) * vec(Y)^T -> pi extracts MM_2!
    # WAIT A SECOND! Can we prove EVERY d-dim V_A <= Mat_n(K) (with V_B = Mat_n(K)) embeds MM_c for c = floor(sqrt(d))?!
    # TEST A POTENTIAL OBSTRUCTION:
    # Let n = 4, d = 4. Try V_A = span of 4 matrices!
    # For ANY basis M_0, M_1, M_2, M_3 of V_A, we want B(Y) = sum_{a,b} Y_{ab} N_{ab} and pi : Mat_n -> Mat_2
    # such that pi(M_r * N_s) = MM_2(E_r, E_s)!
    # Notice: as a bilinear map (M_r, B) |-> M_r * B, we ONLY need { M_r * B : B in Mat_n } to allow
    # finding N_0, N_1, N_2, N_3 in Mat_n such that the 16 matrices { M_r * N_s } satisfy NO linear relations
    # that violate MM_2! Even stronger: if { M_r * N_s } are LINEARLY INDEPENDENT (16 independent matrices in Mat_4!!),
    # then pi can map them to ANYTHING (including MM_2!!)!
    # WAIT A SECOND!! CAN 4 MATRICES M_0..M_3 ALWAYS FIND N_0..N_3 SUCH THAT { M_r * N_s } HAS RANK >= 4 (OR 16)?!
    # Check: if M_r = row 0 only, then ALL M_r * N_s live in row 0 (dim 4, NOT 16!). Yet row 0 STILL embeds MM_2!
    # Why? Because in MM_2, the 16 outputs E_{ab} * E_{cd} only span a 4-dim space (Mat_2), with 8 ZERO products and 8 nonzero!
    # Specifically, MM_2 needs:
    #   M_{00} N_{00} + M_{01} N_{10}  = e_0  (and M_{00} N_{10} = 0, M_{01} N_{00} = 0, etc. mod ker(pi)!)
    # Check if for a SINGLE fixed matrix M_0, M_1, M_2, M_3 in Mat_n(F_2), we can find N_{00}, N_{01}, N_{10}, N_{11}
    # such that the map pi : span{M_r N_s} -> Mat_2 exists (i.e., linear relations among M_r N_s are satisfied by E_r E_s)!
    rng = np.random.default_rng(42)
    print(f"=== Testing MM_2 embedding into V_A x Mat_{n}(F_2) for dim(V_A)={d} ===")

    def can_embed_mm2(Ms):
        """
        Given 4 matrices M[0..3] (indexed as M_00, M_01, M_10, M_11) in Mat_n(F_2),
        try random N[0..3] and check if the 16 pairs (M_r * N_s, E_r * E_s) define a valid linear map pi!
        Condition: rank([flat(M_r N_s) | flat(E_r E_s)]) == rank([flat(M_r N_s)]).
        Actually even better: for fixed Ms, we can pick N_s cleanly!
        """
        # E_r * E_s for r, s in {00, 01, 10, 11}
        Es = [np.array([[1, 0], [0, 0]], dtype=np.uint8),
              np.array([[0, 1], [0, 0]], dtype=np.uint8),
              np.array([[0, 0], [1, 0]], dtype=np.uint8),
              np.array([[0, 0], [0, 1]], dtype=np.uint8)]
        target = np.array([((Es[r] @ Es[s]) & 1).reshape(4) for r in range(4) for s in range(4)], dtype=np.uint8)
        for _ in range(200):
            Ns = [rng.integers(0, 2, size=(n, n), dtype=np.uint8) for _ in range(4)]
            prods = np.array([((Ms[r] @ Ns[s]) & 1).reshape(n * n) for r in range(4) for s in range(4)], dtype=np.uint8)
            # Check if every linear relation among rows of prods holds for rows of target:
            # Equivalently, rank([prods, target]) == rank(prods)
            if gf2_rank(np.hstack([prods, target])) == gf2_rank(prods):
                return True
        return False

    # Test 50 random 4-dim subspaces of Mat_4(F_2) + structured ones!
    structured = [
        ("row 0", [np.eye(1, n, k=j, dtype=np.uint8).repeat(1, axis=0) for j in range(4)]),
    ]
    # Build proper 4x4 structured bases
    def e_mat(i, j):
        M = np.zeros((n, n), dtype=np.uint8)
        M[i, j] = 1
        return M

    tests = [
        ("row 0 (dim 4)", [e_mat(0, 0), e_mat(0, 1), e_mat(0, 2), e_mat(0, 3)]),
        ("col 0 (dim 4)", [e_mat(0, 0), e_mat(1, 0), e_mat(2, 0), e_mat(3, 0)]),
        ("2x2 block", [e_mat(0, 0), e_mat(0, 1), e_mat(1, 0), e_mat(1, 1)]),
        ("diagonal", [e_mat(0, 0), e_mat(1, 1), e_mat(2, 2), e_mat(3, 3)]),
        ("strictly upper 2x3", [e_mat(0, 1), e_mat(0, 2), e_mat(0, 3), e_mat(1, 2)]),
        ("skew-sym 4-dim", [e_mat(0, 1) ^ e_mat(1, 0), e_mat(0, 2) ^ e_mat(2, 0),
                            e_mat(0, 3) ^ e_mat(3, 0), e_mat(1, 2) ^ e_mat(2, 1)]),
        ("commuting nilpotent", [e_mat(0, 2), e_mat(0, 3), e_mat(1, 2), e_mat(1, 3)]),
    ]
    for name, Ms in tests:
        print(f"  [{name}] random N search found MM_2: {can_embed_mm2(Ms)}")

    rand_ok = 0
    for _ in range(30):
        while True:
            Ms = [rng.integers(0, 2, size=(n, n), dtype=np.uint8) for _ in range(4)]
            if gf2_rank(np.array([M.reshape(n * n) for M in Ms])) == 4:
                break
        if can_embed_mm2(Ms):
            rand_ok += 1
    print(f"  [30 random 4-dim V_A in Mat_4(F_2)] found MM_2 via random N: {rand_ok}/30")

    # NOW TEST n=3, d=4 (c=2, c^2=4 > n=3!!):
    # WAIT A SECOND!! On n=3, dim(V_A) = 4, can V_A x Mat_3 ALWAYS embed MM_2?!
    # Check col 0 of Mat_3: only has dim 3 (< 4)! So ANY 4-dim V_A must touch >= 2 rows and >= 2 cols!
    print("\n=== Testing MM_2 embedding into V_A x Mat_3(F_2) for dim(V_A) = 4 (codim h = 5 < 9!) ===")
    n3 = 3
    def can_embed_mm2_n3(Ms):
        Es = [np.array([[1, 0], [0, 0]], dtype=np.uint8),
              np.array([[0, 1], [0, 0]], dtype=np.uint8),
              np.array([[0, 0], [1, 0]], dtype=np.uint8),
              np.array([[0, 0], [0, 1]], dtype=np.uint8)]
        target = np.array([((Es[r] @ Es[s]) & 1).reshape(4) for r in range(4) for s in range(4)], dtype=np.uint8)
        for _ in range(400):
            Ns = [rng.integers(0, 2, size=(n3, n3), dtype=np.uint8) for _ in range(4)]
            prods = np.array([((Ms[r] @ Ns[s]) & 1).reshape(n3 * n3) for r in range(4) for s in range(4)], dtype=np.uint8)
            if gf2_rank(np.hstack([prods, target])) == gf2_rank(prods):
                return True
        return False

    def e3(i, j):
        M = np.zeros((3, 3), dtype=np.uint8)
        M[i, j] = 1
        return M

    # At n=3, h=5: Track 19 gives c = 3 - floor(sqrt(5)) = 3 - 2 = 1!!
    # Look at V_D with D=2 (codim 4): dim V_A = 5! Look at dim V_A = 4 (codim 5!):
    tests3 = [
        ("V_2 minus 1 entry (codim 5, dim 4)", [e3(0, 2), e3(1, 2), e3(2, 0), e3(2, 1)]),
        ("row 0 + (1,0) (codim 5, dim 4)", [e3(0, 0), e3(0, 1), e3(0, 2), e3(1, 0)]),
        ("2x2 block (codim 5, dim 4)", [e3(0, 0), e3(0, 1), e3(1, 0), e3(1, 1)]),
    ]
    for name, Ms in tests3:
        print(f"  [{name}] found MM_2 (beats Track 19's c=1!): {can_embed_mm2_n3(Ms)}")

    rand3_ok = 0
    for _ in range(25):
        while True:
            Ms = [rng.integers(0, 2, size=(3, 3), dtype=np.uint8) for _ in range(4)]
            if gf2_rank(np.array([M.reshape(9) for M in Ms])) == 4:
                break
        if can_embed_mm2_n3(Ms):
            rand3_ok += 1
    print(f"  [25 random 4-dim V_A in Mat_3(F_2), codim=5] found MM_2: {rand3_ok}/25")


def test_coupled_codim_nsq():
    """
    Verify coupled graph non-annihilation on V = {(A, Phi(A))} <= Mat_n(F_2)^2 (codim = n^2):
    A1 * Phi(A2) + A2 * Phi(A1) == 0 for all A1, A2 iff Phi == 0 (for n >= 2).
    """
    print("\n=== Testing coupled subspace V = {(A, Phi(A))} (codim = n^2) ===")
    # 1. Exact linear-system rank check for n = 2, 3: solve A1*Phi(A2) + A2*Phi(A1) = 0 for Phi
    for n in [2, 3]:
        d = n * n
        num_vars = d * d  # Phi represented as d x d matrix over F_2
        basis = []
        for idx in range(d):
            M = np.zeros((n, n), dtype=np.uint8)
            M[idx // n, idx % n] = 1
            basis.append(M)
        rows = []
        # Constraints from pairs (E_a, E_b): E_a * Phi(E_b) + E_b * Phi(E_a) = 0
        for a in range(d):
            Ea = basis[a]
            for b in range(a, d):
                Eb = basis[b]
                for r in range(n):
                    for s in range(n):
                        row = np.zeros(num_vars, dtype=np.uint8)
                        # (Ea * Phi(Eb))_{r,s} = sum_k Ea_{r,k} * Phi(Eb)_{k,s}
                        for k in range(n):
                            if Ea[r, k]:
                                row[b * d + (k * n + s)] ^= 1
                            if Eb[r, k]:
                                row[a * d + (k * n + s)] ^= 1
                        if np.any(row):
                            rows.append(row)
        sys_mat = np.array(rows, dtype=np.uint8)
        rk = gf2_rank(sys_mat)
        assert rk == num_vars, f"Expected full rank {num_vars} at n={n}, got {rk}"
        print(f"  n={n}: exact GF(2) linear-system rank = {rk}/{num_vars} (unique solution Phi = 0) PASS")

    # 2. Random nonzero linear maps Phi : Mat_4(F_2) -> Mat_4(F_2) (50 trials): verify nonzero cross-term!
    rng = np.random.default_rng(99)
    n = 4
    d = n * n
    basis = []
    for idx in range(d):
        M = np.zeros((n, n), dtype=np.uint8)
        M[idx // n, idx % n] = 1
        basis.append(M)
    for trial in range(50):
        Phi_mat = rng.integers(0, 2, size=(d, d), dtype=np.uint8)
        while not np.any(Phi_mat):
            Phi_mat = rng.integers(0, 2, size=(d, d), dtype=np.uint8)
        # Evaluate Phi on basis matrices
        Phi_b = [(Phi_mat[:, idx]).reshape(n, n) for idx in range(d)]
        found_nonzero = False
        for a in range(d):
            for b in range(a, d):
                cross = ((basis[a] @ Phi_b[b]) ^ (basis[b] @ Phi_b[a])) & 1
                if np.any(cross):
                    found_nonzero = True
                    break
            if found_nonzero:
                break
        assert found_nonzero, f"Unexpected annihilating nonzero Phi at trial {trial}!"
    print("  n=4: 50/50 random nonzero linear maps Phi have nonzero cross-term A1*Phi(A2)+A2*Phi(A1) PASS")


if __name__ == "__main__":
    test_VA_outer_product(4, 4)
    test_coupled_codim_nsq()
