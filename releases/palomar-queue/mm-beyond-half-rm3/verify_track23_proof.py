#!/usr/bin/env python3
"""
Pre-formalization verification of core mathematical lemmas for Track 23:
1. Exact arithmetic checks for Branch 1 (r_max <= 7 -> codim <= 1575 -> polarForm rank <= 3150)
   and Branch 2 (exists a* with rank >= 16 -> |S cap H| - |ker(B_{a*}|_H)| > (7/8) |H|).
2. Exact bitwise verification of the prefix-telescoping polarForm rank <= 2*d identity
   for 90 random IsDegLe 3 functions over F_2^d (30 each for d = 4, 5, 6).
3. Exhaustive check of all 8 cases of the alternating symmetry knockout lemma on H.
4. Direct verification of the rank-4 Gram-block lemma (`rank4_of_symp_pair_and_perp`) on
   200 random alternating bilinear forms over F_2^8.
5. Verification of general-projection MM_{floor(sqrt(n))} on V_{n-1} (n = 4, 9)
   and coupled MM_{n/2} on W_diag = {(A, A)} and W_trans = {(A, A^T)} (n = 4, 6).
6. Exhaustive check of f1 1-cut resistance across all 63 nonzero linear hyperplanes (hence all
   126 affine hyperplanes) in F_2^6, plus explicit verification of the 11-branch witness table.
"""

from fractions import Fraction
import numpy as np


def verify_branch2_arithmetic():
    print("=== 1. Exact rational/integer arithmetic audit of Branch 2 (r(a*) >= 8, rank >= 16) ===")
    # Check for d >= 16 (forced automatically by rank(B_{a*}) >= 16 on E of dim d!)
    for d in [16, 17, 18, 20, 30, 100]:
        N = 1 << d
        # From 15 * 2^d <= 96 + 31 * |S|  (all exact integers!):
        # |S| >= ceil((15 * N - 96) / 31)
        S_min = (15 * N - 96 + 30) // 31
        alpha = Fraction(S_min, N)
        # Walsh lower bound: hat{1_A}(L) >= |S|^2 / (2 * |S| * (1 - alpha)) = (alpha / (2 * (1 - alpha))) * N
        # Exact integer form: 2 * (N - S_min) * hat >= S_min * N
        hat_min = Fraction(S_min * N, 2 * (N - S_min))
        # |A \ ker L| = (|A| - hat) / 2 <= (N/2 - hat_min) / 2
        A_out_max = (Fraction(N, 2) - hat_min) / 2
        # |S cap ker L| >= S_min - A_out_max
        S_in_min = S_min - A_out_max
        # |H| = N / 2, |ker(B_{a*}|_H)| <= |H| / 2^16
        H = Fraction(N, 2)
        ker_max = H / (1 << 16)
        # Need |H \ S| + |ker| < (1/8) * |H|, i.e. S_in_min - ker_max > (7/8) * H
        lhs = S_in_min - ker_max
        rhs = Fraction(7, 8) * H
        margin = float((lhs - rhs) / H)
        assert lhs > rhs, f"FAILED at d={d}!"
        if d in (16, 20, 100):
            print(f"  d={d:3d}: alpha>={float(alpha):.6f}, (|S cap H| - |ker|)/|H| >= {float(lhs/H):.6f} > 0.875 (margin={margin:+.6f}) PASS")

    # Also verify pure-integer form we'll put in Lean 4:
    # Claim: For d >= 16 (so 2^d >= 65536):
    #   15 * 2^d <= 96 + 31 * S  ==>  25 * 2^d <= 52 * S  (i.e. S/2^d >= 25/52 = 0.480769...)
    # Check: 52 * (15*N - 96) = 780*N - 4992 vs 31 * 25 * N = 775*N -> 5*N >= 4992 holds for N >= 999 (d >= 10!)
    assert 5 * (1 << 16) >= 4992
    # With alpha >= 25/52:
    #   alpha / (2*(1 - alpha)) = 25 / 54!
    #   A_out <= (1/2 - 25/54) / 2 = (2/54) / 2 = 1/54!
    #   S_in >= (25/52 - 1/54) * N = (675 - 26)/(1404) * N = 649/1404 * N = (649/702) * |H|!
    #   Compare 649/702 - 1/65536 vs 7/8 = 614.25 / 702!!
    #   649/702 - 7/8 = (2596 - 2457)/2808 = 139/2808 > 0.049 >> 1/65536!!
    assert Fraction(649, 702) - Fraction(1, 65536) > Fraction(7, 8)
    print(f"  Clean Lean integer-ratio check: S >= (25/52)*2^d => (|S cap H|-|ker|)/|H| >= 649/702 - 1/65536 = {float(Fraction(649,702)-Fraction(1,65536)):.6f} > 7/8 PASS!")

    # Also check: why a* not in H!
    # If a* in H, then a* + (S cap H) subset H \ A (disjoint from S cap H), so 2 * |S cap H| <= |H| -> IMPOSSIBLE since |S cap H| > (7/8)|H|!
    print("  a* not in H check: 2 * (649/702) > 1 => CONTRADICTION PASS!")

    # Check Branch 1 bound: r <= 7 (2r <= 14)
    r = 7
    dim_Z = 2 * r + (2 * r * (2 * r - 1)) // 2
    codim_max = dim_Z * (2 * r + 1)
    print(f"  Branch 1 (rank <= 14, r <= 7): dim_Z <= {dim_Z}, codim(ker T) <= {codim_max}, polarForm rank <= {2 * codim_max}")
    assert codim_max == 1575 and 2 * codim_max == 3150


def verify_telescoping_polar_identity():
    print("\n=== 2. Exact bitwise verification of 8-line Telescoping polarForm rank <= 2*d identity ===")
    rng = np.random.default_rng(2026)
    for d in [4, 5, 6]:
        N = 1 << d
        monoms_le3 = [m for m in range(N) if m.bit_count() <= 3]
        idx = np.arange(N, dtype=np.int64)
        mon_tt = np.array([((idx & m) == m).astype(np.uint8) for m in monoms_le3])
        for trial in range(30):
            coeffs = rng.integers(0, 2, size=len(monoms_le3), dtype=np.uint8)
            f = ((coeffs @ mon_tt) & 1).astype(np.uint8)

            # Precompute D_{e_k} f(z) = f(z ^ (1<<k)) ^ f(z)
            Df = [f ^ f[idx ^ (1 << k)] for k in range(d)]

            # Precompute T(e_k, u, e_j) = D_{e_k} D_{e_j} f(u) ^ D_{e_k} D_{e_j} f(0)
            # Wait: T(e_k, u, e_j) = polarForm(D_{e_k} f)(u, e_j) = Df[k][u ^ (1<<j)] ^ Df[k][u] ^ Df[k][1<<j] ^ Df[k][0]!
            T_kuj = np.zeros((d, N, d), dtype=np.uint8)
            for k in range(d):
                dk = Df[k]
                for j in range(d):
                    ej = 1 << j
                    T_kuj[k, :, j] = dk[idx ^ ej] ^ dk[idx] ^ dk[ej] ^ dk[0]

            # Build G (2d x N) and H (2d x N):
            G = np.zeros((2 * d, N), dtype=np.uint8)
            H = np.zeros((2 * d, N), dtype=np.uint8)
            for k in range(d):
                G[k, :] = ((idx >> k) & 1).astype(np.uint8)
                H[k, :] = Df[k] ^ Df[k][0]
            for j in range(d):
                # B_j(x) = sum_{k=0}^{d-1} x_k * T(e_k, pref_x(k), e_j)
                Bj = np.zeros(N, dtype=np.uint8)
                for k in range(d):
                    xk = ((idx >> k) & 1).astype(np.uint8)
                    pref_k = idx & ((1 << k) - 1)
                    Bj ^= xk & T_kuj[k, pref_k, j]
                G[d + j, :] = Bj
                H[d + j, :] = ((idx >> j) & 1).astype(np.uint8)

            # Compare (G.T @ H) & 1 against exact polarForm matrix f[x^y] ^ f[x] ^ f[y] ^ f[0]!
            pred = (G.T @ H) & 1
            a = idx[:, None]
            b = idx[None, :]
            exact = f[a ^ b] ^ f[a] ^ f[b] ^ f[0]
            assert np.array_equal(pred, exact), f"MISMATCH at d={d}, trial={trial}!"
        print(f"  d={d}: 30/30 random deg<=3 functions matched EXACTLY on all {N}x{N} pairs! PASS")


def verify_8_case_symmetry():
    print("\n=== 3. Exhaustive check of 8-case alternating-3-form knockout on H ===")
    # Check symbolically for all (b1, b2, b3) in {0, 1}^3 that the chosen triple (u, v, w)
    # has B(u, v) = 0, B(u, w) = 0, and T(u, v, w) == T(h, x, y) using alternatingness!
    # Represent vector as 3-bit mask in span(h=1, x=2, y=4); B is symmetric with 0 diag.
    def eval_B(u, v, b1, b2, b3):
        Bmat = [[0, b1, b2], [b1, 0, b3], [b2, b3, 0]]
        s = 0
        for i in range(3):
            if (u >> i) & 1:
                for j in range(3):
                    if (v >> j) & 1:
                        s ^= Bmat[i][j]
        return s

    def eval_T_coeff(u, v, w):
        """Coefficient of T(h, x, y) in T(u, v, w) over F_2 (det of 3x3 binary matrix [u, v, w])."""
        M = np.array([[(u >> i) & 1 for i in range(3)],
                      [(v >> i) & 1 for i in range(3)],
                      [(w >> i) & 1 for i in range(3)]], dtype=np.int64)
        return int(round(np.linalg.det(M))) & 1

    H_v, X_v, Y_v = 1, 2, 4
    cases = {
        (0, 0, 0): (H_v, X_v, Y_v),
        (0, 0, 1): (H_v, X_v, Y_v),
        (0, 1, 0): (X_v, H_v, Y_v),
        (1, 0, 0): (Y_v, H_v, X_v),
        (1, 1, 0): (X_v ^ Y_v, H_v, X_v),
        (1, 0, 1): (H_v ^ Y_v, X_v, H_v),
        (0, 1, 1): (H_v ^ X_v, Y_v, H_v),
        (1, 1, 1): (H_v ^ X_v ^ Y_v, H_v, X_v),
    }
    for (b1, b2, b3), (u, v, w) in cases.items():
        assert eval_B(u, v, b1, b2, b3) == 0, f"B(u,v)!=0 at {(b1,b2,b3)}"
        assert eval_B(u, w, b1, b2, b3) == 0, f"B(u,w)!=0 at {(b1,b2,b3)}"
        assert eval_T_coeff(u, v, w) == 1, f"T(u,v,w)!=T(h,x,y) at {(b1,b2,b3)}"
    print("  All 8/8 cases of (B(h,x), B(h,y), B(x,y)) verified! PASS")


def gf2_rank(M: np.ndarray) -> int:
    A = (M.copy() & 1).astype(np.uint8)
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


def verify_rank4_gram_block_lemma():
    print("\n=== 4. Direct verification of rank-4 Gram-block lemma (`rank4_of_symp_pair_and_perp`) ===")
    rng = np.random.default_rng(2027)
    checked = 0
    while checked < 200:
        # Random alternating symmetric 8x8 matrix B over F_2
        U = np.triu(rng.integers(0, 2, size=(8, 8), dtype=np.uint8), k=1)
        B = U ^ U.T
        a = rng.integers(0, 2, size=8, dtype=np.uint8)
        e1 = rng.integers(0, 2, size=8, dtype=np.uint8)
        x = rng.integers(0, 2, size=8, dtype=np.uint8)
        y = rng.integers(0, 2, size=8, dtype=np.uint8)
        if int((a @ B @ e1) & 1) != 1:
            continue
        if int((a @ B @ x) & 1) != 0 or int((a @ B @ y) & 1) != 0:
            continue
        if int((x @ B @ y) & 1) != 1:
            continue
        xp = x ^ (int((e1 @ B @ x) & 1) * a)
        yp = y ^ (int((e1 @ B @ y) & 1) * a)
        V = np.stack([a, e1, xp, yp], axis=0)
        G = (V @ B @ V.T) & 1
        expected = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.uint8)
        assert np.array_equal(G, expected), f"Gram block mismatch:\n{G}"
        assert gf2_rank(B) >= 4, f"Expected rank(B) >= 4, got {gf2_rank(B)}"
        checked += 1
    print(f"  Verified exact J_2 (+) J_2 Gram block and rank(B) >= 4 on {checked}/200 random instances! PASS")


def verify_general_proj_and_coupled():
    print("\n=== 5. General projection MM_{floor(sqrt(n))} on V_{n-1} & Coupled MM_{n/2} on W_diag, W_trans ===")
    # Test n = 9 (c = 3!) on V_8 = {A_{i,j} = 0 for i, j < 8} (codim 64, Track 19 gives c = 9 - 8 = 1!)
    # Put vec(X) (length 9) in row 8 of A (A[8, :] = vec(X), all other rows 0) -> A in V_8!
    # Put B = I_3 kron Y (9x9) -> row 8 of A * B IS vec(X * Y)!!
    rng = np.random.default_rng(7)
    for n, c in [(4, 2), (9, 3)]:
        for _ in range(50):
            X = rng.integers(0, 2, size=(c, c), dtype=np.uint8)
            Y = rng.integers(0, 2, size=(c, c), dtype=np.uint8)
            A = np.zeros((n, n), dtype=np.uint8)
            A[n - 1, :c * c] = X.reshape(c * c)
            assert np.all(A[:n - 1, :n - 1] == 0)  # A in V_{n-1}!
            B = np.zeros((n, n), dtype=np.uint8)
            for blk in range(c):
                B[blk * c:(blk + 1) * c, blk * c:(blk + 1) * c] = Y
            AB = (A @ B) & 1
            pi_AB = AB[n - 1, :c * c].reshape(c, c)
            assert np.array_equal(pi_AB, (X @ Y) & 1)
        print(f"  V_{{n-1}} at n={n} (codim={(n-1)**2}): exact MM_{c} (beats Track 19's c=1!) verified on 50 random pairs! PASS")

    # Coupled W_diag = {(A, A)} and W_trans = {(A, A^T)} for n = 2*m (m = 2, 3)
    for m in [2, 3]:
        n = 2 * m
        for _ in range(50):
            X = rng.integers(0, 2, size=(m, m), dtype=np.uint8)
            Y = rng.integers(0, 2, size=(m, m), dtype=np.uint8)
            # W_diag: A1 = [[0, X], [0, 0]], A2 = [[0, 0], [Y, 0]] -> A1*A2 + A2*A1 = [[X*Y, 0], [0, Y*X]]
            A1 = np.zeros((n, n), dtype=np.uint8)
            A1[:m, m:] = X
            A2 = np.zeros((n, n), dtype=np.uint8)
            A2[m:, :m] = Y
            cross_d = ((A1 @ A2) ^ (A2 @ A1)) & 1
            assert np.array_equal(cross_d[:m, :m], (X @ Y) & 1)
            # W_trans: A1 = [[0, X], [0, 0]], A2 = [[0, 0], [0, Y^T]] -> A1*A2^T + A2*A1^T = [[0, X*Y], [(X*Y)^T, 0]]
            A2t = np.zeros((n, n), dtype=np.uint8)
            A2t[m:, m:] = Y.T
            cross_t = ((A1 @ A2t.T) ^ (A2t @ A1.T)) & 1
            assert np.array_equal(cross_t[:m, m:], (X @ Y) & 1)
        print(f"  Coupled W_diag & W_trans at n={n} (codim={n*n}=n^2): exact MM_{m} verified on 50 pairs! PASS")


def verify_f1_erasure_wall():
    print("\n=== 6. Exhaustive check of f1 1-cut resistance across all 63 nonzero linear hyperplanes (126 affine) ===")
    # T1(a, b, c) = sum_{(i,j,k) in S} perm3(a, b, c; i, j, k) over F_2
    # S = {(0,1,3), (0,1,5), (0,1,4), (0,2,3), (1,2,5)}
    S = [(0, 1, 3), (0, 1, 5), (0, 1, 4), (0, 2, 3), (1, 2, 5)]

    def eval_T1(a: int, b: int, c: int) -> int:
        res = 0
        for i, j, k in S:
            ai, aj, ak = (a >> i) & 1, (a >> j) & 1, (a >> k) & 1
            bi, bj, bk = (b >> i) & 1, (b >> j) & 1, (b >> k) & 1
            ci, cj, ck = (c >> i) & 1, (c >> j) & 1, (c >> k) & 1
            res ^= (ai & bj & ck) ^ (ai & bk & cj) ^ (aj & bi & ck) ^ (aj & bk & ci) ^ (ak & bi & cj) ^ (ak & bj & ci)
        return res

    # Verify the exact 11-branch witness tree from MMBeyondHalfRM3/ExtractionAndWalls.lean for ALL 63 nonzero w in F_2^6!
    e = [1 << i for i in range(6)]
    for w_mask in range(1, 64):
        w = [(w_mask >> i) & 1 for i in range(6)]
        if w[4] == 0:
            if (w[0], w[1]) == (0, 0):
                u, v, t = e[0], e[1], e[4]
            elif (w[0], w[1]) == (0, 1):
                if w[2] == 0:
                    u, v, t = (e[0], e[2], e[3]) if w[3] == 0 else (e[0], e[1] ^ e[3], e[4])
                else:
                    u, v, t = e[0], e[1] ^ e[2], e[4]
            elif (w[0], w[1]) == (1, 0):
                if w[2] == 0:
                    u, v, t = (e[1], e[2], e[5]) if w[5] == 0 else (e[0] ^ e[5], e[1], e[4])
                else:
                    u, v, t = e[0] ^ e[2], e[1], e[4]
            else:
                if w[2] == 0:
                    u, v, t = (e[0] ^ e[1], e[2], e[3]) if w[3] == 0 else (e[0] ^ e[3], e[0] ^ e[1], e[4])
                else:
                    u, v, t = e[0] ^ e[2], e[0] ^ e[1], e[4]
        else:
            u = e[0] ^ (w[0] * e[4])
            v = e[2] ^ (w[2] * e[4])
            t = e[3] ^ (w[3] * e[4])
        # Check u, v, t in ker(w) and T1(u, v, t) == 1
        assert (u & w_mask).bit_count() % 2 == 0, f"u not in ker at w={w}"
        assert (v & w_mask).bit_count() % 2 == 0, f"v not in ker at w={w}"
        assert (t & w_mask).bit_count() % 2 == 0, f"t not in ker at w={w}"
        assert eval_T1(u, v, t) == 1, f"T1(u,v,t) != 1 at w={w}"
    print("  Verified MMBeyondHalfRM3/ExtractionAndWalls.lean witness tree on all 63/63 nonzero linear hyperplanes (126 affine hyperplanes)! PASS")


if __name__ == "__main__":
    verify_branch2_arithmetic()
    verify_telescoping_polar_identity()
    verify_8_case_symmetry()
    verify_rank4_gram_block_lemma()
    verify_general_proj_and_coupled()
    verify_f1_erasure_wall()
    print("\nALL 6 VERIFICATION SUITES IN verify_track23_proof.py PASSED!")
