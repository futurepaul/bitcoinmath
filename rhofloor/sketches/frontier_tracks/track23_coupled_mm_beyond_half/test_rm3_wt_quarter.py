#!/usr/bin/env python3
"""
Exploration & verification checks for the RM(3, N) weight <= 2^{N-2} dichotomy:
  (A) exists nonzero linear L with deg(f|_{ker L}) <= 2  (includes deg(f) <= 2),  OR
  (B) f depends on at most K total linear forms (bounded two-argument polar-form rank).

Test 1 (`test_n5_orbits`): Checks 1-cut-to-deg2 on the 2 nonzero GL(5, 2) cubic orbit
        representatives (`x0*x1*x2` and `x0*(x1*x2 + x3*x4)`) in RM(3, 5) / RM(2, 5).
Test 2 (`test_n6_orbits`): Checks all 5 nonzero GL(6, 2) cubic orbit representatives (including
        Hora Table 1 class O5: 012+123+234+135+045, exact min coset weight 18) plus the explicit
        1-cut-resistant witness f1, exhaustively over all 2^15 quadratic + 2^7 affine perturbations.
Test 3 (`test_n7_n8_low_weight`): Probes 9 explicit N = 7 and 4 explicit N = 8 cubic candidates
        over all single-quadratic shifts plus 300 random quadratic shifts (with exact affine FWHT).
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


def eval_on_hyperplane(f_vals: np.ndarray, n: int, mask: int, const: int = 0) -> np.ndarray:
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


def has_1cut_to_deg2(f_vals: np.ndarray, n: int) -> bool:
    if poly_deg(f_vals, n) <= 2:
        return True
    for mask in range(1, 1 << n):
        if poly_deg(eval_on_hyperplane(f_vals, n, mask, 0), n - 1) <= 2:
            return True
    return False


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


def shift_polar_rank(f_vals: np.ndarray, n: int) -> int:
    N = 1 << n
    a = np.arange(N, dtype=np.int64)[:, None]
    b = np.arange(N, dtype=np.int64)[None, :]
    T = f_vals[a ^ b] ^ f_vals[a] ^ f_vals[b] ^ f_vals[0]
    return gf2_rank(T.astype(np.uint8))


def total_essential_vars(f_vals: np.ndarray, n: int) -> int:
    """Dimension of space of linear forms f actually depends on (= n - dim{a : D_a f == 0})."""
    N = 1 << n
    # Count a in F_2^n such that f(x ^ a) == f(x) for all x!
    periods = 0
    for a in range(N):
        if np.array_equal(f_vals ^ f_vals[np.arange(N) ^ a], np.zeros(N, dtype=np.uint8)):
            periods += 1
    # periods = 2^k
    k = periods.bit_length() - 1
    return n - k


def make_vars(n: int):
    idx = np.arange(1 << n, dtype=np.int64)
    return [(idx >> i) & 1 for i in range(n)]


def test_n5_orbits():
    print("=== TEST 1: All 2 nonzero GL(5,2) orbits in RM(3,5)/RM(2,5) (1-cut-to-deg2 depends only on deg-3 part) ===")
    # In Lambda^3(F_2^5) ~= Lambda^2(F_2^5), there are exactly 2 nonzero GL(5,2) orbits:
    # 1. x0*x1*x2 (dual to rank-2 2-form; 1-cuttable by x0 = 0)
    # 2. x0*(x1*x2 + x3*x4) (dual to rank-4 2-form; 1-cuttable by x0 = 0)
    # Since deg(f|_H) <= 2 depends only on the homogeneous degree-3 part of f, every cubic on N=5 is 1-cuttable.
    y = make_vars(5)
    c1 = (y[0] & y[1] & y[2]).astype(np.uint8)
    c2 = (y[0] & ((y[1] & y[2]) ^ (y[3] & y[4]))).astype(np.uint8)
    ok1 = has_1cut_to_deg2(c1, 5)
    ok2 = has_1cut_to_deg2(c2, 5)
    assert ok1 and ok2
    print(f"  N=5 nonzero orbits 1-cuttable: c1={ok1}, c2={ok2} (PASS)")


def test_n6_orbits():
    print("\n=== TEST 2: All 5 nonzero GL(6,2) cubic orbits in RM(3,6)/RM(2,6) + f1 (exact min coset weight) ===")
    # The 5 nonzero GL(6,2) orbits in RM(3,6)/RM(2,6) (Hou / Hora Table 1):
    #   O1: 012                          (min coset weight 8,  1-cuttable)
    #   O2: 012 + 034                    (min coset weight 12, 1-cuttable)
    #   O3: 012 + 345                    (min coset weight 14, NOT 1-cuttable)
    #   O4: 012 + 034 + 135              (min coset weight 16, NOT 1-cuttable; f1 lies in this orbit)
    #   O5: 012 + 123 + 234 + 135 + 045  (min coset weight 18, NOT 1-cuttable; Hora Table 1)
    # Note: for any fixed f_3 + Q, min weight over all affine L+c is 2^5 - (1/2) max |WHT(f_3+Q)|.
    y = make_vars(6)
    orbits = [
        ("O1: 012", y[0] & y[1] & y[2], True, 8),
        ("O2: 012+034", (y[0] & y[1] & y[2]) ^ (y[0] & y[3] & y[4]), True, 12),
        ("O3: 012+345", (y[0] & y[1] & y[2]) ^ (y[3] & y[4] & y[5]), False, 14),
        ("O4: 012+034+135", (y[0] & y[1] & y[2]) ^ (y[0] & y[3] & y[4]) ^ (y[1] & y[3] & y[5]), False, 16),
        ("O5: 012+123+234+135+045",
         (y[0] & y[1] & y[2]) ^ (y[1] & y[2] & y[3]) ^ (y[2] & y[3] & y[4]) ^ (y[1] & y[3] & y[5]) ^ (y[0] & y[4] & y[5]),
         False, 18),
        ("f1=(01+2)(03+15+4)", ((y[0] & y[1]) ^ y[2]) & ((y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4]), False, 16),
    ]
    # All 15 quadratic monomials on 6 vars -> 2^15 = 32768 quadratics!
    # For each orbit, we can EXACTLY check ALL 32,768 quadratics x ALL 128 affines (using FWHT = 0.05s!!)!
    N = 64
    idx = np.arange(N, dtype=np.int64)
    quads = [((idx & m) == m).astype(np.uint8) for m in range(N) if m.bit_count() == 2]
    assert len(quads) == 15

    # Precompute all 2^15 quadratic truth tables using Gray code / batching (32768 x 64)
    Q_all = np.zeros((1 << 15, N), dtype=np.uint8)
    for b in range(15):
        step = 1 << b
        Q_all[step:2*step] = Q_all[:step] ^ quads[b]

    def fwht_batch(sign_mat: np.ndarray) -> np.ndarray:
        """Fast Walsh-Hadamard transform along last axis (length 64)."""
        a = sign_mat.astype(np.int32).copy()
        for bit in range(6):
            step = 1 << bit
            a = a.reshape(a.shape[0], -1, 2 * step)
            u = a[:, :, :step].copy()
            v = a[:, :, step:].copy()
            a[:, :, :step] = u + v
            a[:, :, step:] = u - v
        return a.reshape(sign_mat.shape[0], N)

    for name, f3, exp_1cut, exp_min_wt in orbits:
        f3 = f3.astype(np.uint8)
        one_cut = has_1cut_to_deg2(f3, 6)
        # All 32768 shifts f3 ^ Q
        F_mat = Q_all ^ f3[None, :]
        signs = 1 - 2 * F_mat.astype(np.int32)
        W = fwht_batch(signs)
        max_abs_w = int(np.max(np.abs(W)))
        min_wt = (64 - max_abs_w) // 2
        assert one_cut == exp_1cut, f"{name}: 1cut={one_cut} != {exp_1cut}"
        assert min_wt == exp_min_wt, f"{name}: min_wt={min_wt} != {exp_min_wt}"
        # Count how many (Q, aff) have wt <= 16 (i.e. |W| >= 32)
        count_le16 = int(np.sum(np.abs(W) >= 32))
        print(f"  [{name:24s}] 1cut={str(one_cut):5s}, EXACT min_wt(coset)={min_wt:2d} (<=16? {min_wt<=16}), #with wt<=16 = {count_le16}")


def test_n7_n8_low_weight():
    print("\n=== TEST 3: Probe explicit N = 7 and N = 8 cubic candidates for wt <= 2^{n-2} ===")
    # Probe 9 explicit N = 7 candidates and 4 explicit N = 8 candidates across all
    # single-quadratic shifts plus 300 random quadratic shifts (with exact affine FWHT).
    for n in [7, 8]:
        y = make_vars(n)
        N = 1 << n
        target_wt = 1 << (n - 2)
        candidates = []
        if n == 7:
            # 1. y0*y1*y2 + y3*y4*y5 + y0*y3*y6
            candidates.append(("012+345+036", (y[0]&y[1]&y[2]) ^ (y[3]&y[4]&y[5]) ^ (y[0]&y[3]&y[6])))
            # 2. 012 + 034 + 135 + 246
            candidates.append(("012+034+135+246", (y[0]&y[1]&y[2]) ^ (y[0]&y[3]&y[4]) ^ (y[1]&y[3]&y[5]) ^ (y[2]&y[4]&y[6])))
            # 3. 012 + 345 + 016? That's 01(2+6)+345 -> only 6 vars!
            # 4. f1 + y6*y0 (still 7 vars!)
            candidates.append(("f1 + y6*y0", (((y[0]&y[1])^y[2]) & ((y[0]&y[3])^(y[1]&y[5])^y[4])) ^ (y[6]&y[0])))
            # 5. f1 + y6*y2
            candidates.append(("f1 + y6*y2", (((y[0]&y[1])^y[2]) & ((y[0]&y[3])^(y[1]&y[5])^y[4])) ^ (y[6]&y[2])))
            # 6. 012 + 345 + 06*(1+3) = 012+345+016+036
            candidates.append(("012+345+016+036", (y[0]&y[1]&y[2]) ^ (y[3]&y[4]&y[5]) ^ (y[0]&y[1]&y[6]) ^ (y[0]&y[3]&y[6])))
            # 7. Product of two deg<=2? Already know deg<=3 forces <=6 vars or 1-cut!
            # 8. (01 + 23 + 45) * 6 -> 1-cuttable!
            # 9. 012 + 234 + 456
            candidates.append(("012+234+456", (y[0]&y[1]&y[2]) ^ (y[2]&y[3]&y[4]) ^ (y[4]&y[5]&y[6])))
            # 10. 012 + 034 + 156 + 235
            candidates.append(("012+034+156+235", (y[0]&y[1]&y[2]) ^ (y[0]&y[3]&y[4]) ^ (y[1]&y[5]&y[6]) ^ (y[2]&y[3]&y[5])))
            # 11. Wait: check (01+2)(03+15+4) + (01+2)(06) = (01+2)(0(3+6)+15+4) -> 6 vars!
            # 12. Check y0*(y1y2 + y3y4) + y1*y5*y6
            candidates.append(("0(12+34)+156", (y[0]&((y[1]&y[2])^(y[3]&y[4]))) ^ (y[1]&y[5]&y[6])))
            # 13. Check y0*y1*y2 + y0*y3*y4 + y1*y3*y5 + y2*y4*y6 + y0*y5*y6
            candidates.append(("5-term 7-var", (y[0]&y[1]&y[2]) ^ (y[0]&y[3]&y[4]) ^ (y[1]&y[3]&y[5]) ^ (y[2]&y[4]&y[6]) ^ (y[0]&y[5]&y[6])))
        elif n == 8:
            candidates.append(("012+345+036+147", (y[0]&y[1]&y[2]) ^ (y[3]&y[4]&y[5]) ^ (y[0]&y[3]&y[6]) ^ (y[1]&y[4]&y[7])))
            candidates.append(("0(12+34)+567", (y[0]&((y[1]&y[2])^(y[3]&y[4]))) ^ (y[5]&y[6]&y[7])))
            candidates.append(("012+234+456+670", (y[0]&y[1]&y[2]) ^ (y[2]&y[3]&y[4]) ^ (y[4]&y[5]&y[6]) ^ (y[6]&y[7]&y[0])))
            candidates.append(("012+345+670+673", (y[0]&y[1]&y[2]) ^ (y[3]&y[4]&y[5]) ^ (y[6]&y[7]&(y[0]^y[3]))))

        # For each candidate, compute minimum weight over ALL affine shifts (via FWHT)
        # across zero shift, all single-quadratic shifts, and 300 random quadratic shifts.
        rng = np.random.default_rng(1234)
        idx = np.arange(N, dtype=np.int64)
        quads = [((idx & m) == m).astype(np.uint8) for m in range(N) if m.bit_count() == 2]

        def fwht_1d(arr):
            a = arr.astype(np.int32).copy()
            for bit in range(n):
                step = 1 << bit
                a = a.reshape(-1, 2 * step)
                u = a[:, :step].copy()
                v = a[:, step:].copy()
                a[:, :step] = u + v
                a[:, step:] = u - v
            return a.reshape(-1)

        print(f"  -- n={n} (quarter weight = {target_wt}) --")
        for name, f in candidates:
            f = f.astype(np.uint8)
            min_wt = N
            best_f = None
            # Check f itself + all single-quad shifts + 300 random quad shifts
            shifts = [np.zeros(N, dtype=np.uint8)] + quads
            for _ in range(300):
                mask = rng.integers(0, 2, size=len(quads))
                q = np.zeros(N, dtype=np.uint8)
                for j in np.flatnonzero(mask):
                    q ^= quads[j]
                shifts.append(q)
            for q in shifts:
                fq = f ^ q
                W = fwht_1d(1 - 2 * fq.astype(np.int32))
                j_max = int(np.argmax(np.abs(W)))
                wt = (N - abs(int(W[j_max]))) // 2
                if wt < min_wt:
                    min_wt = wt
                    # reconstruct best_f
                    lin = np.zeros(N, dtype=np.uint8)
                    for b in range(n):
                        if (j_max >> b) & 1:
                            lin ^= y[b].astype(np.uint8)
                    c = 1 if W[j_max] < 0 else 0
                    best_f = fq ^ lin ^ c
            print(f"    [{name:18s}] 1cut={str(has_1cut_to_deg2(f, n)):5s}, min_wt_found={min_wt:3d} (<= {target_wt}? {min_wt <= target_wt}), ess(best)={total_essential_vars(best_f, n)}, rk(best)={shift_polar_rank(best_f, n)}")


if __name__ == "__main__":
    test_n5_orbits()
    test_n6_orbits()
    test_n7_n8_low_weight()
