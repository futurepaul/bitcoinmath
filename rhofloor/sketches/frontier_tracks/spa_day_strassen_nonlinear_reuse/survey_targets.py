#!/usr/bin/env python3
"""Survey algebraic invariants (polar-rank spectra, derivative spectra, trivial bounds)
for small natural algebraic maps over F_2."""

import numpy as np
from itertools import product

def gf2_rank(M):
    """Rank of a binary matrix M (numpy uint8 array)."""
    A = M.copy() & 1
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = -1
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot == -1:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return r

def alt_matrix_from_pairs(n, pairs):
    """Build n x n skew-symmetric (zero-diag symmetric over F_2) matrix from list of (i,j) pairs."""
    M = np.zeros((n, n), dtype=np.uint8)
    for i, j in pairs:
        if i != j:
            M[i, j] ^= 1
            M[j, i] ^= 1
    return M

def analyze_quadratic_map(name, n, mats):
    """Analyze a vector of quadratic forms given by n x n alternating matrices."""
    m = len(mats)
    # Dimension of span of mats in Alt_n(F_2)
    flat = np.array([M[np.triu_indices(n, 1)] for M in mats], dtype=np.uint8)
    dim_out = gf2_rank(flat)
    print(f"=== {name} (n={n} inputs, m={m} outputs, dim_mod_aff={dim_out}) ===")
    if m <= 12:
        hist = {}
        distinct_mats = {}
        for mask in range(1, 1 << m):
            M = np.zeros((n, n), dtype=np.uint8)
            for k in range(m):
                if (mask >> k) & 1:
                    M ^= mats[k]
            r = gf2_rank(M)
            hist[r] = hist.get(r, 0) + 1
            key = M.tobytes()
            if key not in distinct_mats:
                distinct_mats[key] = r
        distinct_hist = {}
        for r in distinct_mats.values():
            if r > 0:
                distinct_hist[r] = distinct_hist.get(r, 0) + 1
        print(f"  Polar-rank spectrum (coeff vectors):    {dict(sorted(hist.items()))}")
        if dim_out < m:
            print(f"  Polar-rank spectrum (distinct nonzero): {dict(sorted(distinct_hist.items()))}")
        max_r = max(hist.keys())
        min_r = min(k for k in hist.keys() if k > 0)
        # Note: Mirwald-Schnorr basic lower bound: MC >= dim_out, and MC >= max_r // 2 + ?
        # Actually polar-rank compression: for any subspace of dimension d where every nonzero element has rank >= 2t,
        # we can also check hyperplane restriction!
        print(f"  Min nonzero polar rank = {min_r} (min single-comb MC = {min_r//2}), Max polar rank = {max_r} (max single-comb MC = {max_r//2})")
    return dim_out

# 1. Cross_3: u x v on (u0,u1,u2,v0,v1,v2)
cross3 = [
    alt_matrix_from_pairs(6, [(1, 5), (2, 4)]), # u1 v2 + u2 v1
    alt_matrix_from_pairs(6, [(2, 3), (0, 5)]), # u2 v0 + u0 v2
    alt_matrix_from_pairs(6, [(0, 4), (1, 3)]), # u0 v1 + u1 v0
]
analyze_quadratic_map("Cross_3 (u x v)", 6, cross3)

# 2. TruncMul_3: F_2[t]/(t^3)
trunc3 = [
    alt_matrix_from_pairs(6, [(0, 3)]),
    alt_matrix_from_pairs(6, [(0, 4), (1, 3)]),
    alt_matrix_from_pairs(6, [(0, 5), (1, 4), (2, 3)]),
]
analyze_quadratic_map("TruncMul_3 (F2[t]/t^3)", 6, trunc3)

# 3. TruncMul_4 = CycMul_4: F_2[t]/(t^4)
trunc4 = [
    alt_matrix_from_pairs(8, [(0, 4)]),
    alt_matrix_from_pairs(8, [(0, 5), (1, 4)]),
    alt_matrix_from_pairs(8, [(0, 6), (1, 5), (2, 4)]),
    alt_matrix_from_pairs(8, [(0, 7), (1, 6), (2, 5), (3, 4)]),
]
analyze_quadratic_map("TruncMul_4 (= CycMul_4 = F2[t]/t^4)", 8, trunc4)

# 4. F2MM_2: 2x2 matmul
f2mm2 = []
for i in range(2):
    for j in range(2):
        pairs = [(2*i + r, 4 + 2*r + j) for r in range(2)]
        f2mm2.append(alt_matrix_from_pairs(8, pairs))
analyze_quadratic_map("F2MM_2 (<2,2,2>)", 8, f2mm2)

# 5. F2MM_{2,2,3}: 2x2 by 2x3
f2mm223 = []
for i in range(2):
    for j in range(3):
        pairs = [(2*i + r, 4 + 3*r + j) for r in range(2)]
        f2mm223.append(alt_matrix_from_pairs(10, pairs))
analyze_quadratic_map("F2MM_{2,2,3} (<2,2,3>)", 10, f2mm223)

# 6. F2MM_{2,3,2}: 2x3 by 3x2
f2mm232 = []
for i in range(2):
    for j in range(2):
        pairs = [(3*i + r, 6 + 2*r + j) for r in range(3)]
        f2mm232.append(alt_matrix_from_pairs(12, pairs))
analyze_quadratic_map("F2MM_{2,3,2} (<2,3,2>)", 12, f2mm232)

# 7. Sq_3: 3x3 matrix squaring A^2
sq3 = []
for i in range(3):
    for j in range(3):
        pairs = [(3*i + k, 3*k + j) for k in range(3) if (3*i + k) != (3*k + j)]
        sq3.append(alt_matrix_from_pairs(9, pairs))
analyze_quadratic_map("Sq_3 (3x3 A^2)", 9, sq3)

# 8. Adj_3: all nine 2x2 minors of 3x3 matrix A
adj3 = []
for i in range(3):
    rows = [r for r in range(3) if r != i]
    for j in range(3):
        cols = [c for c in range(3) if c != j]
        pairs = [(3*rows[0]+cols[0], 3*rows[1]+cols[1]),
                 (3*rows[0]+cols[1], 3*rows[1]+cols[0])]
        adj3.append(alt_matrix_from_pairs(9, pairs))
analyze_quadratic_map("Adj_3 (3x3 adjugate / 2x2 minors)", 9, adj3)

# 9. GF(16): F_2[t]/(t^4 + t + 1)
gf16_pairs = [
    [(0,4), (1,7), (2,6), (3,5)],
    [(0,5), (1,4), (1,7), (2,6), (2,7), (3,5), (3,6)],
    [(0,6), (1,5), (2,4), (2,7), (3,6), (3,7)],
    [(0,7), (1,6), (2,5), (3,4), (3,7)],
]
gf16 = [alt_matrix_from_pairs(8, p) for p in gf16_pairs]
analyze_quadratic_map("GF(16) (calibration: known MC=9)", 8, gf16)

# 10. det_3: 3x3 determinant over F_2 (degree 3!)
print("=== det_3 (3x3 determinant = permanent over F_2, n=9, m=1, deg=3) ===")
# Truth table of det_3 on 512 inputs
tt = np.zeros(512, dtype=np.uint8)
for x in range(512):
    a = [(x >> i) & 1 for i in range(9)]
    det = (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
           a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
           a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1
    tt[x] = det
print(f"  Weight of det_3 = {tt.sum()} / 512 (|GL(3, F_2)| = 168!)")
# Derivative polar-rank spectrum of D_h(det_3) for all 511 nonzero h in M_3(F_2)!
deriv_hist = {}
for h in range(1, 512):
    # D_h(det_3)(x) = tt[x ^ h] ^ tt[x] is quadratic!
    # Its alternating matrix M[i,j] = D_{e_i} D_{e_j} D_h (det_3)(0)
    M = np.zeros((9, 9), dtype=np.uint8)
    for i in range(9):
        for j in range(i+1, 9):
            v = tt[0] ^ tt[h] ^ tt[1<<i] ^ tt[h^(1<<i)] ^ tt[1<<j] ^ tt[h^(1<<j)] ^ tt[(1<<i)|(1<<j)] ^ tt[h ^ (1<<i) ^ (1<<j)]
            if v:
                M[i, j] = M[j, i] = 1
    r = gf2_rank(M)
    # Also compute rank of h as a 3x3 matrix
    Hmat = np.array([[(h >> (3*r0+c0)) & 1 for c0 in range(3)] for r0 in range(3)], dtype=np.uint8)
    rh = gf2_rank(Hmat)
    key = (rh, r)
    deriv_hist[key] = deriv_hist.get(key, 0) + 1
print(f"  (rank(H), polar_rank(D_H det_3)) distribution: {dict(sorted(deriv_hist.items()))}")
