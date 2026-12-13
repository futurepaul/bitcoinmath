#!/usr/bin/env python3
"""Check codim-1 hyperplanes K of all 12 non-trivial hyperplane orbits H of TruncMul_4!"""
import numpy as np

def gf2_rank(M):
    A = M.copy() & 1
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]: piv = i; break
        if piv == -1: continue
        if piv != r: A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]: A[i] ^= A[r]
        r += 1
    return r

def alt_from_pairs(n, pairs):
    M = np.zeros((n, n), dtype=np.uint8)
    for i, j in pairs: M[i,j] ^= 1; M[j,i] ^= 1
    return M

def restrict_alt(M, L_mask):
    n = M.shape[0]
    p = (L_mask & -L_mask).bit_length() - 1
    cols = [j for j in range(n) if j != p]
    S = np.zeros((n, n - 1), dtype=np.uint8)
    for idx, j in enumerate(cols):
        S[j, idx] = 1
        if (L_mask >> j) & 1: S[p, idx] = 1
    R = (S.T @ M @ S) & 1
    np.fill_diagonal(R, 0)
    return R

trunc4 = [
    alt_from_pairs(8, [(0,4)]),
    alt_from_pairs(8, [(0,5),(1,4)]),
    alt_from_pairs(8, [(0,6),(1,5),(2,4)]),
    alt_from_pairs(8, [(0,7),(1,6),(2,5),(3,4)]),
]

reps = [
    ("a3+b2 (64)", (1<<3)|(1<<6)),
    ("a3+b3 (64)", (1<<3)|(1<<7)),
    ("a3+b1 (32)", (1<<3)|(1<<5)),
    ("a3    (16)", (1<<3)),
    ("a3+b0 (16)", (1<<3)|(1<<4)),
    ("a2+b1 (16)", (1<<2)|(1<<5)),
    ("a2+b2 (16)", (1<<2)|(1<<6)),
    ("a2    ( 8)", (1<<2)),
    ("a2+b0 ( 8)", (1<<2)|(1<<4)),
    ("a1    ( 4)", (1<<1)),
    ("a1+b0 ( 4)", (1<<1)|(1<<4)),
    ("a1+b1 ( 4)", (1<<1)|(1<<5)),
]

# For each orbit H, inspect its 127 hyperplanes K (n=6 vars, 4 outputs)!
# Specifically check for each K:
# 1) dim of restricted outputs
# 2) r2_dim of restricted outputs
# 3) max polar rank of restricted outputs
for lbl, L in reps:
    H_mats = [restrict_alt(M, L) for M in trunc4]
    stats = {}
    low_dim = []
    for K in range(1, 128):
        K_mats = [restrict_alt(M, K) for M in H_mats]
        flat = np.array([M[np.triu_indices(6, 1)] for M in K_mats], dtype=np.uint8)
        d = gf2_rank(flat)
        r2 = []
        maxr = 0
        for mask in range(1, 16):
            M = np.zeros((6, 6), dtype=np.uint8)
            for k in range(4):
                if (mask >> k) & 1: M ^= K_mats[k]
            rk = gf2_rank(M)
            if rk > maxr: maxr = rk
            if rk == 2: r2.append(M[np.triu_indices(6, 1)])
        r2d = gf2_rank(np.array(r2, dtype=np.uint8)) if r2 else 0
        key = (d, r2d, maxr)
        stats[key] = stats.get(key, 0) + 1
        if d < 4: low_dim.append((K, d, r2d, maxr))
    print(f"{lbl}: {dict(sorted(stats.items()))}  (dim<4 count={len(low_dim)})")
