#!/usr/bin/env python3
"""Compute hyperplane orbits of TruncMul_4 under Aut(F2[t]/(t^4)) and check restricted polar spectra + qMC."""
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

# Build Aut(TruncMul_4) acting on 8-bit dual vectors L (linear forms on a0,a1,a2,a3,b0,b1,b2,b3):
# Generators:
# 1. Multiply A by u = 1 + u1 t + u2 t^2 + u3 t^3 (lower triangular Toeplitz on a0..a3)
# 2. Multiply B by v = 1 + v1 t + v2 t^2 + v3 t^3
# 3. Swap A <-> B
# 4. Ring aut t -> t + t^2 (a0 + a1(t+t^2) + a2(t^2+t^4) + a3(t^3+...)) -> a0, a1, a2+a1, a3+a2? Wait: (t+t^2)^2=t^2+t^4=t^2, (t+t^2)^3=t^3!
#    So t -> t + t^2 sends: c0->c0, c1->c1, c2->c2+c1, c3->c3! Wait: check (t+t^2)^3 = t^3 + t^4 + t^5 + t^6 = t^3 mod t^4!
# 5. Ring aut t -> t + t^3: sends c0->c0, c1->c1, c2->c2, c3->c3+c1!

def mul_mat(u):
    # matrix of multiplication by u[0]+u[1]t+u[2]t^2+u[3]t^3 on F2^4
    M = np.zeros((4, 4), dtype=np.uint8)
    for j in range(4):
        for i in range(4 - j):
            M[i + j, j] ^= u[i]
    return M

gens = []
# A-units
for u1 in (0,1):
    for u2 in (0,1):
        for u3 in (0,1):
            if u1==u2==u3==0: continue
            G = np.eye(8, dtype=np.uint8)
            G[:4, :4] = mul_mat([1, u1, u2, u3])
            gens.append(G)
# B-units
for u1 in (0,1):
    for u2 in (0,1):
        for u3 in (0,1):
            if u1==u2==u3==0: continue
            G = np.eye(8, dtype=np.uint8)
            G[4:, 4:] = mul_mat([1, u1, u2, u3])
            gens.append(G)
# Swap A <-> B
S = np.zeros((8, 8), dtype=np.uint8)
S[:4, 4:] = np.eye(4, dtype=np.uint8)
S[4:, :4] = np.eye(4, dtype=np.uint8)
gens.append(S)
# t -> t + t^2 (simultaneously on A and B!)
R2 = np.eye(4, dtype=np.uint8); R2[2, 1] = 1
G2 = np.zeros((8, 8), dtype=np.uint8); G2[:4,:4] = R2; G2[4:,4:] = R2
gens.append(G2)
# t -> t + t^3
R3 = np.eye(4, dtype=np.uint8); R3[3, 1] = 1
G3 = np.zeros((8, 8), dtype=np.uint8); G3[:4,:4] = R3; G3[4:,4:] = R3
gens.append(G3)

# Action on dual vectors L (row vectors): L -> L @ G
# Find orbits of 1..255!
parent = list(range(256))
def find(x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x
def union(x, y):
    rx, ry = find(x), find(y)
    if rx != ry: parent[max(rx, ry)] = min(rx, ry)

for L in range(1, 256):
    v = np.array([(L >> i) & 1 for i in range(8)], dtype=np.uint8)
    for G in gens:
        w = (v @ G) & 1
        L2 = sum(int(w[i]) << i for i in range(8))
        union(L, L2)

orbits = {}
for L in range(1, 256):
    r = find(L)
    orbits.setdefault(r, []).append(L)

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

names = ['a0','a1','a2','a3','b0','b1','b2','b3']
print(f"Total hyperplane orbits of TruncMul_4: {len(orbits)}")
for rep, members in sorted(orbits.items(), key=lambda kv: -len(kv[1])):
    rmats = [restrict_alt(M, rep) for M in trunc4]
    hist = {}
    for mask in range(1, 16):
        M = np.zeros((7, 7), dtype=np.uint8)
        for k in range(4):
            if (mask >> k) & 1: M ^= rmats[k]
        r = gf2_rank(M)
        hist[r] = hist.get(r, 0) + 1
    lbl = '+'.join(names[i] for i in range(8) if (rep >> i) & 1)
    print(f"  orbit size {len(members):3d} | rep {lbl:15s} | restricted polar-rank spectrum: {dict(sorted(hist.items()))}")
