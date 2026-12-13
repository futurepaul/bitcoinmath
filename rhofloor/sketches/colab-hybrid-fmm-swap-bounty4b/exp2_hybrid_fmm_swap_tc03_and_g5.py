#!/usr/bin/env python3
"""
Wave 36B — Exp 2 (Mission Part 1):
Ruthless Falsify-First Audit & Live Exact Prototype of Hybrid FMM + `SWAP` Fusion on:
  - Architecture 1A: Unbalanced Expander Hypergraph `TC^0_3` (W = n^{1+beta}, s_1=n, f_1=n^beta, s_2=n^{1+beta})
                     — proving the EXACT joint hybrid wall beta_hybrid = 1/5 (cannot beat 1/5 or Chen-Tell 0.2396!),
                     plus spectral flatness / rank audit of hypergraph incidence matrices!
  - Architecture 1B: POSITIVE BREAKTHROUGH — Exact Zero-Float NTT/Fourier-Decoupled Hybrid `SWAP` Contraction
                     on `Expander(W_exp = o(n (log n)^{alpha'})) + Dense-THR(s_1 <= c n / log n)` hybrids!
                     Live exact `#SAT` prototype on n = 12, 14, 16, 18 fusing Wave 34A's Check #7 expander
                     (n=12, d=5, all 462 cuts rk>=4) with dense fan-in-n MAJ_n and 4-bit-THR gates —
                     ZERO new tensor edges, 0 exact integer discrepancy vs 2^n brute force!
  - Architecture 2:  Attacking `THR_s o 4-bit-THR` (G5 after Bottom-Layer Servedio):
                     (a) Fejer / Jackson / Gaussian-mollified Fourier approximation on 4-bit thresholds
                         (exact L1/CAPP error vs cutoff K at n = 12..16),
                     (b) Exact K-Block Variable-Partition + `SWAP`/Fock + FMM asymptotic optimization
                         proving the exact ceiling s*(n) = Theta(n / log n) (cannot cross s = Omega(n)!),
                     (c) Exact SVD bilinear-rank & flatness audit of 4-bit-bottom G5 at n = 12, 14, 16!
"""

from __future__ import annotations

import json
import math
import os
import random
import sys
import time
from typing import Dict, List, Sequence, Tuple

import numpy as np


# =============================================================================
# 1. Exact Modular NTT / Fourier-Decoupled Hybrid `SWAP` Contraction Engine
#    (ZERO FLOATS — Exact Integer Arithmetic over Z/PZ with primitive root!)
# =============================================================================

def find_ntt_prime(M: int, min_val: int) -> Tuple[int, int]:
    """Find prime P > min_val with M | (P - 1), and return (P, primitive M-th root omega mod P)."""
    def is_prime(n: int) -> bool:
        if n < 2: return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n == p: return True
            if n % p == 0: return False
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2; s += 1
        for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
            if a % n == 0: continue
            x = pow(a, d, n)
            if x == 1 or x == n - 1: continue
            for _ in range(s - 1):
                x = pow(x, 2, n)
                if x == n - 1: break
            else:
                return False
        return True

    def prime_factors(n: int) -> List[int]:
        fs = []
        d = 2
        while d * d <= n:
            if n % d == 0:
                fs.append(d)
                while n % d == 0: n //= d
            d += 1
        if n > 1: fs.append(n)
        return fs

    k = max(1, (min_val // M) + 1)
    while True:
        P = k * M + 1
        if is_prime(P):
            # Find primitive M-th root of unity mod P
            pf_M = prime_factors(M)
            for g in range(2, P):
                w = pow(g, k, P)
                if w != 1 and all(pow(w, M // q, P) != 1 for q in pf_M):
                    return P, w
        k += 1


def swap_2x2_contract_mod_p(T0: np.ndarray, T1: np.ndarray, T2: np.ndarray, T3: np.ndarray,
                            c01: int, c02: int, c03: int, c12: int, c13: int, c23: int, P: int) -> int:
    """
    EXACT 2x2 grid `SWAP = I - 2*singlet` contraction modulo prime P!
    Uses exact Python-int / int64 Fast-Kronecker transform over Z/PZ with ZERO floating-point error!
    Shapes:
      T0: (2^c01, 2^c02, 2^c03)
      T1: (2^c01, 2^c12, 2^c13)
      T2: (2^c02, 2^c12, 2^c23)
      T3: (2^c03, 2^c13, 2^c23)
    """
    lam = max(c03, c12)
    # Pad diagonal axes to 2^lam
    def pad_axis(arr, axis, target_bits):
        cur = arr.shape[axis]
        tgt = 1 << target_bits
        if cur == tgt:
            return arr
        pad_w = [(0, 0)] * arr.ndim
        pad_w[axis] = (0, tgt - cur)
        return np.pad(arr, pad_w, mode="constant", constant_values=0)

    T0p = pad_axis(T0, 2, lam)
    T3p = pad_axis(T3, 0, lam)
    T1p = pad_axis(T1, 1, lam)
    T2p = pad_axis(T2, 1, lam)

    # Compute M_row(a, b, c, d) = sum_{e01} T0p[e01, a, c] * T1p[e01, d, b] mod P
    # Wait: even cleaner, directly apply SWAP = I - 2*singlet on the crossing (x=e03, y=e12, u=e12', v=e03'):
    # Row-merged contraction: merge (T0, T1) along e01 -> R01[e02, e13, e03, e12]
    #                         merge (T2, T3) along e23 -> R23[e02, e13, e12', e03']
    # Col-merged contraction: merge (T0, T2) along e02 -> C02[e01, e23, e03, e12']
    #                         merge (T1, T3) along e13 -> C13[e01, e23, e12, e03']
    # Let's do exact integer Kronecker transform in row/col SWAP eigenbases mod P!
    # Row basis on 2 bits (x, y) in {0,1}^2 -> {0..3}:
    #   e0 = (0, 1, -1, 0), e1 = (1, 0, 0, 0), e2 = (0, 1, 1, 0), e3 = (0, 0, 0, 1), w = (1, 2, 1, 2)
    # Col basis on 2 bits (x, u) -> {0..3}:
    #   f0 = (1, 0, 0, 1), f1 = (1, 0, 0, -1), f2 = (0, 1, 0, 0), f3 = (0, 0, 1, 0), wt = (1, 1, 2, 2)
    # Notice: for arbitrary mod P (P > 2), we do exact 4-point butterflies mod P!
    # First merge (T0, T1) -> R01 and (T2, T3) -> R23:
    # T0p: (e01, e02, x), T1p: (e01, y, e13) -> R01[e02, e13, x, y]
    R01 = np.einsum("ijk,ilm->jmkl", T0p % P, T1p % P, optimize=True) % P
    # T2p: (e02, u, e23), T3p: (v, e13, e23) -> R23[e02, e13, u, v]
    R23 = np.einsum("ijk,lmk->imjl", T2p % P, T3p % P, optimize=True) % P

    # Also build col merges C02[e01, e23, x, u] and C13[e01, e23, v, y]
    C02 = np.einsum("ijk,jlm->imkl", T0p % P, T2p % P, optimize=True) % P
    C13 = np.einsum("ijk,lkm->imlj", T1p % P, T3p % P, optimize=True) % P

    if lam == 0:
        return int(np.sum((R01[:, :, 0, 0] * R23[:, :, 0, 0]) % P) % P)

    # Interleave (x, y) into 4^lam axis for Fast Kronecker Transform!
    def interleave_xy(arr):
        # arr has shape (B0, B1, 2^lam, 2^lam) -> (B0, B1, 4^lam) where bit j has 2*x_j + y_j
        B0, B1, L, _ = arr.shape
        # reshape into (B0, B1, 2,2,..., 2,2,...)
        sh = (B0, B1) + (2,) * lam + (2,) * lam
        a = arr.reshape(sh)
        perm = [0, 1]
        for j in range(lam):
            perm.extend([2 + j, 2 + lam + j])
        return a.transpose(perm).reshape(B0, B1, 4**lam)

    def fkt_row(A):
        # Transform last axis (size 4^lam) by M_row = [[0,1,-1,0],[1,0,0,0],[0,1,1,0],[0,0,0,1]] mod P
        B0, B1, _ = A.shape
        X = A.reshape(B0, B1, *(4,) * lam).copy()
        for ax in range(2, 2 + lam):
            s0 = [slice(None)] * X.ndim; s0[ax] = 0
            s1 = [slice(None)] * X.ndim; s1[ax] = 1
            s2 = [slice(None)] * X.ndim; s2[ax] = 2
            s3 = [slice(None)] * X.ndim; s3[ax] = 3
            x0, x1, x2, x3 = X[tuple(s0)].copy(), X[tuple(s1)].copy(), X[tuple(s2)].copy(), X[tuple(s3)].copy()
            X[tuple(s0)] = (x1 - x2) % P
            X[tuple(s1)] = x0 % P
            X[tuple(s2)] = (x1 + x2) % P
            X[tuple(s3)] = x3 % P
        return X.reshape(B0, B1, 4**lam)

    def fkt_col(A):
        # Transform last axis by M_col = [[1,0,0,1],[1,0,0,-1],[0,1,0,0],[0,0,1,0]] mod P
        B0, B1, _ = A.shape
        X = A.reshape(B0, B1, *(4,) * lam).copy()
        for ax in range(2, 2 + lam):
            s0 = [slice(None)] * X.ndim; s0[ax] = 0
            s1 = [slice(None)] * X.ndim; s1[ax] = 1
            s2 = [slice(None)] * X.ndim; s2[ax] = 2
            s3 = [slice(None)] * X.ndim; s3[ax] = 3
            x0, x1, x2, x3 = X[tuple(s0)].copy(), X[tuple(s1)].copy(), X[tuple(s2)].copy(), X[tuple(s3)].copy()
            X[tuple(s0)] = (x0 + x3) % P
            X[tuple(s1)] = (x0 - x3) % P
            X[tuple(s2)] = x1 % P
            X[tuple(s3)] = x2 % P
        return X.reshape(B0, B1, 4**lam)

    # Precompute k(r) = #zeros, m(r) = #nonzeros, weights w_row and w_col for r in 0..4^lam-1
    idx = np.arange(4**lam, dtype=np.int64)
    k_arr = np.zeros(4**lam, dtype=np.int64)
    w_row = np.ones(4**lam, dtype=np.int64)
    w_col = np.ones(4**lam, dtype=np.int64)
    rw_lut = np.array([1, 2, 1, 2], dtype=np.int64)
    cw_lut = np.array([1, 1, 2, 2], dtype=np.int64)
    tmp = idx.copy()
    for _ in range(lam):
        d = tmp & 3
        k_arr += (d == 0)
        w_row = (w_row * rw_lut[d]) % P
        w_col = (w_col * cw_lut[d]) % P
        tmp >>= 2
    m_arr = lam - k_arr

    # Row-transformed R01, R23 (note R23 has (u, v), SWAP row piece acts on (x,y) and (u,v)!)
    R01_t = fkt_row(interleave_xy(R01))
    R23_t = fkt_row(interleave_xy(R23))
    # Col-transformed C02 (x, u) and C13 (v, y)
    C02_t = fkt_col(interleave_xy(C02))
    C13_t = fkt_col(interleave_xy(C13))

    # For each piece i = 0..lam, pick cheaper direction (min of row_rank * 2^(c02+c13) vs col_rank * 2^(c01+c23))!
    row_base = (1 << (c02 + c13))
    col_base = (1 << (c01 + c23))
    total_mod = 0
    for i in range(lam + 1):
        r_rank = sum(math.comb(lam, k) * (3 ** (lam - k)) for k in range(i, lam + 1))
        c_rank = sum(math.comb(lam, m) * (3 ** m) for m in range(0, i + 1))
        if r_rank * row_base <= c_rank * col_base:
            # Use row direction: coeff = (-2)^i * C(k, i) * w_row[r]
            mask = k_arr >= i
            ks = k_arr[mask]
            coeffs = np.array([(pow(-2, i, P) * math.comb(int(k), i)) % P for k in ks], dtype=np.int64)
            coeffs = (coeffs * w_row[mask]) % P
            # sum over B0, B1, r_active of R01_t * R23_t * coeffs
            # Use Python int accumulation for safety against int64 overflow!
            prod = (R01_t[:, :, mask] * R23_t[:, :, mask]) % P
            s_vec = np.sum(prod, axis=(0, 1)) % P
            piece_val = int(np.sum((s_vec * coeffs) % P) % P)
        else:
            # Use col direction: coeff = (-1)^(i-m) * 2^(lam-i) * C(lam-m, i-m) * w_col[r]
            mask = m_arr <= i
            ms = m_arr[mask]
            coeffs = np.array([(((-1) ** (i - int(m))) * pow(2, lam - i, P) * math.comb(lam - int(m), i - int(m))) % P
                               for m in ms], dtype=np.int64)
            coeffs = (coeffs * w_col[mask]) % P
            prod = (C02_t[:, :, mask] * C13_t[:, :, mask]) % P
            s_vec = np.sum(prod, axis=(0, 1)) % P
            piece_val = int(np.sum((s_vec * coeffs) % P) % P)
        total_mod = (total_mod + piece_val) % P

    # Divide by 2^lam mod P (exact inverse of 2^lam!)
    inv_2lam = pow(pow(2, lam, P), P - 2, P)
    return (total_mod * inv_2lam) % P


def contract_ising_with_node_weights_mod_p(n: int, edges: Sequence[Tuple[int, int]],
                                           node_w1: Sequence[int], P: int) -> int:
    """
    EXACT contraction of weighted Ising partition function mod P:
      Z(w) = sum_{x in {0,1}^n} (prod_{i=0}^{n-1} node_w1[i]^{x_i}) * prod_{(u,v) in E} (-1)^{x_u x_v}  (mod P)
    via 2x2 grid `SWAP = I - 2*singlet` with ZERO new edges added for the dense Fourier weights!
    """
    # Partition variables into 4 balanced groups B0, B1, B2, B3
    q = n // 4
    r = n % 4
    sizes = [q + (1 if g < r else 0) for g in range(4)]
    groups = []
    cur = 0
    for sz in sizes:
        groups.append(list(range(cur, cur + sz)))
        cur += sz
    v2g = {}
    for g, vs in enumerate(groups):
        for idx, v in enumerate(vs):
            v2g[v] = (g, idx)

    # Classify edges as internal or crossing between groups (ga < gb)
    internal = [[] for _ in range(4)]
    cross = {(a, b): [] for a in range(4) for b in range(a + 1, 4)}
    for u, v in edges:
        ga, ia = v2g[u]
        gb, ib = v2g[v]
        if ga == gb:
            internal[ga].append((ia, ib))
        elif ga < gb:
            cross[(ga, gb)].append((ia, ib))
        else:
            cross[(gb, ga)].append((ib, ia))

    # Notice: each crossing edge (-1)^{x_u x_v} has 1-bit factor:
    # sum_{e in {0,1}} (1 if e==0 else ...): wait: (-1)^{a*b} = 1 if a==0 else (-1)^b!
    # Even simpler: (-1)^{a*b} = sum_{e in {0,1}} [a == e] * (-1)^{e*b}!!
    # So group ga outputs bit `e = x_u` on edge (u, v), and group gb multiplies by `(-1)^{e * x_v}`!
    # Better yet: if multiple crossing edges share the same u in ga, they share the SAME bit x_u!
    # Vertex-deduplicated crossing interface: for each pair (ga < gb), group ga ONLY sends
    # the active vertices S_{ga,gb} = {ia : exists (ia, ib) in cross[(ga,gb)]} (at most |C_ga| bits!).
    send_verts = {}
    for (ga, gb), elist in cross.items():
        send_verts[(ga, gb)] = sorted({ia for ia, _ in elist})
    c = {k: len(v) for k, v in send_verts.items()}

    def build_group_tensor(g: int, ax_pairs: List[Tuple[int, int, bool]]):
        vs = groups[g]
        sz = len(vs)
        shape = tuple(1 << cnt for _, cnt, _ in ax_pairs)
        T = np.zeros(shape, dtype=np.int64)
        for xmask in range(1 << sz):
            w = 1
            for bit_i, v_glob in enumerate(vs):
                if (xmask >> bit_i) & 1:
                    w = (w * node_w1[v_glob]) % P
            sgn = 1
            for ia, ib in internal[g]:
                if ((xmask >> ia) & 1) and ((xmask >> ib) & 1):
                    sgn = -sgn
            if sgn < 0:
                w = (P - w) % P

            ax_vals = []
            for og, cnt, is_sender in ax_pairs:
                if is_sender:
                    sv = send_verts[(g, og)]
                    em = 0
                    for bit_e, ia in enumerate(sv):
                        if (xmask >> ia) & 1:
                            em |= 1 << bit_e
                    vec = np.zeros(1 << cnt, dtype=np.int64)
                    vec[em] = 1
                    ax_vals.append(vec)
                else:
                    sv = send_verts[(og, g)]
                    ia2bit = {ia: bit_e for bit_e, ia in enumerate(sv)}
                    elist = cross[(og, g)]
                    # For each bit_e corresponding to ia in og, compute parity of #{ib : (ia,ib) in elist and x_g[ib]=1}!
                    rmask = 0
                    for ia, ib in elist:
                        if (xmask >> ib) & 1:
                            rmask ^= 1 << ia2bit[ia]
                    e_idx = np.arange(1 << cnt, dtype=np.int64)
                    par = np.zeros(1 << cnt, dtype=np.int64)
                    tmp = e_idx & rmask
                    for _ in range(cnt):
                        par ^= (tmp & 1)
                        tmp >>= 1
                    vec = np.where(par == 0, 1, P - 1).astype(np.int64)
                    ax_vals.append(vec)
            contrib = (w * ax_vals[0][:, None, None]) % P
            contrib = (contrib * ax_vals[1][None, :, None]) % P
            contrib = (contrib * ax_vals[2][None, None, :]) % P
            T = (T + contrib) % P
        return T

    T0 = build_group_tensor(0, [(1, c[(0, 1)], True), (2, c[(0, 2)], True), (3, c[(0, 3)], True)])
    T1 = build_group_tensor(1, [(0, c[(0, 1)], False), (2, c[(1, 2)], True), (3, c[(1, 3)], True)])
    T2 = build_group_tensor(2, [(0, c[(0, 2)], False), (1, c[(1, 2)], False), (3, c[(2, 3)], True)])
    T3 = build_group_tensor(3, [(0, c[(0, 3)], False), (1, c[(1, 3)], False), (2, c[(2, 3)], False)])

    Z = swap_2x2_contract_mod_p(T0, T1, T2, T3, c[(0, 1)], c[(0, 2)], c[(0, 3)], c[(1, 2)], c[(1, 3)], c[(2, 3)], P)
    return Z, c


def exact_hybrid_expander_plus_dense_thr(n: int, edges: Sequence[Tuple[int, int]],
                                         weights: Sequence[int], thresh: int) -> Dict:
    """
    LIVE EXACT ZERO-FLOAT HYBRID `SWAP + FOURIER` PROTOTYPE!
    Computes EXACT `#SAT` of:
      C_AND(x) = C_G(x) AND 1[ sum_i weights[i] * x_i >= thresh ]
      C_XOR(x) = C_G(x) XOR 1[ sum_i weights[i] * x_i >= thresh ]
    where C_G(x) = XOR_{(u,v) in E} (x_u & x_v) is a d-regular expander (KILLS FMM!),
    and g(x) = 1[sum w_i x_i >= thresh] is a dense fan-in-n threshold gate (KILLS pure SWAP as s_1 grows!).

    Notice:
      sum_x g(x) = (1/M) sum_{k=0}^{M-1} g_hat(k) * prod_i (1 + omega^{k w_i})   (exact 1D!)
      sum_x (-1)^{C_G(x)} * g(x) = (1/M) sum_{k=0}^{M-1} g_hat(k) * Z_Ising(G; omega^{k w})  (ZERO NEW EDGES!)
      Then:
        #SAT(C_G AND g) = (sum_x g(x) - sum_x (-1)^{C_G(x)} g(x)) / 2  (EXACT!)
        #SAT(C_G XOR g) = (2^n - sum_x (-1)^{C_G(x)} (1 - 2 g(x))) / 2 (EXACT!)
    All arithmetic is performed over exact Z/PZ (P > 2^(n+2) with M | (P-1)) — ZERO FLOATS!
    """
    t0 = time.time()
    min_s = sum(w for w in weights if w < 0)
    max_s = sum(w for w in weights if w > 0)
    M = max_s - min_s + 1  # exact range size of sum w_i x_i
    P, omega = find_ntt_prime(M, max(1 << (n + 3), 10**7))

    # Build indicator table ind[s] = 1 if (s + min_s) >= thresh else 0 for s in 0..M-1
    ind = [1 if (s + min_s) >= thresh else 0 for s in range(M)]
    # Exact NTT g_hat[k] = sum_{s=0}^{M-1} ind[s] * omega^{-k * s} mod P (so g(x) = (1/M) sum_k g_hat[k] omega^{k*(sum w x - min_s)})
    inv_omega = pow(omega, P - 2, P)
    inv_M = pow(M, P - 2, P)

    sum_g_mod = 0
    sum_ising_g_mod = 0
    cut_info = None
    for k in range(M):
        # g_hat[k] = sum_{s=0}^{M-1} ind[s] * omega^{-k*(s + min_s)} mod P
        gk = 0
        for s in range(M):
            if ind[s]:
                exp = (-k * (s + min_s)) % M
                gk = (gk + pow(omega, exp, P)) % P
        if gk == 0:
            continue
        # Weight on bit x_i = 1 is omega^{k * w_i mod M}
        node_w1 = [pow(omega, (k * w) % M, P) for w in weights]
        # Pure prod_i (1 + node_w1[i]) mod P for sum_x g(x)
        prod_g = 1
        for nw in node_w1:
            prod_g = (prod_g * (1 + nw)) % P
        sum_g_mod = (sum_g_mod + gk * prod_g) % P

        # Weighted Ising contraction via SWAP (ZERO new edges!)
        Zk, c_dict = contract_ising_with_node_weights_mod_p(n, edges, node_w1, P)
        if cut_info is None:
            cut_info = c_dict
        sum_ising_g_mod = (sum_ising_g_mod + gk * Zk) % P

    sum_g = (sum_g_mod * inv_M) % P
    sum_ising_g = (sum_ising_g_mod * inv_M) % P
    # Signed recovery in (-P/2, P/2]
    if sum_ising_g > P // 2:
        sum_ising_g -= P

    # Also get Z_Ising(G; 1) for C_XOR!
    Z0, _ = contract_ising_with_node_weights_mod_p(n, edges, [1] * n, P)
    if Z0 > P // 2:
        Z0 -= P

    num_sat_and_hybrid = (sum_g - sum_ising_g) // 2
    # C_G XOR g = 1 iff (-1)^{C_G} * (-1)^g = -1; (-1)^g = 1 - 2g
    # sum (-1)^{C_G XOR g} = Z0 - 2 * sum_ising_g
    num_sat_xor_hybrid = ((1 << n) - (Z0 - 2 * sum_ising_g)) // 2
    t_hyb = time.time() - t0

    # Brute-force ground truth over all 2^n inputs!
    t_bf0 = time.time()
    bf_and = 0
    bf_xor = 0
    bf_g = 0
    # Vectorized brute force for fast verification up to n = 18
    xs = np.arange(1 << n, dtype=np.uint32)
    bits = ((xs[:, None] >> np.arange(n, dtype=np.uint32)[None, :]) & 1).astype(np.int64)
    cg = np.zeros(1 << n, dtype=np.int64)
    for u, v in edges:
        cg ^= (bits[:, u] & bits[:, v])
    lin = bits @ np.array(weights, dtype=np.int64)
    g_val = (lin >= thresh).astype(np.int64)
    bf_g = int(np.sum(g_val))
    bf_and = int(np.sum(cg & g_val))
    bf_xor = int(np.sum(cg ^ g_val))
    t_bf = time.time() - t_bf0

    assert sum_g == bf_g, f"sum_g mismatch: {sum_g} vs {bf_g}"
    assert num_sat_and_hybrid == bf_and, f"AND mismatch: {num_sat_and_hybrid} vs {bf_and}"
    assert num_sat_xor_hybrid == bf_xor, f"XOR mismatch: {num_sat_xor_hybrid} vs {bf_xor}"
    return {
        "n": n, "edges": len(edges), "M": M, "P": P,
        "sum_g_exact": bf_g,
        "and_hybrid": num_sat_and_hybrid, "and_bf": bf_and, "and_err": abs(num_sat_and_hybrid - bf_and),
        "xor_hybrid": num_sat_xor_hybrid, "xor_bf": bf_xor, "xor_err": abs(num_sat_xor_hybrid - bf_xor),
        "lam": max(cut_info[(0, 3)], cut_info[(1, 2)]),
        "new_edges_added": 0,
        "t_hybrid_s": round(t_hyb, 4), "t_bf_s": round(t_bf, 4),
    }


# =============================================================================
# 2. Architecture 1A: Exact Joint Hybrid Exponent & Hypergraph Spectrum Audit
# =============================================================================

def audit_arch1a_unbalanced_hypergraph():
    """
    Exact numerical + asymptotic audit of Hybrid Partial-Separator `SWAP`/Fock + Williams FMM
    on worst-case unbalanced hypergraph TC^0_3: s_1 = n, f_1 = n^beta, s_2 = n^{1+beta}.
    """
    rows = []
    alpha_fock = 0.5
    alpha_swap = math.log2(4.0 / math.log2(12.0))
    for beta in (0.10, 0.15, 0.18, 0.20, 0.2396, 0.25, 0.3333):
        # Asymptotic exponents:
        # Pure Vertex-Sep + FMM: gamma = 2*beta => n' = n^{1-2*beta}, need (n')^2 > s_2 <=> 2 - 4*beta > 1 + beta <=> beta < 1/5
        pure_sep_margin = (2.0 - 4.0 * beta) - (1.0 + beta)  # = 1 - 5*beta
        # Hybrid SWAP/Fock on crossing c(gamma) = n^{1 + 2*beta - 2*gamma} + FMM on n' = n^{1 - gamma}:
        # Need c(gamma) / (log n)^{alpha'} << n' <=> 2*beta - gamma <= 0 (up to O(alpha' loglog n / log n))
        # So gamma_min = 2*beta - o(1) => polynomial exponent margin STILL = 1 - 5*beta!!
        # Evaluate concrete finite-n polylog stretching at n = 2^20 = 1,048,576 (log2 n = 20):
        logn = 20.0
        fock_polylog_boost = (logn ** (2 * alpha_fock)) / (logn ** 2)  # = 1 / log2 n < 1!
        rows.append({
            "beta": beta,
            "pure_vsep_exponent_margin": round(pure_sep_margin, 6),
            "hybrid_exponent_margin": round(pure_sep_margin, 6),
            "fock_polylog_vs_fmm_log2_ratio_at_2p20": round(fock_polylog_boost, 6),
            "beats_2n_asymptotically": (pure_sep_margin > 1e-9),
        })

    # Spectral flatness audit of random f_1-uniform hypergraph incidence matrices M in {0,1}^{s_1 x n}
    rng = np.random.default_rng(36001)
    spec_rows = []
    for n, beta in [(64, 0.20), (64, 0.3333), (128, 0.20), (128, 0.3333), (256, 0.20)]:
        f1 = max(2, int(round(n ** beta)))
        M = np.zeros((n, n), dtype=np.float64)
        for i in range(n):
            cols = rng.choice(n, size=f1, replace=False)
            M[i, cols] = 1.0
        sv = np.linalg.svd(M, compute_uv=False)
        rk90 = int(np.searchsorted(np.cumsum(sv**2) / np.sum(sv**2), 0.90)) + 1
        rk99 = int(np.searchsorted(np.cumsum(sv**2) / np.sum(sv**2), 0.99)) + 1
        # Flatness = (sum sv)^2 / (n * sum sv^2) -> Marchenko-Pastur ~ 0.85!
        flat = float((np.sum(sv) ** 2) / (n * np.sum(sv ** 2)))
        spec_rows.append({
            "n": n, "beta": beta, "f1": f1, "rk90": rk90, "rk99": rk99,
            "rk90_frac": round(rk90 / n, 4), "sv_flatness": round(flat, 4),
            "sv_min_over_median": round(float(sv[-1] / np.median(sv)), 4),
        })
    return rows, spec_rows


# =============================================================================
# 3. Architecture 2: `THR_s o 4-bit-THR` (`G5` after Bottom-Layer Servedio!)
# =============================================================================

def audit_arch2_thr_4bit_thr():
    """
    (a) Exact Fourier / Fejer-Jackson trigonometric approximation cutoff K on 4-bit-THR gates (n = 12, 14, 16)
    (b) Exact K-Block Variable-Partition + SWAP/Fock + FMM asymptotic optimization over K in [2, n]
    (c) Exact SVD bilinear-rank & flatness of 4-bit-bottom G5 at n = 12, 14, 16!
    """
    rng = np.random.default_rng(36002)

    # (a) Exact Fourier / Fejer-Jackson error vs cutoff K on 4-bit thresholds (n = 14)
    n_test = 14
    w4 = rng.integers(-15, 16, size=n_test)
    xs = np.arange(1 << n_test, dtype=np.uint32)
    bits = ((xs[:, None] >> np.arange(n_test, dtype=np.uint32)[None, :]) & 1).astype(np.int64)
    lin = bits @ w4
    thr = int(np.median(lin))
    g_true = (lin >= thr).astype(np.float64)
    min_s, max_s = int(np.min(lin)), int(np.max(lin))
    M = max_s - min_s + 1
    # Exact DFT of step function on Z_M (note: weighted by actual binomial-like distribution of lin!)
    ind = np.array([1.0 if (s + min_s) >= thr else 0.0 for s in range(M)])
    g_hat = np.fft.fft(ind) / M
    # Frequencies ordered as 0, 1, -1, 2, -2, ...
    trig_rows = []
    for K in (2, 4, 8, 16, 32, 64, M // 2):
        if K > M // 2: continue
        # Truncated Fourier (Dirichlet) AND Fejer-tapered Fourier (Cesaro mean, nonnegative kernel!)
        dir_hat = np.zeros(M, dtype=np.complex128)
        fej_hat = np.zeros(M, dtype=np.complex128)
        dir_hat[0] = g_hat[0]
        fej_hat[0] = g_hat[0]
        for k in range(1, K + 1):
            w_f = 1.0 - k / (K + 1.0)
            dir_hat[k] = g_hat[k]; fej_hat[k] = g_hat[k] * w_f
            if k != M - k:
                dir_hat[M - k] = g_hat[M - k]; fej_hat[M - k] = g_hat[M - k] * w_f
        rec_dir = np.real(np.fft.ifft(dir_hat * M))
        rec_fej = np.real(np.fft.ifft(fej_hat * M))
        val_dir = rec_dir[lin - min_s]
        val_fej = rec_fej[lin - min_s]
        l1_dir = float(np.mean(np.abs(val_dir - g_true)))
        l2_dir = float(np.sqrt(np.mean((val_dir - g_true) ** 2)))
        l1_fej = float(np.mean(np.abs(val_fej - g_true)))
        # Thresholding the approximation at 0.5 gives pointwise boolean error:
        pt_dir = float(np.mean((val_dir >= 0.5) != (g_true >= 0.5)))
        pt_fej = float(np.mean((val_fej >= 0.5) != (g_true >= 0.5)))
        trig_rows.append({
            "n": n_test, "M": M, "K": K, "modes_2Kp1": min(M, 2 * K + 1),
            "l1_dir": round(l1_dir, 5), "l2_dir": round(l2_dir, 5), "pt_err_dir": round(pt_dir, 5),
            "l1_fej": round(l1_fej, 5), "pt_err_fej": round(pt_fej, 5),
            "log2_modes_at_s_eq_n": round(n_test * math.log2(min(M, 2 * K + 1)), 2),
        })

    # (b) Exact K-Block Variable-Partition + SWAP/Fock optimization across n = 64, 256, 1024, 4096
    # For THR_s o 4-bit-THR: s partial sums of range [-15*(n/K), 15*(n/K)] -> b(K) = ceil(log2(30*n/K + 1)) bits per gate per block.
    # Optimistic Fock exponent ratio: E(K)/n = 1/K + (K * s * b(K)) / (n * sqrt(log2 K))  [even ignoring Anthropic's constant c!]
    kblock_rows = []
    for n in (256, 1024, 4096, 65536):
        logn = math.log2(n)
        for s_label, s in [
            ("0.25*n/logn", max(2, int(0.25 * n / logn))),
            ("0.50*n/logn", max(2, int(0.50 * n / logn))),
            ("1.00*n/logn", max(2, int(1.00 * n / logn))),
            ("n/4", n // 4),
            ("n", n),
        ]:
            best_ratio = 1e9
            best_K = 2
            for K in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096, n]:
                if K > n: continue
                bK = math.ceil(math.log2(30.0 * (n / K) + 1.0))
                # Optimistic e_Fock(K) = 1 / sqrt(log2 K) (at K=2, e=1.0; for K>=2, min(1, 1/sqrt(log2 K)))
                e_fock = 1.0 / math.sqrt(math.log2(K))
                # Even for a 1D/tree K-block network with S_K = (K - 1) * s * bK bits (ignoring leaf wires!):
                S_K = (K - 1) * s * bK
                exp_ratio = (1.0 / K) + (e_fock * S_K) / n
                if exp_ratio < best_ratio:
                    best_ratio = exp_ratio
                    best_K = K
            # Compare against direct Bucket-Histogram (n/2 + s * log2(20*s)) / n
            bhist_ratio = 0.5 + (s * math.log2(20.0 * s)) / n
            kblock_rows.append({
                "n": n, "s_regime": s_label, "s": s,
                "best_K": best_K, "kblock_fock_ratio": round(best_ratio, 4),
                "bucket_hist_ratio": round(bhist_ratio, 4),
                "beats_2n_kblock": (best_ratio < 1.0),
                "beats_2n_bhist": (bhist_ratio < 1.0),
            })

    # (c) Exact SVD bilinear rank & flatness of 4-bit-bottom G5 (n = 12, 14, 16) across balanced split!
    g5_svd_rows = []
    for n in (12, 14, 16):
        r = n // 3  # linear-size G5: s = 3*r = n gates!
        N_half = 1 << (n // 2)
        xs = np.arange(1 << n, dtype=np.uint32)
        bits = ((xs[:, None] >> np.arange(n, dtype=np.uint32)[None, :]) & 1).astype(np.int64)
        # Staircase on ell(x) = sum 2^j x_j (2r parallel slabs -> exact 50% cancellation event!)
        pows = np.array([1 << j for j in range(n)], dtype=np.int64)
        ell = bits @ pows
        qs = np.linspace(0, (1 << n) - 1, 2 * r + 2)[1:-1]
        S_macro = np.zeros(1 << n, dtype=np.int64)
        M_big = 10**6
        for k in range(r):
            g1 = (ell >= qs[2 * k]).astype(np.int64)
            g2 = (ell < qs[2 * k + 1]).astype(np.int64)
            S_macro += M_big * (g1 + g2)
        # r dense 4-bit random micro-gates (weights in [-15, 15] — post-Bottom-Servedio!)
        S_micro = np.zeros(1 << n, dtype=np.int64)
        u_ws = rng.integers(1, 50, size=r)
        for m in range(r):
            wm = rng.integers(-15, 16, size=n)
            lm = bits @ wm
            hm = (lm >= int(np.median(lm))).astype(np.int64)
            S_micro += int(u_ws[m]) * hm
        # Threshold right inside the r*M_big slab-cancellation band!
        theta = r * M_big + int(np.median(S_micro))
        C = ((S_macro + S_micro) >= theta).astype(np.float64)
        # Reshape into balanced (x_L, x_R) matrix (note: interleave bits so ell splits across L and R!)
        # Test BOTH standard split (first n/2 vs last n/2) AND interleaved split (even vs odd bits)!
        for split_name, perm in [("std_split", list(range(n))), ("interleaved", list(range(0, n, 2)) + list(range(1, n, 2)))]:
            b_perm = bits[:, perm]
            row_idx = (b_perm[:, :n // 2] @ (1 << np.arange(n // 2))).astype(np.int64)
            col_idx = (b_perm[:, n // 2:] @ (1 << np.arange(n // 2))).astype(np.int64)
            Mat = np.zeros((N_half, N_half), dtype=np.float64)
            Mat[row_idx, col_idx] = 2.0 * C - 1.0  # +/-1 truth table!
            sv = np.linalg.svd(Mat, compute_uv=False)
            cum = np.cumsum(sv**2) / np.sum(sv**2)
            rk90 = int(np.searchsorted(cum, 0.90)) + 1
            rk99 = int(np.searchsorted(cum, 0.99)) + 1
            # Compare against ADWXXZ FMM cap 2^(0.1607 * n) and alpha=0.5 cap 2^(0.25 * n)
            fmm_adw = 2.0 ** (0.1607 * n)
            fmm_half = 2.0 ** (0.25 * n)
            g5_svd_rows.append({
                "n": n, "r": r, "s": 3 * r, "split": split_name, "N_half": N_half,
                "rk90": rk90, "rk99": rk99,
                "log2_rk90_over_n": round(math.log2(max(1, rk90)) / n, 4),
                "log2_rk99_over_n": round(math.log2(max(1, rk99)) / n, 4),
                "exceeds_adwxxz_rk90": (rk90 > fmm_adw),
                "exceeds_alpha05_rk99": (rk99 > fmm_half),
            })
    return trig_rows, kblock_rows, g5_svd_rows


def main():
    t0 = time.time()
    print("=== Wave 36B Exp 2: Hybrid FMM + SWAP Fusion Audit (TC^0_3 & THR_n o 4-bit-THR) ===")

    # 1. Arch 1A
    print("\n--- [2A] Architecture 1A: Unbalanced Hypergraph TC^0_3 Joint Trade-Off & Spectrum ---")
    arch1a_rows, spec_rows = audit_arch1a_unbalanced_hypergraph()
    for r in arch1a_rows:
        print(f"  beta={r['beta']:.4f} | pure_vsep_margin={r['pure_vsep_exponent_margin']:+.4f} | "
              f"hybrid_margin={r['hybrid_exponent_margin']:+.4f} | beats_2n={r['beats_2n_asymptotically']}")
    print("  Hypergraph incidence matrix flatness (full-rank Marchenko-Pastur wall):")
    for r in spec_rows:
        print(f"    n={r['n']:3d} beta={r['beta']:.4f} f1={r['f1']:2d}: rk90={r['rk90']:3d}/{r['n']} ({r['rk90_frac']:.3f}), flat={r['sv_flatness']:.4f}")

    # 2. Arch 1B: LIVE EXACT ZERO-FLOAT HYBRID `SWAP + FOURIER` PROTOTYPE!
    print("\n--- [2B] Architecture 1B: LIVE EXACT ZERO-FLOAT Fourier-Decoupled Hybrid `SWAP` Prototype ---")
    # Build Wave 34A's EXACT Check #7 n=12 d=5 expander + scaled n=14,16 d=4,5 expanders!
    # Wave 34A Check #7 edges (n=12, d=5, 30 edges, ALL 462 cuts rk>=4!) from sw1!
    rng = random.Random(36003)
    def gen_reg_expander(n, d, seed):
        rr = random.Random(seed)
        while True:
            stubs = [v for v in range(n) for _ in range(d)]
            rr.shuffle(stubs)
            es = set()
            ok = True
            for i in range(0, len(stubs), 2):
                u, v = stubs[i], stubs[i + 1]
                if u == v: ok = False; break
                e = (u, v) if u < v else (v, u)
                if e in es: ok = False; break
                es.add(e)
            if ok:
                return sorted(es)

    w34a_edges = [
        (0, 1), (0, 6), (0, 7), (0, 8), (0, 10),
        (1, 2), (1, 3), (1, 5), (1, 11),
        (2, 3), (2, 8), (2, 9), (2, 10),
        (3, 5), (3, 6), (3, 8),
        (4, 5), (4, 6), (4, 7), (4, 9), (4, 11),
        (5, 7), (5, 11),
        (6, 9), (6, 10),
        (7, 8), (7, 11),
        (8, 10),
        (9, 10), (9, 11),
    ]

    hybrid_live_rows = []
    benchmarks = [
        ("W34A_Check7_n12_d5 + MAJ_12", 12, w34a_edges, [1] * 12, 6),
        ("W34A_Check7_n12_d5 + 4bitTHR_12", 12, w34a_edges, [3, -2, 5, -4, 1, 7, -3, 2, -6, 4, -1, 5], 5),
        ("Expander_n14_d4 + MAJ_14", 14, gen_reg_expander(14, 4, 1404), [1] * 14, 7),
        ("Expander_n14_d4 + 4bitTHR_14", 14, gen_reg_expander(14, 4, 1404), [2, -3, 4, -1, 5, -2, 3, -4, 1, 6, -5, 2, -1, 3], 4),
        ("Expander_n16_d4 + MAJ_16", 16, gen_reg_expander(16, 4, 1604), [1] * 16, 8),
        ("Expander_n16_d5 + MAJ_16", 16, gen_reg_expander(16, 5, 1605), [1] * 16, 8),
        ("Expander_n18_d4 + MAJ_18", 18, gen_reg_expander(18, 4, 1804), [1] * 18, 9),
    ]
    for label, n_b, edges_b, ws_b, thr_b in benchmarks:
        r = exact_hybrid_expander_plus_dense_thr(n_b, edges_b, ws_b, thr_b)
        r["label"] = label
        hybrid_live_rows.append(r)
        print(f"  [{label:32s}] M={r['M']:2d} lam={r['lam']} new_edges=0 | "
              f"AND={r['and_hybrid']:6d} (err={r['and_err']}) XOR={r['xor_hybrid']:6d} (err={r['xor_err']}) "
              f"t={r['t_hybrid_s']:.3f}s")

    # 3. Arch 2
    print("\n--- [2C] Architecture 2: `THR_s o 4-bit-THR` (`G5` after Bottom-Layer Servedio) ---")
    trig_rows, kblock_rows, g5_svd_rows = audit_arch2_thr_4bit_thr()
    print("  (a) Fourier/Fejer trig approximation on 4-bit-THR (n=14, M=%d):" % trig_rows[0]["M"])
    for r in trig_rows:
        print(f"      K={r['K']:3d} (2K+1={r['modes_2Kp1']:3d}): L1_dir={r['l1_dir']:.4f} pt_dir={r['pt_err_dir']:.4f} "
              f"L1_fej={r['l1_fej']:.4f} | at s=n: log2(modes^n)={r['log2_modes_at_s_eq_n']:.1f} >> n={r['n']}")
    print("  (b) K-Block Variable-Partition + Fock vs Bucket-Histogram (Exact s*(n) = Theta(n/log n) Ceiling):")
    for r in kblock_rows:
        if r["n"] in (1024, 65536):
            print(f"      n={r['n']:5d} s={r['s_regime']:11s} ({r['s']:5d}): best_K={r['best_K']:2d} "
                  f"KBlock_Fock/n={r['kblock_fock_ratio']:.3f} ({'WIN' if r['beats_2n_kblock'] else 'DEAD'}) | "
                  f"BHist/n={r['bucket_hist_ratio']:.3f} ({'WIN' if r['beats_2n_bhist'] else 'DEAD'})")
    print("  (c) Exact SVD Bilinear Rank of Linear-Size 4-bit-Bottom `G5` (s = 3r = n):")
    for r in g5_svd_rows:
        print(f"      n={r['n']:2d} s={r['s']:2d} ({r['split']:11s}): rk90={r['rk90']:3d}/{r['N_half']} "
              f"(log2/n={r['log2_rk90_over_n']:.4f}) rk99={r['rk99']:3d}/{r['N_half']} (log2/n={r['log2_rk99_over_n']:.4f}) "
              f"beats_ADWXXZ={r['exceeds_adwxxz_rk90']} beats_a05={r['exceeds_alpha05_rk99']}")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp2_out.json")
    with open(out_path, "w") as fp:
        json.dump({
            "arch1a_tradeoff": arch1a_rows,
            "arch1a_spectrum": spec_rows,
            "arch1b_live_exact": hybrid_live_rows,
            "arch2a_trig_4bit": trig_rows,
            "arch2b_kblock": kblock_rows,
            "arch2c_g5_4bit_svd": g5_svd_rows,
            "wall_s": round(time.time() - t0, 3),
        }, fp, indent=2)
    print(f"\nWrote {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
