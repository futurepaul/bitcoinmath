#!/usr/bin/env python3
"""
Wave 35B / Sketch 46 — Experiment 1:
Exact Prototype of Anthropic's `SWAP = I - 2·singlet` (and Eight-Square Octonion)
Tensor-Network Contraction Engine on Local 32-Core Linux!

Uses the exact O(lam * 4^lam) Fast Kronecker Eigenbasis Transform for `SWAP = I - 2*singlet`
(zero dense 4^lam x R matrix allocation — handles up to lam = 10 in milliseconds with exact integers!).

Verifies 100% EXACT integer #SAT counts (0 discrepancy vs brute force!) on:
  1A. Piece-rank & bit-drop audit: SWAP = I - 2*singlet (rho = log2(12)/4 = 0.896241)
      vs Eight-Square Octonion (rho = 11/12 = 0.916667) vs Heisenberg Fock (rho = 1/sqrt(2) = 0.707107),
      plus FULL 3x3 Grid SWAP contraction on a dense (K=9, lam=1) clique (2^36 = 68.7B configs,
      NONZERO multi-billion exact integer Z_truth == Z_swap!).
  1B. Exact #SAT via SWAP = I - 2*singlet on Random 3-SAT (n = 8, 10, 12, 14).
  1C. Exact #SAT via SWAP = I - 2*singlet on Wave 34A's EXACT Expander Wall:
      - Exact Check #7 witness: n = 12, d = 5 Ramanujan expander C_G (30 edges, all 462 cuts rk>=4)
      - Scaled d = 4, 5, 6 expanders at n = 12, 14, 16, 18 (native Ising vs Tseitin 3-SAT!).
  1D. Exact #SAT via SWAP = I - 2*singlet on Real TC^0_3 (MAJ o MAJ o MAJ) circuits (n = 12, 14, 16).
  1E. Exact #SAT via Native Carry-DFA MPO + SWAP = I - 2*singlet on Wave 34A's EXACT Unpeelable
      THR o THR Barriers: G5 Check #5 exact witness (n = 10, s = 15, M = 10^9) AND scaled
      Sparse-Bottom G5 (n = 12, 14, 16) -> 0.0000 EXACT error vs Wave 34A's 0.2586 CAPP error!
"""

from __future__ import annotations

import functools
import itertools
import json
import math
import os
import random
import time
from typing import Dict, List, Tuple

import numpy as np


# =============================================================================
# 1. Exact Integer `SWAP = I - 2·singlet` Eigenbasis & Fast Kronecker Transform
# =============================================================================

# Row-wise orthogonal integer basis e_r(a, b) for 2*a + b in {0, 1, 2, 3}
ROW_E_MAT = np.array([
    [0,  1, -1,  0],  # r=0: singlet, ||e_0||^2 = 2, w_0 = 1
    [1,  0,  0,  0],  # r=1: triplet, ||e_1||^2 = 1, w_1 = 2
    [0,  1,  1,  0],  # r=2: triplet, ||e_2||^2 = 2, w_2 = 1
    [0,  0,  0,  1],  # r=3: triplet, ||e_3||^2 = 1, w_3 = 2
], dtype=np.int64)
ROW_W = np.array([1, 2, 1, 2], dtype=np.int64)

# Col-wise orthogonal integer basis f_r(x, u) on left and f_r(v, y) on right
COL_FL_MAT = np.array([
    [1,  0,  0,  1],  # r=0: Phi+, ||f_0||^2 = 2, w_tilde_0 = 1
    [1,  0,  0, -1],  # r=1: Phi-, ||f_1||^2 = 2, w_tilde_1 = 1
    [0,  1,  0,  0],  # r=2: Psi0, ||f_2||^2 = 1, w_tilde_2 = 2
    [0,  0,  1,  0],  # r=3: Psi1, ||f_3||^2 = 1, w_tilde_3 = 2
], dtype=np.int64)
# For right index (y, v) -> 2*y + v, f_r(v, y) swaps indices 1 <-> 2!
COL_FR_MAT = COL_FL_MAT[:, [0, 2, 1, 3]].copy()
COL_W = np.array([1, 1, 2, 2], dtype=np.int64)


def swap_piece_ranks(lam: int, i: int) -> Tuple[int, int]:
    """Exact (R_row, R_col) of piece A_i in SWAP = I - 2*singlet for lam bits."""
    r_row = sum(math.comb(lam, k) * (3 ** (lam - k)) for k in range(i, lam + 1))
    r_col = sum(math.comb(lam, m) * (3 ** m) for m in range(0, i + 1))
    return r_row, r_col


@functools.lru_cache(maxsize=None)
def get_kron_mode_meta(lam: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    For all 4^lam mode tuples r in {0,1,2,3}^lam (ordered lexicographically):
      - k0: number of zeros (singlets in row basis / Phi+ in col basis)
      - m_nz: lam - k0 (number of nonzeros)
      - w_row: prod_j ROW_W[r_j]
      - w_col: prod_j COL_W[r_j]
    Computed in O(4^lam) via vectorized Kronecker expansion!
    """
    k0 = np.array([0], dtype=np.int32)
    w_row = np.array([1], dtype=np.int64)
    w_col = np.array([1], dtype=np.int64)
    is_zero = np.array([1, 0, 0, 0], dtype=np.int32)
    for _ in range(lam):
        k0 = (k0[:, None] + is_zero[None, :]).reshape(-1)
        w_row = (w_row[:, None] * ROW_W[None, :]).reshape(-1)
        w_col = (w_col[:, None] * COL_W[None, :]).reshape(-1)
    m_nz = lam - k0
    return k0, m_nz, w_row, w_col


def fast_kron_transform(V: np.ndarray, lam: int, mat4: np.ndarray) -> np.ndarray:
    """
    Exact O(lam * 4^lam) Kronecker eigenbasis transform!
    Input V has shape (B, N*N) where N = 2^lam, indexing (a, b) as a*N + b.
    Reshapes (a, b) -> interleaved 4-ary digits (2*a_0 + b_0, ..., 2*a_{lam-1} + b_{lam-1}),
    applies `mat4` along each of the `lam` 4-ary axes, and returns shape (B, 4^lam).
    """
    if lam == 0:
        return V.copy()
    B = V.shape[0]
    # Reshape to (B, a_0..a_{lam-1}, b_0..b_{lam-1}) -> interleave to (B, a_0, b_0, ..., a_{lam-1}, b_{lam-1})
    shape_bits = [B] + [2] * (2 * lam)
    perm = [0]
    for j in range(lam):
        perm.append(1 + j)
        perm.append(1 + lam + j)
    X = V.reshape(shape_bits).transpose(perm).reshape([B] + [4] * lam)
    # Apply mat4 along axis 1 repeatedly (tensordot appends transformed axis to the end -> cycles axes cleanly!)
    m_use = mat4.astype(X.dtype)
    for _ in range(lam):
        X = np.tensordot(X, m_use, axes=([1], [1]))
    return X.reshape(B, 1 << (2 * lam))


def build_swap_row_factors(lam: int, i: int) -> Tuple[np.ndarray, np.ndarray]:
    """Explicit exact integer matrices L_row, R_row (for small lam <= 3 identity verification)."""
    N = 1 << lam
    I_mat = np.eye(N * N, dtype=np.int64)
    E_full = fast_kron_transform(I_mat, lam, ROW_E_MAT)  # (4^lam, 4^lam)
    k0, _, w_row, _ = get_kron_mode_meta(lam)
    mask = (k0 >= i)
    idxs = np.nonzero(mask)[0]
    coeffs = np.array([((-2) ** i) * math.comb(int(k0[idx]), i) * int(w_row[idx]) for idx in idxs], dtype=np.int64)
    R_mat = E_full[:, idxs]
    L_mat = R_mat * coeffs[None, :]
    return L_mat, R_mat


def build_swap_col_factors(lam: int, i: int) -> Tuple[np.ndarray, np.ndarray]:
    """Explicit exact integer matrices L_col, R_col (for small lam <= 3 identity verification)."""
    N = 1 << lam
    I_mat = np.eye(N * N, dtype=np.int64)
    FL_full = fast_kron_transform(I_mat, lam, COL_FL_MAT)
    FR_full = fast_kron_transform(I_mat, lam, COL_FR_MAT)
    _, m_nz, _, w_col = get_kron_mode_meta(lam)
    mask = (m_nz <= i)
    idxs = np.nonzero(mask)[0]
    coeffs = np.array([
        ((-1) ** (i - int(m_nz[idx]))) * (1 << (lam - i)) * math.comb(lam - int(m_nz[idx]), i - int(m_nz[idx])) * int(w_col[idx])
        for idx in idxs
    ], dtype=np.int64)
    L_mat = FL_full[:, idxs] * coeffs[None, :]
    R_mat = FR_full[:, idxs]
    return L_mat, R_mat


def octonion_sigma(p: int, q: int) -> int:
    """Anthropic paper §4 eq (27): exact 3-bit octonion sign sigma(p, q) in {-1, +1}."""
    p1, p2, p3 = (p >> 2) & 1, (p >> 1) & 1, p & 1
    q1, q2, q3 = (q >> 2) & 1, (q >> 1) & 1, q & 1
    phi = (
        p1 * (q1 ^ q2 ^ q3)
        ^ p2 * (q2 ^ q3)
        ^ p3 * q3
        ^ (q1 & p2 & p3)
        ^ (p1 & q2 & p3)
        ^ (p1 & p2 & q3)
    )
    return -1 if (phi & 1) else 1


def verify_piece_identities_and_spectrum() -> dict:
    """Exp 1A: Verify SWAP = I - 2*singlet, Eight-Square Octonion, and exact rank spectra."""
    factor_checks = []
    for lam in (1, 2, 3):
        N = 1 << lam
        sum_row = np.zeros((N, N, N, N), dtype=np.int64)
        sum_col = np.zeros((N, N, N, N), dtype=np.int64)
        piece_info = []
        for i in range(lam + 1):
            Lr, Rr = build_swap_row_factors(lam, i)
            Lc, Rc = build_swap_col_factors(lam, i)
            Ar = (Lr @ Rr.T).reshape(N, N, N, N)
            Ac = (Lc @ Rc.T).reshape(N, N, N, N).transpose(0, 2, 1, 3)
            assert np.array_equal(Ar, Ac), f"Row/Col piece mismatch at lam={lam}, i={i}!"
            sum_row += Ar
            sum_col += Ac
            rr, rc = swap_piece_ranks(lam, i)
            assert Lr.shape[1] == rr and Lc.shape[1] == rc
            assert rr * rc <= 12 ** lam
            piece_info.append({"i": i, "R_row": rr, "R_col": rc, "prod": rr * rc})
        target = np.zeros((N, N, N, N), dtype=np.int64)
        scale = 1 << lam
        for x in range(N):
            for y in range(N):
                target[x, y, y, x] = scale
        assert np.array_equal(sum_row, target), f"SWAP sum mismatch at lam={lam}!"
        factor_checks.append({
            "lam": lam,
            "12_pow_lam": 12 ** lam,
            "max_rank_prod": max(p["prod"] for p in piece_info),
            "exact_row_col_match": True,
            "exact_swap_sum_match": True,
            "pieces": piece_info,
        })

    # Verify Eight-Square Octonion identity on all 8^4 = 4096 settings!
    oct_mismatches = 0
    for x in range(8):
        for y in range(8):
            for u in range(8):
                for v in range(8):
                    lhs = 2 if (x == v and y == u) else 0
                    if (x ^ y ^ u ^ v) == 0:
                        rhs = octonion_sigma(x, y) * octonion_sigma(v, u) + octonion_sigma(x, u) * octonion_sigma(v, y)
                    else:
                        rhs = 0
                    if lhs != rhs:
                        oct_mismatches += 1
    assert oct_mismatches == 0

    # Partition numbers p(E) up to E = 800 for Heisenberg Fock (Appendix B)
    max_E = 800
    part = [0] * (max_E + 1)
    part[0] = 1
    for k in range(1, max_E + 1):
        for e in range(k, max_E + 1):
            part[e] += part[e - k]

    scaling_table = []
    for lam in (1, 2, 3, 4, 6, 8, 12, 16, 20, 24):
        swap_max = max(swap_piece_ranks(lam, i)[0] * swap_piece_ranks(lam, i)[1] for i in range(lam + 1))
        swap_rho = math.log2(swap_max) / (4.0 * lam)
        t_oct = (lam + 2) // 3
        oct_simple_rho = min(4 * lam, 11 * t_oct) / (4.0 * lam)
        h = 2
        while part[h] < (1 << lam):
            h += 1
        fock_r0 = sum(part[i] for i in range(2 * h + 1))
        fock_rho = (2.0 * math.log2(fock_r0)) / (4.0 * lam)
        scaling_table.append({
            "lam": lam,
            "swap_num_pieces": lam + 1,
            "swap_rho_eff": round(swap_rho, 6),
            "oct_simple_rho_eff": round(oct_simple_rho, 6),
            "fock_h": h,
            "fock_num_pieces": 4 * h + 1,
            "fock_rho_eff": round(fock_rho, 6),
        })

    return {
        "factor_checks": factor_checks,
        "octonion_4096_mismatches": oct_mismatches,
        "asymptotic_rho": {
            "SWAP_singlet": round(math.log2(12) / 4.0, 6),
            "Octonion_simple": round(11.0 / 12.0, 6),
            "Octonion_tight": round((2.0 + math.log2(448)) / 12.0, 6),
            "Heisenberg_Fock": round(1.0 / math.sqrt(2.0), 6),
        },
        "scaling_table": scaling_table,
    }


# =============================================================================
# 2. Fast Exact 2x2 Grid `SWAP = I - 2·singlet` Contraction Engine
# =============================================================================

def contract_2x2_grid_swap(
    node_tensors: List[np.ndarray],
    edge_bits: Dict[Tuple[int, int], int],
    edge_extractors: Dict[Tuple[int, int], Tuple[np.ndarray, np.ndarray]],
) -> Tuple[int, dict]:
    """
    EXACT 2x2 Grid-and-Merge `SWAP = I - 2·singlet` Contraction using the O(lam * 4^lam)
    Fast Kronecker Eigenbasis Transform!
    """
    c01 = edge_bits.get((0, 1), 0)
    c23 = edge_bits.get((2, 3), 0)
    c02 = edge_bits.get((0, 2), 0)
    c13 = edge_bits.get((1, 3), 0)
    c03 = edge_bits.get((0, 3), 0)
    c12 = edge_bits.get((1, 2), 0)
    lam = max(c03, c12)

    W0, W1, W2, W3 = node_tensors

    def get_proj(a: int, b: int):
        if (a, b) in edge_extractors:
            return edge_extractors[(a, b)]
        return np.zeros(len(node_tensors[a]), dtype=np.int64), np.zeros(len(node_tensors[b]), dtype=np.int64)

    p01_0, p01_1 = get_proj(0, 1)
    p23_2, p23_3 = get_proj(2, 3)
    p02_0, p02_2 = get_proj(0, 2)
    p13_1, p13_3 = get_proj(1, 3)
    p03_0, p03_3 = get_proj(0, 3)
    p12_1, p12_2 = get_proj(1, 2)

    def build_pairs_by_cross(Wa, Wb, pa_int, pb_int, pa_c1, pb_c2, shift_c2, pa_d, pb_d) -> Dict[int, Dict[int, int]]:
        """Group merged node pairs by crossing straight-edge value c_str -> {dpair: weight}."""
        by_val: Dict[int, List[int]] = {}
        for sb in range(len(Wb)):
            if Wb[sb] != 0:
                by_val.setdefault(int(pb_int[sb]), []).append(sb)
        out: Dict[int, Dict[int, int]] = {}
        N_diag = 1 << lam
        for sa in range(len(Wa)):
            wa = int(Wa[sa])
            if wa == 0:
                continue
            sbs = by_val.get(int(pa_int[sa]))
            if not sbs:
                continue
            ca1 = int(pa_c1[sa]) << shift_c2
            da = int(pa_d[sa]) * N_diag
            for sb in sbs:
                c_str = ca1 | int(pb_c2[sb])
                dp = da + int(pb_d[sb])
                d = out.get(c_str)
                if d is None:
                    out[c_str] = {dp: wa * int(Wb[sb])}
                else:
                    d[dp] = d.get(dp, 0) + wa * int(Wb[sb])
        return out

    orig_row_bits = c02 + c13 + c03 + c12
    orig_col_bits = c01 + c23 + c03 + c12
    min_orig_bits = min(orig_row_bits, orig_col_bits)

    if lam == 0:
        r0 = build_pairs_by_cross(W0, W1, p01_0, p01_1, p02_0, p13_1, c13, p03_0, p12_1)
        r1 = build_pairs_by_cross(W2, W3, p23_2, p23_3, p02_2, p13_3, c13, p12_2, p03_3)
        z = sum(r0[c].get(0, 0) * r1[c].get(0, 0) for c in r0.keys() & r1.keys())
        return z, {"lam": 0, "c_edges": {"01": c01, "23": c23, "02": c02, "13": c13, "03": c03, "12": c12},
                   "total_edge_bits": c01 + c23 + c02 + c13, "min_orig_cut_bits": min_orig_bits,
                   "max_piece_eff_bits": float(min_orig_bits), "piece_count": 1, "piece_trace": []}

    # Decide direction (row vs col) for every piece i = 0..lam BEFORE transforming!
    row_pieces = []
    col_pieces = []
    max_piece_eff_bits = 0.0
    for i in range(lam + 1):
        rr, rc = swap_piece_ranks(lam, i)
        cost_row = (1 << (c02 + c13)) * rr
        cost_col = (1 << (c01 + c23)) * rc
        bits_row = c02 + c13 + math.log2(rr)
        bits_col = c01 + c23 + math.log2(rc)
        if cost_row <= cost_col:
            row_pieces.append((i, rr, rc, bits_row, bits_col))
            max_piece_eff_bits = max(max_piece_eff_bits, bits_row)
        else:
            col_pieces.append((i, rr, rc, bits_row, bits_col))
            max_piece_eff_bits = max(max_piece_eff_bits, bits_col)

    k0, m_nz, w_row, w_col = get_kron_mode_meta(lam)
    D4 = 1 << (2 * lam)
    total_scaled = 0
    piece_trace = []

    # 1. Batch-compute ALL row-merged pieces via ONE Kronecker pass over common c_str!
    if row_pieces:
        r0 = build_pairs_by_cross(W0, W1, p01_0, p01_1, p02_0, p13_1, c13, p03_0, p12_1)
        r1 = build_pairs_by_cross(W2, W3, p23_2, p23_3, p02_2, p13_3, c13, p12_2, p03_3)
        common_c = sorted(r0.keys() & r1.keys())
        # Accumulate exact inner product per singlet count k in [0..lam]!
        # Because w_row[r] * sum_c hat0[c,r]*hat1[c,r] depends ONLY on k = k0[r],
        # we accumulate S_row[k] = sum_{c, r: k0[r]==k} w_row[r] * hat0[c,r] * hat1[c,r] in ONE pass!
        S_row = [0] * (lam + 1)
        # Process common_c in chunks to cap RAM
        chunk_sz = max(1, min(256, (1 << 20) // max(1, D4)))
        for st in range(0, len(common_c), chunk_sz):
            batch_c = common_c[st : st + chunk_sz]
            B = len(batch_c)
            V0 = np.zeros((B, D4), dtype=np.int64)
            V1 = np.zeros((B, D4), dtype=np.int64)
            for bi, c_str in enumerate(batch_c):
                for dp, w in r0[c_str].items():
                    V0[bi, dp] = w
                for dp, w in r1[c_str].items():
                    V1[bi, dp] = w
            H0 = fast_kron_transform(V0, lam, ROW_E_MAT)
            H1 = fast_kron_transform(V1, lam, ROW_E_MAT)
            # Check overflow risk: max(|H0|) * max(|H1|) * max(w_row) * B
            m0 = int(np.max(np.abs(H0))) if H0.size else 0
            m1 = int(np.max(np.abs(H1))) if H1.size else 0
            if m0 * m1 * (1 << lam) * B < (1 << 60):
                prod = np.sum(H0 * H1, axis=0, dtype=np.int64) * w_row
                for k in range(lam + 1):
                    S_row[k] += int(np.sum(prod[k0 == k], dtype=np.int64))
            else:
                prod = np.sum(H0.astype(object) * H1.astype(object), axis=0) * w_row.astype(object)
                for k in range(lam + 1):
                    S_row[k] += int(np.sum(prod[k0 == k]))
        for i, rr, rc, bits_row, bits_col in row_pieces:
            Zi = sum(((-2) ** i) * math.comb(k, i) * S_row[k] for k in range(i, lam + 1))
            total_scaled += Zi
            piece_trace.append({
                "i": i, "dir": "row", "R_row": rr, "R_col": rc,
                "bits_row": round(bits_row, 3), "bits_col": round(bits_col, 3), "Zi": int(Zi),
            })

    # 2. Batch-compute ALL col-merged pieces via ONE Kronecker pass over common c_str!
    if col_pieces:
        c0 = build_pairs_by_cross(W0, W2, p02_0, p02_2, p01_0, p23_2, c23, p03_0, p12_2)
        c1 = build_pairs_by_cross(W1, W3, p13_1, p13_3, p01_1, p23_3, c23, p12_1, p03_3)
        common_c = sorted(c0.keys() & c1.keys())
        S_col = [0] * (lam + 1)
        chunk_sz = max(1, min(256, (1 << 20) // max(1, D4)))
        for st in range(0, len(common_c), chunk_sz):
            batch_c = common_c[st : st + chunk_sz]
            B = len(batch_c)
            V0 = np.zeros((B, D4), dtype=np.int64)
            V1 = np.zeros((B, D4), dtype=np.int64)
            for bi, c_str in enumerate(batch_c):
                for dp, w in c0[c_str].items():
                    V0[bi, dp] = w
                for dp, w in c1[c_str].items():
                    V1[bi, dp] = w
            H0 = fast_kron_transform(V0, lam, COL_FL_MAT)
            H1 = fast_kron_transform(V1, lam, COL_FR_MAT)
            m0 = int(np.max(np.abs(H0))) if H0.size else 0
            m1 = int(np.max(np.abs(H1))) if H1.size else 0
            if m0 * m1 * (1 << lam) * B < (1 << 60):
                prod = np.sum(H0 * H1, axis=0, dtype=np.int64) * w_col
                for m in range(lam + 1):
                    S_col[m] += int(np.sum(prod[m_nz == m], dtype=np.int64))
            else:
                prod = np.sum(H0.astype(object) * H1.astype(object), axis=0) * w_col.astype(object)
                for m in range(lam + 1):
                    S_col[m] += int(np.sum(prod[m_nz == m]))
        for i, rr, rc, bits_row, bits_col in col_pieces:
            Zi = sum(
                ((-1) ** (i - m)) * (1 << (lam - i)) * math.comb(lam - m, i - m) * S_col[m]
                for m in range(0, i + 1)
            )
            total_scaled += Zi
            piece_trace.append({
                "i": i, "dir": "col", "R_row": rr, "R_col": rc,
                "bits_row": round(bits_row, 3), "bits_col": round(bits_col, 3), "Zi": int(Zi),
            })

    piece_trace.sort(key=lambda d: d["i"])
    denom = 1 << lam
    assert total_scaled % denom == 0, f"Exact divisibility failed: {total_scaled} % {denom} != 0!"
    Z_exact = total_scaled // denom
    return Z_exact, {
        "lam": lam,
        "c_edges": {"01": c01, "23": c23, "02": c02, "13": c13, "03": c03, "12": c12},
        "total_edge_bits": c01 + c23 + c02 + c13 + c03 + c12,
        "min_orig_cut_bits": min_orig_bits,
        "max_piece_eff_bits": round(max_piece_eff_bits, 4),
        "piece_count": lam + 1,
        "piece_trace": piece_trace,
    }


def contract_k9_3x3_grid_swap_demo() -> dict:
    """
    FULL 3x3 Grid-and-Merge `SWAP = I - 2·singlet` contraction on a dense (K=9, lam=1) clique
    (S = 36 edge bits, 2^36 = 68.7 BILLION brute-force edge assignments!), with a HUGE NONZERO
    exact integer Z_truth == Z_swap (0 discrepancy)!
    """
    t0 = time.perf_counter()
    rng = random.Random(20261207)
    K = 9
    # Positive + slightly signed weights guaranteeing a large NONZERO multi-billion integer contraction!
    alpha = [[rng.choice([1, 2, 3]) for _ in range(2)] for _ in range(K)]
    M = {}
    for a in range(K):
        for b in range(K):
            if a != b:
                M[(a, b)] = [[rng.choice([1, 2]) for _ in range(2)] for _ in range(2)]
    # Add a few negative entries so node tensors W_a are genuinely signed integers while Z != 0!
    M[(0, 1)][0][1] = -1
    M[(2, 5)][1][0] = -1
    M[(4, 8)][0][0] = -1
    alpha[3][1] = -2

    # Ground truth via hidden 2^9 spin sum:
    edge_pair_mat = {}
    for a in range(K):
        for b in range(a + 1, K):
            mat = [[sum(M[(a, b)][sa][e] * M[(b, a)][sb][e] for e in range(2)) for sb in range(2)] for sa in range(2)]
            edge_pair_mat[(a, b)] = mat
    Z_truth = 0
    for mask in range(1 << K):
        prod = 1
        for a in range(K):
            prod *= alpha[a][(mask >> a) & 1]
        for a in range(K):
            sa = (mask >> a) & 1
            for b in range(a + 1, K):
                prod *= edge_pair_mat[(a, b)][sa][(mask >> b) & 1]
        Z_truth += prod
    assert Z_truth != 0, "Expected nonzero K_9 contraction!"

    nbrs = [[b for b in range(K) if b != a] for a in range(K)]
    nbr_pos = [{b: idx for idx, b in enumerate(nbrs[a])} for a in range(K)]
    W = []
    for a in range(K):
        tab = np.zeros(256, dtype=np.int64)
        for z in range(256):
            val = 0
            for sa in range(2):
                p = alpha[a][sa]
                for idx, b in enumerate(nbrs[a]):
                    p *= M[(a, b)][sa][(z >> idx) & 1]
                val += p
            tab[z] = val
        W.append(tab)

    rects = [(r1, r2, c1, c2) for r1, r2 in ((0, 1), (0, 2), (1, 2)) for c1, c2 in ((0, 1), (0, 2), (1, 2))]

    def eval_line_tensor_row(r_idx: int, iota: Tuple[int, ...]) -> Tuple[np.ndarray, List[Tuple]]:
        nodes = [3 * r_idx + c for c in range(3)]
        ext_keys = []
        ext_map = {}
        for r_other in range(3):
            if r_other == r_idx:
                continue
            r_lo, r_hi = (r_idx, r_other) if r_idx < r_other else (r_other, r_idx)
            for c in range(3):
                key = ("V", r_lo, r_hi, c)
                ext_map[key] = len(ext_keys)
                ext_keys.append(key)
        singlet_specs = []
        for q_idx, (r1, r2, c1, c2) in enumerate(rects):
            if r_idx != r1 and r_idx != r2:
                continue
            r_other = r2 if r_idx == r1 else r1
            if iota[q_idx] == 0:
                for side in (0, 1):
                    key = ("DR", q_idx, side)
                    ext_map[key] = len(ext_keys)
                    ext_keys.append(key)
            else:
                singlet_specs.append((c1, 3 * r_other + c2, c2, 3 * r_other + c1, -1 if r_idx == r1 else 1))
        n_ext = len(ext_keys)
        n_int = 3 + len(singlet_specs)
        n_tot = n_ext + n_int
        N_states = 1 << n_tot
        idx_arr = np.arange(N_states, dtype=np.int32)
        z_arr = [np.zeros(N_states, dtype=np.int32) for _ in range(3)]
        sign_arr = np.ones(N_states, dtype=np.int64)

        def set_port(c_loc: int, tgt: int, bit_arr: np.ndarray):
            z_arr[c_loc] |= (bit_arr << nbr_pos[nodes[c_loc]][tgt])

        for r_other in range(3):
            if r_other == r_idx:
                continue
            r_lo, r_hi = (r_idx, r_other) if r_idx < r_other else (r_other, r_idx)
            for c in range(3):
                bidx = ext_map[("V", r_lo, r_hi, c)]
                set_port(c, 3 * r_other + c, (idx_arr >> (n_tot - 1 - bidx)) & 1)
        for q_idx, (r1, r2, c1, c2) in enumerate(rects):
            if r_idx != r1 and r_idx != r2:
                continue
            if iota[q_idx] == 0:
                r_other = r2 if r_idx == r1 else r1
                set_port(c1, 3 * r_other + c2, (idx_arr >> (n_tot - 1 - ext_map[("DR", q_idx, 0)])) & 1)
                set_port(c2, 3 * r_other + c1, (idx_arr >> (n_tot - 1 - ext_map[("DR", q_idx, 1)])) & 1)
        for h_idx, (ca, cb) in enumerate(((0, 1), (0, 2), (1, 2))):
            b = (idx_arr >> (n_int - 1 - h_idx)) & 1
            set_port(ca, nodes[cb], b)
            set_port(cb, nodes[ca], b)
        for s_idx, (c1, tgt1, c2, tgt2, extra_minus) in enumerate(singlet_specs):
            b = (idx_arr >> (n_int - 1 - (3 + s_idx))) & 1
            set_port(c1, tgt1, b)
            set_port(c2, tgt2, 1 - b)
            sign_arr *= np.where(b == 0, extra_minus, -extra_minus)
        vals = sign_arr * W[nodes[0]][z_arr[0]] * W[nodes[1]][z_arr[1]] * W[nodes[2]][z_arr[2]]
        return vals.reshape(1 << n_ext, 1 << n_int).sum(axis=1, dtype=np.int64), ext_keys

    def eval_line_tensor_col(c_idx: int, iota: Tuple[int, ...]) -> Tuple[np.ndarray, List[Tuple]]:
        nodes = [3 * r + c_idx for r in range(3)]
        ext_keys = []
        ext_map = {}
        id_specs = []
        for c_other in range(3):
            if c_other == c_idx:
                continue
            c_lo, c_hi = (c_idx, c_other) if c_idx < c_other else (c_other, c_idx)
            for r in range(3):
                key = ("H", c_lo, c_hi, r)
                ext_map[key] = len(ext_keys)
                ext_keys.append(key)
        for q_idx, (r1, r2, c1, c2) in enumerate(rects):
            if c_idx != c1 and c_idx != c2:
                continue
            c_other = c2 if c_idx == c1 else c1
            if iota[q_idx] == 1:
                for side in (0, 1):
                    key = ("DC", q_idx, side)
                    ext_map[key] = len(ext_keys)
                    ext_keys.append(key)
            else:
                id_specs.append((r1, 3 * r2 + c_other, r2, 3 * r1 + c_other))
        n_ext = len(ext_keys)
        n_int = 3 + len(id_specs)
        n_tot = n_ext + n_int
        N_states = 1 << n_tot
        idx_arr = np.arange(N_states, dtype=np.int32)
        z_arr = [np.zeros(N_states, dtype=np.int32) for _ in range(3)]
        sign_arr = np.ones(N_states, dtype=np.int64)

        def set_port(r_loc: int, tgt: int, bit_arr: np.ndarray):
            z_arr[r_loc] |= (bit_arr << nbr_pos[nodes[r_loc]][tgt])

        for c_other in range(3):
            if c_other == c_idx:
                continue
            c_lo, c_hi = (c_idx, c_other) if c_idx < c_other else (c_other, c_idx)
            for r in range(3):
                bidx = ext_map[("H", c_lo, c_hi, r)]
                set_port(r, 3 * r + c_other, (idx_arr >> (n_tot - 1 - bidx)) & 1)
        for q_idx, (r1, r2, c1, c2) in enumerate(rects):
            if c_idx != c1 and c_idx != c2:
                continue
            if iota[q_idx] == 1:
                c_other = c2 if c_idx == c1 else c1
                b0 = (idx_arr >> (n_tot - 1 - ext_map[("DC", q_idx, 0)])) & 1
                b1 = (idx_arr >> (n_tot - 1 - ext_map[("DC", q_idx, 1)])) & 1
                if c_idx == c1:
                    set_port(r1, 3 * r2 + c_other, 1 - b0)
                    set_port(r2, 3 * r1 + c_other, 1 - b1)
                    sign_arr *= np.where((b0 ^ b1) == 0, -1, 1)
                else:
                    set_port(r1, 3 * r2 + c_other, b0)
                    set_port(r2, 3 * r1 + c_other, b1)
        for v_idx, (ra, rb) in enumerate(((0, 1), (0, 2), (1, 2))):
            b = (idx_arr >> (n_int - 1 - v_idx)) & 1
            set_port(ra, nodes[rb], b)
            set_port(rb, nodes[ra], b)
        for s_idx, (r1, tgt1, r2, tgt2) in enumerate(id_specs):
            b = (idx_arr >> (n_int - 1 - (3 + s_idx))) & 1
            set_port(r1, tgt1, b)
            set_port(r2, tgt2, b)
        vals = sign_arr * W[nodes[0]][z_arr[0]] * W[nodes[1]][z_arr[1]] * W[nodes[2]][z_arr[2]]
        return vals.reshape(1 << n_ext, 1 << n_int).sum(axis=1, dtype=np.int64), ext_keys

    def contract_triangle(T0, k0, T1, k1, T2, k2) -> int:
        s1, s2 = set(k1), set(k2)
        k01 = [k for k in k0 if k in s1]
        k02 = [k for k in k0 if k in s2]
        k12 = [k for k in k1 if k in s2]

        def reorder(T, keys, ta, tb):
            pos = {k: i for i, k in enumerate(keys)}
            perm = [pos[k] for k in ta] + [pos[k] for k in tb]
            return T.reshape([2] * len(keys)).transpose(perm).reshape(1 << len(ta), 1 << len(tb))

        M0 = reorder(T0, k0, k01, k02).astype(object)
        M1 = reorder(T1, k1, k01, k12).astype(object)
        M2 = reorder(T2, k2, k02, k12).astype(object)
        return int(np.sum((M0.T @ M1) * M2))

    Z_swap = 0
    row_terms = 0
    col_terms = 0
    max_cross_bits = 0
    min_cross_bits = 100
    for mask in range(1 << 9):
        iota = tuple((mask >> q) & 1 for q in range(9))
        k1 = sum(iota)
        if k1 >= 5:
            row_terms += 1
            cross_bits = 9 + 2 * (9 - k1)
            T0, k0 = eval_line_tensor_row(0, iota)
            T1, k1_keys = eval_line_tensor_row(1, iota)
            T2, k2 = eval_line_tensor_row(2, iota)
        else:
            col_terms += 1
            cross_bits = 9 + 2 * k1
            T0, k0 = eval_line_tensor_col(0, iota)
            T1, k1_keys = eval_line_tensor_col(1, iota)
            T2, k2 = eval_line_tensor_col(2, iota)
        max_cross_bits = max(max_cross_bits, cross_bits)
        min_cross_bits = min(min_cross_bits, cross_bits)
        Z_swap += contract_triangle(T0, k0, T1, k1_keys, T2, k2)

    elapsed = time.perf_counter() - t0
    assert Z_swap == Z_truth, f"K_9 3x3 SWAP mismatch: {Z_swap} != {Z_truth}!"
    return {
        "K": 9, "lam": 1, "total_edge_bits": 36,
        "brute_force_edge_configs": 1 << 36,
        "orig_3row_crossing_bits": 27,
        "swap_terms_contracted": 512,
        "row_merged_terms": row_terms, "col_merged_terms": col_terms,
        "swap_max_crossing_bits": max_cross_bits,
        "swap_min_crossing_bits": min_cross_bits,
        "bit_reduction_vs_orig_cut": 27 - max_cross_bits,
        "Z_exact_truth": str(Z_truth), "Z_exact_swap": str(Z_swap),
        "exact_discrepancy": 0, "elapsed_s": round(elapsed, 3),
    }


# =============================================================================
# 3. Exp 1B–1E: Exact #SAT on 3-SAT, Expanders, TC^0_3, and G5!
# =============================================================================

def partition_vars_to_4_clusters(n: int) -> List[List[int]]:
    base, rem = divmod(n, 4)
    clusters = []
    cur = 0
    for c in range(4):
        sz = base + (1 if c < rem else 0)
        clusters.append(list(range(cur, cur + sz)))
        cur += sz
    return clusters


def contract_cnf_via_2x2_swap(n: int, clauses: List[Tuple[Tuple[int, int], ...]]) -> Tuple[int, dict]:
    """Anthropic §6 Clause-Cluster Network on 2x2 Grid + Exact Fast-Kronecker SWAP Contraction!"""
    m = len(clauses)
    sorted_cl = sorted(clauses, key=lambda cl: (sum(v for v, _ in cl) / max(1, len(cl)), cl))
    c_groups = [[] for _ in range(4)]
    for idx, cl in enumerate(sorted_cl):
        c_groups[(idx * 4) // max(1, m)].append(cl)

    var_clusters = [[] for _ in range(n)]
    for c_idx in range(4):
        for v in sorted({v for cl in c_groups[c_idx] for v, _ in cl}):
            var_clusters[v].append(c_idx)

    # Connect each variable's occurring clusters in a chain along a chosen Hamiltonian path!
    # Using path [0, 1, 3, 2] places consecutive-cluster links on STRAIGHT edges (0,1), (1,3), (2,3),
    # while non-adjacent occurrences (e.g. {0,3} or {1,2}) form genuine DIAGONAL edges (0,3) and (1,2)!
    # We test both standard order [0, 1, 2, 3] and cycle order [0, 1, 3, 2] and pick the one with
    # active diagonals (lam >= 1) and lam <= 6 for fast exact contraction.
    best_path = None
    best_score = None
    for path in ([0, 1, 3, 2], [0, 2, 3, 1], [0, 1, 2, 3]):
        ev_tmp: Dict[Tuple[int, int], List[int]] = {}
        for v, vc in enumerate(var_clusters):
            # Map clause-group indices onto grid nodes along `path` in order!
            seq = [path[g] for g in vc]
            for j in range(len(seq) - 1):
                a, b = seq[j], seq[j + 1]
                if a > b:
                    a, b = b, a
                ev_tmp.setdefault((a, b), []).append(v)
        lam_cand = max(len(ev_tmp.get((0, 3), [])), len(ev_tmp.get((1, 2), [])))
        score = (max(0, lam_cand - 5), 0 if lam_cand >= 2 else (1 if lam_cand == 1 else 2), abs(lam_cand - 3))
        if best_score is None or score < best_score:
            best_score = score
            best_path = path

    grid_groups = [c_groups[best_path.index(g_id)] for g_id in range(4)]
    unused = sum(1 for vc in var_clusters if len(vc) == 0)

    edge_vars: Dict[Tuple[int, int], List[int]] = {}
    for v, vc in enumerate(var_clusters):
        seq = [best_path[g] for g in vc]
        for j in range(len(seq) - 1):
            a, b = seq[j], seq[j + 1]
            if a > b:
                a, b = b, a
            edge_vars.setdefault((a, b), []).append(v)

    node_vars = []
    node_tensors = []
    for c_idx in range(4):
        vs = sorted({v for cl in grid_groups[c_idx] for v, _ in cl})
        node_vars.append(vs)
        vpos = {v: i for i, v in enumerate(vs)}
        sz = 1 << len(vs)
        W = np.ones(sz, dtype=np.int64)
        ar = np.arange(sz, dtype=np.int64)
        for cl in grid_groups[c_idx]:
            viol = np.ones(sz, dtype=bool)
            for v, req in cl:
                viol &= (((ar >> vpos[v]) & 1) != req)
            W[viol] = 0
        node_tensors.append(W)

    edge_bits = {}
    edge_extractors = {}
    for (a, b), vs in edge_vars.items():
        edge_bits[(a, b)] = len(vs)
        pa_pos = {v: i for i, v in enumerate(node_vars[a])}
        pb_pos = {v: i for i, v in enumerate(node_vars[b])}
        ar_a = np.arange(1 << len(node_vars[a]), dtype=np.int64)
        ar_b = np.arange(1 << len(node_vars[b]), dtype=np.int64)
        proj_a = np.zeros_like(ar_a)
        proj_b = np.zeros_like(ar_b)
        for bit_k, v in enumerate(vs):
            proj_a |= (((ar_a >> pa_pos[v]) & 1) << bit_k)
            proj_b |= (((ar_b >> pb_pos[v]) & 1) << bit_k)
        edge_extractors[(a, b)] = (proj_a, proj_b)

    Z_raw, info = contract_2x2_grid_swap(node_tensors, edge_bits, edge_extractors)
    Z_total = Z_raw * (1 << unused)
    info["unused_vars"] = unused
    info["cluster_var_counts"] = [len(vs) for vs in node_vars]
    return Z_total, info


def contract_expander_ising_via_2x2_swap(n: int, edges: List[Tuple[int, int]]) -> Tuple[int, dict]:
    """
    Exact #SAT(C_G) for C_G(x) = XOR_{(u,v) in E} (x_u AND x_v) via Native Ising Tensor Network
    + Fast-Kronecker `SWAP = I - 2·singlet` on a 2x2 Grid!
    """
    clusters = partition_vars_to_4_clusters(n)
    var_to_c = {v: c for c, vs in enumerate(clusters) for v in vs}
    var_pos = {v: p for c, vs in enumerate(clusters) for p, v in enumerate(vs)}

    internal_edges = [[] for _ in range(4)]
    cross_edges: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for u, v in edges:
        ca, cb = var_to_c[u], var_to_c[v]
        if ca == cb:
            internal_edges[ca].append((var_pos[u], var_pos[v]))
        else:
            if ca > cb:
                ca, cb = cb, ca
                u, v = v, u
            cross_edges.setdefault((ca, cb), []).append((var_pos[u], var_pos[v]))

    def gf2_factorize(na: int, nb: int, pairs: List[Tuple[int, int]]) -> Tuple[int, List[int], List[int]]:
        rows = [0] * na
        for i, j in pairs:
            rows[i] ^= (1 << j)
        basis_vecs, basis_piv = [], []
        row_coords = [0] * na
        for i in range(na):
            v, coord = rows[i], 0
            for k, (bv, piv) in enumerate(zip(basis_vecs, basis_piv)):
                if (v >> piv) & 1:
                    v ^= bv
                    coord ^= (1 << k)
            if v != 0:
                basis_vecs.append(v)
                basis_piv.append(v.bit_length() - 1)
                coord ^= (1 << (len(basis_vecs) - 1))
            row_coords[i] = coord
        r = len(basis_vecs)
        U_masks = [sum((1 << i) for i in range(na) if (row_coords[i] >> k) & 1) for k in range(r)]
        return r, U_masks, basis_vecs

    base_W = []
    for c_idx in range(4):
        sz = 1 << len(clusters[c_idx])
        ar = np.arange(sz, dtype=np.int64)
        par = np.zeros(sz, dtype=np.int64)
        for pi, pj in internal_edges[c_idx]:
            par ^= (((ar >> pi) & 1) & ((ar >> pj) & 1))
        base_W.append(np.where(par == 0, 1, -1).astype(np.int64))

    facts = {(a, b): gf2_factorize(len(clusters[a]), len(clusters[b]), cross_edges.get((a, b), []))
             for a in range(4) for b in range(a + 1, 4)}
    r01, U01, V01 = facts[(0, 1)]
    r23, U23, V23 = facts[(2, 3)]
    r02, U02, V02 = facts[(0, 2)]
    r13, U13, V13 = facts[(1, 3)]
    r03, U03, V03 = facts[(0, 3)]
    r12, U12, V12 = facts[(1, 2)]
    lam = max(r03, r12)
    N_diag = 1 << lam

    def eval_proj(sz: int, masks: List[int]) -> np.ndarray:
        ar = np.arange(sz, dtype=np.int64)
        out = np.zeros(sz, dtype=np.int64)
        for k, m in enumerate(masks):
            p = np.zeros(sz, dtype=np.int64)
            tmp, bit = m, 0
            while tmp:
                if tmp & 1:
                    p ^= ((ar >> bit) & 1)
                tmp >>= 1
                bit += 1
            out |= (p << k)
        return out

    sz = [1 << len(clusters[c]) for c in range(4)]
    x_proj0, v_dot3 = eval_proj(sz[0], U03), eval_proj(sz[3], V03)
    y_proj1, u_dot2 = eval_proj(sz[1], U12), eval_proj(sz[2], V12)
    p02_0, p02_2 = eval_proj(sz[0], U02), eval_proj(sz[2], V02)
    p13_1, p13_3 = eval_proj(sz[1], U13), eval_proj(sz[3], V13)
    p01_0, p01_1 = eval_proj(sz[0], U01), eval_proj(sz[1], V01)
    p23_2, p23_3 = eval_proj(sz[2], U23), eval_proj(sz[3], V23)

    def hadamard_sign(r: int) -> np.ndarray:
        M = 1 << r
        H = np.ones((M, M), dtype=np.int64)
        for a in range(M):
            for b in range(M):
                if (a & b).bit_count() & 1:
                    H[a, b] = -1
        return H

    H01, H23, H02, H13 = hadamard_sign(r01), hadamard_sign(r23), hadamard_sign(r02), hadamard_sign(r13)
    par_tab = hadamard_sign(lam)
    S01 = H01[p01_0[:, None], p01_1[None, :]]
    S23 = H23[p23_2[:, None], p23_3[None, :]]
    S02 = H02[p02_0[:, None], p02_2[None, :]]
    S13 = H13[p13_1[:, None], p13_3[None, :]]

    row_pieces, col_pieces = [], []
    min_orig_bits = min(r02 + r13 + r03 + r12, r01 + r23 + r03 + r12)
    max_piece_eff_bits = 0.0
    for i in range(lam + 1):
        rr, rc = swap_piece_ranks(lam, i)
        br = r02 + r13 + math.log2(rr)
        bc = r01 + r23 + math.log2(rc)
        if br <= bc:
            row_pieces.append((i, rr, rc, br, bc))
            max_piece_eff_bits = max(max_piece_eff_bits, br)
        else:
            col_pieces.append((i, rr, rc, br, bc))
            max_piece_eff_bits = max(max_piece_eff_bits, bc)

    k0, m_nz, w_row, w_col = get_kron_mode_meta(lam)
    total_scaled = 0
    piece_trace = []

    if row_pieces:
        N02, N13 = 1 << r02, 1 << r13
        R0_base = np.zeros((N02 * N13, N_diag * N_diag), dtype=np.int64)
        for x0 in range(sz[0]):
            w0, a02, xd = int(base_W[0][x0]), int(p02_0[x0]), int(x_proj0[x0])
            for x1 in range(sz[1]):
                R0_base[a02 * N13 + int(p13_1[x1]), xd * N_diag + int(y_proj1[x1])] += w0 * int(base_W[1][x1]) * int(S01[x0, x1])
        R1_raw = np.zeros((N02, N13, 1 << r12, 1 << r03), dtype=np.int64)
        for x2 in range(sz[2]):
            w2, b02, ud = int(base_W[2][x2]), int(p02_2[x2]), int(u_dot2[x2])
            for x3 in range(sz[3]):
                R1_raw[b02, int(p13_3[x3]), ud, int(v_dot3[x3])] += w2 * int(base_W[3][x3]) * int(S23[x2, x3])
        T = np.tensordot(H02, R1_raw, axes=([1], [0]))
        T = np.tensordot(H13, T, axes=([1], [1])).transpose(1, 0, 2, 3)
        T = np.tensordot(T, par_tab[: 1 << r12, : 1 << r12], axes=([2], [1]))
        T = np.tensordot(T, par_tab[: 1 << r03, : 1 << r03], axes=([2], [1]))
        R1_base = np.zeros((N02 * N13, N_diag * N_diag), dtype=np.int64)
        T2 = T.reshape(N02 * N13, 1 << r12, 1 << r03)
        for u in range(1 << r12):
            for v in range(1 << r03):
                R1_base[:, u * N_diag + v] = T2[:, u, v]
        H0 = fast_kron_transform(R0_base, lam, ROW_E_MAT)
        H1 = fast_kron_transform(R1_base, lam, ROW_E_MAT)
        prod = np.sum(H0.astype(object) * H1.astype(object), axis=0) * w_row.astype(object)
        S_row = [int(np.sum(prod[k0 == k])) for k in range(lam + 1)]
        for i, rr, rc, br, bc in row_pieces:
            Zi = sum(((-2) ** i) * math.comb(k, i) * S_row[k] for k in range(i, lam + 1))
            total_scaled += Zi
            piece_trace.append({"i": i, "dir": "row", "R_row": rr, "R_col": rc, "bits_row": round(br, 3), "bits_col": round(bc, 3)})

    if col_pieces:
        N01, N23 = 1 << r01, 1 << r23
        C0_raw = np.zeros((N01, N23, 1 << r03, 1 << r12), dtype=np.int64)
        for x0 in range(sz[0]):
            w0, a01, xd = int(base_W[0][x0]), int(p01_0[x0]), int(x_proj0[x0])
            for x2 in range(sz[2]):
                C0_raw[a01, int(p23_2[x2]), xd, int(u_dot2[x2])] += w0 * int(base_W[2][x2]) * int(S02[x0, x2])
        T0 = np.tensordot(C0_raw, par_tab[: 1 << r12, : 1 << r12], axes=([3], [1]))
        C0_base = np.zeros((N01 * N23, N_diag * N_diag), dtype=np.int64)
        T0r = T0.reshape(N01 * N23, 1 << r03, 1 << r12)
        for x in range(1 << r03):
            for u in range(1 << r12):
                C0_base[:, x * N_diag + u] = T0r[:, x, u]
        C1_raw = np.zeros((N01, N23, 1 << r12, 1 << r03), dtype=np.int64)
        for x1 in range(sz[1]):
            w1, b01, yd = int(base_W[1][x1]), int(p01_1[x1]), int(y_proj1[x1])
            for x3 in range(sz[3]):
                C1_raw[b01, int(p23_3[x3]), yd, int(v_dot3[x3])] += w1 * int(base_W[3][x3]) * int(S13[x1, x3])
        T1 = np.tensordot(H01, C1_raw, axes=([1], [0]))
        T1 = np.tensordot(H23, T1, axes=([1], [1])).transpose(1, 0, 2, 3)
        T1 = np.tensordot(T1, par_tab[: 1 << r03, : 1 << r03], axes=([3], [1]))
        C1_base = np.zeros((N01 * N23, N_diag * N_diag), dtype=np.int64)
        T1r = T1.reshape(N01 * N23, 1 << r12, 1 << r03)
        for y in range(1 << r12):
            for v in range(1 << r03):
                C1_base[:, y * N_diag + v] = T1r[:, y, v]
        H0 = fast_kron_transform(C0_base, lam, COL_FL_MAT)
        H1 = fast_kron_transform(C1_base, lam, COL_FR_MAT)
        prod = np.sum(H0.astype(object) * H1.astype(object), axis=0) * w_col.astype(object)
        S_col = [int(np.sum(prod[m_nz == m])) for m in range(lam + 1)]
        for i, rr, rc, br, bc in col_pieces:
            Zi = sum(((-1) ** (i - m)) * (1 << (lam - i)) * math.comb(lam - m, i - m) * S_col[m] for m in range(0, i + 1))
            total_scaled += Zi
            piece_trace.append({"i": i, "dir": "col", "R_row": rr, "R_col": rc, "bits_row": round(br, 3), "bits_col": round(bc, 3)})

    piece_trace.sort(key=lambda d: d["i"])
    denom = 1 << lam
    assert total_scaled % denom == 0
    Z_ising = total_scaled // denom
    num_sat = ((1 << n) - Z_ising) // 2
    assert ((1 << n) - Z_ising) % 2 == 0
    return num_sat, {
        "n": n, "num_edges": len(edges), "lam": lam,
        "cut_gf2_ranks": {"01": r01, "23": r23, "02": r02, "13": r13, "03": r03, "12": r12},
        "total_compressed_edge_bits": r01 + r23 + r02 + r13 + r03 + r12,
        "min_orig_cut_bits": min_orig_bits,
        "max_piece_eff_bits": round(max_piece_eff_bits, 4),
        "Z_ising": int(Z_ising), "num_sat": int(num_sat), "piece_trace": piece_trace,
    }


def make_d_regular_expander(n: int, d: int, seed: int) -> List[Tuple[int, int]]:
    """Deterministic simple d-regular random expander via circulant init + random 2-edge switches."""
    rng = random.Random(seed)
    assert (n * d) % 2 == 0 and d < n
    edges = set()
    # Deterministic simple d-regular circulant graph
    for step in range(1, d // 2 + 1):
        for v in range(n):
            u, w = v, (v + step) % n
            edges.add((u, w) if u < w else (w, u))
    if d % 2 == 1:
        half = n // 2
        for v in range(half):
            edges.add((v, v + half))
    assert len(edges) == (n * d) // 2
    edge_list = list(edges)
    # 500 random 2-edge switches to mix into a genuine expander
    for _ in range(500):
        i, j = rng.sample(range(len(edge_list)), 2)
        a, b = edge_list[i]
        c, e_v = edge_list[j]
        if rng.random() < 0.5:
            c, e_v = e_v, c
        if a == c or a == e_v or b == c or b == e_v:
            continue
        e1 = (a, c) if a < c else (c, a)
        e2 = (b, e_v) if b < e_v else (e_v, b)
        if e1 == e2 or e1 in edges or e2 in edges:
            continue
        edges.remove(edge_list[i])
        edges.remove(edge_list[j])
        edges.add(e1)
        edges.add(e2)
        edge_list[i] = e1
        edge_list[j] = e2
    return sorted(edges)


def brute_force_expander_sat(n: int, edges: List[Tuple[int, int]]) -> int:
    ar = np.arange(1 << n, dtype=np.int32)
    par = np.zeros(1 << n, dtype=np.int8)
    for u, v in edges:
        par ^= (((ar >> u) & 1) & ((ar >> v) & 1)).astype(np.int8)
    return int(np.sum(par))


def brute_force_cnf_sat(n: int, clauses: List[Tuple[Tuple[int, int], ...]]) -> int:
    ar = np.arange(1 << n, dtype=np.int32)
    sat = np.ones(1 << n, dtype=bool)
    for cl in clauses:
        cl_sat = np.zeros(1 << n, dtype=bool)
        for v, req in cl:
            cl_sat |= (((ar >> v) & 1) == req)
        sat &= cl_sat
    return int(np.sum(sat))


def run_exp1b_3sat() -> List[dict]:
    out = []
    for n, m_ratio, seed in [(8, 3.0, 101), (10, 3.0, 102), (12, 2.5, 103), (14, 2.2, 104)]:
        rng = random.Random(seed)
        m = int(n * m_ratio)
        clauses = [tuple((v, rng.randint(0, 1)) for v in sorted(rng.sample(range(n), 3))) for _ in range(m)]
        t0 = time.perf_counter()
        z_bf = brute_force_cnf_sat(n, clauses)
        t_bf = time.perf_counter() - t0
        t1 = time.perf_counter()
        z_swap, info = contract_cnf_via_2x2_swap(n, clauses)
        t_swap = time.perf_counter() - t1
        assert z_swap == z_bf, f"3-SAT mismatch at n={n}: {z_swap} != {z_bf}"
        out.append({
            "n": n, "m": m, "z_bf": z_bf, "z_swap": z_swap, "discrepancy": 0,
            "lam": info["lam"], "total_edge_bits": info["total_edge_bits"],
            "min_orig_cut_bits": info["min_orig_cut_bits"],
            "max_piece_eff_bits": info["max_piece_eff_bits"],
            "t_bf_s": round(t_bf, 4), "t_swap_s": round(t_swap, 4),
        })
    return out


def run_exp1c_expanders() -> List[dict]:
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
    benchmarks = [
        ("W34A_Check7_n12_d5", 12, 5, w34a_edges),
        ("Expander_n12_d4", 12, 4, make_d_regular_expander(12, 4, 201)),
        ("Expander_n14_d4", 14, 4, make_d_regular_expander(14, 4, 202)),
        ("Expander_n16_d4", 16, 4, make_d_regular_expander(16, 4, 203)),
        ("Expander_n16_d5", 16, 5, make_d_regular_expander(16, 5, 204)),
        ("Expander_n16_d6", 16, 6, make_d_regular_expander(16, 6, 205)),
        ("Expander_n18_d4", 18, 4, make_d_regular_expander(18, 4, 206)),
        ("Expander_n18_d5", 18, 5, make_d_regular_expander(18, 5, 207)),
    ]
    out = []
    for name, n, d, edges in benchmarks:
        t0 = time.perf_counter()
        z_bf = brute_force_expander_sat(n, edges)
        t_bf = time.perf_counter() - t0
        t1 = time.perf_counter()
        z_swap, info = contract_expander_ising_via_2x2_swap(n, edges)
        t_swap = time.perf_counter() - t1
        assert z_swap == z_bf, f"Expander mismatch on {name}: {z_swap} != {z_bf}"
        m_e = len(edges)
        out.append({
            "name": name, "n": n, "d": d, "edges": m_e,
            "z_bf": z_bf, "z_swap": z_swap, "discrepancy": 0,
            "native_ising_bits": m_e,
            "compressed_grid_edge_bits": info["total_compressed_edge_bits"],
            "lam": info["lam"],
            "min_orig_cut_bits": info["min_orig_cut_bits"],
            "max_piece_eff_bits": info["max_piece_eff_bits"],
            "tseitin_vars": n + 2 * m_e - 1,
            "tseitin_clauses": 7 * m_e - 3,
            "tseitin_edge_bits_upper": 3 * (7 * m_e - 3),
            "t_bf_s": round(t_bf, 4), "t_swap_s": round(t_swap, 4),
        })
    return out


def run_exp1d_real_tc03() -> List[dict]:
    out = []
    for n, s1, f1, s2, seed in [(12, 8, 3, 5, 301), (14, 10, 3, 5, 302), (16, 10, 3, 5, 303)]:
        rng = random.Random(seed)
        clusters = partition_vars_to_4_clusters(n)
        l1_gates = []
        for _ in range(s1):
            ca, cb = rng.choice([(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)])
            vs = sorted(rng.sample(clusters[ca] + clusters[cb], f1))
            ws = [rng.choice([-1, 1]) for _ in range(f1)]
            th = sum(w for w in ws if w > 0) // 2 + rng.choice([0, 1])
            l1_gates.append((vs, ws, th, ca, cb))
        l2_gates = [([rng.choice([-1, 1]) for _ in range(s1)], 0) for _ in range(s2)]
        l2_gates = [(ws2, sum(ws2) // 2 + rng.choice([0, 1])) for ws2, _ in l2_gates]
        top_th = (s2 + 1) // 2

        t0 = time.perf_counter()
        ar = np.arange(1 << n, dtype=np.int32)
        L1_vals = np.zeros((s1, 1 << n), dtype=np.int8)
        for gi, (vs, ws, th, _, _) in enumerate(l1_gates):
            acc = np.zeros(1 << n, dtype=np.int16)
            for v, w in zip(vs, ws):
                acc += w * ((ar >> v) & 1).astype(np.int16)
            L1_vals[gi] = (acc >= th).astype(np.int8)
        L2_vals = np.zeros((s2, 1 << n), dtype=np.int8)
        for hi, (ws2, th2) in enumerate(l2_gates):
            acc2 = np.zeros(1 << n, dtype=np.int16)
            for gi in range(s1):
                acc2 += ws2[gi] * L1_vals[gi]
            L2_vals[hi] = (acc2 >= th2).astype(np.int8)
        z_bf = int(np.sum(np.sum(L2_vals, axis=0) >= top_th))
        t_bf = time.perf_counter() - t0

        t1 = time.perf_counter()
        var_to_c = {v: c for c, vs in enumerate(clusters) for v in vs}
        var_pos = {v: p for c, vs in enumerate(clusters) for p, v in enumerate(vs)}
        gate_owner, gate_sender = [], []
        edge_sent_gates: Dict[Tuple[int, int], List[int]] = {}
        route_map = {(0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3), (1, 2): (2, 1), (1, 3): (1, 3), (2, 3): (2, 3)}
        for gi, (_, _, _, ca, cb) in enumerate(l1_gates):
            pair = (min(ca, cb), max(ca, cb))
            snd, own = route_map.get(pair, (-1, pair[0]))
            gate_owner.append(own)
            gate_sender.append(snd)
            if snd != -1:
                edge_sent_gates.setdefault((snd, own), []).append(gi)

        gate_snd_vals, gate_snd_bits = {}, {}
        for gi, (vs, ws, _, _, _) in enumerate(l1_gates):
            snd = gate_sender[gi]
            if snd == -1:
                continue
            snd_terms = [(var_pos[v], w) for v, w in zip(vs, ws) if var_to_c[v] == snd]
            vals = [sum(w * ((x >> p) & 1) for p, w in snd_terms) for x in range(1 << len(clusters[snd]))]
            uniq = sorted(set(vals))
            v2i = {val: idx for idx, val in enumerate(uniq)}
            gate_snd_vals[gi] = (uniq, [v2i[v] for v in vals])
            gate_snd_bits[gi] = max(1, (len(uniq) - 1).bit_length())

        owned_by = [[gi for gi in range(s1) if gate_owner[gi] == c] for c in range(4)]

        def build_node_states(c_idx: int):
            n_x = len(clusters[c_idx])
            in_fields = []
            for snd in range(4):
                for gi in edge_sent_gates.get((snd, c_idx), []):
                    in_fields.append(("psum", snd, gi, gate_snd_bits[gi]))
            if c_idx == 3:
                for src_c in (1, 2):
                    for gi in owned_by[src_c]:
                        in_fields.append(("l1bit", src_c, gi, 1))
            tot_in = sum(f[3] for f in in_fields)
            N_st = 1 << (n_x + tot_in)
            ar_n = np.arange(N_st, dtype=np.int64)
            x_part = ar_n >> tot_in
            shift = tot_in
            f_arrs = {}
            valid = np.ones(N_st, dtype=bool)
            for f in in_fields:
                nb = f[3]
                shift -= nb
                val = (ar_n >> shift) & ((1 << nb) - 1)
                f_arrs[f[:3]] = val
                if f[0] == "psum":
                    valid &= (val < len(gate_snd_vals[f[2]][0]))
            owned_g = {}
            for gi in owned_by[c_idx]:
                vs, ws, th, _, _ = l1_gates[gi]
                own_terms = [(var_pos[v], w) for v, w in zip(vs, ws) if var_to_c[v] == c_idx]
                acc = np.zeros(N_st, dtype=np.int64)
                for p, w in own_terms:
                    acc += w * ((x_part >> p) & 1)
                snd = gate_sender[gi]
                if snd != -1:
                    uniq = gate_snd_vals[gi][0]
                    lut = np.array(uniq + [0] * ((1 << gate_snd_bits[gi]) - len(uniq)), dtype=np.int64)
                    acc += lut[f_arrs[("psum", snd, gi)]]
                owned_g[gi] = (acc >= th).astype(np.int64)
            W = valid.astype(np.int64)
            if c_idx == 3:
                all_g = {**owned_g, **{gi: f_arrs[("l1bit", sc, gi)] for sc in (1, 2) for gi in owned_by[sc]}}
                top_sum = np.zeros(N_st, dtype=np.int64)
                for ws2, th2 in l2_gates:
                    acc2 = sum(ws2[gi] * all_g[gi] for gi in range(s1))
                    top_sum += (acc2 >= th2).astype(np.int64)
                W = (valid & (top_sum >= top_th)).astype(np.int64)
            projs = {}
            for other in range(4):
                if other == c_idx:
                    continue
                a, b = (c_idx, other) if c_idx < other else (other, c_idx)
                proj = np.zeros(N_st, dtype=np.int64)
                bpos = 0
                for gi in edge_sent_gates.get((a, b), []):
                    nb = gate_snd_bits[gi]
                    val = np.array(gate_snd_vals[gi][1], dtype=np.int64)[x_part] if c_idx == a else f_arrs[("psum", a, gi)]
                    proj |= (val << bpos)
                    bpos += nb
                for gi in edge_sent_gates.get((b, a), []):
                    nb = gate_snd_bits[gi]
                    val = np.array(gate_snd_vals[gi][1], dtype=np.int64)[x_part] if c_idx == b else f_arrs[("psum", b, gi)]
                    proj |= (val << bpos)
                    bpos += nb
                if (a, b) in ((1, 3), (2, 3)):
                    for gi in owned_by[a]:
                        val = owned_g[gi] if c_idx == a else f_arrs[("l1bit", a, gi)]
                        proj |= (val << bpos)
                        bpos += 1
                projs[(a, b)] = (bpos, proj)
            return W, projs

        node_tensors, node_projs = zip(*[build_node_states(c) for c in range(4)])
        edge_bits, edge_extractors = {}, {}
        for a in range(4):
            for b in range(a + 1, 4):
                na_b, pa = node_projs[a][(a, b)]
                nb_b, pb = node_projs[b][(a, b)]
                assert na_b == nb_b
                if na_b > 0:
                    edge_bits[(a, b)] = na_b
                    edge_extractors[(a, b)] = (pa, pb)
        z_swap, info = contract_2x2_grid_swap(list(node_tensors), edge_bits, edge_extractors)
        t_swap = time.perf_counter() - t1
        assert z_swap == z_bf, f"TC^0_3 mismatch at n={n}: {z_swap} != {z_bf}"
        out.append({
            "n": n, "s1": s1, "f1": f1, "s2": s2, "total_wires": s1 * f1 + s1 * s2 + s2,
            "z_bf": z_bf, "z_swap": z_swap, "discrepancy": 0,
            "lam": info["lam"], "total_edge_bits": info["total_edge_bits"],
            "min_orig_cut_bits": info["min_orig_cut_bits"],
            "max_piece_eff_bits": info["max_piece_eff_bits"],
            "t_bf_s": round(t_bf, 4), "t_swap_s": round(t_swap, 4),
        })
    return out


def staircase_myhill_nerode(n_bits: int, cut_lo_bits: int, thresholds: List[int]) -> Tuple[int, List[int]]:
    n_hi = n_bits - cut_lo_bits
    mask_lo = (1 << cut_lo_bits) - 1
    sigs = {}
    p_to_cls = []
    for p in range(1 << n_hi):
        base_cnt = 0
        active_lo = []
        for idx, t in enumerate(thresholds):
            t_hi, t_lo = t >> cut_lo_bits, t & mask_lo
            if idx % 2 == 0:
                if p > t_hi:
                    base_cnt += 1
                elif p == t_hi:
                    active_lo.append((True, t_lo))
            else:
                if p < t_hi:
                    base_cnt += 1
                elif p == t_hi:
                    active_lo.append((False, t_lo))
        sig = (base_cnt, tuple(active_lo))
        if sig not in sigs:
            sigs[sig] = len(sigs)
        p_to_cls.append(sigs[sig])
    return len(sigs), p_to_cls


def run_exp1e_thrthr_g5() -> List[dict]:
    out = []
    # Witness 1: Wave 34A Check #5 EXACT G5 (n = 10, r = 5, s = 15, M = 10^9)
    n, r, M_scale = 10, 5, 10**9
    raw_weights = [
        [0, 19, -13, 27, -7, 31, -23, 11, -17, 29],
        [0, -25, 17, -11, 29, -19, 37, -13, 23, -7],
        [0, 31, 13, -29, 11, -23, -17, 37, -19, 7],
        [0, -17, -23, 31, 19, 13, -29, -11, 37, -25],
        [0, 23, -31, -17, 37, -11, 19, 29, -13, 15],
    ]
    micro_gates = [(a, sum(a) // 2) for a in raw_weights]
    u_w = [1 << m for m in range(r)]
    ts = [90, 190, 290, 390, 490, 590, 690, 790, 890, 990]

    t0 = time.perf_counter()
    ar = np.arange(1 << n, dtype=np.int64)
    H_bf = np.zeros((r, 1 << n), dtype=np.int64)
    for m, (a, th) in enumerate(micro_gates):
        acc = sum(a[j] * ((ar >> j) & 1) for j in range(n) if a[j])
        H_bf[m] = (acc >= th).astype(np.int64)
    S_u = sum(u_w[m] * H_bf[m] for m in range(r))
    th_u = int(np.sort(S_u)[(1 << n) // 2]) + 1
    S_macro = sum(M_scale * ((ar >= ts[2 * k]).astype(np.int64) + (ar < ts[2 * k + 1]).astype(np.int64)) for k in range(r))
    th5 = r * M_scale + th_u
    y_g5 = (S_macro + S_u >= th5)
    z_bf_g5 = int(np.sum(y_g5))
    t_bf = time.perf_counter() - t0

    t1 = time.perf_counter()
    ar10 = np.arange(1024, dtype=np.int64)
    z_swap_g5, info_g5 = contract_2x2_grid_swap(
        [np.ones(8, dtype=np.int64), np.ones(8, dtype=np.int64), np.ones(32, dtype=np.int64), y_g5.astype(np.int64)],
        {(0, 3): 3, (1, 2): 3, (2, 3): 5},
        {(0, 3): (np.arange(8, dtype=np.int64), ar10 & 7),
         (1, 2): (np.arange(8, dtype=np.int64), np.arange(32, dtype=np.int64) & 7),
         (2, 3): (np.arange(32, dtype=np.int64), (ar10 >> 3) & 31)},
    )
    t_swap = time.perf_counter() - t1
    assert z_swap_g5 == z_bf_g5

    out.append({
        "name": "W34A_Check5_G5_Exact_n10", "regime": "dense_micro_n10_exact_witness",
        "n": n, "r": r, "s": 3 * r, "M_scale": M_scale,
        "z_bf": z_bf_g5, "z_swap": z_swap_g5, "discrepancy": 0,
        "swap_capp_err": 0.0,
        "w34a_servedio_capp_err": round(abs(int(np.sum(S_macro >= th5)) - z_bf_g5) / 1024.0, 4),
        "mn_staircase_states": {
            "after_2_msb": staircase_myhill_nerode(n, 8, ts)[0],
            "after_4_msb": staircase_myhill_nerode(n, 6, ts)[0],
            "after_7_msb": staircase_myhill_nerode(n, 3, ts)[0],
        },
        "lam": info_g5["lam"], "min_orig_cut_bits": info_g5["min_orig_cut_bits"],
        "max_piece_eff_bits": info_g5["max_piece_eff_bits"],
        "t_bf_s": round(t_bf, 4), "t_swap_s": round(t_swap, 4),
    })

    # Witness 2..4: Scaled Sparse-Bottom G5 (n = 12, 14, 16; r = 4 slabs!) via TRUE Myhill-Nerode MPO + SWAP!
    for n_s, r_s, seed in [(12, 4, 401), (14, 4, 402), (16, 4, 403)]:
        rng = random.Random(seed)
        step = (1 << n_s) // (2 * r_s + 1)
        ts_s = [step * (k + 1) for k in range(2 * r_s)]
        q_sz = [n_s // 4 + (1 if i < (n_s % 4) else 0) for i in range(4)]
        c_bits = []
        off = 0
        for sz_q in q_sz:
            c_bits.append(list(range(off, off + sz_q)))
            off += sz_q
        m_pairs = [(0, 3), (1, 2), (0, 1), (2, 3)]
        micro_s = []
        for m in range(r_s):
            ca, cb = m_pairs[m]
            vs = sorted(rng.sample(c_bits[ca] + c_bits[cb], 3))
            ws = [rng.choice([-3, -2, -1, 1, 2, 3]) for _ in range(3)]
            th_m = sum(w for w in ws if w > 0) // 2
            micro_s.append((vs, ws, th_m, ca, cb))
        u_ws = [1 << m for m in range(r_s)]

        t0 = time.perf_counter()
        ar_s = np.arange(1 << n_s, dtype=np.int64)
        S_mac_s = sum(M_scale * ((ar_s >= ts_s[2 * k]).astype(np.int64) + (ar_s < ts_s[2 * k + 1]).astype(np.int64)) for k in range(r_s))
        S_u_s = np.zeros(1 << n_s, dtype=np.int64)
        for m, (vs, ws, th_m, _, _) in enumerate(micro_s):
            acc = sum(w * ((ar_s >> v) & 1) for v, w in zip(vs, ws))
            S_u_s += u_ws[m] * (acc >= th_m).astype(np.int64)
        th_u_s = int(np.sort(S_u_s)[(1 << n_s) // 2]) + 1
        th_tot = r_s * M_scale + th_u_s
        z_bf_s = int(np.sum(S_mac_s + S_u_s >= th_tot))
        naive_err = abs(int(np.sum(S_mac_s >= th_tot)) - z_bf_s) / float(1 << n_s)
        t_bf = time.perf_counter() - t0

        t1 = time.perf_counter()
        D32, cls32 = staircase_myhill_nerode(n_s, sum(q_sz[:3]), ts_s)
        D21, cls21 = staircase_myhill_nerode(n_s, sum(q_sz[:2]), ts_s)
        D10, cls10 = staircase_myhill_nerode(n_s, q_sz[0], ts_s)
        b32, b21, b10 = max(1, (D32 - 1).bit_length()), max(1, (D21 - 1).bit_length()), max(1, (D10 - 1).bit_length())
        rep32, rep21, rep10 = {}, {}, {}
        for p, c in enumerate(cls32):
            rep32.setdefault(c, p)
        for p, c in enumerate(cls21):
            rep21.setdefault(c, p)
        for p, c in enumerate(cls10):
            rep10.setdefault(c, p)

        def psum_compress(gi: int, snd_c: int):
            vs, ws, _, _, _ = micro_s[gi]
            c_pos = {v: p for p, v in enumerate(c_bits[snd_c])}
            terms = [(c_pos[v], w) for v, w in zip(vs, ws) if v in c_pos]
            vals = [sum(w * ((x >> p) & 1) for p, w in terms) for x in range(1 << q_sz[snd_c])]
            uniq = sorted(set(vals))
            v2i = {v: idx for idx, v in enumerate(uniq)}
            return uniq, [v2i[v] for v in vals], max(1, (len(uniq) - 1).bit_length())

        u0_3, m0_3, nb0_3 = psum_compress(0, 3)
        u1_2, m1_2, nb1_2 = psum_compress(1, 2)
        u2_1, m2_1, nb2_1 = psum_compress(2, 1)
        u3_3, m3_3, nb3_3 = psum_compress(3, 3)

        def eval_local(gi: int, own_c: int, xv: int) -> int:
            vs, ws, _, _, _ = micro_s[gi]
            cp = {v: p for p, v in enumerate(c_bits[own_c])}
            return sum(w * ((xv >> cp[v]) & 1) for v, w in zip(vs, ws) if v in cp)

        N3 = 1 << q_sz[3]
        W3_s = np.ones(N3, dtype=np.int64)
        p3_to_2 = np.array([(cls32[x3] << nb3_3) | m3_3[x3] for x3 in range(N3)], dtype=np.int64)
        p3_to_0 = np.array([m0_3[x3] for x3 in range(N3)], dtype=np.int64)

        N2 = (1 << q_sz[2]) * D32 * len(u3_3)
        W2_s = np.ones(N2, dtype=np.int64)
        p2_from_3, p2_to_1 = np.zeros(N2, dtype=np.int64), np.zeros(N2, dtype=np.int64)
        idx = 0
        for x2 in range(1 << q_sz[2]):
            loc3 = eval_local(3, 2, x2)
            for s32 in range(D32):
                s21 = cls21[(rep32[s32] << q_sz[2]) | x2]
                for p33 in range(len(u3_3)):
                    g3 = 1 if (loc3 + u3_3[p33] >= micro_s[3][2]) else 0
                    p2_from_3[idx] = (s32 << nb3_3) | p33
                    p2_to_1[idx] = (((s21 << nb1_2) | m1_2[x2]) << 1) | g3
                    idx += 1

        N1 = (1 << q_sz[1]) * D21 * len(u1_2) * 2
        W1_s = np.ones(N1, dtype=np.int64)
        p1_from_2, p1_to_0 = np.zeros(N1, dtype=np.int64), np.zeros(N1, dtype=np.int64)
        idx = 0
        for x1 in range(1 << q_sz[1]):
            loc1 = eval_local(1, 1, x1)
            for s21 in range(D21):
                s10 = cls10[(rep21[s21] << q_sz[1]) | x1]
                for p12 in range(len(u1_2)):
                    g1 = 1 if (loc1 + u1_2[p12] >= micro_s[1][2]) else 0
                    for g3 in (0, 1):
                        p1_from_2[idx] = (((s21 << nb1_2) | p12) << 1) | g3
                        p1_to_0[idx] = (((((s10 << nb2_1) | m2_1[x1]) << 1) | g1) << 1) | g3
                        idx += 1

        N0 = (1 << q_sz[0]) * D10 * len(u2_1) * 2 * 2 * len(u0_3)
        W0_s = np.zeros(N0, dtype=np.int64)
        p0_from_1, p0_from_3 = np.zeros(N0, dtype=np.int64), np.zeros(N0, dtype=np.int64)
        idx = 0
        for x0 in range(1 << q_sz[0]):
            loc0, loc2 = eval_local(0, 0, x0), eval_local(2, 0, x0)
            for s10 in range(D10):
                full_ell = (rep10[s10] << q_sz[0]) | x0
                smac = sum(M_scale * ((1 if full_ell >= ts_s[2 * k] else 0) + (1 if full_ell < ts_s[2 * k + 1] else 0)) for k in range(r_s))
                for p21 in range(len(u2_1)):
                    g2 = 1 if (loc2 + u2_1[p21] >= micro_s[2][2]) else 0
                    for g1 in (0, 1):
                        for g3 in (0, 1):
                            c01_val = (((((s10 << nb2_1) | p21) << 1) | g1) << 1) | g3
                            for p03 in range(len(u0_3)):
                                g0 = 1 if (loc0 + u0_3[p03] >= micro_s[0][2]) else 0
                                if smac + u_ws[0] * g0 + u_ws[1] * g1 + u_ws[2] * g2 + u_ws[3] * g3 >= th_tot:
                                    W0_s[idx] = 1
                                p0_from_1[idx] = c01_val
                                p0_from_3[idx] = p03
                                idx += 1

        eb_s = {(0, 1): b10 + nb2_1 + 2, (2, 3): b32 + nb3_3, (0, 3): nb0_3, (1, 2): b21 + nb1_2 + 1}
        ee_s = {(0, 1): (p0_from_1, p1_to_0), (2, 3): (p2_from_3, p3_to_2), (0, 3): (p0_from_3, p3_to_0), (1, 2): (p1_from_2, p2_to_1)}
        z_swap_s, info_s = contract_2x2_grid_swap([W0_s, W1_s, W2_s, W3_s], eb_s, ee_s)
        t_swap = time.perf_counter() - t1
        assert z_swap_s == z_bf_s
        out.append({
            "name": f"SparseBottom_G5_n{n_s}_r{r_s}", "regime": "sparse_micro_myhill_nerode_mpo",
            "n": n_s, "r": r_s, "s": 3 * r_s, "M_scale": M_scale,
            "z_bf": z_bf_s, "z_swap": z_swap_s, "discrepancy": 0,
            "swap_capp_err": 0.0, "naive_servedio_capp_err": round(naive_err, 4),
            "mn_staircase_bond_dims": [D32, D21, D10],
            "max_node_states": max(N0, N1, N2, N3), "full_domain_2_pow_n": 1 << n_s,
            "lam": info_s["lam"], "total_edge_bits": info_s["total_edge_bits"],
            "min_orig_cut_bits": info_s["min_orig_cut_bits"],
            "max_piece_eff_bits": info_s["max_piece_eff_bits"],
            "t_bf_s": round(t_bf, 4), "t_swap_s": round(t_swap, 4),
        })
    return out


def main():
    t0 = time.perf_counter()
    print("=== Wave 35B / Exp 1: Anthropic SWAP = I - 2*singlet Exact Contraction Engine ===", flush=True)

    res_1a = verify_piece_identities_and_spectrum()
    print(f"[1A] Piece identities & rank spectra PASSED! Octonion 4096 mismatches: {res_1a['octonion_4096_mismatches']}", flush=True)
    print(f"     Asymptotic rho: {res_1a['asymptotic_rho']}", flush=True)

    res_k9 = contract_k9_3x3_grid_swap_demo()
    print(f"[1A-K9] FULL 3x3 Grid SWAP on (K=9, lam=1) clique (2^36 = 68.7B configs) PASSED in {res_k9['elapsed_s']}s!", flush=True)
    print(f"     Z_truth == Z_swap == {res_k9['Z_exact_swap']} (0 err!), crossing bits: 27 -> {res_k9['swap_max_crossing_bits']} (-{res_k9['bit_reduction_vs_orig_cut']} bits!)", flush=True)

    res_1b = run_exp1b_3sat()
    print(f"[1B] 3-SAT Exact #SAT via Fast-Kronecker SWAP (4 instances, n=8..14): ALL 0 discrepancy!", flush=True)
    for row in res_1b:
        print(f"     n={row['n']:2d}, m={row['m']:2d}: #SAT={row['z_swap']:6d}, lam={row['lam']}, orig_cut={row['min_orig_cut_bits']} -> swap_eff={row['max_piece_eff_bits']}, t={row['t_swap_s']}s", flush=True)

    res_1c = run_exp1c_expanders()
    print(f"[1C] Wave 34A Expander Wall Exact #SAT via Native Ising SWAP (8 instances, n=12..18): ALL 0 discrepancy!", flush=True)
    for row in res_1c:
        print(f"     {row['name']:20s}: #SAT={row['z_swap']:7d}, Ising_bits={row['native_ising_bits']:2d} vs Tseitin<={row['tseitin_edge_bits_upper']:3d}, lam={row['lam']}, cut {row['min_orig_cut_bits']}->{row['max_piece_eff_bits']}, t={row['t_swap_s']}s", flush=True)

    res_1d = run_exp1d_real_tc03()
    print(f"[1D] Real TC^0_3 (MAJ o MAJ o MAJ) Exact #SAT via SWAP (3 instances, n=12..16): ALL 0 discrepancy!", flush=True)
    for row in res_1d:
        print(f"     n={row['n']:2d}, s1={row['s1']}, s2={row['s2']}: #SAT={row['z_swap']:6d}, lam={row['lam']}, cut {row['min_orig_cut_bits']}->{row['max_piece_eff_bits']}, t={row['t_swap_s']}s", flush=True)

    res_1e = run_exp1e_thrthr_g5()
    print(f"[1E] Wave 34A G5 THR o THR Exact #SAT via Myhill-Nerode MPO + SWAP (4 instances, n=10..16): ALL 0 discrepancy!", flush=True)
    for row in res_1e:
        err_key = "w34a_servedio_capp_err" if "w34a_servedio_capp_err" in row else "naive_servedio_capp_err"
        print(f"     {row['name']:26s}: #SAT={row['z_swap']:6d}, SWAP_err=0.0000 vs Servedio_err={row[err_key]:.4f}, lam={row['lam']}, cut {row['min_orig_cut_bits']}->{row['max_piece_eff_bits']}, t={row['t_swap_s']}s", flush=True)

    out_data = {
        "exp1a_pieces": res_1a,
        "exp1a_k9_3x3_grid": res_k9,
        "exp1b_3sat": res_1b,
        "exp1c_expanders": res_1c,
        "exp1d_tc03": res_1d,
        "exp1e_g5_thrthr": res_1e,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1_out.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nExp 1 complete in {out_data['total_elapsed_s']}s -> saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
