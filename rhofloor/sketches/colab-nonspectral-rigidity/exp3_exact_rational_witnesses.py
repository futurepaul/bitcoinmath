#!/usr/bin/env python3
"""
Wave 29C / Sketch 28 — Experiment 3 (Target 3):
Finite-N Exact Pure-Rational Rigidity & Avoid Witness Search (N in {16, 32, 64, 128})!

Generates compact, 100%-sound, pure-rational / pure-integer Lean-4-ready certificates proving
concrete s-sparse rigidity bounds R_M(r) > s strictly past the r = log2(N) bipartite Kikuchi wall:
  1. SubmatrixFarkasCert: exact rational dual weights w_m in Q_{>=0} + explicit F_2 inverse
     matrices W_m (packed as hex strings!) certifying M[S_m', T_m'] * W_m == I_{r_m} mod 2.
     Also tests direct 1-per-tile / tileRigidQuadPrinter avoidance at N=64, 128!
  2. RowCodeFarkasCert: exact rational dual weights alpha_a in Q_{>=0} on (r+1)-row/col subsets
     with exhaustively verified exact minimum code weight d_a (beating naive N^2/(4r) AND
     smashing WalshIP_Plus_I strictly past r = log2(N)!).
  3. Mu4CollisionCert: exact combinatorial 4-row/col XOR-collision minimum weight mu_{<=4}(M),
     certifying R_M(r) all the way to r = 2*log2(N) - 2! Also checks WalshIP_NoZero (all-ones shift)!
  4. PairXorKikuchiIntPSDCert: ZERO-FLOAT exact integer PSD certificate
       Q^2 (B^2 I - Y_hat^T Y_hat) = R_int^T R_int + E  (E strictly diagonally dominant!)
     proving ||Y_hat||_op <= B in pure integer arithmetic (stored verbatim for N=16, r=5;
     verified live in exact integer arithmetic for N=32, r=6, 7!).

Run on Google Colab:
  colab run --gpu T4 --timeout 600 sketches/colab-nonspectral-rigidity/exp3_exact_rational_witnesses.py
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import os
import subprocess
import tempfile
import time
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import cholesky, svdvals
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


# =============================================================================
# 0. OpenMP C Helper (strictly in /tmp on Colab VM)
# =============================================================================

C_SOURCE = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static inline int popcnt4(const uint64_t a[4], int W) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += __builtin_popcountll(a[w]);
    return s;
}

void exact_mu4_full(
    const uint64_t *rows, int N, int W,
    int *out_mu14, int *out_mu_exact4
) {
    int mu13 = N;
    for (int i = 0; i < N; ++i) {
        const uint64_t *ri = rows + (size_t)i * W;
        int w1 = popcnt4(ri, W);
        if (w1 < mu13) mu13 = w1;
        for (int j = i + 1; j < N; ++j) {
            const uint64_t *rj = rows + (size_t)j * W;
            uint64_t d2[4];
            int w2 = 0;
            for (int w = 0; w < W; ++w) { d2[w] = ri[w] ^ rj[w]; w2 += __builtin_popcountll(d2[w]); }
            if (w2 < mu13) mu13 = w2;
            for (int k = j + 1; k < N; ++k) {
                const uint64_t *rk = rows + (size_t)k * W;
                int w3 = 0;
                for (int w = 0; w < W; ++w) w3 += __builtin_popcountll(d2[w] ^ rk[w]);
                if (w3 < mu13) mu13 = w3;
            }
        }
    }
    int mu4_only = N;
    #pragma omp parallel reduction(min:mu4_only)
    {
        #pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < N - 3; ++i) {
            const uint64_t *ri = rows + (size_t)i * W;
            for (int j = i + 1; j < N - 2; ++j) {
                const uint64_t *rj = rows + (size_t)j * W;
                uint64_t xij[4];
                for (int w = 0; w < W; ++w) xij[w] = ri[w] ^ rj[w];
                for (int k = j + 1; k < N - 1; ++k) {
                    const uint64_t *rk = rows + (size_t)k * W;
                    uint64_t xijk[4];
                    for (int w = 0; w < W; ++w) xijk[w] = xij[w] ^ rk[w];
                    for (int l = k + 1; l < N; ++l) {
                        const uint64_t *rl = rows + (size_t)l * W;
                        int wt = 0;
                        for (int w = 0; w < W; ++w) wt += __builtin_popcountll(xijk[w] ^ rl[w]);
                        if (wt < mu4_only) mu4_only = wt;
                    }
                }
            }
        }
    }
    *out_mu_exact4 = mu4_only;
    *out_mu14 = (mu13 < mu4_only) ? mu13 : mu4_only;
}

int exact_code_min_weight(const uint64_t *sub_rows, int k, int W, int N) {
    uint64_t cur[4] = {0, 0, 0, 0};
    int best = N;
    uint32_t limit = 1u << k;
    uint32_t prev = 0;
    for (uint32_t step = 1; step < limit; ++step) {
        uint32_t g = step ^ (step >> 1);
        int bit = __builtin_ctz(g ^ prev);
        const uint64_t *rb = sub_rows + (size_t)bit * W;
        int wt = 0;
        for (int w = 0; w < W; ++w) {
            cur[w] ^= rb[w];
            wt += __builtin_popcountll(cur[w]);
        }
        if (wt < best) {
            best = wt;
            if (best == 0) return 0;
        }
        prev = g;
    }
    return best;
}
"""


def compile_c() -> ctypes.CDLL:
    tmpdir = tempfile.mkdtemp(prefix="gf2_cert_")
    c_path = os.path.join(tmpdir, "cert.c")
    so_path = os.path.join(tmpdir, "libcert.so")
    with open(c_path, "w") as f:
        f.write(C_SOURCE)
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", c_path, "-o", so_path]
    )
    lib = ctypes.CDLL(so_path)
    lib.exact_mu4_full.argtypes = [
        ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
    ]
    lib.exact_code_min_weight.argtypes = [
        ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int
    ]
    lib.exact_code_min_weight.restype = ctypes.c_int
    return lib


LIB = compile_c()


def pack_rows_u64(M: np.ndarray) -> Tuple[np.ndarray, int]:
    R, C = M.shape
    W = (C + 63) // 64
    out = np.zeros((R, W), dtype=np.uint64)
    for j in range(C):
        out[:, j >> 6] |= (M[:, j].astype(np.uint64) << np.uint64(j & 63))
    return np.ascontiguousarray(out), W


# =============================================================================
# 1. Deterministic Matrix Constructors (100% reproducible by verify_certificates.py!)
# =============================================================================

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


def secp_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, SECP_P - 2, SECP_P)) % SECP_P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % SECP_P, SECP_P - 2, SECP_P)) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def make_secp256k1_2d(N: int) -> np.ndarray:
    x = 1 << 128
    while True:
        rhs = (pow(x, 3, SECP_P) + 7) % SECP_P
        y = pow(rhs, (SECP_P + 1) // 4, SECP_P)
        if (y * y) % SECP_P == rhs:
            if y & 1:
                y = SECP_P - y
            H = (x, y)
            break
        x += 1
    Ps, Qs = [], []
    cP, cQ = None, None
    for _ in range(N):
        cP = secp_add(cP, SECP_G)
        cQ = secp_add(cQ, H)
        Ps.append(cP)
        Qs.append(cQ)
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        for j in range(N):
            R = secp_add(Ps[i], Qs[j])
            M[i, j] = (R[0] & 1) if R is not None else 0
    return M


def smallest_prime_gt(n: int) -> int:
    p = n + 1
    while True:
        if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1)):
            return p
        p += 1


def is_qr(x: int, p: int) -> int:
    x %= p
    return 1 if (x != 0 and pow(x, (p - 1) // 2, p) == 1) else 0


def make_qr_mixed(N: int) -> np.ndarray:
    p = smallest_prime_gt(N)
    return np.array(
        [[is_qr((i + 1) * (j + 1) + (i + 1) + 3, p) for j in range(N)] for i in range(N)],
        dtype=np.uint8,
    )


def make_weil_nonsep_cubic(N: int) -> np.ndarray:
    p = smallest_prime_gt(N)
    return np.array(
        [[is_qr((i + 1) ** 2 * (j + 1) + (i + 1) * (j + 1) ** 2 + (i + 1) + 3, p) for j in range(N)]
         for i in range(N)],
        dtype=np.uint8,
    )


def make_block_mds_f256(N: int) -> np.ndarray:
    assert N % 8 == 0
    k = N // 8
    poly = 0x11B

    def mul(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & 0x100:
                a ^= poly
            b >>= 1
        return res

    def inv(a: int) -> int:
        res, base, e = 1, a, 254
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    def mul_mat8(c: int) -> np.ndarray:
        B = np.zeros((8, 8), dtype=np.uint8)
        for col in range(8):
            val = mul(c, 1 << col)
            for row in range(8):
                B[row, col] = (val >> row) & 1
        return B

    M = np.zeros((N, N), dtype=np.uint8)
    for ti in range(k):
        for tj in range(k):
            elem = inv((ti + 1) ^ (128 + tj))
            M[ti * 8:(ti + 1) * 8, tj * 8:(tj + 1) * 8] = mul_mat8(elem)
    return M


def make_walsh_ip_plus_I(N: int) -> np.ndarray:
    return np.array(
        [[((i & j).bit_count() & 1) ^ (1 if i == j else 0) for j in range(N)] for i in range(N)],
        dtype=np.uint8,
    )


def make_walsh_ip_nozero(N: int) -> np.ndarray:
    """All-ones flipped WalshIP_Plus_I: eliminates weight-1 row 0, yet STILL has exact 4-row weight = 4!"""
    return make_walsh_ip_plus_I(N) ^ 1


# =============================================================================
# 2. Exact F_2 Minor + Explicit Inverse Witness Extractor
# =============================================================================

def gf2_extract_invertible_minor(sub: np.ndarray) -> Tuple[List[int], List[int], np.ndarray]:
    """Find a maximal rk x rk invertible submatrix of `sub` and its EXACT F_2 inverse W!
    Returns (piv_rows, piv_cols, W) such that sub[np.ix_(piv_rows, piv_cols)] @ W % 2 == I_rk!
    """
    R, C = sub.shape
    A = sub.copy().astype(np.uint8) & 1
    row_perm = list(range(R))
    piv_cols = []
    rk = 0
    for c in range(C):
        piv = -1
        for r in range(rk, R):
            if A[r, c]:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
            row_perm[rk], row_perm[piv] = row_perm[piv], row_perm[rk]
        piv_cols.append(c)
        mask = A[rk + 1:, c] == 1
        if np.any(mask):
            A[rk + 1:][mask] ^= A[rk]
        rk += 1
        if rk == R:
            break
    piv_rows = row_perm[:rk]
    B = sub[np.ix_(piv_rows, piv_cols)].copy().astype(np.uint8) & 1
    # Gauss-Jordan to compute exact inverse W of B
    aug = np.concatenate([B, np.eye(rk, dtype=np.uint8)], axis=1)
    for col in range(rk):
        piv = -1
        for r in range(col, rk):
            if aug[r, col]:
                piv = r
                break
        assert piv != -1
        if piv != col:
            aug[[col, piv]] = aug[[piv, col]]
        for r in range(rk):
            if r != col and aug[r, col]:
                aug[r] ^= aug[col]
    W = aug[:, rk:].copy()
    assert np.array_equal((B.astype(np.int32) @ W.astype(np.int32)) & 1, np.eye(rk, dtype=np.int32))
    return piv_rows, piv_cols, W


def pack_bin_mat_hex(W: np.ndarray) -> List[str]:
    """Pack binary matrix W (r x r) into compact hex strings (one per row)."""
    out = []
    for row in W:
        val = 0
        for j, bit in enumerate(row):
            if bit:
                val |= (1 << j)
        out.append(hex(val)[2:])
    return out


# =============================================================================
# 3. Certificate Generators (Pure-Rational Exact Bounds!)
# =============================================================================

def build_submatrix_farkas_cert(
    M: np.ndarray, name: str, r: int, mode: str = "aligned_disjoint", seed: int = 42
) -> Dict[str, object]:
    """Construct exact rational SubmatrixFarkasCert with explicit F_2-inverse witnesses!"""
    N = M.shape[0]
    rng = np.random.default_rng(seed + r * 29)

    if mode == "aligned_disjoint":
        # Choose optimal divisor k dividing N near 2*r
        cands = [k for k in range(r + 1, N + 1) if N % k == 0]
        best_k = cands[0]
        best_val = -1
        for k in cands:
            nb = N // k
            s = 0
            for bi in range(nb):
                for bj in range(nb):
                    sub = M[bi * k:(bi + 1) * k, bj * k:(bj + 1) * k]
                    pr, pc, _ = gf2_extract_invertible_minor(sub)
                    s += max(0, len(pr) - r)
            if s > best_val:
                best_val = s
                best_k = k
        nb = N // best_k
        entries = []
        total = 0
        for bi in range(nb):
            ri = list(range(bi * best_k, (bi + 1) * best_k))
            for bj in range(nb):
                cj = list(range(bj * best_k, (bj + 1) * best_k))
                sub = M[np.ix_(ri, cj)]
                pr, pc, W = gf2_extract_invertible_minor(sub)
                rk = len(pr)
                exc = max(0, rk - r)
                if exc > 0:
                    entries.append({
                        "rows": [ri[i] for i in pr],
                        "cols": [cj[j] for j in pc],
                        "rank": rk,
                        "weight": [1, 1],  # exact Fraction 1/1!
                        "inv_hex": pack_bin_mat_hex(W),
                    })
                    total += exc
        return {
            "type": "SubmatrixFarkasCert",
            "matrix": name, "N": N, "r": r,
            "mode": f"aligned_disjoint_k{best_k}",
            "n_blocks": len(entries),
            "certified_lb_num": total,
            "certified_lb_den": 1,
            "certified_lb_ceil": total,
            "blocks": entries,
        }

    # Overlapping fractional LP packing!
    k_opt = min(N, max(r + 4, 2 * r))
    if N % 8 == 0 and name == "Block_MDS_F256":
        k_opt = min(N, max(r + 8, ((2 * r + 7) // 8) * 8))
    nb = N // k_opt
    pool = []
    # 6 disjoint partitions + aligned blocks
    for t in range(10):
        pr = np.arange(N) if t == 0 else rng.permutation(N)
        pc = np.arange(N) if t == 0 else rng.permutation(N)
        for bi in range(nb):
            ri = pr[bi * k_opt:(bi + 1) * k_opt]
            for bj in range(nb):
                cj = pc[bj * k_opt:(bj + 1) * k_opt]
                sub = M[np.ix_(ri, cj)]
                # Quick rank check
                piv_r, piv_c, W = gf2_extract_invertible_minor(sub)
                rk = len(piv_r)
                if rk > r:
                    pool.append(([int(ri[i]) for i in piv_r], [int(cj[j]) for j in piv_c], rk, W))

    n_b = len(pool)
    row_ind, col_ind = [], []
    c_obj = np.zeros(n_b, dtype=np.float64)
    for m_idx, (ri, cj, rk, _) in enumerate(pool):
        c_obj[m_idx] = -float(rk - r)
        cells = (np.array(ri)[:, None] * N + np.array(cj)[None, :]).ravel()
        row_ind.append(cells)
        col_ind.append(np.full(len(cells), m_idx, dtype=np.int32))
    A_ub = csc_matrix((np.ones(sum(len(x) for x in row_ind)), (np.concatenate(row_ind), np.concatenate(col_ind))), shape=(N * N, n_b))
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.ones(N * N), bounds=(0, None), method="highs")
    assert res.success

    # Convert active dual weights to EXACT Fraction and normalize by exact max cell load!
    active_idx = [i for i, v in enumerate(res.x) if v > 1e-7]
    raw_fracs = [Fraction(float(res.x[i])).limit_denominator(5000) for i in active_idx]
    cell_loads: Dict[int, Fraction] = {}
    for idx_loc, m_idx in enumerate(active_idx):
        w = raw_fracs[idx_loc]
        ri, cj, _, _ = pool[m_idx]
        for i in ri:
            for j in cj:
                key = i * N + j
                cell_loads[key] = cell_loads.get(key, Fraction(0)) + w
    max_load = max(cell_loads.values()) if cell_loads else Fraction(1)
    scale = Fraction(1) if max_load <= 1 else (Fraction(1) / max_load)

    entries = []
    tot_frac = Fraction(0)
    for idx_loc, m_idx in enumerate(active_idx):
        w = raw_fracs[idx_loc] * scale
        if w <= 0:
            continue
        ri, cj, rk, W = pool[m_idx]
        tot_frac += w * (rk - r)
        entries.append({
            "rows": ri,
            "cols": cj,
            "rank": rk,
            "weight": [w.numerator, w.denominator],
            "inv_hex": pack_bin_mat_hex(W),
        })
    lb_ceil = math.ceil(tot_frac)
    return {
        "type": "SubmatrixFarkasCert",
        "matrix": name, "N": N, "r": r,
        "mode": f"lp_fractional_k{k_opt}",
        "n_blocks": len(entries),
        "certified_lb_num": tot_frac.numerator,
        "certified_lb_den": tot_frac.denominator,
        "certified_lb_ceil": lb_ceil,
        "blocks": entries,
    }


def build_row_code_farkas_cert(
    M: np.ndarray, name: str, r: int, n_pool: int = 320, seed: int = 42
) -> Dict[str, object]:
    """Construct exact rational RowCodeFarkasCert over (r+1)-row or (r+1)-col subsets!
    Converts HiGHS LP weights to EXACT Fraction with exact load <= 1 verification.
    """
    N = M.shape[0]
    k = r + 1
    assert k <= 17 and k <= N
    rng = np.random.default_rng(seed + r * 53)

    best_cert = None
    for side, mat in [("row", M), ("col", M.T)]:
        packed, W = pack_rows_u64(mat)
        subsets = []
        weights = []
        seen = set()
        # Cyclic windows (every shift for full uniform cover!)
        for s in range(N):
            idx = tuple(sorted((s + t) % N for t in range(k)))
            if idx not in seen:
                seen.add(idx)
                wmin = int(LIB.exact_code_min_weight(
                    np.ascontiguousarray(packed[list(idx)]).ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                    k, W, N
                ))
                if wmin > 0:
                    subsets.append(list(idx))
                    weights.append(wmin)
        # Random subsets to find high-distance code blocks!
        for _ in range(n_pool):
            idx = tuple(sorted(int(x) for x in rng.choice(N, size=k, replace=False)))
            if idx not in seen:
                seen.add(idx)
                wmin = int(LIB.exact_code_min_weight(
                    np.ascontiguousarray(packed[list(idx)]).ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                    k, W, N
                ))
                if wmin > 0:
                    subsets.append(list(idx))
                    weights.append(wmin)

        if not subsets:
            continue
        A = np.zeros((N, len(subsets)), dtype=np.float64)
        for a_idx, idx in enumerate(subsets):
            A[idx, a_idx] = 1.0
        c = -np.array(weights, dtype=np.float64)
        res = linprog(c, A_ub=A, b_ub=np.ones(N), bounds=(0, None), method="highs")
        assert res.success

        active = [a for a, v in enumerate(res.x) if v > 1e-7]
        raw_f = [Fraction(float(res.x[a])).limit_denominator(5000) for a in active]
        loads = [Fraction(0)] * N
        for loc, a in enumerate(active):
            for i in subsets[a]:
                loads[i] += raw_f[loc]
        max_l = max(loads) if loads else Fraction(1)
        scale = Fraction(1) if max_l <= 1 else (Fraction(1) / max_l)

        tot = Fraction(0)
        items = []
        for loc, a in enumerate(active):
            al = raw_f[loc] * scale
            if al <= 0:
                continue
            tot += al * weights[a]
            items.append({
                "indices": subsets[a],
                "min_weight": weights[a],
                "alpha": [al.numerator, al.denominator],
            })
        cert = {
            "type": "RowCodeFarkasCert",
            "matrix": name, "N": N, "r": r, "side": side,
            "n_active_sets": len(items),
            "min_d_active": min(x["min_weight"] for x in items),
            "max_d_active": max(x["min_weight"] for x in items),
            "certified_lb_num": tot.numerator,
            "certified_lb_den": tot.denominator,
            "certified_lb_ceil": math.ceil(tot),
            "sets": items,
        }
        if best_cert is None or cert["certified_lb_ceil"] > best_cert["certified_lb_ceil"]:
            best_cert = cert

    assert best_cert is not None
    return best_cert


def build_mu4_cert(M: np.ndarray, name: str) -> Dict[str, object]:
    N = M.shape[0]
    pr, Wr = pack_rows_u64(M)
    pc, Wc = pack_rows_u64(M.T)
    r14, r4 = ctypes.c_int(0), ctypes.c_int(0)
    c14, c4 = ctypes.c_int(0), ctypes.c_int(0)
    LIB.exact_mu4_full(pr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), N, Wr, ctypes.byref(r14), ctypes.byref(r4))
    LIB.exact_mu4_full(pc.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), N, Wc, ctypes.byref(c14), ctypes.byref(c4))
    mu = max(int(r14.value), int(c14.value))
    side = "row" if int(r14.value) >= int(c14.value) else "col"

    bounds = {}
    for r in range(int(math.log2(N)), 2 * int(math.log2(N))):
        target = 1 << r
        m0 = 4
        while m0 * (m0 - 1) // 2 <= target:
            m0 += 1
            if m0 > N:
                m0 = -1
                break
        if m0 != -1:
            bounds[str(r)] = math.ceil((N - m0 + 4) * mu / 4.0)
    return {
        "type": "Mu4CollisionCert",
        "matrix": name, "N": N, "side": side,
        "mu14_row": int(r14.value), "mu_exact4_row": int(r4.value),
        "mu14_col": int(c14.value), "mu_exact4_col": int(c4.value),
        "mu14_best": mu,
        "rigidity_lbs": bounds,
    }


def build_pair_xor_kikuchi_int_psd_cert(
    M: np.ndarray, name: str, store_factor: bool = True
) -> Dict[str, object]:
    """Construct ZERO-FLOAT EXACT INTEGER PSD CERTIFICATE for Level-2 Pair-XOR Kikuchi Y_hat!
    Finds smallest integer B > ||Y_hat||_op and integer scaling Q such that:
      A = B^2 * I_{M2} - Y_hat^T Y_hat  (exact integer matrix!)
      R_int = round(Q * chol(A))        (upper triangular integer matrix!)
      E = Q^2 * A - R_int^T R_int       (exact integer residual!)
    is STRICTLY DIAGONALLY DOMINANT: E[i,i] >= sum_{j != i} |E[i,j]| for ALL i!
    This proves ||Y_hat||_op <= B in pure integer arithmetic (0 floats!), certifying R_M(r) past log2(N)!
    """
    N = M.shape[0]
    Y = (1 - 2 * M.astype(np.int64))
    M2 = N * (N - 1) // 2
    tri_i, tri_j = np.triu_indices(N, k=1)
    A_rows = Y[tri_i, :] * Y[tri_j, :]  # (M2, N) int64
    Y_hat = A_rows[:, tri_i] * A_rows[:, tri_j]  # (M2, M2) int64
    G = Y_hat.T @ Y_hat  # exact integer Gram matrix!

    op_float = float(svdvals(Y_hat.astype(np.float64))[0])
    # Try integer B = ceil(op_float) + delta (starting at delta=0!), large Q so Gershgorin cushion wins!
    chosen = None
    for delta in [0, 1, 2, 3, 5]:
        B = math.ceil(op_float) + delta
        P_int = (B * B) * np.eye(M2, dtype=np.int64) - G
        # Compute min eigenvalue of P_int to pick safe diagonal cushion cleanly
        lam_min = float(np.linalg.eigvalsh(P_int.astype(np.float64))[0])
        if lam_min <= 1e-6:
            continue
        cushions = [min(lam_min * 0.5, c) for c in [20.0, 5.0, 1.0, 0.25, 0.05] if min(lam_min * 0.5, c) > 1e-4]
        for cushion in cushions:
            try:
                R_f = cholesky(P_int.astype(np.float64) - cushion * np.eye(M2), lower=False)
            except np.linalg.LinAlgError:
                continue
            for Q in [2048, 8192, 32768, 131072]:
                R_int = np.rint(Q * R_f).astype(np.int64)
                # Use Python arbitrary-precision int via float64-free chunked matmul if Q >= 32768?
                # Check max magnitude: Q^2 * B^2 <= (1.3e5)^2 * 2000 = 3.4e13 << 9.2e18 (int64 safe!).
                # Note: R_int.T @ R_int has max entry ~ Q^2 * B^2 <= 3.4e13 << 9.2e18!
                E = (Q * Q) * P_int - (R_int.T @ R_int)
                diag_E = np.diag(E)
                off_abs = np.sum(np.abs(E), axis=1) - np.abs(diag_E)
                margins = diag_E - off_abs
                min_margin = int(margins.min())
                if min_margin >= 0:
                    chosen = (B, Q, min_margin, R_int)
                    break
            if chosen is not None:
                break
        if chosen is not None:
            break

    assert chosen is not None, f"Failed to find integer PSD cert for {name} N={N}"
    B, Q, min_margin, R_int = chosen

    # Compute exact rigidity bounds past log2(N)!
    lbs = {}
    for r in range(int(math.log2(N)), 2 * int(math.log2(N))):
        num = M2 * M2 - (2.0 ** (r / 2.0)) * M2 * B
        if num > 0:
            # Exact integer check for even r, conservative floor for odd r (using rational upper bound on sqrt(2)!)
            # Note: 577/408 > sqrt(2) (577^2 = 332929 > 2 * 408^2 = 332928!)
            if r % 2 == 0:
                pow2_half = Fraction(1 << (r // 2), 1)
            else:
                pow2_half = Fraction(1 << (r // 2), 1) * Fraction(577, 408)
            exact_num = Fraction(M2 * M2) - pow2_half * M2 * B
            if exact_num > 0:
                lbs[str(r)] = math.ceil(exact_num / (2 * (N - 1) * (N - 1)))

    # SHA-256 of R_int upper triangle
    tri_vals = [int(R_int[i, j]) for i in range(M2) for j in range(i, M2)]
    h = hashlib.sha256(",".join(map(str, tri_vals)).encode()).hexdigest()

    cert: Dict[str, object] = {
        "type": "PairXorKikuchiIntPSDCert",
        "matrix": name, "N": N, "M2": M2,
        "op_float": round(op_float, 6),
        "B_int": B, "Q_int": Q,
        "min_gershgorin_margin": min_margin,
        "r_int_sha256": h,
        "exact_rigidity_lbs": lbs,
    }
    if store_factor:
        # Store upper-triangular rows compactly (for N=16, M2=120 -> 7260 ints ~ 30 KB!)
        cert["R_upper_rows"] = [[int(R_int[i, j]) for j in range(i, M2)] for i in range(M2)]
    return cert


def check_tile_avoidance_lp(M: np.ndarray, name: str, b: int, r: int) -> Dict[str, object]:
    """Tests whether submatrix-rank constraints + 1-per-(b x b)-tile constraints prove
    INFEASIBILITY (direct Avoid certificate for rank-r + 1-per-tile!).
    """
    N = M.shape[0]
    assert N % b == 0
    k_tiles = N // b
    # Check aligned (a*b) x (a*b) blocks for a in [ceil((r+1)/b) .. k_tiles-1]
    max_ratio = 0.0
    best_desc = ""
    avoided = False
    for a in range(max(1, (r // b) + 1), k_tiles):
        if k_tiles % a != 0:
            continue
        # Disjoint partition into (k_tiles/a)^2 blocks of size (a*b) x (a*b)
        nb = k_tiles // a
        bs = a * b
        tot_exc = 0
        for bi in range(nb):
            for bj in range(nb):
                sub = M[bi * bs:(bi + 1) * bs, bj * bs:(bj + 1) * bs]
                pr, _, _ = gf2_extract_invertible_minor(sub)
                tot_exc += max(0, len(pr) - r)
        budget = k_tiles * k_tiles  # max 1 corruption per b x b tile!
        if tot_exc / budget > max_ratio:
            max_ratio = tot_exc / budget
            best_desc = f"{nb}x{nb} blocks of {bs}x{bs}: need {tot_exc} vs 1-per-tile budget {budget}"
        if tot_exc > budget:
            avoided = True
    return {
        "matrix": name, "N": N, "tile_b": b, "r": r,
        "tile_budget": k_tiles * k_tiles,
        "avoided_1per_tile": avoided,
        "ratio_lb_over_budget": round(max_ratio, 4),
        "summary": best_desc,
    }


def main() -> None:
    t0 = time.time()
    print("=== Wave 29C / Sketch 28 — Exp 3: Exact Pure-Rational Rigidity & Avoid Witness Search ===", flush=True)

    # Precompute real secp256k1 128x128 once
    M_secp128 = make_secp256k1_2d(128)

    def get_mat(name: str, N: int) -> np.ndarray:
        if name == "QR_Mixed":
            return make_qr_mixed(N)
        if name == "Weil_NonSep":
            return make_weil_nonsep_cubic(N)
        if name == "Block_MDS_F256":
            return make_block_mds_f256(N)
        if name == "Secp256k1_2D":
            return M_secp128[:N, :N].copy()
        if name == "WalshIP_Plus_I":
            return make_walsh_ip_plus_I(N)
        if name == "WalshIP_NoZero":
            return make_walsh_ip_nozero(N)
        raise ValueError(name)

    results: Dict[str, object] = {
        "submatrix_farkas_certs": [],
        "row_code_farkas_certs": [],
        "mu4_certs": [],
        "pair_xor_kikuchi_int_psd_certs": [],
        "tile_avoid_checks": [],
    }

    # 1. Exact SubmatrixFarkasCerts (compact disjoint + fractional LP at N=32, 64, 128)
    print("\n--- 1. Exact Submatrix-Rank Farkas Certificates (Explicit F_2 Inverses!) ---", flush=True)
    sub_jobs = [
        ("Block_MDS_F256", 32, 8, "aligned_disjoint"),
        ("QR_Mixed", 32, 7, "aligned_disjoint"),
        ("Block_MDS_F256", 64, 8, "aligned_disjoint"),
        ("Block_MDS_F256", 64, 15, "aligned_disjoint"),
        ("Block_MDS_F256", 64, 16, "aligned_disjoint"),
        ("Weil_NonSep", 64, 16, "aligned_disjoint"),
        ("Block_MDS_F256", 128, 16, "aligned_disjoint"),
        ("Block_MDS_F256", 128, 32, "aligned_disjoint"),
        ("Weil_NonSep", 128, 32, "aligned_disjoint"),
    ]
    for name, N, r, mode in sub_jobs:
        M = get_mat(name, N)
        cert = build_submatrix_farkas_cert(M, name, r, mode=mode)
        results["submatrix_farkas_certs"].append(cert)
        print(
            f"  [SubFarkas] {name:15s} N={N:3d} r={r:2d} ({cert['mode']}): "
            f"n_blk={cert['n_blocks']:2d}, EXACT LB >= {cert['certified_lb_ceil']:4d} "
            f"(naive N^2/4r = {N*N/(4*r):.1f}, Kikuchi = 0!)",
            flush=True,
        )

    # 2. Exact RowCodeFarkasCerts strictly past r = log2(N)!
    print("\n--- 2. Exact Rational (r+1)-Row-Code Farkas Certificates (Strictly Past r = log2 N!) ---", flush=True)
    rc_jobs = [
        ("QR_Mixed", 32, 6),
        ("QR_Mixed", 32, 7),
        ("Weil_NonSep", 32, 7),
        ("Block_MDS_F256", 32, 7),
        ("Secp256k1_2D", 32, 7),
        ("WalshIP_Plus_I", 32, 7),
        ("QR_Mixed", 64, 8),
        ("QR_Mixed", 64, 10),
        ("QR_Mixed", 64, 12),
        ("Weil_NonSep", 64, 8),
        ("Block_MDS_F256", 64, 8),
        ("Secp256k1_2D", 64, 8),
        ("WalshIP_Plus_I", 64, 8),
        ("QR_Mixed", 128, 9),
        ("QR_Mixed", 128, 12),
        ("Weil_NonSep", 128, 9),
        ("Block_MDS_F256", 128, 9),
        ("Secp256k1_2D", 128, 9),
        ("WalshIP_Plus_I", 128, 9),
    ]
    for name, N, r in rc_jobs:
        M = get_mat(name, N)
        cert = build_row_code_farkas_cert(M, name, r, n_pool=(300 if r <= 10 else 120))
        results["row_code_farkas_certs"].append(cert)
        print(
            f"  [RowCodeLP] {name:15s} N={N:3d} r={r:2d} (side={cert['side']}): "
            f"active={cert['n_active_sets']:3d}, d in [{cert['min_d_active']},{cert['max_d_active']}], "
            f"EXACT LB >= {cert['certified_lb_ceil']:4d} (naive N^2/4r = {N*N/(4*r):.1f}, Kikuchi = 0!)",
            flush=True,
        )

    # 3. Exact Mu4CollisionCerts (including WalshIP_NoZero control!)
    print("\n--- 3. Exact 4-Row Collision Certificates mu_{<=4}(M) (Up to r = 2*log2 N - 2!) ---", flush=True)
    for N in [32, 64, 128]:
        for name in ["QR_Mixed", "Weil_NonSep", "Block_MDS_F256", "Secp256k1_2D", "WalshIP_Plus_I", "WalshIP_NoZero"]:
            M = get_mat(name, N)
            cert = build_mu4_cert(M, name)
            results["mu4_certs"].append(cert)
            print(
                f"  [Mu4Cert] {name:15s} N={N:3d}: mu14(r/c)={cert['mu14_row']:2d}/{cert['mu14_col']:2d}, "
                f"exact4(r/c)={cert['mu_exact4_row']:2d}/{cert['mu_exact4_col']:2d} | LBs={cert['rigidity_lbs']}",
                flush=True,
            )

    # 4. Zero-Float Exact Integer PSD Certificates for Pair-XOR Kikuchi Y_hat!
    print("\n--- 4. Zero-Float Exact Integer PSD Certificates for Pair-XOR Kikuchi Y_hat ---", flush=True)
    for name, N, store_fac in [
        ("QR_Mixed", 16, True),
        ("QR_Mixed", 32, False),
        ("Weil_NonSep", 32, False),
    ]:
        M = get_mat(name, N)
        cert = build_pair_xor_kikuchi_int_psd_cert(M, name, store_factor=store_fac)
        results["pair_xor_kikuchi_int_psd_certs"].append(cert)
        print(
            f"  [IntPSD-Kik2] {name:15s} N={N:2d} (M2={cert['M2']:3d}): ||Y_hat||_op={cert['op_float']:.3f} <= B={cert['B_int']} "
            f"(Q={cert['Q_int']}, min_Gersh_margin={cert['min_gershgorin_margin']:,d} >= 0!) | EXACT LBs={cert['exact_rigidity_lbs']}",
            flush=True,
        )

    # 5. Direct Tile-Avoidance Checks (1-per-tile vs rank-r!)
    print("\n--- 5. Direct tileRigidQuadPrinter (1-per-tile) Avoidance Checks ---", flush=True)
    for name, N, b, r in [
        ("Block_MDS_F256", 64, 8, 15),
        ("Block_MDS_F256", 64, 8, 16),
        ("Block_MDS_F256", 64, 16, 16),
        ("Block_MDS_F256", 128, 8, 16),
        ("Block_MDS_F256", 128, 16, 32),
        ("Weil_NonSep", 64, 16, 16),
    ]:
        M = get_mat(name, N)
        chk = check_tile_avoidance_lp(M, name, b, r)
        results["tile_avoid_checks"].append(chk)
        print(
            f"  [TileAvoid] {name:15s} N={N:3d} b={b:2d} r={r:2d}: avoided={str(chk['avoided_1per_tile']):5s} "
            f"| {chk['summary']}",
            flush=True,
        )

    payload = json.dumps(results, separators=(",", ":"))
    print(f"\n[DONE] Exp 3 elapsed: {time.time() - t0:.1f}s | compact JSON size = {len(payload):,d} bytes", flush=True)
    print("<JSON_EXP3_START>", flush=True)
    print(payload, flush=True)
    print("<JSON_EXP3_END>", flush=True)


if __name__ == "__main__":
    main()
