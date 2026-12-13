#!/usr/bin/env python3
"""
Wave 29C / Sketch 28 — Experiment 2:
Scaling y^2 = x^3 + 7 (j=0, n != p) vs. Matched Smart Anomalous Curves (n = p, DLP in P)
& Anti-Small-Curve-Artifact Audit Across p in {19, 31, 43, 67, 103, 199} (+ prime-order checks)!

Answers Paul's exact questions with 100% candor:
  1. Which non-spectral metrics genuinely separate y^2 = x^3 + 7 from WalshIP_Plus_I?
  2. Which metrics genuinely separate y^2 = x^3 + 7 (n != p) from Smart n = p
     (testing BOTH Smart_RawXY affine coords AND Smart_Phi p-adic lift coords, with both
     arbitrary generator G and canonical phi(G)=1), and WHICH metrics FAIL the Loophole Test?
  3. Does the scaling curve p = 19 -> 31 -> 43 -> 67 -> 103 -> 199 stabilize cleanly to an
     asymptotic law (Theta(sqrt(p)), Theta(p), Theta(p^2)), or show small-p artifacts that
     vanish or drift at p = 199?

Run on Google Colab (T4 GPU recommended):
  colab run --gpu T4 --timeout 600 sketches/colab-nonspectral-rigidity/exp2_curve_scaling_audit.py
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import svdvals
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

import torch

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")

# =============================================================================
# 0. Runtime-Compiled OpenMP C Accelerator (strictly in /tmp on Colab VM)
# =============================================================================

C_SOURCE = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static inline int popcnt4(const uint64_t a[4], int W) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += __builtin_popcountll(a[w]);
    return s;
}

void exact_quad_metrics(
    const uint64_t *rows, int N, int W,
    int *out_mu4, double *out_q4_k44
) {
    int mu = N;
    for (int i = 0; i < N; ++i) {
        const uint64_t *ri = rows + (size_t)i * W;
        int w1 = popcnt4(ri, W);
        if (w1 < mu) mu = w1;
        for (int j = i + 1; j < N; ++j) {
            const uint64_t *rj = rows + (size_t)j * W;
            uint64_t d2[4];
            int w2 = 0;
            for (int w = 0; w < W; ++w) {
                d2[w] = ri[w] ^ rj[w];
                w2 += __builtin_popcountll(d2[w]);
            }
            if (w2 < mu) mu = w2;
            for (int k = j + 1; k < N; ++k) {
                const uint64_t *rk = rows + (size_t)k * W;
                int w3 = 0;
                for (int w = 0; w < W; ++w)
                    w3 += __builtin_popcountll(d2[w] ^ rk[w]);
                if (w3 < mu) mu = w3;
            }
        }
    }

    int global_mu = mu;
    double sum_k44 = 0.0;
    double invN = 2.0 / (double)N;

    #pragma omp parallel reduction(min:global_mu) reduction(+:sum_k44)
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
                        for (int w = 0; w < W; ++w)
                            wt += __builtin_popcountll(xijk[w] ^ rl[w]);
                        if (wt < global_mu) global_mu = wt;
                        double c = 1.0 - invN * (double)wt;
                        double c2 = c * c;
                        sum_k44 += c2 * c2;
                    }
                }
            }
        }
    }
    double n4 = (double)N * (N - 1) * (N - 2) * (N - 3) / 24.0;
    *out_mu4 = global_mu;
    *out_q4_k44 = (n4 > 0.0) ? (sum_k44 / n4) : 0.0;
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

int gf2_rank_packed(const uint64_t *mat, int nrows, int W) {
    uint64_t *A = (uint64_t *)malloc((size_t)nrows * W * sizeof(uint64_t));
    memcpy(A, mat, (size_t)nrows * W * sizeof(uint64_t));
    int rk = 0;
    for (int w = 0; w < W && rk < nrows; ++w) {
        for (int b = 0; b < 64 && rk < nrows; ++b) {
            uint64_t mask = 1ULL << b;
            int piv = -1;
            for (int r = rk; r < nrows; ++r) {
                if (A[(size_t)r * W + w] & mask) {
                    piv = r;
                    break;
                }
            }
            if (piv == -1) continue;
            if (piv != rk) {
                for (int ww = w; ww < W; ++ww) {
                    uint64_t tmp = A[(size_t)rk * W + ww];
                    A[(size_t)rk * W + ww] = A[(size_t)piv * W + ww];
                    A[(size_t)piv * W + ww] = tmp;
                }
            }
            const uint64_t *rp = A + (size_t)rk * W;
            for (int r = rk + 1; r < nrows; ++r) {
                uint64_t *rr = A + (size_t)r * W;
                if (rr[w] & mask) {
                    for (int ww = w; ww < W; ++ww) rr[ww] ^= rp[ww];
                }
            }
            rk++;
        }
    }
    free(A);
    return rk;
}

int gf2_rank_masked(const uint64_t *rows, const int *row_idx, int nrows, const uint64_t *col_mask, int W) {
    uint64_t *A = (uint64_t *)malloc((size_t)nrows * W * sizeof(uint64_t));
    for (int i = 0; i < nrows; ++i) {
        const uint64_t *src = rows + (size_t)row_idx[i] * W;
        uint64_t *dst = A + (size_t)i * W;
        for (int w = 0; w < W; ++w) dst[w] = src[w] & col_mask[w];
    }
    int rk = gf2_rank_packed(A, nrows, W);
    free(A);
    return rk;
}

int adv_cut_rank_2opt(const uint64_t *rows, int N, int W, int n_restarts, uint64_t seed) {
    int half = N / 2;
    int best_rk = half;
    int *perm = (int *)malloc((size_t)N * sizeof(int));
    int *Aidx = (int *)malloc((size_t)half * sizeof(int));
    int *Bidx = (int *)malloc((size_t)(N - half) * sizeof(int));
    uint64_t col_mask[4];
    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
    #define NEXT_RNG() (rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17, rng)

    for (int trial = 0; trial < n_restarts + 4; ++trial) {
        if (trial == 0) {
            for (int i = 0; i < N; ++i) perm[i] = i;
        } else if (trial == 1) {
            int p = 0;
            for (int i = 0; i < N; i += 2) perm[p++] = i;
            for (int i = 1; i < N; i += 2) perm[p++] = i;
        } else if (trial == 2) {
            int p = 0;
            for (int i = 0; i < N; ++i) if ((__builtin_popcount(i) & 1) == 0) perm[p++] = i;
            for (int i = 0; i < N; ++i) if ((__builtin_popcount(i) & 1) == 1) perm[p++] = i;
        } else if (trial == 3) {
            /* Split by modular arithmetic: first half vs second half shifted */
            int p = 0;
            for (int i = 0; i < N; ++i) perm[i] = (i + N / 4) % N;
        } else {
            for (int i = 0; i < N; ++i) perm[i] = i;
            for (int i = N - 1; i > 0; --i) {
                int j = (int)(NEXT_RNG() % (uint64_t)(i + 1));
                int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
            }
        }
        for (int i = 0; i < half; ++i) Aidx[i] = perm[i];
        for (int i = 0; i < N - half; ++i) Bidx[i] = perm[half + i];
        memset(col_mask, 0, sizeof(col_mask));
        for (int i = 0; i < N - half; ++i) col_mask[Bidx[i] >> 6] |= (1ULL << (Bidx[i] & 63));
        int cur_rk = gf2_rank_masked(rows, Aidx, half, col_mask, W);
        if (cur_rk < best_rk) best_rk = cur_rk;

        if (trial < 10) {
            int max_sweeps = (N <= 70) ? 6 : 3;
            int max_pairs = (N <= 70) ? half * (N - half) : 500;
            for (int sw = 0; sw < max_sweeps; ++sw) {
                int improved = 0;
                for (int it = 0; it < max_pairs; ++it) {
                    int ia, ib;
                    if (N <= 70) {
                        ia = it / (N - half);
                        ib = it % (N - half);
                    } else {
                        ia = (int)(NEXT_RNG() % (uint64_t)half);
                        ib = (int)(NEXT_RNG() % (uint64_t)(N - half));
                    }
                    int a = Aidx[ia], b = Bidx[ib];
                    Aidx[ia] = b;
                    col_mask[b >> 6] &= ~(1ULL << (b & 63));
                    col_mask[a >> 6] |= (1ULL << (a & 63));
                    int nrk = gf2_rank_masked(rows, Aidx, half, col_mask, W);
                    if (nrk < cur_rk) {
                        Bidx[ib] = a;
                        cur_rk = nrk;
                        improved = 1;
                        if (cur_rk < best_rk) best_rk = cur_rk;
                    } else {
                        Aidx[ia] = a;
                        col_mask[a >> 6] &= ~(1ULL << (a & 63));
                        col_mask[b >> 6] |= (1ULL << (b & 63));
                    }
                }
                if (!improved) break;
            }
        }
    }
    free(perm); free(Aidx); free(Bidx);
    return best_rk;
}
"""


def compile_c_helper() -> ctypes.CDLL:
    tmpdir = tempfile.mkdtemp(prefix="gf2_curve_")
    c_path = os.path.join(tmpdir, "accel.c")
    so_path = os.path.join(tmpdir, "libaccel.so")
    with open(c_path, "w") as f:
        f.write(C_SOURCE)
    subprocess.check_call(
        ["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", c_path, "-o", so_path, "-lm"]
    )
    lib = ctypes.CDLL(so_path)
    lib.exact_quad_metrics.argtypes = [
        ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double)
    ]
    lib.exact_code_min_weight.argtypes = [
        ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int
    ]
    lib.exact_code_min_weight.restype = ctypes.c_int
    lib.gf2_rank_packed.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int]
    lib.gf2_rank_packed.restype = ctypes.c_int
    lib.adv_cut_rank_2opt.argtypes = [
        ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64
    ]
    lib.adv_cut_rank_2opt.restype = ctypes.c_int
    return lib


LIB = compile_c_helper()


def pack_rows_u64(M: np.ndarray) -> Tuple[np.ndarray, int]:
    R, C = M.shape
    W = (C + 63) // 64
    out = np.zeros((R, W), dtype=np.uint64)
    for j in range(C):
        out[:, j >> 6] |= (M[:, j].astype(np.uint64) << np.uint64(j & 63))
    return np.ascontiguousarray(out), W


def gf2_rank_fast(M: np.ndarray) -> int:
    packed, W = pack_rows_u64(M)
    return int(LIB.gf2_rank_packed(packed.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), M.shape[0], W))


def exact_quad_metrics_fast(M: np.ndarray) -> Tuple[int, float]:
    packed, W = pack_rows_u64(M)
    mu = ctypes.c_int(0)
    q44 = ctypes.c_double(0.0)
    LIB.exact_quad_metrics(
        packed.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        M.shape[0], W, ctypes.byref(mu), ctypes.byref(q44)
    )
    return int(mu.value), float(q44.value)


def exact_code_min_weight_fast(packed: np.ndarray, idx: Sequence[int], W: int, N: int) -> int:
    sub = np.ascontiguousarray(packed[list(idx)])
    return int(LIB.exact_code_min_weight(sub.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), len(idx), W, N))


def adv_cut_rank_fast(M: np.ndarray, n_restarts: int = 60, seed: int = 12345) -> int:
    packed, W = pack_rows_u64(M)
    return int(LIB.adv_cut_rank_2opt(
        packed.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        M.shape[0], W, n_restarts, ctypes.c_uint64(seed)
    ))


# =============================================================================
# 1. Exact Elliptic Curves (y^2 = x^3 + 7 & Matched Smart Anomalous n = p)
# =============================================================================

def factorize(n: int) -> List[int]:
    facs = []
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            facs.append(d)
            x //= d
        d += 1
    if x > 1:
        facs.append(x)
    return facs


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return len(factorize(n)) == 1


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def curve_order_exact(p: int, a: int, c: int) -> int:
    if (4 * a * a * a + 27 * c * c) % p == 0:
        return -1  # singular
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + c) % p
        if rhs == 0:
            continue
        r = pow(rhs, (p - 1) // 2, p)
        s += 1 if r == 1 else -1
    return p + 1 + s


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def point_order(P, a: int, p: int, group_order: int) -> int:
    ord_p = group_order
    for q in set(factorize(group_order)):
        while ord_p % q == 0 and ec_mul(ord_p // q, P, a, p) is None:
            ord_p //= q
    return ord_p


def enumerate_largest_cyclic_subgroup(p: int, a: int, c: int) -> Dict[str, object]:
    """Enumerate all affine points on y^2 = x^3 + a*x + c mod p and pick generator G of maximal order."""
    n = curve_order_exact(p, a, c)
    all_pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + c) % p
        if rhs == 0:
            all_pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            assert y is not None
            y0, y1 = sorted([y, p - y])
            all_pts.append((x, y0))
            all_pts.append((x, y1))
    assert len(all_pts) + 1 == n

    # Find point of largest order (preferring prime order if n is prime, else largest cyclic generator)
    best_G = None
    best_ord = 0
    for pt in all_pts:
        if pt[1] == 0:
            continue
        o = point_order(pt, a, p, n)
        if o > best_ord:
            best_ord = o
            best_G = pt
            if o == n:
                break
    assert best_G is not None

    # Enumerate <G> = {k*G : 1 <= k < best_ord}
    pts_by_k = [None] * best_ord
    k_by_pt = {}
    valid_x_even_k = np.full(p, -1, dtype=np.int64)
    cur = best_G
    for k in range(1, best_ord):
        assert cur is not None
        pts_by_k[k] = cur
        k_by_pt[cur] = k
        x, y = cur
        if y % 2 == 0:
            valid_x_even_k[x] = k
        cur = ec_add(cur, best_G, a, p)
    assert cur is None

    # Affine-ordered points of <G> \ {O}: sorted by (x, y % 2, y)
    affine_pts = sorted(k_by_pt.keys(), key=lambda pt: (pt[0], pt[1] & 1, pt[1]))
    return {
        "p": p, "a": a, "c": c, "n": n, "ord_G": best_ord, "G": best_G,
        "pts_by_k": pts_by_k, "k_by_pt": k_by_pt,
        "affine_pts": affine_pts, "valid_x_even_k": valid_x_even_k,
        "factors": factorize(n),
    }


# --- Exact Smart Z/p^2Z Hensel Lift ---

def inv_mod_p2(val: int, p: int, p2: int) -> int:
    val %= p2
    assert val % p != 0
    v0 = pow(val % p, -1, p)
    return (v0 * (2 - val * v0)) % p2


def normalize_p2(X: int, Y: int, Z: int, p: int, p2: int):
    X %= p2
    Y %= p2
    Z %= p2
    if Z % p != 0:
        zi = inv_mod_p2(Z, p, p2)
        return ((X * zi) % p2, (Y * zi) % p2, 1)
    yi = inv_mod_p2(Y, p, p2)
    nx = (X * yi) % p2
    nz = (Z * yi) % p2
    assert nx % p == 0 and nz == 0
    return (nx, 1, 0)


def ec_add_p2(P1, P2, a: int, b_lift: int, p: int, p2: int):
    x1, y1, z1 = P1
    x2, y2, z2 = P2
    b3 = (3 * b_lift) % p2
    t0 = (x1 * x2) % p2
    t1 = (y1 * y2) % p2
    t2 = (z1 * z2) % p2
    t3 = (x1 * y2 + x2 * y1) % p2
    t4 = (y1 * z2 + y2 * z1) % p2
    t5 = (x1 * z2 + x2 * z1) % p2
    a_t5 = (a * t5) % p2
    b3_t2 = (b3 * t2) % p2
    u_minus = (t1 - a_t5 - b3_t2) % p2
    u_plus = (t1 + a_t5 + b3_t2) % p2
    a_sq = (a * a) % p2
    v = (a * t0 + b3 * t5 - a_sq * t2) % p2
    w = (3 * t0 + a * t2) % p2
    x3 = (t3 * u_minus - t4 * v) % p2
    y3 = (w * v + u_plus * u_minus) % p2
    z3 = (t4 * u_plus + t3 * w) % p2
    return normalize_p2(x3, y3, z3, p, p2)


def ec_smul_p2(k: int, base, a: int, b_lift: int, p: int, p2: int):
    acc = (0, 1, 0)
    cur = base
    while k > 0:
        if k & 1:
            acc = ec_add_p2(acc, cur, a, b_lift, p, p2)
        cur = ec_add_p2(cur, cur, a, b_lift, p, p2)
        k >>= 1
    return acc


def hensel_lift_p2(x: int, y: int, a: int, b_lift: int, p: int, p2: int):
    rhs = (x * x * x + a * x + b_lift) % p2
    diff = (rhs - y * y) % p2
    assert diff % p == 0
    d = (diff // p) % p
    k = (d * pow((2 * y) % p, -1, p)) % p
    y_tilde = (y + k * p) % p2
    assert (y_tilde * y_tilde - rhs) % p2 == 0
    return (x % p2, y_tilde, 1)


def smart_phi_single(pt, a: int, b_lift: int, p: int, p2: int) -> int:
    x, y = pt
    lifted = hensel_lift_p2(x, y, a, b_lift, p, p2)
    q = ec_smul_p2(p, lifted, a, b_lift, p, p2)
    X, Y, Z = q
    assert Z % p == 0 and Y % p != 0
    ratio = ((-X) * inv_mod_p2(Y, p, p2)) % p2
    assert ratio % p == 0
    return (ratio // p) % p


def find_smart_anomalous_curve(p: int) -> Dict[str, object]:
    """Find an exact anomalous curve y^2 = x^3 + a*x + c mod p (order n == p)
    with verified non-canonical Z/p^2Z Smart lift phi(k*G) == k*phi(G) mod p for ALL 1 <= k < p!
    """
    p2 = p * p
    for a in range(0, p):
        for c in range(1, p):
            if curve_order_exact(p, a, c) != p:
                continue
            info = enumerate_largest_cyclic_subgroup(p, a, c)
            assert info["ord_G"] == p
            G = info["G"]
            # Find non-canonical lift b_lift = c + shift * p with phi(G) != 0 mod p
            for shift in range(0, 5):
                b_lift = (c + shift * p) % p2
                phi_G = smart_phi_single(G, a, b_lift, p, p2)
                if phi_G != 0:
                    # Verify 100% homomorphism on ALL p-1 points!
                    phi_by_k = [0] * p
                    for k in range(1, p):
                        ph = smart_phi_single(info["pts_by_k"][k], a, b_lift, p, p2)
                        assert ph == (k * phi_G) % p, f"Smart lift mismatch at p={p}, k={k}"
                        phi_by_k[k] = ph
                    info["b_lift"] = b_lift
                    info["phi_G"] = phi_G
                    info["phi_G_inv"] = pow(phi_G, -1, p)
                    info["phi_by_k"] = phi_by_k
                    return info
    raise RuntimeError(f"No anomalous curve found for p={p}")


# =============================================================================
# 2. All Metrics (Spectral, Cut-Rank, Disj-Rank, Gowers U2/U3_ZN, Q4_K44, mu4,
#    Level-2 Pair-XOR Kikuchi, Farkas LP, Monotone Attacker)
# =============================================================================

def metric_gowers_zn(Y: np.ndarray, seed: int = 101) -> Tuple[float, float]:
    """Exact U2(Z_N^2)^4 and U3(Z_N^2)^8 (exact for N <= 70, 1024 shifts for N > 70)."""
    N = Y.shape[0]
    Yt = torch.tensor(Y, dtype=torch.float64, device=DEVICE)
    F = torch.fft.fft2(Yt) / float(N * N)
    u2_4 = float(torch.sum(torch.abs(F) ** 4).item())

    if N <= 70:
        all_c = [(cx, cy) for cx in range(N) for cy in range(N)]
        acc = 0.0
        ar = torch.arange(N, device=DEVICE)
        for st in range(0, len(all_c), 256):
            bc = all_c[st:st + 256]
            cx = torch.tensor([c[0] for c in bc], device=DEVICE)
            cy = torch.tensor([c[1] for c in bc], device=DEVICE)
            ir = (ar[None, :] + cx[:, None]) % N
            ic = (ar[None, :] + cy[:, None]) % N
            deriv = Yt[None, :, :] * Yt[ir[:, :, None], ic[:, None, :]]
            Fd = torch.fft.fft2(deriv) / float(N * N)
            acc += float(torch.sum(torch.abs(Fd) ** 4).item())
        u3_8 = acc / float(N * N)
    else:
        rng = np.random.default_rng(seed + N)
        n_sh = 1024
        ar = torch.arange(N, device=DEVICE)
        cx = torch.tensor(rng.integers(0, N, size=n_sh), device=DEVICE)
        cy = torch.tensor(rng.integers(0, N, size=n_sh), device=DEVICE)
        acc = 0.0
        for st in range(0, n_sh, 128):
            ir = (ar[None, :] + cx[st:st + 128, None]) % N
            ic = (ar[None, :] + cy[st:st + 128, None]) % N
            deriv = Yt[None, :, :] * Yt[ir[:, :, None], ic[:, None, :]]
            Fd = torch.fft.fft2(deriv) / float(N * N)
            acc += float(torch.sum(torch.abs(Fd) ** 4).item())
        u3_8 = acc / float(n_sh)
    return u2_4, u3_8


def metric_pair_xor_kikuchi(Y: np.ndarray) -> Tuple[float, int]:
    """Exact ||Y_hat||_op of C(N,2) x C(N,2) Pair-XOR Kikuchi matrix on GPU."""
    N = Y.shape[0]
    M2 = N * (N - 1) // 2
    tri_i, tri_j = np.triu_indices(N, k=1)
    if N <= 50:
        A = Y[tri_i, :] * Y[tri_j, :]
        Y_hat = A[:, tri_i] * A[:, tri_j]
        op = float(svdvals(Y_hat)[0])
    else:
        Yt = torch.tensor(Y, dtype=torch.float64, device=DEVICE)
        ti = torch.tensor(tri_i, dtype=torch.long, device=DEVICE)
        tj = torch.tensor(tri_j, dtype=torch.long, device=DEVICE)
        A_t = Yt[ti, :] * Yt[tj, :]
        B_t = Yt[:, ti].T * Yt[:, tj].T

        def mv(V_mat):
            K = V_mat.shape[1]
            out = torch.empty((M2, K), dtype=torch.float64, device=DEVICE)
            for c in range(K):
                S = torch.zeros((N, N), dtype=torch.float64, device=DEVICE)
                S[ti, tj] = V_mat[:, c]
                S[tj, ti] = V_mat[:, c]
                out[:, c] = 0.5 * torch.sum(A_t * (A_t @ S), dim=1)
            return out

        def rmv(U_mat):
            K = U_mat.shape[1]
            out = torch.empty((M2, K), dtype=torch.float64, device=DEVICE)
            for c in range(K):
                S = torch.zeros((N, N), dtype=torch.float64, device=DEVICE)
                S[ti, tj] = U_mat[:, c]
                S[tj, ti] = U_mat[:, c]
                out[:, c] = 0.5 * torch.sum(B_t * (B_t @ S), dim=1)
            return out

        gen = torch.Generator(device=DEVICE)
        gen.manual_seed(27182 + N)
        Q = torch.randn((M2, 6), dtype=torch.float64, device=DEVICE, generator=gen)
        Q, _ = torch.linalg.qr(Q)
        prev = 0.0
        for it in range(40):
            Qu, _ = torch.linalg.qr(mv(Q))
            Q, R = torch.linalg.qr(rmv(Qu))
            if it >= 10 and it % 3 == 0:
                s0 = float(torch.linalg.svdvals(R)[0].item())
                if abs(s0 - prev) / max(1.0, s0) < 1e-10:
                    break
                prev = s0
        op = float(torch.linalg.svdvals(mv(Q))[0].item())

    rmax = 0
    for rv in range(1, 22):
        if M2 > (2.0 ** (rv / 2.0)) * op:
            rmax = rv
        else:
            break
    return op, rmax


def metric_farkas_lp(M: np.ndarray, r: int, seed: int = 42) -> int:
    N = M.shape[0]
    if r >= N - 1:
        return 0
    rng = np.random.default_rng(seed + r * 17)
    packed_r, W_r = pack_rows_u64(M)
    packed_c, W_c = pack_rows_u64(M.T)

    # Disjoint block packings + fractional row/col code LP
    best_lb = 0.0
    for k in sorted(set([min(N, max(r + 2, 2 * r)), min(N, max(r + 2, int(1.5 * r))), N // 2])):
        if k <= r or k > N:
            continue
        nb = N // k
        if nb == 0:
            continue
        for t in range(5):
            pr = np.arange(N) if t == 0 else rng.permutation(N)
            pc = np.arange(N) if t == 0 else rng.permutation(N)
            s = 0
            for bi in range(nb):
                ri = pr[bi * k:(bi + 1) * k]
                for bj in range(nb):
                    cj = pc[bj * k:(bj + 1) * k]
                    rk = gf2_rank_fast(M[np.ix_(ri, cj)])
                    if rk > r:
                        s += (rk - r)
            if s > best_lb:
                best_lb = float(s)

    # Row & col (r+1)-code Farkas LP (for r+1 <= 15)
    k_code = r + 1
    if k_code <= 15 and k_code <= N:
        for packed_side, W_side in [(packed_r, W_r), (packed_c, W_c)]:
            subsets = []
            weights = []
            step = max(1, N // 48)
            for s in range(0, N, step):
                idx = [(s + t) % N for t in range(k_code)]
                wmin = exact_code_min_weight_fast(packed_side, idx, W_side, N)
                if wmin > 0:
                    subsets.append(idx)
                    weights.append(wmin)
            for _ in range(24):
                idx = rng.choice(N, size=k_code, replace=False).tolist()
                wmin = exact_code_min_weight_fast(packed_side, idx, W_side, N)
                if wmin > 0:
                    subsets.append(idx)
                    weights.append(wmin)
            if subsets:
                A_rc = np.zeros((N, len(subsets)), dtype=np.float64)
                for a_idx, idx in enumerate(subsets):
                    A_rc[idx, a_idx] = 1.0
                c_rc = -np.array(weights, dtype=np.float64)
                res = linprog(c_rc, A_ub=A_rc, b_ub=np.ones(N), bounds=(0, None), method="highs")
                if res.success:
                    alpha = np.maximum(0.0, res.x)
                    ml = float((A_rc @ alpha).max())
                    if ml > 1.0:
                        alpha /= ml
                    best_lb = max(best_lb, float(np.dot(alpha, -c_rc)))
    return math.ceil(best_lb - 1e-9)


POPCNT_LUT = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def popcnt_packed(arr: np.ndarray) -> np.ndarray:
    b = arr.view(np.uint8).reshape(arr.shape[:-1] + (arr.shape[-1] * 8,))
    return POPCNT_LUT[b].sum(axis=-1, dtype=np.int32)


def attack_f2_rigidity_fast(M: np.ndarray, r: int, seed: int = 42) -> int:
    N = M.shape[0]
    if r >= N:
        return 0
    rng = np.random.default_rng(seed + r * 19)

    def peel(B_in: np.ndarray, k_l: int) -> int:
        B = B_in.copy()
        for _ in range(k_l):
            rw, cw = B.sum(axis=1), B.sum(axis=0)
            if rw.max() == 0:
                return 0
            if rw.max() >= cw.max():
                B[int(np.argmax(rw)), :] = 0
            else:
                B[:, int(np.argmax(cw))] = 0
        return int(B.sum())

    best_s = min(int(M.sum()), peel(M, r), peel(M ^ 1, max(0, r - 1)) if r >= 1 else int(M.sum()))
    r_core = min(r, 10)
    r_extra = r - r_core
    M_rows, W = pack_rows_u64(M)
    M_cols, _ = pack_rows_u64(M.T)

    def decode(mr, vr):
        rr = vr.shape[0]
        cw = np.zeros((1, W), dtype=np.uint64)
        for k in range(rr):
            cw = np.concatenate([cw, cw ^ vr[k:k + 1]], axis=0)
        tot = 0
        bidx = np.zeros(mr.shape[0], dtype=np.int32)
        for st in range(0, mr.shape[0], 32):
            ed = min(mr.shape[0], st + 32)
            wts = popcnt_packed(mr[st:ed, None, :] ^ cw[None, :, :])
            idx = np.argmin(wts, axis=1)
            bidx[st:ed] = idx
            tot += int(wts[np.arange(ed - st), idx].sum())
        return tot, bidx

    def c2p(codes, rr):
        U = np.zeros((rr, W), dtype=np.uint64)
        for i, c in enumerate(codes):
            ci = int(c)
            w, bit = i >> 6, np.uint64(1) << np.uint64(i & 63)
            for k in range(rr):
                if (ci >> k) & 1:
                    U[k, w] |= bit
        return U

    def recon(Uc, Vr):
        L = np.zeros((N, W), dtype=np.uint64)
        for k in range(Vr.shape[0]):
            vk = Vr[k]
            for i in range(N):
                if (int(Uc[k, i >> 6]) >> (i & 63)) & 1:
                    L[i] ^= vk
        E_rows = M_rows ^ L
        E = np.zeros((N, N), dtype=np.uint8)
        for j in range(N):
            E[:, j] = ((E_rows[:, j >> 6] >> np.uint64(j & 63)) & np.uint64(1)).astype(np.uint8)
        return E

    k_bits = int(math.ceil(math.log2(max(2, N))))
    ip_mat = np.array([[(j >> b) & 1 for j in range(N)] for b in range(k_bits)], dtype=np.uint8)
    ip_p, _ = pack_rows_u64(ip_mat)
    inits = [
        np.concatenate([ip_p, M_rows[:r_core - k_bits]], axis=0) if r_core >= k_bits else ip_p[:r_core].copy(),
        M_rows[np.argsort(-popcnt_packed(M_rows))[:r_core]].copy(),
    ]
    for _ in range(6):
        inits.append(M_rows[rng.choice(N, size=r_core, replace=False)].copy())

    best_core = N * N
    best_pair = None
    for iv in inits:
        V = iv.copy()
        s, cu = decode(M_rows, V)
        Uc = c2p(cu, r_core)
        for _ in range(5):
            _, cv = decode(M_cols, Uc)
            Vn = c2p(cv, r_core)
            sn, cun = decode(M_rows, Vn)
            if sn < s:
                s, V, cu = sn, Vn, cun
                Uc = c2p(cu, r_core)
            else:
                break
        if s < best_core:
            best_core = s
            best_pair = (Uc.copy(), V.copy())

    if best_pair is not None:
        if r_extra == 0:
            best_s = min(best_s, best_core)
        else:
            E = recon(best_pair[0], best_pair[1])
            best_s = min(best_s, peel(E, r_extra), attack_f2_rigidity_fast(E, r_extra, seed=seed + 555))
    return best_s


def evaluate_matrix(M: np.ndarray, r_past: int, seed: int = 42) -> Dict[str, float]:
    N = M.shape[0]
    Y = 1.0 - 2.0 * M.astype(np.float64)
    rk = gf2_rank_fast(M)
    op = float(svdvals(Y)[0])
    rMaxSp = 0
    for rv in range(1, 20):
        if N * N - (2.0 ** (rv / 2.0)) * N * op > 0:
            rMaxSp = rv
        else:
            break
    cut_adv = adv_cut_rank_fast(M, n_restarts=50, seed=seed + N)
    # Disjoint off-diagonal (N//4) x (N//4) min rank
    q = max(2, N // 4)
    rng = np.random.default_rng(seed + 900 + N)
    min_disj = q
    for bi in range(min(4, N // q)):
        for bj in range(min(4, N // q)):
            if bi != bj:
                rk_d = gf2_rank_fast(M[bi * q:(bi + 1) * q, bj * q:(bj + 1) * q])
                min_disj = min(min_disj, rk_d)
    for _ in range(40):
        perm = rng.permutation(N)
        rk_d = gf2_rank_fast(M[np.ix_(perm[:q], perm[q:2 * q])])
        min_disj = min(min_disj, rk_d)

    u2_zn, u3_zn = metric_gowers_zn(Y, seed=seed)
    mu4_r, q44_r = exact_quad_metrics_fast(M)
    mu4_c, q44_c = exact_quad_metrics_fast(M.T)
    mu4 = max(mu4_r, mu4_c)
    q44 = 0.5 * (q44_r + q44_c)
    op_yhat, rMaxK2 = metric_pair_xor_kikuchi(Y)

    lp_past = metric_farkas_lp(M, r_past, seed=seed)
    attk_past = attack_f2_rigidity_fast(M, r_past, seed=seed)
    assert lp_past <= attk_past, f"Soundness fail LP {lp_past} > Attk {attk_past} at N={N}, r={r_past}"

    return {
        "N": float(N),
        "rk_frac": rk / float(N),
        "op_over_sqrtN": op / math.sqrt(N),
        "rMaxSp": float(rMaxSp),
        "cut_adv": float(cut_adv),
        "cut_adv_frac": cut_adv / (N / 2.0),
        "disj_q_frac": min_disj / float(q),
        "U2_ZN_xN2": u2_zn * (N * N),
        "U3_ZN_xN2": u3_zn * (N * N),
        "Q4_K44_xN2": q44 * (N * N),
        "mu4_over_N": mu4 / float(N),
        "mu4": float(mu4),
        "yhat_over_N": op_yhat / float(N),
        "rMaxKik2": float(rMaxK2),
        "lp_past": float(lp_past),
        "attk_past": float(attk_past),
        "attk_past_frac": attk_past / float(N * N),
    }


def make_walsh_trunc(N: int) -> np.ndarray:
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        for j in range(N):
            M[i, j] = ((i & j).bit_count() & 1) ^ (1 if i == j else 0)
    return M


# =============================================================================
# 3. Build Curve Matrices & Run Scaling Audit across p in {19, 31, 43, 67, 103, 199}
# =============================================================================

def build_suite_for_prime(p: int) -> Tuple[Dict[str, object], Dict[str, List[np.ndarray]], Dict[str, List[np.ndarray]]]:
    """Builds exact Suite I (Curve-Group Ops, size N1) and Suite II (ECDLP-Bit Shift/Mix, size p)."""
    secp = enumerate_largest_cyclic_subgroup(p, 0, 7)
    smart = find_smart_anomalous_curve(p)

    meta = {
        "p": p,
        "secp_n": secp["n"],
        "secp_ord_G": secp["ord_G"],
        "secp_factors": secp["factors"],
        "secp_is_prime_order": is_prime(secp["n"]),
        "smart_a": smart["a"],
        "smart_c": smart["c"],
        "smart_b_lift": smart["b_lift"],
        "smart_phi_G": smart["phi_G"],
        "smart_phi_G_inv": smart["phi_G_inv"],
    }

    # --- Suite I: Common size N1 = min(p - 1, secp_ord_G - 1) ---
    N1 = min(p - 1, secp["ord_G"] - 1)
    meta["N1"] = N1

    # 1. Secp_Mul: lsb(x(((i+1)(j+1) + (i+1)) G))
    ord_s = secp["ord_G"]
    M_secp_mul = np.zeros((N1, N1), dtype=np.uint8)
    for i in range(N1):
        for j in range(N1):
            k = ((i + 1) * (j + 1) + (i + 1)) % ord_s
            pt = secp["pts_by_k"][k]
            M_secp_mul[i, j] = (pt[0] & 1) if pt is not None else 0

    # 2. Secp_AddByX: affine-ordered points P_u + P_v -> lsb(x(P_u + P_v))
    ap_s = secp["affine_pts"][:N1]
    M_secp_addx = np.zeros((N1, N1), dtype=np.uint8)
    M_secp_addk = np.zeros((N1, N1), dtype=np.uint8)
    for u in range(N1):
        ku = secp["k_by_pt"][ap_s[u]]
        for v in range(N1):
            kv = secp["k_by_pt"][ap_s[v]]
            ks = (ku + kv) % ord_s
            pt = secp["pts_by_k"][ks]
            M_secp_addx[u, v] = (pt[0] & 1) if pt is not None else 0
            M_secp_addk[u, v] = ks & 1

    # 3. SmartRaw_Mul & SmartRaw_AddByX
    M_sraw_mul = np.zeros((N1, N1), dtype=np.uint8)
    for i in range(N1):
        for j in range(N1):
            k = ((i + 1) * (j + 1) + (i + 1)) % p
            pt = smart["pts_by_k"][k]
            M_sraw_mul[i, j] = (pt[0] & 1) if pt is not None else 0

    ap_a = smart["affine_pts"][:N1]
    M_sraw_addx = np.zeros((N1, N1), dtype=np.uint8)
    for u in range(N1):
        ku = smart["k_by_pt"][ap_a[u]]
        for v in range(N1):
            kv = smart["k_by_pt"][ap_a[v]]
            ks = (ku + kv) % p
            pt = smart["pts_by_k"][ks]
            M_sraw_addx[u, v] = (pt[0] & 1) if pt is not None else 0

    # 4. SmartPhi_Mul & SmartPhi_AddByPhi
    phi_G = smart["phi_G"]
    M_sphi_mul = np.zeros((N1, N1), dtype=np.uint8)
    M_sphi_add = np.zeros((N1, N1), dtype=np.uint8)
    for i in range(N1):
        for j in range(N1):
            M_sphi_mul[i, j] = (((i + 1) * (j + 1) + (i + 1)) * phi_G % p) & 1
            M_sphi_add[i, j] = (((i + 1) + (j + 1)) % p) & 1

    rand1 = [np.random.default_rng(5000 + p * 31 + s).integers(0, 2, size=(N1, N1), dtype=np.uint8) for s in range(3)]
    suite1 = {
        "Secp_Mul": [M_secp_mul],
        "Secp_AddByX": [M_secp_addx],
        "Secp_AddK_Trap": [M_secp_addk],
        "SmartRaw_Mul": [M_sraw_mul],
        "SmartRaw_AddByX": [M_sraw_addx],
        "SmartPhi_Mul": [M_sphi_mul],
        "SmartPhi_Add": [M_sphi_add],
        "WalshIP_Plus_I": [make_walsh_trunc(N1)],
        "Random_F2(3x)": rand1,
    }

    # --- Suite II: Direct ECDLP-Bit lsb(k) Input Matrices (exact size p x p!) ---
    # g_secp(x) = lsb(k(x, y_even)) on valid x of <G>, 0 on invalid x
    g_secp = np.array([(int(secp["valid_x_even_k"][x]) & 1) if secp["valid_x_even_k"][x] >= 0 else 0 for x in range(p)], dtype=np.uint8)
    g_sraw = np.array([(int(smart["valid_x_even_k"][x]) & 1) if smart["valid_x_even_k"][x] >= 0 else 0 for x in range(p)], dtype=np.uint8)
    c_inv = smart["phi_G_inv"]
    g_sphi = np.array([((x * c_inv) % p) & 1 for x in range(p)], dtype=np.uint8)
    g_sphi_canon = np.array([x & 1 for x in range(p)], dtype=np.uint8)

    u_arr = np.arange(p)[:, None]
    v_arr = np.arange(p)[None, :]
    idx_shift = (u_arr + v_arr) % p
    idx_mix = (u_arr * v_arr + u_arr + 1) % p

    rand2 = [np.random.default_rng(8000 + p * 37 + s).integers(0, 2, size=(p, p), dtype=np.uint8) for s in range(3)]
    suite2 = {
        "Secp_DLP_Shift": [g_secp[idx_shift]],
        "Secp_DLP_Mix": [g_secp[idx_mix]],
        "SmartRaw_Shift": [g_sraw[idx_shift]],
        "SmartRaw_Mix": [g_sraw[idx_mix]],
        "SmartPhi_Shift": [g_sphi[idx_shift]],
        "SmartPhi_Mix": [g_sphi[idx_mix]],
        "SmartPhi1_Shift": [g_sphi_canon[idx_shift]],
        "SmartPhi1_Mix": [g_sphi_canon[idx_mix]],
        "WalshIP_Plus_I": [make_walsh_trunc(p)],
        "Random_F2(3x)": rand2,
    }
    return meta, suite1, suite2


def fit_power_law(xs: Sequence[float], ys: Sequence[float]) -> Tuple[float, float]:
    """Fit y ~ c * x^alpha via log-log OLS; returns (alpha, c)."""
    lx = np.log(np.array(xs, dtype=np.float64))
    ly = np.log(np.maximum(1e-12, np.array(ys, dtype=np.float64)))
    A = np.vstack([lx, np.ones_like(lx)]).T
    alpha, logc = np.linalg.lstsq(A, ly, rcond=None)[0]
    return float(alpha), float(math.exp(logc))


def main() -> None:
    t0 = time.time()
    print(f"=== Wave 29C / Sketch 28 — Exp 2: Scaling y^2 = x^3 + 7 vs Smart n = p Audit (device={DEVICE}) ===", flush=True)

    # First check exact orders of y^2 = x^3 + 7 at requested 6 primes + nearest prime-order check!
    primes = [19, 31, 43, 67, 103, 199]
    print("\n--- Curve Order Census for y^2 = x^3 + 7 mod p ---", flush=True)
    for p in primes:
        n = curve_order_exact(p, 0, 7)
        print(f"  p = {p:3d} (mod 12 = {p%12:2d}): |E(F_p)| = {n:3d} = {' * '.join(map(str, factorize(n)))}  (prime? {is_prime(n)})", flush=True)

    # Also note p=13 (prime n=19) or p=37 if p=19 has small cofactor; let's include p=13 if p=19 isn't prime order!
    # Check p=19: if ord_G < 12, also run p=37 or p=13? Let's include exact 6 requested primes ALWAYS,
    # AND if p=19 has a cofactor, also include p=13 (y^2=x^3+7 -> check order) as bonus sanity check!
    extra = []
    if not is_prime(curve_order_exact(19, 0, 7)):
        for cand in [13, 37, 79]:
            nc = curve_order_exact(cand, 0, 7)
            if is_prime(nc) and nc != cand:
                extra.append(cand)
                print(f"  [Prime-order supplement] p = {cand:3d}: |E(F_p)| = {nc:3d} (PRIME, n != p!)", flush=True)
                break

    all_primes = sorted(set(primes + extra))
    out: Dict[str, object] = {"primes": all_primes, "meta": {}, "suite1": {}, "suite2": {}, "scaling_fits": {}}

    for p in all_primes:
        tp = time.time()
        meta, suite1, suite2 = build_suite_for_prime(p)
        out["meta"][str(p)] = meta
        N1 = meta["N1"]
        r1_past = max(2, int(math.floor(math.log2(max(4, N1)))) + 1)
        r2_past = max(2, int(math.floor(math.log2(max(4, p)))) + 1)

        print(
            f"\n================ p = {p} | y^2=x^3+7: n={meta['secp_n']} (ord_G={meta['secp_ord_G']}, facs={meta['secp_factors']}) "
            f"| Smart n=p: a={meta['smart_a']}, c={meta['smart_c']}, phi(G)={meta['smart_phi_G']} ================",
            flush=True,
        )

        # Suite I
        print(f"  [Suite I: Curve-Group Ops, N1={N1}, r_past={r1_past}]", flush=True)
        print(
            f"    {'Family':16s} | rk%  | ||Y||/sN | rSp | cut% | disj% | U2*N^2 | U3*N^2 | Q4*N^2 | mu4/N | Yh/N | rK2 | LP({r1_past}) | Attk({r1_past})",
            flush=True,
        )
        s1_res = {}
        for name, mats in suite1.items():
            recs = [evaluate_matrix(M, r1_past, seed=42 + i) for i, M in enumerate(mats)]
            avg = {k: float(np.mean([r[k] for r in recs])) for k in recs[0]}
            s1_res[name] = avg
            print(
                f"    {name:16s} | {100*avg['rk_frac']:4.0f} | {avg['op_over_sqrtN']:8.3f} | {avg['rMaxSp']:3.0f} | "
                f"{100*avg['cut_adv_frac']:4.0f} | {100*avg['disj_q_frac']:5.0f} | {avg['U2_ZN_xN2']:6.2f} | "
                f"{avg['U3_ZN_xN2']:6.2f} | {avg['Q4_K44_xN2']:6.2f} | {avg['mu4_over_N']:5.3f} | "
                f"{avg['yhat_over_N']:4.2f} | {avg['rMaxKik2']:3.0f} | {avg['lp_past']:6.0f} | {avg['attk_past']:8.0f}",
                flush=True,
            )
        out["suite1"][str(p)] = s1_res

        # Suite II
        print(f"  [Suite II: Direct ECDLP lsb(k) Matrices, N2=p={p}, r_past={r2_past}]", flush=True)
        print(
            f"    {'Family':16s} | rk%  | ||Y||/sN | rSp | cut% | disj% | U2*N^2 | U3*N^2 | Q4*N^2 | mu4/N | Yh/N | rK2 | LP({r2_past}) | Attk({r2_past})",
            flush=True,
        )
        s2_res = {}
        for name, mats in suite2.items():
            recs = [evaluate_matrix(M, r2_past, seed=142 + i) for i, M in enumerate(mats)]
            avg = {k: float(np.mean([r[k] for r in recs])) for k in recs[0]}
            s2_res[name] = avg
            print(
                f"    {name:16s} | {100*avg['rk_frac']:4.0f} | {avg['op_over_sqrtN']:8.3f} | {avg['rMaxSp']:3.0f} | "
                f"{100*avg['cut_adv_frac']:4.0f} | {100*avg['disj_q_frac']:5.0f} | {avg['U2_ZN_xN2']:6.2f} | "
                f"{avg['U3_ZN_xN2']:6.2f} | {avg['Q4_K44_xN2']:6.2f} | {avg['mu4_over_N']:5.3f} | "
                f"{avg['yhat_over_N']:4.2f} | {avg['rMaxKik2']:3.0f} | {avg['lp_past']:6.0f} | {avg['attk_past']:8.0f}",
                flush=True,
            )
        out["suite2"][str(p)] = s2_res
        print(f"  [p={p} finished in {time.time() - tp:.1f}s]", flush=True)

    # --- Scaling-Law Fits across p in {19, 31, 43, 67, 103, 199} ---
    print("\n=== SCALING-LAW FITS (p = 19 -> 199; Early 19..43 vs Late 67..199) ===", flush=True)
    fits = {}
    for suite_key, fam_list in [
        ("suite1", ["Secp_Mul", "Secp_AddByX", "SmartRaw_Mul", "SmartPhi_Mul", "SmartPhi_Add", "WalshIP_Plus_I", "Random_F2(3x)"]),
        ("suite2", ["Secp_DLP_Shift", "Secp_DLP_Mix", "SmartRaw_Shift", "SmartRaw_Mix", "SmartPhi_Shift", "SmartPhi_Mix", "SmartPhi1_Shift", "WalshIP_Plus_I", "Random_F2(3x)"]),
    ]:
        fits[suite_key] = {}
        for fam in fam_list:
            fits[suite_key][fam] = {}
            for mkey, raw_fn in [
                ("op_norm", lambda r: r["op_over_sqrtN"] * math.sqrt(r["N"])),
                ("cut_adv", lambda r: max(0.5, r["cut_adv"])),
                ("yhat_op", lambda r: r["yhat_over_N"] * r["N"]),
                ("attk_past", lambda r: max(1.0, r["attk_past"])),
            ]:
                xs = [out[suite_key][str(p)][fam]["N"] for p in primes]
                ys = [raw_fn(out[suite_key][str(p)][fam]) for p in primes]
                a_all, c_all = fit_power_law(xs, ys)
                a_early, _ = fit_power_law(xs[:3], ys[:3])
                a_late, _ = fit_power_law(xs[3:], ys[3:])
                fits[suite_key][fam][mkey] = {
                    "alpha_all": a_all, "c_all": c_all,
                    "alpha_early": a_early, "alpha_late": a_late,
                }
        print(f"\n  [{suite_key}] Power-Law Exponents (alpha in y ~ c * N^alpha):", flush=True)
        print(f"    {'Family':16s} | op(all/E/L)      | cut(all/E/L)     | Yhat(all/E/L)    | Attk(all/E/L)", flush=True)
        for fam in fam_list:
            f = fits[suite_key][fam]
            print(
                f"    {fam:16s} | "
                f"{f['op_norm']['alpha_all']:4.2f}/{f['op_norm']['alpha_early']:4.2f}/{f['op_norm']['alpha_late']:4.2f} | "
                f"{f['cut_adv']['alpha_all']:4.2f}/{f['cut_adv']['alpha_early']:4.2f}/{f['cut_adv']['alpha_late']:4.2f} | "
                f"{f['yhat_op']['alpha_all']:4.2f}/{f['yhat_op']['alpha_early']:4.2f}/{f['yhat_op']['alpha_late']:4.2f} | "
                f"{f['attk_past']['alpha_all']:4.2f}/{f['attk_past']['alpha_early']:4.2f}/{f['attk_past']['alpha_late']:4.2f}",
                flush=True,
            )
    out["scaling_fits"] = fits

    print(f"\n[DONE] Total Exp 2 elapsed: {time.time() - t0:.1f}s", flush=True)
    print("<JSON_EXP2_START>", flush=True)
    print(json.dumps(out), flush=True)
    print("<JSON_EXP2_END>", flush=True)


if __name__ == "__main__":
    main()
