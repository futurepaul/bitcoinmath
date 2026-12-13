#!/usr/bin/env python3
"""
Wave 29C / Sketch 28 — Experiment 2B:
Clean Prime-Order y^2 = x^3 + 7 (n PRIME, n != p) & Unbiased-Representation Scaling Audit!

Fixes the 3 Small-Curve Artifacts uncovered by Exp 2A:
  Artifact #1: y^2 = x^3 + 7 at p in {19, 31, 103, 199} has composite/non-cyclic orders
               (12, 21, 111, 189 with ord_G=63!). Here we audit the EXACT prime-order ladder
               of y^2 = x^3 + 7 spanning p ~ 13..229 (6 primes with exact PRIME n != p!).
  Artifact #2: Full-range Secp_Mul hits x(kG) = x(-kG) row duplication (rk=49%, mu4=0).
               Fixed via (i) Secp_Mul_Half on 1..(n-1)/2 and (ii) Secp_Mul_XY = lsb(x) XOR lsb(y)!
  Artifact #3: Zero-padding invalid x-coordinates creates a 75/25 bias (mean(Y) = +0.5).
               Fixed via (i) Exact Masked {-1, 0, +1} matrices (Sketch 18 model, zero mean!)
               and (ii) 50/50 Balanced Valid-Only / Full-Curve Point-Ordered Binary matrices!

Run on Google Colab (T4 GPU recommended):
  colab run --gpu T4 --timeout 600 sketches/colab-nonspectral-rigidity/exp2b_prime_order_unbiased_audit.py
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
            for (int w = 0; w < W; ++w) { d2[w] = ri[w] ^ rj[w]; w2 += __builtin_popcountll(d2[w]); }
            if (w2 < mu) mu = w2;
            for (int k = j + 1; k < N; ++k) {
                const uint64_t *rk = rows + (size_t)k * W;
                int w3 = 0;
                for (int w = 0; w < W; ++w) w3 += __builtin_popcountll(d2[w] ^ rk[w]);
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
                        for (int w = 0; w < W; ++w) wt += __builtin_popcountll(xijk[w] ^ rl[w]);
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
                if (A[(size_t)r * W + w] & mask) { piv = r; break; }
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
                    if (N <= 70) { ia = it / (N - half); ib = it % (N - half); }
                    else { ia = (int)(NEXT_RNG() % (uint64_t)half); ib = (int)(NEXT_RNG() % (uint64_t)(N - half)); }
                    int a = Aidx[ia], b = Bidx[ib];
                    Aidx[ia] = b;
                    col_mask[b >> 6] &= ~(1ULL << (b & 63));
                    col_mask[a >> 6] |= (1ULL << (a & 63));
                    int nrk = gf2_rank_masked(rows, Aidx, half, col_mask, W);
                    if (nrk < cur_rk) {
                        Bidx[ib] = a; cur_rk = nrk; improved = 1;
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


def compile_c() -> ctypes.CDLL:
    tmpdir = tempfile.mkdtemp(prefix="gf2_c2b_")
    c_path = os.path.join(tmpdir, "a.c")
    so_path = os.path.join(tmpdir, "a.so")
    with open(c_path, "w") as f:
        f.write(C_SOURCE)
    subprocess.check_call(["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", c_path, "-o", so_path, "-lm"])
    lib = ctypes.CDLL(so_path)
    lib.exact_quad_metrics.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double)]
    lib.exact_code_min_weight.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int]
    lib.exact_code_min_weight.restype = ctypes.c_int
    lib.gf2_rank_packed.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int]
    lib.gf2_rank_packed.restype = ctypes.c_int
    lib.adv_cut_rank_2opt.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64]
    lib.adv_cut_rank_2opt.restype = ctypes.c_int
    return lib


LIB = compile_c()


def pack_rows_u64(M: np.ndarray) -> Tuple[np.ndarray, int]:
    R, C = M.shape
    W = (C + 63) // 64
    out = np.zeros((R, W), dtype=np.uint64)
    for j in range(C):
        out[:, j >> 6] |= (M[:, j].astype(np.uint64) << np.uint64(j & 63))
    return np.ascontiguousarray(out), W


def gf2_rank_fast(M: np.ndarray) -> int:
    p, W = pack_rows_u64(M)
    return int(LIB.gf2_rank_packed(p.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), M.shape[0], W))


def exact_quad_metrics_fast(M: np.ndarray) -> Tuple[int, float]:
    p, W = pack_rows_u64(M)
    mu, q44 = ctypes.c_int(0), ctypes.c_double(0.0)
    LIB.exact_quad_metrics(p.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), M.shape[0], W, ctypes.byref(mu), ctypes.byref(q44))
    return int(mu.value), float(q44.value)


def exact_code_min_weight_fast(packed: np.ndarray, idx: Sequence[int], W: int, N: int) -> int:
    sub = np.ascontiguousarray(packed[list(idx)])
    return int(LIB.exact_code_min_weight(sub.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), len(idx), W, N))


def adv_cut_rank_fast(M: np.ndarray, n_restarts: int = 50, seed: int = 12345) -> int:
    p, W = pack_rows_u64(M)
    return int(LIB.adv_cut_rank_2opt(p.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), M.shape[0], W, n_restarts, ctypes.c_uint64(seed)))


# =============================================================================
# 1. Exact Curve & Smart Lift Helpers
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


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
        return -1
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


def enumerate_prime_curve(p: int, a: int, c: int) -> Dict[str, object]:
    n = curve_order_exact(p, a, c)
    assert is_prime(n)
    G = None
    for x in range(1, p):
        rhs = (x * x * x + a * x + c) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y % 2 == 1:
                y = p - y
            G = (x, y)
            break
    assert G is not None
    pts_by_k = [None] * n
    k_by_pt = {}
    valid_x_even_k = np.full(p, -1, dtype=np.int64)
    cur = G
    for k in range(1, n):
        pts_by_k[k] = cur
        k_by_pt[cur] = k
        if cur[1] % 2 == 0:
            valid_x_even_k[cur[0]] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None
    valid_xs = [x for x in range(p) if valid_x_even_k[x] >= 0]
    assert len(valid_xs) == (n - 1) // 2
    affine_pts = sorted(k_by_pt.keys(), key=lambda pt: (pt[0], pt[1] & 1, pt[1]))
    return {
        "p": p, "a": a, "c": c, "n": n, "G": G,
        "pts_by_k": pts_by_k, "k_by_pt": k_by_pt,
        "valid_x_even_k": valid_x_even_k, "valid_xs": valid_xs,
        "affine_pts": affine_pts,
    }


def inv_mod_p2(val: int, p: int, p2: int) -> int:
    val %= p2
    v0 = pow(val % p, -1, p)
    return (v0 * (2 - val * v0)) % p2


def normalize_p2(X: int, Y: int, Z: int, p: int, p2: int):
    X %= p2; Y %= p2; Z %= p2
    if Z % p != 0:
        zi = inv_mod_p2(Z, p, p2)
        return ((X * zi) % p2, (Y * zi) % p2, 1)
    yi = inv_mod_p2(Y, p, p2)
    return ((X * yi) % p2, 1, (Z * yi) % p2)


def ec_add_p2(P1, P2, a: int, b_lift: int, p: int, p2: int):
    x1, y1, z1 = P1; x2, y2, z2 = P2
    b3 = (3 * b_lift) % p2
    t0 = (x1 * x2) % p2; t1 = (y1 * y2) % p2; t2 = (z1 * z2) % p2
    t3 = (x1 * y2 + x2 * y1) % p2; t4 = (y1 * z2 + y2 * z1) % p2; t5 = (x1 * z2 + x2 * z1) % p2
    a_t5 = (a * t5) % p2; b3_t2 = (b3 * t2) % p2
    u_minus = (t1 - a_t5 - b3_t2) % p2; u_plus = (t1 + a_t5 + b3_t2) % p2
    v = (a * t0 + b3 * t5 - (a * a % p2) * t2) % p2
    w = (3 * t0 + a * t2) % p2
    return normalize_p2(t3 * u_minus - t4 * v, w * v + u_plus * u_minus, t4 * u_plus + t3 * w, p, p2)


def ec_smul_p2(k: int, base, a: int, b_lift: int, p: int, p2: int):
    acc, cur = (0, 1, 0), base
    while k > 0:
        if k & 1:
            acc = ec_add_p2(acc, cur, a, b_lift, p, p2)
        cur = ec_add_p2(cur, cur, a, b_lift, p, p2)
        k >>= 1
    return acc


def smart_phi_single(pt, a: int, b_lift: int, p: int, p2: int) -> int:
    x, y = pt
    rhs = (x * x * x + a * x + b_lift) % p2
    d = ((rhs - y * y) % p2 // p) % p
    y_t = (y + ((d * pow((2 * y) % p, -1, p)) % p) * p) % p2
    X, Y, Z = ec_smul_p2(p, (x % p2, y_t, 1), a, b_lift, p, p2)
    assert Z % p == 0 and Y % p != 0
    return (((-X) * inv_mod_p2(Y, p, p2)) % p2 // p) % p


def find_smart_anomalous(p: int) -> Dict[str, object]:
    p2 = p * p
    for a in range(0, p):
        for c in range(1, p):
            if curve_order_exact(p, a, c) != p:
                continue
            info = enumerate_prime_curve(p, a, c)
            G = info["G"]
            for sh in range(5):
                bl = (c + sh * p) % p2
                pg = smart_phi_single(G, a, bl, p, p2)
                if pg != 0:
                    # Verify 100% homomorphism
                    phi_even_mask = np.zeros(p, dtype=bool)
                    phi_even_k = np.full(p, -1, dtype=np.int64)
                    for k in range(1, p):
                        ph = smart_phi_single(info["pts_by_k"][k], a, bl, p, p2)
                        assert ph == (k * pg) % p
                        if info["pts_by_k"][k][1] % 2 == 0:
                            phi_even_mask[ph] = True
                            phi_even_k[ph] = k
                    info["phi_G"] = pg
                    info["phi_G_inv"] = pow(pg, -1, p)
                    info["phi_even_mask"] = phi_even_mask
                    info["phi_even_k"] = phi_even_k
                    info["phi_valid_list"] = [ph for ph in range(p) if phi_even_mask[ph]]
                    return info
    raise RuntimeError(f"No anomalous curve at p={p}")


# =============================================================================
# 2. Metrics (Unbiased Masked {-1,0,+1} AND Binary {0,1}!)
# =============================================================================

def metric_gowers_zn(Y: np.ndarray, seed: int = 101) -> Tuple[float, float]:
    N = Y.shape[0]
    Yt = torch.tensor(Y, dtype=torch.float64, device=DEVICE)
    F = torch.fft.fft2(Yt) / float(N * N)
    u2_4 = float(torch.sum(torch.abs(F) ** 4).item())
    if N <= 75:
        all_c = [(cx, cy) for cx in range(N) for cy in range(N)]
        acc = 0.0
        ar = torch.arange(N, device=DEVICE)
        for st in range(0, len(all_c), 256):
            bc = all_c[st:st + 256]
            cx = torch.tensor([c[0] for c in bc], device=DEVICE)
            cy = torch.tensor([c[1] for c in bc], device=DEVICE)
            ir = (ar[None, :] + cx[:, None]) % N
            ic = (ar[None, :] + cy[:, None]) % N
            Fd = torch.fft.fft2(Yt[None, :, :] * Yt[ir[:, :, None], ic[:, None, :]]) / float(N * N)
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
            Fd = torch.fft.fft2(Yt[None, :, :] * Yt[ir[:, :, None], ic[:, None, :]]) / float(N * N)
            acc += float(torch.sum(torch.abs(Fd) ** 4).item())
        u3_8 = acc / float(n_sh)
    return u2_4, u3_8


def metric_pair_xor_kikuchi(Y: np.ndarray) -> Tuple[float, int]:
    N = Y.shape[0]
    M2 = N * (N - 1) // 2
    tri_i, tri_j = np.triu_indices(N, k=1)
    if N <= 55:
        A = Y[tri_i, :] * Y[tri_j, :]
        op = float(svdvals(A[:, tri_i] * A[:, tri_j])[0])
    else:
        Yt = torch.tensor(Y, dtype=torch.float64, device=DEVICE)
        ti = torch.tensor(tri_i, dtype=torch.long, device=DEVICE)
        tj = torch.tensor(tri_j, dtype=torch.long, device=DEVICE)
        A_t = Yt[ti, :] * Yt[tj, :]
        B_t = Yt[:, ti].T * Yt[:, tj].T

        def mv(Vm):
            out = torch.empty_like(Vm)
            for c in range(Vm.shape[1]):
                S = torch.zeros((N, N), dtype=torch.float64, device=DEVICE)
                S[ti, tj] = Vm[:, c]; S[tj, ti] = Vm[:, c]
                out[:, c] = 0.5 * torch.sum(A_t * (A_t @ S), dim=1)
            return out

        def rmv(Um):
            out = torch.empty_like(Um)
            for c in range(Um.shape[1]):
                S = torch.zeros((N, N), dtype=torch.float64, device=DEVICE)
                S[ti, tj] = Um[:, c]; S[tj, ti] = Um[:, c]
                out[:, c] = 0.5 * torch.sum(B_t * (B_t @ S), dim=1)
            return out

        gen = torch.Generator(device=DEVICE); gen.manual_seed(27182 + N)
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
            best_lb = max(best_lb, float(s))
    k_code = r + 1
    if k_code <= 15 and k_code <= N:
        for packed_side, W_side in [(packed_r, W_r), (packed_c, W_c)]:
            subsets, weights = [], []
            step = max(1, N // 48)
            for s in range(0, N, step):
                idx = [(s + t) % N for t in range(k_code)]
                wmin = exact_code_min_weight_fast(packed_side, idx, W_side, N)
                if wmin > 0:
                    subsets.append(idx); weights.append(wmin)
            for _ in range(24):
                idx = rng.choice(N, size=k_code, replace=False).tolist()
                wmin = exact_code_min_weight_fast(packed_side, idx, W_side, N)
                if wmin > 0:
                    subsets.append(idx); weights.append(wmin)
            if subsets:
                A_rc = np.zeros((N, len(subsets)), dtype=np.float64)
                for a_idx, idx in enumerate(subsets):
                    A_rc[idx, a_idx] = 1.0
                res = linprog(-np.array(weights, dtype=np.float64), A_ub=A_rc, b_ub=np.ones(N), bounds=(0, None), method="highs")
                if res.success:
                    alpha = np.maximum(0.0, res.x)
                    ml = float((A_rc @ alpha).max())
                    if ml > 1.0:
                        alpha /= ml
                    best_lb = max(best_lb, float(np.dot(alpha, weights)))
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

    def peel(B_in, k_l):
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
        cw = np.zeros((1, W), dtype=np.uint64)
        for k in range(vr.shape[0]):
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
    ip_p, _ = pack_rows_u64(np.array([[(j >> b) & 1 for j in range(N)] for b in range(k_bits)], dtype=np.uint8))
    inits = [
        np.concatenate([ip_p, M_rows[:r_core - k_bits]], axis=0) if r_core >= k_bits else ip_p[:r_core].copy(),
        M_rows[np.argsort(-popcnt_packed(M_rows))[:r_core]].copy(),
    ]
    for _ in range(6):
        inits.append(M_rows[rng.choice(N, size=r_core, replace=False)].copy())
    best_core, best_pair = N * N, None
    for iv in inits:
        V = iv.copy()
        s, cu = decode(M_rows, V)
        Uc = c2p(cu, r_core)
        for _ in range(5):
            _, cv = decode(M_cols, Uc)
            Vn = c2p(cv, r_core)
            sn, cun = decode(M_rows, Vn)
            if sn < s:
                s, V, cu = sn, Vn, cun; Uc = c2p(cu, r_core)
            else:
                break
        if s < best_core:
            best_core, best_pair = s, (Uc.copy(), V.copy())
    if best_pair is not None:
        if r_extra == 0:
            best_s = min(best_s, best_core)
        else:
            E = recon(best_pair[0], best_pair[1])
            best_s = min(best_s, peel(E, r_extra), attack_f2_rigidity_fast(E, r_extra, seed=seed + 555))
    return best_s


def eval_bin(M: np.ndarray, r_past: int, seed: int = 42) -> Dict[str, float]:
    N = M.shape[0]
    Y = 1.0 - 2.0 * M.astype(np.float64)
    rk = gf2_rank_fast(M)
    op = float(svdvals(Y)[0])
    rMaxSp = sum(1 for rv in range(1, 20) if N * N > (2.0 ** (rv / 2.0)) * N * op)
    cut_adv = adv_cut_rank_fast(M, n_restarts=50, seed=seed + N)
    u2_zn, u3_zn = metric_gowers_zn(Y, seed=seed)
    mu4_r, q44_r = exact_quad_metrics_fast(M)
    mu4_c, q44_c = exact_quad_metrics_fast(M.T)
    mu4 = max(mu4_r, mu4_c)
    q44 = 0.5 * (q44_r + q44_c)
    op_yh, rK2 = metric_pair_xor_kikuchi(Y)
    lp = metric_farkas_lp(M, r_past, seed=seed)
    attk = attack_f2_rigidity_fast(M, r_past, seed=seed)
    assert lp <= attk
    return {
        "N": float(N),
        "rk_frac": rk / float(N),
        "op_over_sqrtN": op / math.sqrt(N),
        "rMaxSp": float(rMaxSp),
        "cut_adv": float(cut_adv),
        "cut_adv_frac": cut_adv / (N / 2.0),
        "U2_xN2": u2_zn * N * N,
        "U3_xN2": u3_zn * N * N,
        "Q4_xN2": q44 * N * N,
        "mu4_over_N": mu4 / float(N),
        "yhat_over_N": op_yh / float(N),
        "rMaxKik2": float(rK2),
        "lp_past": float(lp),
        "attk_past": float(attk),
    }


def eval_masked(Y: np.ndarray, seed: int = 42) -> Dict[str, float]:
    """Unbiased {-1, 0, +1} masked matrix metrics (Sketch 18 model, zero invalid-x bias!)."""
    N = Y.shape[0]
    dens = float(np.mean(Y != 0))
    op = float(svdvals(Y)[0])
    # Exact FKLMS sign-rank lower bound ratio: |S| / (||Y||_op * N)
    n_supp = float(np.sum(Y != 0))
    r_fklms = n_supp / (op * N) if op > 0 else 0.0
    u2, u3 = metric_gowers_zn(Y, seed=seed)
    # Normalize U2 and U3 by dens^2 and dens^4 respectively so random masked has ~O(1/N^2)!
    u2_norm = (u2 * N * N) / max(1e-9, dens * dens)
    u3_norm = (u3 * N * N) / max(1e-9, dens ** 4)
    op_yh, _ = metric_pair_xor_kikuchi(Y)
    return {
        "N": float(N), "dens": dens,
        "op_over_sqrt_dN": op / math.sqrt(max(1e-9, dens) * N),
        "R_FKLMS": r_fklms,
        "U2_norm": u2_norm,
        "U3_norm": u3_norm,
        "yhat_over_d2N": op_yh / (max(1e-9, dens * dens) * N),
    }


def make_walsh(N: int) -> np.ndarray:
    return np.array([[((i & j).bit_count() & 1) ^ (1 if i == j else 0) for j in range(N)] for i in range(N)], dtype=np.uint8)


def fit_power_law(xs, ys) -> Tuple[float, float]:
    lx = np.log(np.array(xs, dtype=np.float64))
    ly = np.log(np.maximum(1e-12, np.array(ys, dtype=np.float64)))
    A = np.vstack([lx, np.ones_like(lx)]).T
    a, c = np.linalg.lstsq(A, ly, rcond=None)[0]
    return float(a), float(math.exp(c))


def main() -> None:
    t0 = time.time()
    print(f"=== Wave 29C / Sketch 28 — Exp 2B: Clean PRIME-ORDER y^2=x^3+7 & Unbiased Scaling Audit (device={DEVICE}) ===", flush=True)

    # Scan ALL primes p <= 240 where y^2 = x^3 + 7 has EXACT PRIME ORDER n != p!
    prime_order_list = []
    for p in range(13, 240):
        if is_prime(p) and p % 3 == 1:
            n = curve_order_exact(p, 0, 7)
            if is_prime(n) and n != p:
                prime_order_list.append((p, n))
    print(f"All exact prime-order y^2 = x^3 + 7 primes in [13..240]: {prime_order_list}", flush=True)

    # Select 6 evenly-spaced log-scale exact prime-order primes spanning ~13 -> ~223!
    # Pick closest to targets [19, 31, 43, 67, 103, 199] without duplicates!
    targets = [19, 31, 43, 67, 103, 199]
    chosen = []
    used = set()
    for t in targets:
        best = min([pn for pn in prime_order_list if pn[0] not in used], key=lambda pn: abs(pn[0] - t))
        chosen.append(best)
        used.add(best[0])
    chosen.sort()
    print(f"Selected 6-prime EXACT PRIME-ORDER scaling ladder: {chosen}", flush=True)

    out: Dict[str, object] = {
        "all_prime_order_j0_b7": prime_order_list,
        "ladder": chosen,
        "meta": {},
        "suiteA_unbiased_ops": {},
        "suiteB_valid_binary_ecdlp": {},
        "suiteC_masked_ecdlp": {},
        "scaling_fits": {},
    }

    for p, n_secp in chosen:
        tp = time.time()
        secp = enumerate_prime_curve(p, 0, 7)
        smart = find_smart_anomalous(p)
        out["meta"][str(p)] = {
            "p": p, "secp_n": n_secp, "smart_a": smart["a"], "smart_c": smart["c"],
            "smart_phi_G": smart["phi_G"], "smart_phi_G_inv": smart["phi_G_inv"],
        }
        print(f"\n================ p = {p} | y^2=x^3+7: PRIME n = {n_secp} | Smart n=p: a={smart['a']}, c={smart['c']}, phi(G)={smart['phi_G']} ================", flush=True)

        # --- Suite A: Unbiased Curve-Group Ops (size N_full = min(p-1, n_secp-1), NO x(-P)=x(P) collapse!) ---
        Nf = min(p - 1, n_secp - 1)
        rf = max(2, int(math.floor(math.log2(max(4, Nf)))) + 1)
        # 1. Secp_Mul_XY: (x(kG) XOR y(kG)) & 1  (breaks x(P)=x(-P) cleanly!)
        M_smul_xy = np.zeros((Nf, Nf), dtype=np.uint8)
        for i in range(Nf):
            for j in range(Nf):
                pt = secp["pts_by_k"][((i + 1) * (j + 1) + (i + 1)) % n_secp]
                M_smul_xy[i, j] = ((pt[0] ^ pt[1]) & 1) if pt is not None else 0
        # 2. Secp_AddByX: lsb(x(P_u + P_v)) on affine-ordered points
        ap_s = secp["affine_pts"][:Nf]
        M_sadd = np.zeros((Nf, Nf), dtype=np.uint8)
        for u in range(Nf):
            ku = secp["k_by_pt"][ap_s[u]]
            for v in range(Nf):
                pt = secp["pts_by_k"][(ku + secp["k_by_pt"][ap_s[v]]) % n_secp]
                M_sadd[u, v] = (pt[0] & 1) if pt is not None else 0
        # 3. SmartRaw_Mul_XY & SmartRaw_AddByX
        M_rmul_xy = np.zeros((Nf, Nf), dtype=np.uint8)
        for i in range(Nf):
            for j in range(Nf):
                pt = smart["pts_by_k"][((i + 1) * (j + 1) + (i + 1)) % p]
                M_rmul_xy[i, j] = ((pt[0] ^ pt[1]) & 1) if pt is not None else 0
        ap_a = smart["affine_pts"][:Nf]
        M_radd = np.zeros((Nf, Nf), dtype=np.uint8)
        for u in range(Nf):
            ku = smart["k_by_pt"][ap_a[u]]
            for v in range(Nf):
                pt = smart["pts_by_k"][(ku + smart["k_by_pt"][ap_a[v]]) % p]
                M_radd[u, v] = (pt[0] & 1) if pt is not None else 0
        # 4. SmartPhi_Mul_Full & SmartPhi_Add
        pg = smart["phi_G"]
        M_pmul = np.array([[(((i + 1) * (j + 1) + (i + 1)) * pg % p) & 1 for j in range(Nf)] for i in range(Nf)], dtype=np.uint8)
        M_padd = np.array([[(((i + 1) + (j + 1)) % p) & 1 for j in range(Nf)] for i in range(Nf)], dtype=np.uint8)
        rands_a = [np.random.default_rng(11000 + p * 31 + s).integers(0, 2, size=(Nf, Nf), dtype=np.uint8) for s in range(3)]

        sA = {
            "Secp_Mul_XY": [M_smul_xy],
            "Secp_AddByX": [M_sadd],
            "SmartRaw_Mul_XY": [M_rmul_xy],
            "SmartRaw_AddByX": [M_radd],
            "SmartPhi_Mul": [M_pmul],
            "SmartPhi_Add": [M_padd],
            "WalshIP_Plus_I": [make_walsh(Nf)],
            "Random_F2(3x)": rands_a,
        }
        print(f"  [Suite A: Unbiased Curve Ops, Nf={Nf}, r_past={rf}]", flush=True)
        print(f"    {'Family':16s} | rk%  | ||Y||/sN | rSp | cut% | U2*N^2 | U3*N^2 | Q4*N^2 | mu4/N | Yh/N | rK2 | LP({rf}) | Attk({rf})", flush=True)
        resA = {}
        for nm, ms in sA.items():
            rs = [eval_bin(M, rf, seed=42 + i) for i, M in enumerate(ms)]
            avg = {k: float(np.mean([r[k] for r in rs])) for k in rs[0]}
            resA[nm] = avg
            print(
                f"    {nm:16s} | {100*avg['rk_frac']:4.0f} | {avg['op_over_sqrtN']:8.3f} | {avg['rMaxSp']:3.0f} | "
                f"{100*avg['cut_adv_frac']:4.0f} | {avg['U2_xN2']:6.2f} | {avg['U3_xN2']:6.2f} | "
                f"{avg['Q4_xN2']:6.2f} | {avg['mu4_over_N']:5.3f} | {avg['yhat_over_N']:4.2f} | {avg['rMaxKik2']:3.0f} | "
                f"{avg['lp_past']:5.0f} | {avg['attk_past']:7.0f}",
                flush=True,
            )
        out["suiteA_unbiased_ops"][str(p)] = resA

        # --- Suite B: 50/50 Balanced Valid-Only Binary ECDLP lsb(k) (size Nv = min((n_secp-1)//2, (p-1)//2)) ---
        Nv = min((n_secp - 1) // 2, (p - 1) // 2)
        rv = max(2, int(math.floor(math.log2(max(4, Nv)))) + 1)
        vx_s = secp["valid_xs"][:Nv]
        vx_r = smart["valid_xs"][:Nv]
        # On SmartPhi, sorted valid phi-values on y_even:
        vphi = smart["phi_valid_list"][:Nv]
        b_secp = np.array([int(secp["valid_x_even_k"][x]) & 1 for x in vx_s], dtype=np.uint8)
        b_sraw = np.array([int(smart["valid_x_even_k"][x]) & 1 for x in vx_r], dtype=np.uint8)
        b_sphi = np.array([int(smart["phi_even_k"][ph]) & 1 for ph in vphi], dtype=np.uint8)
        # And contiguous phi = 1..Nv with canonical generator (pure k = phi):
        b_sphi_cont = np.array([((k + 1) * smart["phi_G_inv"] % p) & 1 for k in range(Nv)], dtype=np.uint8)
        b_sphi1_cont = np.array([(k + 1) & 1 for k in range(Nv)], dtype=np.uint8)

        ua = np.arange(Nv)[:, None]
        va = np.arange(Nv)[None, :]
        sh = (ua + va) % Nv
        mx = (ua * va + ua + 1) % Nv
        rands_b = [np.random.default_rng(15000 + p * 37 + s).integers(0, 2, size=(Nv, Nv), dtype=np.uint8) for s in range(3)]
        sB = {
            "Secp_ValShift": [b_secp[sh]],
            "Secp_ValMix": [b_secp[mx]],
            "SmartRaw_ValSh": [b_sraw[sh]],
            "SmartRaw_ValMx": [b_sraw[mx]],
            "SmartPhi_ValSh": [b_sphi[sh]],
            "SmartPhi_ContSh": [b_sphi_cont[sh]],
            "SmartPhi1_ContSh": [b_sphi1_cont[sh]],
            "WalshIP_Plus_I": [make_walsh(Nv)],
            "Random_F2(3x)": rands_b,
        }
        print(f"  [Suite B: 50/50 Balanced Valid-Only Binary ECDLP, Nv={Nv}, r_past={rv}]", flush=True)
        print(f"    {'Family':16s} | rk%  | ||Y||/sN | rSp | cut% | U2*N^2 | U3*N^2 | Q4*N^2 | mu4/N | Yh/N | rK2 | LP({rv}) | Attk({rv})", flush=True)
        resB = {}
        for nm, ms in sB.items():
            rs = [eval_bin(M, rv, seed=82 + i) for i, M in enumerate(ms)]
            avg = {k: float(np.mean([r[k] for r in rs])) for k in rs[0]}
            resB[nm] = avg
            print(
                f"    {nm:16s} | {100*avg['rk_frac']:4.0f} | {avg['op_over_sqrtN']:8.3f} | {avg['rMaxSp']:3.0f} | "
                f"{100*avg['cut_adv_frac']:4.0f} | {avg['U2_xN2']:6.2f} | {avg['U3_xN2']:6.2f} | "
                f"{avg['Q4_xN2']:6.2f} | {avg['mu4_over_N']:5.3f} | {avg['yhat_over_N']:4.2f} | {avg['rMaxKik2']:3.0f} | "
                f"{avg['lp_past']:5.0f} | {avg['attk_past']:7.0f}",
                flush=True,
            )
        out["suiteB_valid_binary_ecdlp"][str(p)] = resB

        # --- Suite C: Exact Unbiased Masked {-1, 0, +1} ECDLP (size p x p, Sketch 18 exact model!) ---
        gs_m = np.array([(1.0 - 2.0 * (int(secp["valid_x_even_k"][x]) & 1)) if secp["valid_x_even_k"][x] >= 0 else 0.0 for x in range(p)])
        gr_m = np.array([(1.0 - 2.0 * (int(smart["valid_x_even_k"][x]) & 1)) if smart["valid_x_even_k"][x] >= 0 else 0.0 for x in range(p)])
        gp_m = np.array([(1.0 - 2.0 * (int(smart["phi_even_k"][ph]) & 1)) if smart["phi_even_mask"][ph] else 0.0 for ph in range(p)])
        gp_full = np.array([(1.0 - 2.0 * (((ph * smart["phi_G_inv"]) % p) & 1)) if ph != 0 else 0.0 for ph in range(p)])
        rng_m = np.random.default_rng(19000 + p)
        g_rand = np.where(gs_m != 0, rng_m.choice([-1.0, 1.0], size=p), 0.0)

        up = np.arange(p)[:, None]; vp = np.arange(p)[None, :]
        ish = (up + vp) % p
        imx = (up * vp + up + 1) % p
        sC = {
            "Secp_Mask_Shift": gs_m[ish],
            "Secp_Mask_Mix": gs_m[imx],
            "SmartRaw_MaskSh": gr_m[ish],
            "SmartRaw_MaskMx": gr_m[imx],
            "SmartPhi_MaskSh": gp_m[ish],
            "SmartPhi_MaskMx": gp_m[imx],
            "SmartPhi_FullSh": gp_full[ish],
            "Rand_Mask_Shift": g_rand[ish],
        }
        print(f"  [Suite C: Exact Zero-Bias Masked {{-1,0,+1}} ECDLP (Sketch 18 model), p={p}]", flush=True)
        print(f"    {'Family':16s} | dens | op/s(dN) | R_FKLMS | U2_norm  | U3_norm  | Yh/(d^2 N)", flush=True)
        resC = {}
        for nm, Ym in sC.items():
            ev = eval_masked(Ym, seed=122)
            resC[nm] = ev
            print(
                f"    {nm:16s} | {ev['dens']:4.2f} | {ev['op_over_sqrt_dN']:8.3f} | {ev['R_FKLMS']:7.3f} | "
                f"{ev['U2_norm']:8.2f} | {ev['U3_norm']:8.2f} | {ev['yhat_over_d2N']:10.3f}",
                flush=True,
            )
        out["suiteC_masked_ecdlp"][str(p)] = resC
        print(f"  [p={p} finished in {time.time() - tp:.1f}s]", flush=True)

    # --- Clean Scaling-Law Fits across ALL 6 exact prime-order curves! ---
    ps = [pn[0] for pn in chosen]
    print(f"\n=== CLEAN PRIME-ORDER SCALING FITS (p = {ps[0]} -> {ps[-1]}; Early {ps[:3]} vs Late {ps[3:]}) ===", flush=True)
    fits = {}
    for skey, fams in [
        ("suiteA_unbiased_ops", ["Secp_Mul_XY", "Secp_AddByX", "SmartRaw_Mul_XY", "SmartRaw_AddByX", "SmartPhi_Mul", "SmartPhi_Add", "WalshIP_Plus_I", "Random_F2(3x)"]),
        ("suiteB_valid_binary_ecdlp", ["Secp_ValShift", "Secp_ValMix", "SmartRaw_ValSh", "SmartPhi_ContSh", "SmartPhi1_ContSh", "WalshIP_Plus_I", "Random_F2(3x)"]),
    ]:
        fits[skey] = {}
        print(f"\n  [{skey}] Exponents alpha in y ~ c * N^alpha (All / Early / Late):", flush=True)
        print(f"    {'Family':16s} | op(A/E/L)        | cut(A/E/L)       | Yhat(A/E/L)      | Attk(A/E/L)", flush=True)
        for fam in fams:
            fits[skey][fam] = {}
            xs = [out[skey][str(p)][fam]["N"] for p in ps]
            for mk, fn in [
                ("op", lambda r: r["op_over_sqrtN"] * math.sqrt(r["N"])),
                ("cut", lambda r: max(0.5, r["cut_adv"])),
                ("yhat", lambda r: r["yhat_over_N"] * r["N"]),
                ("attk", lambda r: max(1.0, r["attk_past"])),
            ]:
                ys = [fn(out[skey][str(p)][fam]) for p in ps]
                aa, ca = fit_power_law(xs, ys)
                ae, _ = fit_power_law(xs[:3], ys[:3])
                al, _ = fit_power_law(xs[3:], ys[3:])
                fits[skey][fam][mk] = {"all": aa, "c": ca, "early": ae, "late": al}
            f = fits[skey][fam]
            print(
                f"    {fam:16s} | "
                f"{f['op']['all']:4.2f}/{f['op']['early']:4.2f}/{f['op']['late']:4.2f} | "
                f"{f['cut']['all']:4.2f}/{f['cut']['early']:4.2f}/{f['cut']['late']:4.2f} | "
                f"{f['yhat']['all']:4.2f}/{f['yhat']['early']:4.2f}/{f['yhat']['late']:4.2f} | "
                f"{f['attk']['all']:4.2f}/{f['attk']['early']:4.2f}/{f['attk']['late']:4.2f}",
                flush=True,
            )

    # Suite C scaling fits (op_norm and U2/U3 growth vs p!)
    fits["suiteC_masked_ecdlp"] = {}
    print("\n  [suiteC_masked_ecdlp] Scaling Exponents vs p (op ~ p^a, R_FKLMS ~ p^b, U2_norm ~ p^c, U3_norm ~ p^d):", flush=True)
    for fam in ["Secp_Mask_Shift", "Secp_Mask_Mix", "SmartRaw_MaskSh", "SmartPhi_MaskSh", "SmartPhi_MaskMx", "SmartPhi_FullSh", "Rand_Mask_Shift"]:
        xs = [float(p) for p in ps]
        a_op, _ = fit_power_law(xs, [out["suiteC_masked_ecdlp"][str(p)][fam]["op_over_sqrt_dN"] * math.sqrt(out["suiteC_masked_ecdlp"][str(p)][fam]["dens"] * p) for p in ps])
        a_fk, _ = fit_power_law(xs, [out["suiteC_masked_ecdlp"][str(p)][fam]["R_FKLMS"] for p in ps])
        a_u2, _ = fit_power_law(xs, [out["suiteC_masked_ecdlp"][str(p)][fam]["U2_norm"] for p in ps])
        a_u3, _ = fit_power_law(xs, [out["suiteC_masked_ecdlp"][str(p)][fam]["U3_norm"] for p in ps])
        fits["suiteC_masked_ecdlp"][fam] = {"op": a_op, "R_FKLMS": a_fk, "U2_norm": a_u2, "U3_norm": a_u3}
        print(f"    {fam:16s} | op ~ p^{a_op:5.2f} | R_FKLMS ~ p^{a_fk:5.2f} | U2_norm ~ p^{a_u2:5.2f} | U3_norm ~ p^{a_u3:5.2f}", flush=True)

    out["scaling_fits"] = fits
    print(f"\n[DONE] Exp 2B elapsed: {time.time() - t0:.1f}s", flush=True)
    print("<JSON_EXP2B_START>", flush=True)
    print(json.dumps(out), flush=True)
    print("<JSON_EXP2B_END>", flush=True)


if __name__ == "__main__":
    main()
