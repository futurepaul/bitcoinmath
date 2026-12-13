#!/usr/bin/env python3
"""
Wave 32A / Sketch 34 — Experiment 1: Falsify-First Tiny-Circuit Ceiling Audit on tor_2 (n = 4..12)
==================================================================================================
Brutally honest falsification audit of 2-adic SNF cut torsion tor_2(M_f) = rk_Q(M_f) - rk_{F_2}(M_f):
  - Part 1A: Named P/poly, AC^0, AC^0[XOR], TC^0, Symmetric, Read-Once, and Lock benchmarks across
    n = 4, 6, 8, 9, 10, 12 (computing EXACT 2-adic & 3-adic SNF invariant factors across BOTH
    canonical/aligned cuts AND exhaustive/200-sample balanced cuts!).
    Tests TWO exact provable exponential tiny-circuit killers:
      1. IP_2(x, y) = XOR_{i=1}^k x_i y_i (n=2k, k-AND depth-2 AC^0[XOR]):
         tor_2 = 2^k - 1 - k  (EXPONENTIAL!)
      2. Overlap2_k(x, y) = 1[|x cap y| >= 2] = OR_{i<j} x_i y_i x_j y_j
         (MONOTONE depth-2 AC^0, O(n^2) 4-DNF, ZERO XORs, ZERO NOTs!):
         tor_2 = 2^{k-1} - k  (EXPONENTIAL — exact diagonal SNF multiset {|S|-1 : |S|>=2}!)
    Contrasted against bounded/zero-torsion subclasses:
      - Tribes_w2 (OR x_i y_i): provably tor_2 == 0 for ALL n!
      - AND-of-XORs (any product of linear forms): provably tor_2 == 0 for ALL n & ALL cuts!
      - MAJ_n, e_2^{(n)}, e_3^{(n)}: tor_2 == 0 for ALL n & ALL cuts!
      - Exhaustive sweep over 100% of ALL 2^{n+1} symmetric functions for n = 4, 6, 8, 10, 12!
      - Read-Once AND/OR/NOT formulas (ROF): massive random + adversarial audit across depths 2..5!
  - Part 1B: Exact & Adversarial Ceiling Audit for m-AND F_2 circuits (MC <= m, m = 1, 2, 3, 4)
    across n = 4, 6, 8, 10 (random sampling + adversarial hill-climbing + exact provable bound
    rk_Q <= 2^{2m} + 1 independent of n!).

Run strictly on Google Colab (session w32a-torsion):
  colab exec -s w32a-torsion --timeout 600 -f sketches/colab-2adic-crease/exp1_tiny_circuit_torsion_audit.py
"""

from __future__ import annotations

import collections
import ctypes
import itertools
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Sequence, Tuple

import numpy as np


# =============================================================================
# 1. Runtime-Compiled OpenMP C Accelerator for Exact p-Adic SNF + Big-Prime Rank
# =============================================================================

C_SNF_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

static inline uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)mod);
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1 % mod;
    a %= mod;
    while (e > 0) {
        if (e & 1ULL) r = mod_mul(r, a, mod);
        a = mod_mul(a, a, mod);
        e >>= 1;
    }
    return r;
}

static uint64_t mod_inv_general(uint64_t a, uint64_t mod) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)mod, newr = (int64_t)(a % mod);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) return 0;
    if (t < 0) t += (int64_t)mod;
    return (uint64_t)t;
}

/* Exact rank mod prime P = 2305843009213693951 (2^61 - 1, Mersenne prime!) */
int rank_mod_mersenne61(const int64_t *mat, int R, int C) {
    const uint64_t P = 2305843009213693951ULL;
    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    if (!A) return -1;
    for (int r = 0; r < nr; ++r) {
        for (int c = 0; c < nc; ++c) {
            int64_t v = transpose ? mat[(size_t)c * (size_t)C + (size_t)r]
                                  : mat[(size_t)r * (size_t)C + (size_t)c];
            int64_t rem = v % (int64_t)P;
            if (rem < 0) rem += (int64_t)P;
            A[(size_t)r * (size_t)nc + (size_t)c] = (uint64_t)rem;
        }
    }
    int rank = 0;
    for (int c = 0; c < nc && rank < nr; ++c) {
        int piv = -1;
        for (int r = rank; r < nr; ++r) {
            if (A[(size_t)r * (size_t)nc + (size_t)c] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != rank) {
            uint64_t *r1 = A + (size_t)rank * (size_t)nc;
            uint64_t *r2 = A + (size_t)piv * (size_t)nc;
            for (int j = c; j < nc; ++j) {
                uint64_t tmp = r1[j]; r1[j] = r2[j]; r2[j] = tmp;
            }
        }
        uint64_t *rp = A + (size_t)rank * (size_t)nc;
        uint64_t inv = mod_pow(rp[c], P - 2, P);
        for (int j = c; j < nc; ++j) rp[j] = mod_mul(rp[j], inv, P);
        for (int r = rank + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t f = rr[c];
            if (f != 0) {
                for (int j = c; j < nc; ++j) {
                    uint64_t sub = mod_mul(f, rp[j], P);
                    rr[j] = (rr[j] >= sub) ? (rr[j] - sub) : (rr[j] + P - sub);
                }
            }
        }
        rank++;
    }
    free(A);
    return rank;
}

/* Exact 2-adic SNF invariant factor valuations over Z / 2^60 Z.
   Returns number of nonzero valuations written to out_vals (length <= min(R, C)). */
int snf_2adic_c(const int64_t *mat, int R, int C, int *out_vals) {
    const uint64_t MASK = (1ULL << 60) - 1ULL;
    const uint64_t MOD = (1ULL << 60);
    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    if (!A) return -1;
    for (int r = 0; r < nr; ++r) {
        for (int c = 0; c < nc; ++c) {
            int64_t v = transpose ? mat[(size_t)c * (size_t)C + (size_t)r]
                                  : mat[(size_t)r * (size_t)C + (size_t)c];
            A[(size_t)r * (size_t)nc + (size_t)c] = ((uint64_t)v) & MASK;
        }
    }
    int nvals = 0;
    for (int t = 0; t < nr && t < nc; ++t) {
        int best_v = 61, br = -1, bc = -1;
        for (int r = t; r < nr; ++r) {
            uint64_t *row = A + (size_t)r * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t x = row[c];
                if (x) {
                    int v = __builtin_ctzll(x);
                    if (v < best_v) {
                        best_v = v; br = r; bc = c;
                        if (best_v == 0) break;
                    }
                }
            }
            if (best_v == 0) break;
        }
        if (br == -1) break;
        if (br != t) {
            uint64_t *r1 = A + (size_t)t * (size_t)nc;
            uint64_t *r2 = A + (size_t)br * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t tmp = r1[c]; r1[c] = r2[c]; r2[c] = tmp;
            }
        }
        if (bc != t) {
            for (int r = t; r < nr; ++r) {
                uint64_t *row = A + (size_t)r * (size_t)nc;
                uint64_t tmp = row[t]; row[t] = row[bc]; row[bc] = tmp;
            }
        }
        uint64_t *rt = A + (size_t)t * (size_t)nc;
        uint64_t piv = rt[t];
        int v = best_v;
        out_vals[nvals++] = v;
        uint64_t u = piv >> v;
        if (u != 1ULL) {
            uint64_t u_inv = mod_inv_general(u, MOD);
            for (int c = t; c < nc; ++c) {
                rt[c] = (uint64_t)(((u128)rt[c] * (u128)u_inv) & (u128)MASK);
            }
        }
        for (int r = t + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t x = rr[t];
            if (x) {
                uint64_t q = x >> v;
                for (int c = t; c < nc; ++c) {
                    uint64_t prod = (uint64_t)(((u128)q * (u128)rt[c]) & (u128)MASK);
                    rr[c] = (rr[c] - prod) & MASK;
                }
            }
        }
    }
    free(A);
    return nvals;
}

/* Exact p-adic SNF invariant factor valuations over Z / p^K Z for odd prime p. */
int snf_padic_c(const int64_t *mat, int R, int C, uint64_t p, int K, int *out_vals) {
    uint64_t p_pows[64];
    p_pows[0] = 1;
    for (int i = 1; i <= K; ++i) p_pows[i] = p_pows[i - 1] * p;
    uint64_t MOD = p_pows[K];

    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    if (!A) return -1;
    for (int r = 0; r < nr; ++r) {
        for (int c = 0; c < nc; ++c) {
            int64_t v = transpose ? mat[(size_t)c * (size_t)C + (size_t)r]
                                  : mat[(size_t)r * (size_t)C + (size_t)c];
            int64_t rem = v % (int64_t)MOD;
            if (rem < 0) rem += (int64_t)MOD;
            A[(size_t)r * (size_t)nc + (size_t)c] = (uint64_t)rem;
        }
    }
    int nvals = 0;
    for (int t = 0; t < nr && t < nc; ++t) {
        int best_v = K + 1, br = -1, bc = -1;
        for (int r = t; r < nr; ++r) {
            uint64_t *row = A + (size_t)r * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t x = row[c];
                if (x) {
                    int v = 0;
                    while (x % p == 0) { x /= p; v++; }
                    if (v < best_v) {
                        best_v = v; br = r; bc = c;
                        if (best_v == 0) break;
                    }
                }
            }
            if (best_v == 0) break;
        }
        if (br == -1) break;
        if (br != t) {
            uint64_t *r1 = A + (size_t)t * (size_t)nc;
            uint64_t *r2 = A + (size_t)br * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t tmp = r1[c]; r1[c] = r2[c]; r2[c] = tmp;
            }
        }
        if (bc != t) {
            for (int r = t; r < nr; ++r) {
                uint64_t *row = A + (size_t)r * (size_t)nc;
                uint64_t tmp = row[t]; row[t] = row[bc]; row[bc] = tmp;
            }
        }
        uint64_t *rt = A + (size_t)t * (size_t)nc;
        uint64_t piv = rt[t];
        int v = best_v;
        out_vals[nvals++] = v;
        uint64_t pv = p_pows[v];
        uint64_t u = piv / pv;
        if (u != 1ULL) {
            uint64_t u_inv = mod_inv_general(u, MOD);
            for (int c = t; c < nc; ++c) {
                rt[c] = mod_mul(rt[c], u_inv, MOD);
            }
        }
        for (int r = t + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t x = rr[t];
            if (x) {
                uint64_t q = x / pv;
                for (int c = t; c < nc; ++c) {
                    uint64_t sub = mod_mul(q, rt[c], MOD);
                    rr[c] = (rr[c] >= sub) ? (rr[c] - sub) : (rr[c] + MOD - sub);
                }
            }
        }
    }
    free(A);
    return nvals;
}
"""


def compile_snf_lib():
    tmp = tempfile.mkdtemp(prefix="snf_exp1_")
    c_path = os.path.join(tmp, "snf.c")
    so_path = os.path.join(tmp, "snf.so")
    with open(c_path, "w") as f:
        f.write(C_SNF_SRC)
    subprocess.check_call(["gcc", "-O3", "-shared", "-fPIC", c_path, "-o", so_path])
    lib = ctypes.CDLL(so_path)
    i64p = ctypes.POINTER(ctypes.c_int64)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.rank_mod_mersenne61.argtypes = [i64p, ctypes.c_int, ctypes.c_int]
    lib.rank_mod_mersenne61.restype = ctypes.c_int
    lib.snf_2adic_c.argtypes = [i64p, ctypes.c_int, ctypes.c_int, ip]
    lib.snf_2adic_c.restype = ctypes.c_int
    lib.snf_padic_c.argtypes = [i64p, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int, ip]
    lib.snf_padic_c.restype = ctypes.c_int
    return lib


def dedup_unimod_int64(M: np.ndarray) -> np.ndarray:
    """SNF-preserving deduplication of zero and duplicate rows/columns."""
    if M.size == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.ascontiguousarray(M, dtype=np.int64)
    # Remove zero rows first
    nz_r = np.any(M != 0, axis=1)
    M = M[nz_r]
    if M.shape[0] == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.unique(M, axis=0)
    nz_c = np.any(M != 0, axis=0)
    M = M[:, nz_c]
    if M.shape[1] == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.unique(M, axis=1)
    return np.ascontiguousarray(M, dtype=np.int64)


def snf_2_and_3(lib, M: np.ndarray, check_rk: bool = True) -> Dict[str, object]:
    D = dedup_unimod_int64(M)
    R, C = D.shape
    if R == 0 or C == 0:
        return {
            "rk_F2": 0, "rk_Q": 0, "tor_2": 0, "sum_v2": 0, "max_v2": -1,
            "v2_hist": {}, "tor_3": 0, "sum_v3": 0,
        }
    mmin = min(R, C)
    ptr = D.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    buf2 = (ctypes.c_int * mmin)()
    n2 = lib.snf_2adic_c(ptr, R, C, buf2)
    vals2 = [buf2[i] for i in range(n2)]
    buf3 = (ctypes.c_int * mmin)()
    n3 = lib.snf_padic_c(ptr, R, C, 3, 37, buf3)
    vals3 = [buf3[i] for i in range(n3)]
    if check_rk:
        rk_p = lib.rank_mod_mersenne61(ptr, R, C)
        assert n2 == rk_p and n3 == rk_p, f"SNF rank mismatch: n2={n2}, n3={n3}, rk_P={rk_p}"
    rk_f2 = sum(1 for v in vals2 if v == 0)
    rk_f3 = sum(1 for v in vals3 if v == 0)
    return {
        "rk_F2": rk_f2,
        "rk_Q": n2,
        "tor_2": n2 - rk_f2,
        "sum_v2": sum(vals2),
        "max_v2": max(vals2) if vals2 else -1,
        "v2_hist": dict(sorted(collections.Counter(vals2).items())),
        "tor_3": n3 - rk_f3,
        "sum_v3": sum(vals3),
    }


def int_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    c = tt.astype(np.int64).copy()
    for bit in range(d):
        v = c.reshape(-1, 2, 1 << bit)
        v[:, 1, :] -= v[:, 0, :]
    return c.reshape(-1)


def cut_matrix(tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int]) -> np.ndarray:
    kx, ky = len(X_idx), len(Y_idx)
    xm = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        xm |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    ym = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        ym |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    return tt[xm[:, None] | ym[None, :]]


def sample_balanced_cuts(n: int, max_cuts: int, rng: random.Random) -> List[Tuple[List[int], List[int]]]:
    k = n // 2
    all_idx = list(range(n))
    total = math.comb(n, k) // (2 if n % 2 == 0 else 1)
    if total <= max_cuts:
        cuts = []
        for comb in itertools.combinations(all_idx, k):
            if n % 2 == 0 and 0 not in comb:
                continue
            X = list(comb)
            Y = [i for i in all_idx if i not in comb]
            cuts.append((X, Y))
        return cuts
    seen = set()
    cuts = []
    # Always include canonical split [0..k-1] and interleaved [0,2,4..]
    for X in (list(range(k)), list(range(0, n, 2))[:k]):
        key = tuple(sorted(X))
        if key not in seen:
            seen.add(key)
            Y = [i for i in all_idx if i not in X]
            cuts.append((X, Y))
    while len(cuts) < max_cuts:
        X = sorted(rng.sample(all_idx, k))
        if n % 2 == 0 and 0 not in X:
            X = [i for i in all_idx if i not in X]
        key = tuple(X)
        if key not in seen:
            seen.add(key)
            Y = [i for i in all_idx if i not in X]
            cuts.append((X, Y))
    return cuts


# =============================================================================
# 2. Named Benchmark Truth Tables (n = 4, 6, 8, 9, 10, 12)
# =============================================================================

def build_named_benchmarks(n: int, rng: random.Random) -> List[Tuple[str, str, np.ndarray]]:
    """Return list of (name, family_tag, truth_table_uint8) for dimension n."""
    N = 1 << n
    xs = np.arange(N, dtype=np.int32)
    pop = np.array([int(x).bit_count() for x in range(N)], dtype=np.int32)
    out: List[Tuple[str, str, np.ndarray]] = []

    if n % 2 == 0:
        k = n // 2
        x_lo = xs & ((1 << k) - 1)
        x_hi = xs >> k
        ov = np.array([int(a & b).bit_count() for a, b in zip(x_lo, x_hi)], dtype=np.int32)

        # 1. IP_2 (k-AND depth-2 AC^0[XOR]): EXACT EXPONENTIAL KILLER tor_2 = 2^k - 1 - k!
        out.append(("IP_2", "AC0[XOR]_kAND", (ov & 1).astype(np.uint8)))

        # 2. Overlap2 (MONOTONE depth-2 AC^0, O(n^2) 4-DNF, ZERO XORs!): tor_2 = 2^{k-1} - k!
        out.append(("Overlap2_MonoDNF", "Mono_AC0_Depth2", (ov >= 2).astype(np.uint8)))

        if k >= 3:
            out.append(("Overlap3_MonoDNF", "Mono_AC0_Depth2", (ov >= 3).astype(np.uint8)))
            out.append(("Exact2_Pairs", "AC0_Depth3", (ov == 2).astype(np.uint8)))

        # 3. Tribes_w2 = OR_{i=1}^k x_i y_i = NOT DISJ_k (Read-once monotone 2-DNF!)
        out.append(("Tribes_w2_ReadOnce", "ReadOnce_Mono", (ov >= 1).astype(np.uint8)))

        # 4. AND_of_XORs (EQ_k) and random dense AND_of_XORs
        out.append(("AND_of_XORs_EQ", "AND_of_XORs", (x_lo == x_hi).astype(np.uint8)))
        # Product of k dense random linear forms
        tt_ax = np.ones(N, dtype=np.uint8)
        for _ in range(k):
            mask = rng.randrange(1, N)
            const = rng.randrange(2)
            par = np.array([((int(x) & mask).bit_count() ^ const) & 1 for x in range(N)], dtype=np.uint8)
            tt_ax &= par
        out.append(("AND_of_XORs_Dense", "AND_of_XORs", tt_ax))

        # 5. OR_of_XORs = NOT EQ_k
        out.append(("OR_of_XORs_NEQ", "OR_of_XORs", (x_lo != x_hi).astype(np.uint8)))

    if n % 3 == 0:
        w = 3
        m = n // 3
        tt_t3 = np.zeros(N, dtype=np.uint8)
        for j in range(m):
            mk = ((1 << w) - 1) << (w * j)
            tt_t3 |= ((xs & mk) == mk).astype(np.uint8)
        out.append(("Tribes_w3_ReadOnce", "ReadOnce_Mono", tt_t3))

    # Symmetric functions
    out.append(("MAJ_ge_half", "Symmetric_TC0", (pop >= (n + 1) // 2).astype(np.uint8)))
    out.append(("EXACT_half", "Symmetric_TC0", (pop == n // 2).astype(np.uint8)))
    out.append(("MOD_3_eq0", "Symmetric_MOD", (pop % 3 == 0).astype(np.uint8)))
    out.append(("MOD_3_ne0", "Symmetric_MOD", (pop % 3 != 0).astype(np.uint8)))
    out.append(("MOD_4_eq0", "Symmetric_MOD", (pop % 4 == 0).astype(np.uint8)))
    out.append(("MOD_4_ge2_bit1", "Symmetric_MOD", ((pop % 4) >= 2).astype(np.uint8)))
    out.append(("MOD_4_ne0", "Symmetric_MOD", (pop % 4 != 0).astype(np.uint8)))
    out.append(("MOD_5_eq0", "Symmetric_MOD", (pop % 5 == 0).astype(np.uint8)))
    out.append(("MOD_5_ne0", "Symmetric_MOD", (pop % 5 != 0).astype(np.uint8)))
    out.append(("e2_sym", "Symmetric_ANF", (((pop * (pop - 1)) // 2) & 1).astype(np.uint8)))
    out.append(("e3_sym", "Symmetric_ANF", (((pop * (pop - 1) * (pop - 2)) // 6) & 1).astype(np.uint8)))
    if n >= 6:
        out.append(("e4_sym", "Symmetric_ANF", (((pop * (pop - 1) * (pop - 2) * (pop - 3)) // 24) & 1).astype(np.uint8)))

    # Weighted MOD_4 (breaks symmetry! 1[sum w_i x_i mod 4 == 0] and >= 2)
    weights = [(i % 3) + 1 for i in range(n)]
    wsum = np.zeros(N, dtype=np.int32)
    for i, w in enumerate(weights):
        wsum += w * ((xs >> i) & 1)
    out.append(("WMOD_4_ge2", "Weighted_MOD4", ((wsum % 4) >= 2).astype(np.uint8)))

    # f_9^{lock} at n = 9
    if n == 9:
        for var in ("canonical", "shifted", "raw_prod"):
            tt9 = np.zeros(512, dtype=np.uint8)
            for x in range(512):
                g = [[(x >> (3 * a + b)) & 1 for b in range(3)] for a in range(3)]
                r = [g[a][0] ^ g[a][1] ^ g[a][2] for a in range(3)]
                c = [g[0][b] ^ g[1][b] ^ g[2][b] for b in range(3)]
                e2r = (r[0] & r[1]) ^ (r[0] & r[2]) ^ (r[1] & r[2])
                e2c = (c[0] & c[1]) ^ (c[0] & c[2]) ^ (c[1] & c[2])
                if var == "canonical":
                    tt9[x] = e2r & e2c
                elif var == "shifted":
                    tt9[x] = (e2r ^ 1) & (e2c ^ 1)
                else:
                    tt9[x] = (r[0] ^ r[1]) & (r[1] ^ r[2]) & (c[0] ^ c[1]) & (c[1] ^ c[2])
            out.append((f"f9_lock_{var}", "QuarticLock_3AND", tt9))

    # Random control
    tt_rand = np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8)
    out.append(("Rand_Unif", "Random", tt_rand))

    return out


# =============================================================================
# 3. Exhaustive Symmetric Ceiling & Read-Once Formula Audit
# =============================================================================

def audit_all_symmetric(lib, ns: Sequence[int]) -> Dict[str, object]:
    """100% EXHAUSTIVE over ALL 2^{n+1} symmetric Boolean functions!"""
    res = {}
    for n in ns:
        kL = n // 2
        kR = n - kL
        # Deduplicated cut matrix of ANY symmetric function g(|x|) is (kL+1) x (kR+1): M[a, b] = g(a + b)
        best_tor2 = -1
        best_g = None
        best_v2h = None
        tor2_hist = collections.Counter()
        max_sum_v2 = -1
        for mask in range(1 << (n + 1)):
            g = [(mask >> s) & 1 for s in range(n + 1)]
            M = np.array([[g[a + b] for b in range(kR + 1)] for a in range(kL + 1)], dtype=np.int64)
            st = snf_2_and_3(lib, M, check_rk=False)
            t2 = st["tor_2"]
            tor2_hist[t2] += 1
            if st["sum_v2"] > max_sum_v2:
                max_sum_v2 = st["sum_v2"]
            if t2 > best_tor2:
                best_tor2 = t2
                best_g = g
                best_v2h = st["v2_hist"]
        # Re-verify best witness with full big-prime rank check
        M_best = np.array([[best_g[a + b] for b in range(kR + 1)] for a in range(kL + 1)], dtype=np.int64)
        st_best = snf_2_and_3(lib, M_best, check_rk=True)
        res[str(n)] = {
            "n": n,
            "total_symmetric": 1 << (n + 1),
            "max_tor_2": best_tor2,
            "max_sum_v2": max_sum_v2,
            "tor_2_hist": dict(sorted(tor2_hist.items())),
            "best_witness_profile": best_g,
            "best_witness_snf": st_best,
        }
        print(
            f"  [Sym EXHAUSTIVE n={n:2d}] total={1<<(n+1):5d} | max tor_2={best_tor2} (sum_v2={max_sum_v2}) | "
            f"hist={dict(sorted(tor2_hist.items()))} | best_g={best_g}",
            flush=True,
        )
    return res


def eval_rof_tree(node, xs: np.ndarray) -> np.ndarray:
    kind = node[0]
    if kind == "VAR":
        v = ((xs >> node[1]) & 1).astype(np.uint8)
        return (v ^ 1) if node[2] else v
    left = eval_rof_tree(node[1], xs)
    right = eval_rof_tree(node[2], xs)
    out = (left & right) if kind == "AND" else (left | right)
    return (out ^ 1) if node[3] else out


def random_rof_tree(vars_list: List[int], allow_not: bool, rng: random.Random):
    if len(vars_list) == 1:
        neg = rng.randrange(2) if allow_not else 0
        return ("VAR", vars_list[0], neg)
    split = rng.randrange(1, len(vars_list))
    L = random_rof_tree(vars_list[:split], allow_not, rng)
    R = random_rof_tree(vars_list[split:], allow_not, rng)
    op = "AND" if rng.randrange(2) == 0 else "OR"
    neg = rng.randrange(2) if allow_not else 0
    return (op, L, R, neg)


def audit_read_once_formulas(lib, rng: random.Random) -> Dict[str, object]:
    """Test whether Read-Once AND/OR/NOT formulas ALWAYS have tor_2 == 0 or can break!"""
    out = {}
    for n, n_trials in [(6, 500), (8, 400), (10, 200)]:
        N = 1 << n
        xs = np.arange(N, dtype=np.int32)
        X = list(range(n // 2))
        Y = list(range(n // 2, n))
        for allow_not, label in [(False, "MonoROF"), (True, "GenROF")]:
            max_t2 = 0
            max_t3 = 0
            n_pos_t2 = 0
            witness = None
            for _ in range(n_trials):
                perm = list(range(n))
                rng.shuffle(perm)
                tree = random_rof_tree(perm, allow_not, rng)
                tt = eval_rof_tree(tree, xs)
                M = cut_matrix(tt, X, Y)
                st = snf_2_and_3(lib, M, check_rk=False)
                if st["tor_2"] > 0:
                    n_pos_t2 += 1
                if st["tor_2"] > max_t2:
                    max_t2 = st["tor_2"]
                    witness = {"tree": repr(tree), "snf": snf_2_and_3(lib, M, check_rk=True)}
                if st["tor_3"] > max_t3:
                    max_t3 = st["tor_3"]
            key = f"{label}_n{n}"
            out[key] = {
                "n": n, "label": label, "trials": n_trials,
                "max_tor_2": max_t2, "n_pos_tor_2": n_pos_t2, "max_tor_3": max_t3,
                "witness": witness,
            }
            print(
                f"  [ROF {label:7s} n={n:2d}] trials={n_trials:3d} | max_tor_2={max_t2} (pos={n_pos_t2}) | max_tor_3={max_t3}",
                flush=True,
            )
    return out


# =============================================================================
# 4. m-AND F_2 Circuit (MC <= m) Random + Adversarial Ceiling Audit
# =============================================================================

def eval_mand_circuit_tt(n: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_mask: int) -> np.ndarray:
    """Fast vectorized evaluation of an m-AND full-affine F_2 circuit on {0,1}^n."""
    N = 1 << n
    xs = np.arange(N, dtype=np.int32)
    wires = [np.ones(N, dtype=np.uint8)] + [((xs >> i) & 1).astype(np.uint8) for i in range(n)]
    for t in range(m):
        lm, rm = L_masks[t], R_masks[t]
        lv = np.zeros(N, dtype=np.uint8)
        rv = np.zeros(N, dtype=np.uint8)
        for w in range(1 + n + t):
            if (lm >> w) & 1:
                lv ^= wires[w]
            if (rm >> w) & 1:
                rv ^= wires[w]
        wires.append(lv & rv)
    out = np.zeros(N, dtype=np.uint8)
    for w in range(1 + n + m):
        if (O_mask >> w) & 1:
            out ^= wires[w]
    return out


def audit_mand_circuits(lib, rng: random.Random) -> Dict[str, object]:
    """
    Random + Adversarial hill-climbing ceiling audit for 1-AND, 2-AND, 3-AND, 4-AND F_2 circuits!
    Note: ANY m-AND circuit has cut matrix determined by <= 2m+1 linear forms on X and Y,
    so max tor_2(m-AND) has a HARD CEILING independent of n (<= 2^{2m} + 1)!
    """
    results = {}
    configs = [
        (1, 6, 800, 300),
        (1, 8, 500, 200),
        (2, 6, 1200, 600),
        (2, 8, 1200, 600),
        (3, 6, 1000, 600),
        (3, 8, 1000, 600),
        (3, 10, 500, 400),
        (4, 8, 800, 600),
        (4, 10, 400, 400),
    ]
    for m, n, n_rand, n_hill in configs:
        X = list(range(n // 2))
        Y = list(range(n // 2, n))
        rand_t2 = []
        best_t2 = -1
        best_sum_v2 = -1
        best_circ = None

        def random_circ(depth_mode: str):
            Ls, Rs = [], []
            for t in range(m):
                if depth_mode == "depth1":
                    # Pure XOR-of-ANDs (each gate uses only const + x0..x_{n-1})
                    lm = rng.randrange(1 << (1 + n))
                    rm = rng.randrange(1 << (1 + n))
                else:
                    lm = rng.randrange(1 << (1 + n + t))
                    rm = rng.randrange(1 << (1 + n + t))
                Ls.append(lm)
                Rs.append(rm)
            Om = rng.randrange(1 << (1 + n + m))
            return Ls, Rs, Om

        # Phase 1: Random sampling (half general depth, half depth-1 XOR-of-ANDs)
        for trial in range(n_rand):
            mode = "depth1" if (trial % 2 == 0) else "general"
            Ls, Rs, Om = random_circ(mode)
            tt = eval_mand_circuit_tt(n, m, Ls, Rs, Om)
            M = cut_matrix(tt, X, Y)
            st = snf_2_and_3(lib, M, check_rk=False)
            t2 = st["tor_2"]
            rand_t2.append(t2)
            if (t2, st["sum_v2"]) > (best_t2, best_sum_v2):
                best_t2 = t2
                best_sum_v2 = st["sum_v2"]
                best_circ = (list(Ls), list(Rs), Om, mode)

        # Phase 2: Adversarial multi-restart bit-flip hill-climbing directly maximizing (tor_2, sum_v2)!
        n_restarts = 10
        steps_per = max(20, n_hill // n_restarts)
        for r_idx in range(n_restarts):
            if r_idx == 0 and best_circ is not None:
                cL, cR, cO = list(best_circ[0]), list(best_circ[1]), best_circ[2]
            else:
                cL, cR, cO = random_circ("general")
            cur_tt = eval_mand_circuit_tt(n, m, cL, cR, cO)
            cur_st = snf_2_and_3(lib, cut_matrix(cur_tt, X, Y), check_rk=False)
            cur_score = (cur_st["tor_2"], cur_st["sum_v2"])

            for _ in range(steps_per):
                nL, nR, nO = list(cL), list(cR), cO
                # Flip 1 or 2 random wire bits
                flips = 1 if rng.random() < 0.7 else 2
                for _ in range(flips):
                    which = rng.randrange(2 * m + 1)
                    if which < m:
                        bit = rng.randrange(1 + n + which)
                        nL[which] ^= (1 << bit)
                    elif which < 2 * m:
                        t = which - m
                        bit = rng.randrange(1 + n + t)
                        nR[t] ^= (1 << bit)
                    else:
                        bit = rng.randrange(1 + n + m)
                        nO ^= (1 << bit)
                tt = eval_mand_circuit_tt(n, m, nL, nR, nO)
                st = snf_2_and_3(lib, cut_matrix(tt, X, Y), check_rk=False)
                sc = (st["tor_2"], st["sum_v2"])
                if sc >= cur_score:
                    cL, cR, cO = nL, nR, nO
                    cur_score = sc
                    if sc > (best_t2, best_sum_v2):
                        best_t2, best_sum_v2 = sc
                        best_circ = (list(cL), list(cR), cO, "adversarial")

        # Exact verification of best circuit!
        bL, bR, bO, bmode = best_circ
        b_tt = eval_mand_circuit_tt(n, m, bL, bR, bO)
        b_snf = snf_2_and_3(lib, cut_matrix(b_tt, X, Y), check_rk=True)
        # Also verify unimodular equivalence SNF(M_tt) == SNF(M_mobius) on best witness!
        b_mob = int_mobius_np(b_tt, n)
        b_snf_mob = snf_2_and_3(lib, cut_matrix(b_mob, X, Y), check_rk=True)
        assert b_snf["v2_hist"] == b_snf_mob["v2_hist"], "Unimodular SNF mismatch!"

        key = f"m{m}_n{n}"
        results[key] = {
            "m": m, "n": n,
            "theoretical_rkQ_cap": (1 << (2 * m)) + 1,
            "rand_trials": n_rand,
            "rand_tor2_mean": round(float(np.mean(rand_t2)), 3),
            "rand_tor2_max": int(max(rand_t2)),
            "adv_tor2_max": b_snf["tor_2"],
            "adv_sum_v2": b_snf["sum_v2"],
            "adv_snf": b_snf,
            "best_circuit": {"L": bL, "R": bR, "O": bO, "source": bmode},
        }
        print(
            f"  [{m}-AND n={n:2d}] rand mean/max={results[key]['rand_tor2_mean']:.2f}/{results[key]['rand_tor2_max']:2d} | "
            f"ADV max tor_2={b_snf['tor_2']:2d} (rkF2={b_snf['rk_F2']}, rkQ={b_snf['rk_Q']}, sum_v2={b_snf['sum_v2']}, "
            f"v2_hist={b_snf['v2_hist']}, src={bmode})",
            flush=True,
        )
    return results


# =============================================================================
# 5. Main Runner
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 100)
    print("WAVE 32A / SKETCH 34 — EXP 1: FALSIFY-FIRST TINY-CIRCUIT CEILING AUDIT ON tor_2 (n = 4..12)")
    print("=" * 100, flush=True)

    lib = compile_snf_lib()
    rng = random.Random(20263201)

    # Part 1A: Named benchmarks across n = 4, 6, 8, 9, 10, 12
    print("\n### PART 1A — NAMED TINY P/poly, AC^0, MONOTONE, SYMMETRIC & LOCK BENCHMARKS ###", flush=True)
    named_results: Dict[str, Dict[str, object]] = {}
    for n in (4, 6, 8, 9, 10, 12):
        max_cuts = 126 if n <= 10 else 60
        cuts = sample_balanced_cuts(n, max_cuts, rng)
        benches = build_named_benchmarks(n, rng)
        print(f"\n--- Dimension n = {n} ({len(cuts)} balanced cuts evaluated per benchmark) ---", flush=True)
        print(
            f"  {'Benchmark':<20} {'Family':<17} | {'can_rk2/Q/tor2':>14} {'sum_v2':>6} {'tor3':>4} | "
            f"{'cuts tor2 (min/med/mean/max)':>28} | {'hid/nnzZ':>11}",
            flush=True,
        )
        print("  " + "-" * 112, flush=True)
        dim_out = {}
        for name, fam, tt in benches:
            c = int_mobius_np(tt, n)
            nz = int(np.sum(c != 0))
            hid = int(np.sum((c != 0) & ((c & 1) == 0)))

            # Canonical cut (first cut in cuts = [0..k-1] vs [k..n-1])
            X0, Y0 = cuts[0]
            M0 = cut_matrix(tt, X0, Y0)
            st0 = snf_2_and_3(lib, M0, check_rk=True)

            # Verify unimodular SNF equivalence on canonical cut for n <= 10
            if n <= 10:
                C0 = cut_matrix(c, X0, Y0)
                st0_mob = snf_2_and_3(lib, C0, check_rk=True)
                assert st0["v2_hist"] == st0_mob["v2_hist"], f"{name}: M_tt vs C_mob SNF mismatch!"

            t2s, sv2s, t3s = [], [], []
            best_cut_st = st0
            best_cut_xy = (X0, Y0)
            for X, Y in cuts:
                st = snf_2_and_3(lib, cut_matrix(tt, X, Y), check_rk=False)
                t2s.append(st["tor_2"])
                sv2s.append(st["sum_v2"])
                t3s.append(st["tor_3"])
                if st["tor_2"] > best_cut_st["tor_2"]:
                    best_cut_st = st
                    best_cut_xy = (X, Y)
            # Re-verify best cut with big-prime rank check
            best_cut_st = snf_2_and_3(lib, cut_matrix(tt, best_cut_xy[0], best_cut_xy[1]), check_rk=True)

            # Assert exact mathematical theorems on IP_2, Overlap2, Tribes_w2, AND_of_XORs, MAJ!
            if name == "IP_2":
                k = n // 2
                assert st0["tor_2"] == (1 << k) - 1 - k, f"IP_2 theorem fail: {st0}"
            elif name == "Overlap2_MonoDNF":
                k = n // 2
                assert st0["tor_2"] == (1 << (k - 1)) - k, f"Overlap2 theorem fail: {st0}"
            elif name == "Tribes_w2_ReadOnce":
                assert st0["tor_2"] == 0, f"Tribes_w2 theorem fail: {st0}"
            elif fam == "AND_of_XORs":
                assert max(t2s) == 0, f"AND_of_XORs nonzero tor_2: {max(t2s)}"
            elif name == "MAJ_ge_half":
                assert max(t2s) == 0, f"MAJ nonzero tor_2: {max(t2s)}"

            rec = {
                "family": fam,
                "nnz_Z": nz,
                "hid_even": hid,
                "crease_pct": round(100.0 * hid / nz, 1) if nz else 0.0,
                "canonical_snf": st0,
                "n_cuts": len(cuts),
                "tor2_min": int(min(t2s)),
                "tor2_median": round(float(np.median(t2s)), 2),
                "tor2_mean": round(float(np.mean(t2s)), 3),
                "tor2_max": int(max(t2s)),
                "sum_v2_max": int(max(sv2s)),
                "tor3_max": int(max(t3s)),
                "best_cut_X": best_cut_xy[0],
                "best_cut_v2_hist": best_cut_st["v2_hist"],
            }
            dim_out[name] = rec
            can_str = f"{st0['rk_F2']}/{st0['rk_Q']}/{st0['tor_2']}"
            cuts_str = f"{rec['tor2_min']}/{rec['tor2_median']:.1f}/{rec['tor2_mean']:.2f}/{rec['tor2_max']}"
            print(
                f"  {name:<20} {fam:<17} | {can_str:>14} {st0['sum_v2']:>6d} {st0['tor_3']:>4d} | "
                f"{cuts_str:>28} | {hid:>4d}/{nz:<6d}",
                flush=True,
            )
        named_results[str(n)] = dim_out

    # Part 1B: Exhaustive ALL 2^{n+1} symmetric Boolean functions
    print("\n### PART 1B — 100% EXHAUSTIVE AUDIT OF ALL 2^{n+1} SYMMETRIC BOOLEAN FUNCTIONS (n = 4..12) ###", flush=True)
    sym_res = audit_all_symmetric(lib, [4, 6, 8, 10, 12])

    # Part 1C: Read-Once Formula audit
    print("\n### PART 1C — READ-ONCE AND/OR/NOT FORMULA AUDIT (n = 6, 8, 10) ###", flush=True)
    rof_res = audit_read_once_formulas(lib, rng)

    # Part 1D: m-AND F_2 circuit ceiling audit (random + adversarial hill climbing)
    print("\n### PART 1D — m-AND F_2 CIRCUIT CEILING AUDIT (m = 1, 2, 3, 4; RANDOM + ADVERSARIAL) ###", flush=True)
    mand_res = audit_mand_circuits(lib, rng)

    payload = {
        "meta": {"experiment": "exp1_tiny_circuit_torsion_audit", "elapsed_s": round(time.time() - t0, 2)},
        "part1A_named_benchmarks": named_results,
        "part1B_symmetric_exhaustive": sym_res,
        "part1C_read_once_audit": rof_res,
        "part1D_mand_ceiling_audit": mand_res,
    }
    out_path = "/content/exp1_results.json"
    if os.path.isdir("/content"):
        with open(out_path, "w") as f:
            json.dump(payload, f, separators=(",", ":"))
        print(f"\nSaved {out_path} ({os.path.getsize(out_path)} bytes)", flush=True)
    print(f"Total Exp 1 elapsed: {payload['meta']['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
