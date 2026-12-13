#!/usr/bin/env python3
"""
Wave 32A / Sketch 34 — Experiment 2: Exhaustive & Multi-Cut Audit of Cube_8 + All 6 Multi-Ring Graphs
=====================================================================================================
Audits ALL 6 Multi-Ring graphs from Sketch 31:
  Prism_6 (9e), G6_10e_2tri (10e), Octahedron_6 (12e), Cube_8 (12e), K_6 (15e), K4_K4_4e (16e)
across BOTH:
  - ALL balanced vertex-induced cuts (10 for n=6, 35 for n=8), AND
  - General balanced edge cuts (100% EXHAUSTIVE for d <= 12: 126/126 on Prism_6 & G6_10e_2tri,
    462/462 on Octahedron_6 & Cube_8!; 60-100 cuts on K_6 & K4_K4_4e!).
Compares ExistsHC vs. ExistsPM vs. Exists2Factor vs. Rand_Unif / Rand_DensHC / Rand_MonoHC on:
  - tor_2, sum_v2, max_v2, tor_3, sum_v3, tor_5, tor_7 (min, median, mean, max, nonzero%)!
Directly tests the killer question:
  Does Cube_8's tor_2 = 0 exception disappear when rotating away from the canonical cut, or on
  max_cut tor_2 / tor_3 / tor_7 / sum_v2?

Run strictly on Google Colab (session w32a-torsion):
  colab exec -s w32a-torsion --timeout 600 -f sketches/colab-2adic-crease/exp2_multicut_cube8_and_graphs.py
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
import tempfile
import time
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np


# =============================================================================
# 1. Runtime-Compiled OpenMP C Accelerator for Exact p-Adic SNF (p = 2, 3, 5, 7)
# =============================================================================

C_SNF_SRC = r"""
#include <stdint.h>
#include <stdlib.h>

typedef unsigned __int128 u128;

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
            if (A[(size_t)r * (size_t)nc + (size_t)c] != 0) { piv = r; break; }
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
    tmp = tempfile.mkdtemp(prefix="snf_exp2_")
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
    if M.size == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.ascontiguousarray(M, dtype=np.int64)
    M = M[np.any(M != 0, axis=1)]
    if M.shape[0] == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.unique(M, axis=0)
    M = M[:, np.any(M != 0, axis=0)]
    if M.shape[1] == 0:
        return np.zeros((0, 0), dtype=np.int64)
    M = np.unique(M, axis=1)
    return np.ascontiguousarray(M, dtype=np.int64)


def snf_multi_prime(lib, M: np.ndarray, primes: Tuple[int, ...] = (2, 3, 5, 7), check_rk: bool = False) -> Dict[str, object]:
    D = dedup_unimod_int64(M)
    R, C = D.shape
    if R == 0 or C == 0:
        return {
            "rk_Q": 0, "rk_F2": 0, "tor_2": 0, "sum_v2": 0, "max_v2": -1,
            "tor_3": 0, "sum_v3": 0, "tor_5": 0, "tor_7": 0, "v2_hist": {},
        }
    mmin = min(R, C)
    ptr = D.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    buf = (ctypes.c_int * mmin)()
    n2 = lib.snf_2adic_c(ptr, R, C, buf)
    vals2 = [buf[i] for i in range(n2)]
    out: Dict[str, object] = {
        "rk_Q": n2,
        "rk_F2": sum(1 for v in vals2 if v == 0),
        "tor_2": n2 - sum(1 for v in vals2 if v == 0),
        "sum_v2": sum(vals2),
        "max_v2": max(vals2) if vals2 else -1,
        "v2_hist": dict(sorted(collections.Counter(vals2).items())),
    }
    K_map = {3: 37, 5: 25, 7: 21}
    for p in primes:
        if p == 2:
            continue
        np_c = lib.snf_padic_c(ptr, R, C, p, K_map[p], buf)
        vp = [buf[i] for i in range(np_c)]
        if check_rk:
            assert np_c == n2, f"Rank mismatch p={p}: {np_c} vs {n2}"
        out[f"tor_{p}"] = np_c - sum(1 for v in vp if v == 0)
        if p == 3:
            out["sum_v3"] = sum(vp)
    if check_rk:
        rk_p = lib.rank_mod_mersenne61(ptr, R, C)
        assert n2 == rk_p, f"Mersenne61 rank mismatch: n2={n2} vs rk_P={rk_p}"
    return out


# =============================================================================
# 2. The 6 Multi-Ring Graphs & Exact Witness Generators
# =============================================================================

def build_6_multiring_graphs() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    G6_10e_2tri = Prism6 + [(0, 4)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    K6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    K4K4_4e = (
        [(i, j) for i in range(4) for j in range(i + 1, 4)]
        + [(4 + i, 4 + j) for i in range(4) for j in range(i + 1, 4)]
        + [(0, 4), (1, 5), (2, 6), (3, 7)]
    )
    return [
        ("Prism_6", 6, Prism6),
        ("G6_10e_2tri", 6, G6_10e_2tri),
        ("Octahedron_6", 6, Oct6),
        ("Cube_8", 8, Cube8),
        ("K_6", 6, K6),
        ("K4_K4_4e", 8, K4K4_4e),
    ]


def enumerate_pm_masks(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    target = n // 2
    m = len(edges)
    out: Set[int] = set()

    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.add(mask); return
        if m - start < target - cnt:
            return
        for idx in range(start, m):
            u, v = edges[idx]
            uv = (1 << u) | (1 << v)
            if (used & uv) == 0:
                dfs(idx + 1, used | uv, mask | (1 << idx), cnt + 1)

    dfs(0, 0, 0, 0)
    return sorted(out)


def enumerate_2factor_and_hc_masks(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int]]:
    m = len(edges)
    adj_inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj_inc[u].append((v, idx)); adj_inc[v].append((u, idx))
    two_factors: Set[int] = set()
    deg = [0] * n
    rem_deg = [len(adj_inc[u]) for u in range(n)]

    def dfs(eidx: int, mask: int, chosen: int) -> None:
        if chosen == n:
            if all(d == 2 for d in deg):
                two_factors.add(mask)
            return
        if eidx == m or chosen + (m - eidx) < n:
            return
        u, v = edges[eidx]
        rem_deg[u] -= 1; rem_deg[v] -= 1
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1; deg[v] += 1
            if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
                dfs(eidx + 1, mask | (1 << eidx), chosen + 1)
            deg[u] -= 1; deg[v] -= 1
        if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
            dfs(eidx + 1, mask, chosen)
        rem_deg[u] += 1; rem_deg[v] += 1

    dfs(0, 0, 0)

    def is_conn(mask: int) -> bool:
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u].append(v); adj[v].append(u)
        vis = 1; st = [0]; cnt = 1
        while st:
            cur = st.pop()
            for nb in adj[cur]:
                if not ((vis >> nb) & 1):
                    vis |= 1 << nb; cnt += 1; st.append(nb)
        return cnt == n

    all_2f = sorted(two_factors)
    return all_2f, [mk for mk in all_2f if is_conn(mk)]


def build_tt_exists(d: int, masks: Sequence[int]) -> np.ndarray:
    tt = np.zeros(1 << d, dtype=np.uint8)
    for mk in masks:
        tt[mk] = 1
    for bit in range(d):
        v = tt.reshape(-1, 2, 1 << bit)
        v[:, 1, :] |= v[:, 0, :]
    return tt


def cut_matrix(tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int]) -> np.ndarray:
    kx, ky = len(X_idx), len(Y_idx)
    xm = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        xm |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    ym = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        ym |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    return tt[xm[:, None] | ym[None, :]]


def build_vertex_induced_cuts(n: int, edges: List[Tuple[int, int]]) -> List[Tuple[List[int], List[int]]]:
    """All balanced vertex bipartitions (VL, VR) with 0 in VL, completed to balanced edge cuts."""
    d = len(edges)
    tx = d // 2
    seen = set()
    cuts = []
    for rest in itertools.combinations(range(1, n), n // 2 - 1):
        VL = {0} | set(rest)
        EL = [i for i, (u, v) in enumerate(edges) if u in VL and v in VL]
        ER = [i for i, (u, v) in enumerate(edges) if u not in VL and v not in VL]
        EC = [i for i, (u, v) in enumerate(edges) if (u in VL) != (v in VL)]
        need = max(0, min(len(EC), tx - len(EL)))
        X = EL + EC[:need]
        Y = ER + EC[need:]
        if len(X) > tx:
            Y = X[tx:] + Y
            X = X[:tx]
        X = sorted(X)
        Y = sorted(Y)
        key = (tuple(X), tuple(Y))
        if key not in seen:
            seen.add(key)
            cuts.append((X, Y))
    return cuts


def build_general_balanced_cuts(d: int, max_cuts: int, rng: random.Random) -> Tuple[List[Tuple[List[int], List[int]]], bool]:
    k = d // 2
    all_idx = list(range(d))
    total = math.comb(d, k) // (2 if d % 2 == 0 else 1)
    if total <= max_cuts:
        cuts = []
        for comb in itertools.combinations(all_idx, k):
            if d % 2 == 0 and 0 not in comb:
                continue
            X = list(comb)
            Y = [i for i in all_idx if i not in comb]
            cuts.append((X, Y))
        return cuts, True
    seen = set()
    cuts = []
    while len(cuts) < max_cuts:
        X = sorted(rng.sample(all_idx, k))
        if d % 2 == 0 and 0 not in X:
            X = [i for i in all_idx if i not in X]
        key = tuple(X)
        if key not in seen:
            seen.add(key)
            Y = [i for i in all_idx if i not in X]
            cuts.append((X, Y))
    return cuts, False


def summarize_stats(vals: List[int]) -> Dict[str, object]:
    if not vals:
        return {"min": 0, "median": 0.0, "mean": 0.0, "max": 0, "nz_frac": 0.0}
    return {
        "min": int(min(vals)),
        "median": round(float(np.median(vals)), 2),
        "mean": round(float(np.mean(vals)), 3),
        "max": int(max(vals)),
        "nz_frac": round(sum(1 for v in vals if v > 0) / float(len(vals)), 3),
    }


# =============================================================================
# 3. Main Runner
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 108)
    print("WAVE 32A / SKETCH 34 — EXP 2: EXHAUSTIVE & MULTI-CUT AUDIT OF Cube_8 + ALL 6 MULTI-RING GRAPHS")
    print("=" * 108, flush=True)

    lib = compile_snf_lib()
    rng = random.Random(20263202)
    graphs = build_6_multiring_graphs()
    all_results: Dict[str, object] = {}

    for gname, n, edges in graphs:
        tg = time.time()
        d = len(edges)
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs = enumerate_2factor_and_hc_masks(n, edges)

        tt_pm = build_tt_exists(d, pms)
        tt_2f = build_tt_exists(d, twofs)
        tt_hc = build_tt_exists(d, hcs)

        # Three Natural-Proofs Random Controls
        N = 1 << d
        dens_hc = float(np.mean(tt_hc))
        tt_rand_u = np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8)
        tt_rand_d = np.array([1 if rng.random() < dens_hc else 0 for _ in range(N)], dtype=np.uint8)
        # Rand_MonoHC: monotone OR of |hcs| random n-edge subsets!
        rand_w = set()
        while len(rand_w) < len(hcs):
            chosen = rng.sample(range(d), n)
            mk = sum(1 << i for i in chosen)
            rand_w.add(mk)
        tt_rand_m = build_tt_exists(d, sorted(rand_w))

        preds = [
            ("ExistsPM", tt_pm),
            ("Exists2F", tt_2f),
            ("ExistsHC", tt_hc),
            ("Rand_Unif", tt_rand_u),
            ("Rand_DensHC", tt_rand_d),
            ("Rand_MonoHC", tt_rand_m),
        ]

        vcuts = build_vertex_induced_cuts(n, edges)
        max_ecuts = 500 if d <= 12 else (70 if d == 15 else 80)
        ecuts, is_exh = build_general_balanced_cuts(d, max_ecuts, rng)
        # Merge vertex cuts at front for non-exhaustive cases so all vertex cuts are covered
        if not is_exh:
            seen_e = {tuple(x) for x, _ in ecuts}
            for x, y in vcuts:
                if tuple(x) not in seen_e:
                    ecuts.append((x, y))
                    seen_e.add(tuple(x))

        print(
            f"\n--- {gname} (n={n}, d={d}e, #PM={len(pms)}, #2F={len(twofs)}, #HC={len(hcs)}) | "
            f"vcuts={len(vcuts)}, ecuts={len(ecuts)} ({'EXHAUSTIVE' if is_exh else 'sampled'}) ---",
            flush=True,
        )
        print(
            f"  {'Predicate':<12} {'CutFam':<6} {'N':>3} | {'tor2(min/med/mean/max)':>24} {'nz%':>5} | "
            f"{'sum_v2(mean/max)':>16} | {'tor3(mean/max)':>14} | {'t5max':>5} {'t7max':>5}",
            flush=True,
        )
        print("  " + "-" * 104, flush=True)

        g_res: Dict[str, object] = {
            "n": n, "d": d, "n_pm": len(pms), "n_2f": len(twofs), "n_hc": len(hcs),
            "n_vcuts": len(vcuts), "n_ecuts": len(ecuts), "ecuts_exhaustive": is_exh,
            "predicates": {},
        }

        for pname, tt in preds:
            # On d >= 15 for dense Rand_Unif/Rand_DensHC, cap ecuts to 25 (still ~0.3-0.5s total)
            is_dense_rand = (d >= 15 and pname in ("Rand_Unif", "Rand_DensHC"))
            vc_use = vcuts if not is_dense_rand else vcuts[:min(10, len(vcuts))]
            ec_use = ecuts if not is_dense_rand else ecuts[:min(25, len(ecuts))]
            primes = (2, 3, 5, 7) if (d <= 12 or not is_dense_rand) else (2, 3)

            pred_out = {}
            for fam_name, cut_list in [("vcut", vc_use), ("ecut", ec_use)]:
                t2s, sv2s, mv2s, t3s, sv3s, t5s, t7s = [], [], [], [], [], [], []
                best_t2_cut = None
                best_t2_st = None
                best_t3_cut = None
                best_t3_st = None
                best_t7_val = -1
                for X, Y in cut_list:
                    M = cut_matrix(tt, X, Y)
                    st = snf_multi_prime(lib, M, primes=primes, check_rk=False)
                    t2s.append(st["tor_2"])
                    sv2s.append(st["sum_v2"])
                    mv2s.append(st["max_v2"])
                    t3s.append(st["tor_3"])
                    sv3s.append(st["sum_v3"])
                    t5s.append(st.get("tor_5", 0))
                    t7s.append(st.get("tor_7", 0))
                    if best_t2_st is None or (st["tor_2"], st["sum_v2"]) > (best_t2_st["tor_2"], best_t2_st["sum_v2"]):
                        best_t2_st = st
                        best_t2_cut = X
                    if best_t3_st is None or (st["tor_3"], st["sum_v3"]) > (best_t3_st["tor_3"], best_t3_st["sum_v3"]):
                        best_t3_st = st
                        best_t3_cut = X
                    if st.get("tor_7", 0) > best_t7_val:
                        best_t7_val = st.get("tor_7", 0)

                # Re-verify best tor_2 cut with Mersenne-61 rank check!
                if best_t2_cut is not None:
                    best_Y = [i for i in range(d) if i not in best_t2_cut]
                    best_t2_st = snf_multi_prime(lib, cut_matrix(tt, best_t2_cut, best_Y), primes=primes, check_rk=True)

                s_t2 = summarize_stats(t2s)
                s_sv2 = summarize_stats(sv2s)
                s_t3 = summarize_stats(t3s)
                s_sv3 = summarize_stats(sv3s)
                s_t5 = summarize_stats(t5s)
                s_t7 = summarize_stats(t7s)

                pred_out[fam_name] = {
                    "n_cuts": len(cut_list),
                    "tor_2": s_t2,
                    "sum_v2": s_sv2,
                    "max_v2_max": int(max(mv2s)) if mv2s else -1,
                    "tor_3": s_t3,
                    "sum_v3": s_sv3,
                    "tor_5_max": s_t5["max"],
                    "tor_7_max": s_t7["max"],
                    "best_tor2_cut_X": best_t2_cut,
                    "best_tor2_snf": best_t2_st,
                    "best_tor3_cut_X": best_t3_cut,
                }
                t2_str = f"{s_t2['min']}/{s_t2['median']:.1f}/{s_t2['mean']:.2f}/{s_t2['max']}"
                sv2_str = f"{s_sv2['mean']:.2f}/{s_sv2['max']}"
                t3_str = f"{s_t3['mean']:.2f}/{s_t3['max']}"
                print(
                    f"  {pname:<12} {fam_name:<6} {len(cut_list):>3d} | {t2_str:>24} {100*s_t2['nz_frac']:>4.0f}% | "
                    f"{sv2_str:>16} | {t3_str:>14} | {s_t5['max']:>5d} {s_t7['max']:>5d}",
                    flush=True,
                )
            g_res["predicates"][pname] = pred_out
        g_res["elapsed_s"] = round(time.time() - tg, 2)
        all_results[gname] = g_res

    payload = {
        "meta": {"experiment": "exp2_multicut_cube8_and_graphs", "elapsed_s": round(time.time() - t0, 2)},
        "graphs": all_results,
    }
    out_path = "/content/exp2_results.json"
    if os.path.isdir("/content"):
        with open(out_path, "w") as f:
            json.dump(payload, f, separators=(",", ":"))
        print(f"\nSaved {out_path} ({os.path.getsize(out_path)} bytes)", flush=True)
    print(f"Total Exp 2 elapsed: {payload['meta']['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
