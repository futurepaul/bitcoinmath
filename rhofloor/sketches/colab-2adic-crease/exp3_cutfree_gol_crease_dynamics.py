#!/usr/bin/env python3
r"""
Wave 32A / Sketch 34 — Experiment 3: Paul's Cut-Free "Game of Life" Crease Dynamics on 2^{[d]}
==============================================================================================
Builds TWO completely cut-free (100% S_d-invariant, ZERO scissor cut!) families of invariants
directly on the unfolded integer Mobius crease map c : 2^{[d]} -> Z:

  Part 3A — Persistent 2-Adic Simplicial & Cubical Hypercube Homology (exact Z-SNF Betti & torsion!):
    1. Upward Crease-Thickness Relative Complex (2^{[d]}, 2^{[d]} \ K_r^up) for r = 0, 1, 2, 3
       where K_r = {S : c(S) != 0 and v_2(c(S)) >= r} (at r=0 for monotone f, exact H_*(Delta_f; Z)!).
    2. Mod-2^r Disappearing-Ink Support Filtration U_r^up = up({S : c(S) != 0 mod 2^r}) for r = 1, 2, 3, inf
       (measures exact homological birth/death caused by hidden even-nonzero creases!).
    3. Direct Induced Cubical Subcomplex Cub(V_r) & Magnitude Cub(B_m) inside Q_d (zero closure!).

  Part 3B — Cut-Free "Game of Life" Cellular-Automaton Crease Wave Dynamics (t = 0, 1, 2, 3, 4):
    1. Directed Edge-Toggle Jacobian J_c[e, S] = c(S U {e}) - c(S)  (d x 2^d exact 2/3/5/7-adic SNF +
       hidden-crease toggle cascade!).
    2. Symmetric Hypercube Gradient J~_c[e, S] = c(S ^ {e}) - c(S) & Pairwise Toggle Gram W_c = J_c J_c^T.
    3. Hypercube Laplacian Krylov Wave [c, L c, L^2 c, L^3 c, L^4 c] & Adjacency Wave [c, A c, ..., A^4 c]
       (exact SNF torsion, wave spread, 2-adic valuation amplification!).
    4. Disappearing-Ink AND-Fold Squaring Dynamics u^{(0)} = c mod 2, u^{(t+1)} = u^{(t)} *_OR u^{(t)}
       (exact ANF fold multiplicity & trajectory matrix [u^{(0)}, u^{(1)}, u^{(2)}, c] SNF!).
    5. Nonlinear Mod-16 Cellular Automaton Crease Collisions s^{(t+1)} = (s + s * A s + A s) mod 16.

Benchmarked across ALL 6 Multi-Ring graphs (ExistsPM, Exists2F, ExistsHC), tiny P/poly circuits
(MOD_4, MAJ, 3-AND, IP_2, Overlap2, Tribes), and Random controls (Rand_Unif, Rand_DensHC, Rand_MonoHC)!

Run strictly on Google Colab (session w32a-torsion):
  colab exec -s w32a-torsion --timeout 600 -f sketches/colab-2adic-crease/exp3_cutfree_gol_crease_dynamics.py
"""

from __future__ import annotations

import collections
import ctypes
import json
import os
import random
import subprocess
import tempfile
import time
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np


# =============================================================================
# 1. Runtime-Compiled C Accelerator: Sparse-Friendly Exact p-Adic SNF + Rank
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
        for (int j = c; j < nc; ++j) {
            if (rp[j]) rp[j] = mod_mul(rp[j], inv, P);
        }
        for (int r = rank + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t f = rr[c];
            if (f != 0) {
                for (int j = c; j < nc; ++j) {
                    if (rp[j]) {
                        uint64_t sub = mod_mul(f, rp[j], P);
                        rr[j] = (rr[j] >= sub) ? (rr[j] - sub) : (rr[j] + P - sub);
                    }
                }
            }
        }
        rank++;
    }
    free(A);
    return rank;
}

/* Sparse-friendly 2-adic SNF over Z/2^60Z (skips zero entries in pivot row for huge speedup on boundary mats!) */
int snf_2adic_c(const int64_t *mat, int R, int C, int *out_vals) {
    const uint64_t MASK = (1ULL << 60) - 1ULL;
    const uint64_t MOD = (1ULL << 60);
    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    int *nz_cols = (int *)malloc((size_t)nc * sizeof(int));
    if (!A || !nz_cols) { free(A); free(nz_cols); return -1; }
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
        /* Fast scan: prefer smallest v, and among v==0 prefer first sparse row! */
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
                if (rt[c]) rt[c] = (uint64_t)(((u128)rt[c] * (u128)u_inv) & (u128)MASK);
            }
        }
        int nnz_t = 0;
        for (int c = t; c < nc; ++c) {
            if (rt[c]) nz_cols[nnz_t++] = c;
        }
        for (int r = t + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t x = rr[t];
            if (x) {
                uint64_t q = x >> v;
                for (int k = 0; k < nnz_t; ++k) {
                    int c = nz_cols[k];
                    uint64_t prod = (uint64_t)(((u128)q * (u128)rt[c]) & (u128)MASK);
                    rr[c] = (rr[c] - prod) & MASK;
                }
            }
        }
    }
    free(nz_cols);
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
    int *nz_cols = (int *)malloc((size_t)nc * sizeof(int));
    if (!A || !nz_cols) { free(A); free(nz_cols); return -1; }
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
                if (rt[c]) rt[c] = mod_mul(rt[c], u_inv, MOD);
            }
        }
        int nnz_t = 0;
        for (int c = t; c < nc; ++c) {
            if (rt[c]) nz_cols[nnz_t++] = c;
        }
        for (int r = t + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t x = rr[t];
            if (x) {
                uint64_t q = x / pv;
                for (int k = 0; k < nnz_t; ++k) {
                    int c = nz_cols[k];
                    uint64_t sub = mod_mul(q, rt[c], MOD);
                    rr[c] = (rr[c] >= sub) ? (rr[c] - sub) : (rr[c] + MOD - sub);
                }
            }
        }
    }
    free(nz_cols);
    free(A);
    return nvals;
}
"""


def compile_snf_lib():
    tmp = tempfile.mkdtemp(prefix="snf_exp3_")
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


def snf_matrix(lib, M: np.ndarray, primes: Tuple[int, ...] = (2, 3, 5, 7), dedup: bool = False, check_rk: bool = False) -> Dict[str, object]:
    if M.size == 0 or M.shape[0] == 0 or M.shape[1] == 0:
        return {"rk_Q": 0, "rk_F2": 0, "tor_2": 0, "sum_v2": 0, "max_v2": -1, "tor_3": 0, "sum_v3": 0, "tor_5": 0, "tor_7": 0, "v2_hist": {}}
    D = np.ascontiguousarray(M, dtype=np.int64)
    if dedup:
        D = D[np.any(D != 0, axis=1)]
        if D.shape[0] == 0:
            return {"rk_Q": 0, "rk_F2": 0, "tor_2": 0, "sum_v2": 0, "max_v2": -1, "tor_3": 0, "sum_v3": 0, "tor_5": 0, "tor_7": 0, "v2_hist": {}}
        D = D[:, np.any(D != 0, axis=0)]
        if D.shape[1] == 0:
            return {"rk_Q": 0, "rk_F2": 0, "tor_2": 0, "sum_v2": 0, "max_v2": -1, "tor_3": 0, "sum_v3": 0, "tor_5": 0, "tor_7": 0, "v2_hist": {}}
        D = np.ascontiguousarray(D, dtype=np.int64)
    R, C = D.shape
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
        out[f"tor_{p}"] = np_c - sum(1 for v in vp if v == 0)
        if p == 3:
            out["sum_v3"] = sum(vp)
    if check_rk:
        rk_p = lib.rank_mod_mersenne61(ptr, R, C)
        assert n2 == rk_p, f"Rank mismatch n2={n2} vs rk_P={rk_p}"
    return out


# =============================================================================
# 2. Graphs, Tiny Circuits, Mobius & Zeta Transforms
# =============================================================================

def int_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    c = tt.astype(np.int64).copy()
    for bit in range(d):
        v = c.reshape(-1, 2, 1 << bit)
        v[:, 1, :] -= v[:, 0, :]
    return c.reshape(-1)


def int_zeta_np(c: np.ndarray, d: int) -> np.ndarray:
    z = c.astype(np.int64).copy()
    for bit in range(d):
        v = z.reshape(-1, 2, 1 << bit)
        v[:, 1, :] += v[:, 0, :]
    return z.reshape(-1)


def upward_closure_mask(indicator: np.ndarray, d: int) -> np.ndarray:
    u = indicator.astype(np.uint8).copy()
    for bit in range(d):
        v = u.reshape(-1, 2, 1 << bit)
        v[:, 1, :] |= v[:, 0, :]
    return u.reshape(-1)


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
    target = n // 2; m = len(edges); out: Set[int] = set()
    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.add(mask); return
        if m - start < target - cnt:
            return
        for idx in range(start, m):
            u, v = edges[idx]; uv = (1 << u) | (1 << v)
            if (used & uv) == 0:
                dfs(idx + 1, used | uv, mask | (1 << idx), cnt + 1)
    dfs(0, 0, 0, 0)
    return sorted(out)


def enumerate_2factor_and_hc_masks(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int]]:
    m = len(edges); adj_inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj_inc[u].append((v, idx)); adj_inc[v].append((u, idx))
    two_factors: Set[int] = set(); deg = [0] * n; rem_deg = [len(adj_inc[u]) for u in range(n)]
    def dfs(eidx: int, mask: int, chosen: int) -> None:
        if chosen == n:
            if all(d == 2 for d in deg):
                two_factors.add(mask)
            return
        if eidx == m or chosen + (m - eidx) < n:
            return
        u, v = edges[eidx]; rem_deg[u] -= 1; rem_deg[v] -= 1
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
    return upward_closure_mask(tt, d)


def build_tiny_circuits(d: int, rng: random.Random) -> List[Tuple[str, np.ndarray]]:
    N = 1 << d
    xs = np.arange(N, dtype=np.int32)
    pop = np.array([int(x).bit_count() for x in range(N)], dtype=np.int32)
    out: List[Tuple[str, np.ndarray]] = []
    out.append(("Tiny_MAJ", (pop >= (d + 1) // 2).astype(np.uint8)))
    out.append(("Tiny_MOD4_ge2", ((pop % 4) >= 2).astype(np.uint8)))
    out.append(("Tiny_MOD4_eq0", (pop % 4 == 0).astype(np.uint8)))
    # Explicit 3-AND circuit: IP_2 on 3 pairs (x0*x1 ^ x2*x3 ^ x4*x5) + linear shift
    b = [((xs >> i) & 1).astype(np.uint8) for i in range(d)]
    tt_3and = (b[0] & b[1]) ^ (b[2] & b[3]) ^ (b[4] & b[5])
    out.append(("Tiny_3AND_IP3", tt_3and))
    if d % 2 == 0:
        k = d // 2
        x_lo = xs & ((1 << k) - 1)
        x_hi = xs >> k
        ov = np.array([int(a & b).bit_count() for a, b in zip(x_lo, x_hi)], dtype=np.int32)
        out.append(("Tiny_IP2_full", (ov & 1).astype(np.uint8)))
        out.append(("Tiny_Overlap2", (ov >= 2).astype(np.uint8)))
        out.append(("Tiny_Tribes_w2", (ov >= 1).astype(np.uint8)))
    return out


# =============================================================================
# 3. Part 3A — Cut-Free Persistent 2-Adic Simplicial & Cubical Homology
# =============================================================================

def compute_upward_cohomology(lib, U_mask: np.ndarray, d: int, verify_d2: bool = True) -> Dict[str, object]:
    """
    Given an upward-closed subset U subset 2^{[d]}, compute EXACT integral cohomology
    H^k(U; Z) via coboundary delta_k: Z[U_k] -> Z[U_{k+1}] (satisfying delta_{k+1} o delta_k = 0!).
    For monotone f with U = {f = 1}, this is Alexander-dual to reduced homology H~_*(Delta_f; Z)!
    Returns Betti vector, total Betti, Euler char, and exact Z-SNF torsion (tor_2, tor_3, tor_5, tor_7).
    """
    levels: List[List[int]] = [[] for _ in range(d + 1)]
    idx_maps: List[Dict[int, int]] = [{} for _ in range(d + 1)]
    active = np.nonzero(U_mask)[0]
    for s in active:
        si = int(s)
        k = si.bit_count()
        idx_maps[k][si] = len(levels[k])
        levels[k].append(si)

    if len(active) == 0:
        return {"n_cells": 0, "betti": [], "betti_sum": 0, "euler": 0, "tor_2": 0, "tor_3": 0, "tor_5": 0, "tor_7": 0, "sum_v2": 0}

    ranks = [0] * (d + 1)  # ranks[k] = rk(delta_k : C^k -> C^{k+1})
    tor2_tot = 0; tor3_tot = 0; tor5_tot = 0; tor7_tot = 0; sum_v2_tot = 0
    prev_mat = None

    for k in range(d):
        ck = levels[k]
        ck1 = levels[k + 1]
        if not ck or not ck1:
            prev_mat = None
            continue
        R = len(ck1)
        C = len(ck)
        M = np.zeros((R, C), dtype=np.int64)
        map1 = idx_maps[k + 1]
        for col_j, s in enumerate(ck):
            # delta_k([S]) = sum_{e not in S} (-1)^{popcount(S & ((1<<e)-1))} [S | (1<<e)]
            for e in range(d):
                bit = 1 << e
                if not (s & bit):
                    t = s | bit
                    row_i = map1.get(t)
                    if row_i is not None:
                        sgn = -1 if ((s & (bit - 1)).bit_count() & 1) else 1
                        M[row_i, col_j] = sgn
        if verify_d2 and prev_mat is not None:
            # Verify delta_k @ delta_{k-1} == 0 identically!
            prod = M @ prev_mat
            assert not np.any(prod), f"Coboundary delta^2 != 0 at k={k}!"
        st = snf_matrix(lib, M, primes=(2, 3, 5, 7), dedup=False, check_rk=False)
        ranks[k] = st["rk_Q"]
        tor2_tot += st["tor_2"]
        tor3_tot += st["tor_3"]
        tor5_tot += st["tor_5"]
        tor7_tot += st["tor_7"]
        sum_v2_tot += st["sum_v2"]
        prev_mat = M

    betti = []
    for k in range(d + 1):
        dim_k = len(levels[k])
        rk_in = ranks[k - 1] if k > 0 else 0
        rk_out = ranks[k] if k < d else 0
        bk = dim_k - rk_out - rk_in
        assert bk >= 0, f"Negative Betti at k={k}: {bk}"
        betti.append(bk)
    euler = sum(((-1) ** k) * betti[k] for k in range(d + 1))
    # Compact nonzero Betti dict
    nz_betti = {str(k): b for k, b in enumerate(betti) if b > 0}
    return {
        "n_cells": int(len(active)),
        "nz_betti": nz_betti,
        "betti_sum": int(sum(betti)),
        "euler": int(euler),
        "tor_2": int(tor2_tot),
        "tor_3": int(tor3_tot),
        "tor_5": int(tor5_tot),
        "tor_7": int(tor7_tot),
        "sum_v2": int(sum_v2_tot),
    }


def compute_cubical_homology(lib, V_mask: np.ndarray, d: int, max_dim: int = 2) -> Dict[str, object]:
    """
    Direct 100%-cut-free induced cubical subcomplex Cub(V) inside the Boolean hypercube Q_d!
    NO upward/downward closure — directly measures geometry of the raw cell set V subset Q_d:
      - 0-cubes: vertices v in V
      - 1-cubes: hypercube edges (v, e) with v, v|(1<<e) in V and bit e of v == 0
      - 2-cubes: squares (v, e1, e2) with all 4 corners in V and e1 < e2
    Computes exact Z-SNF beta_0, beta_1, tor_2(d_2), tor_3(d_2)!
    """
    verts = [int(x) for x in np.nonzero(V_mask)[0]]
    v_set = set(verts)
    v_idx = {v: i for i, v in enumerate(verts)}
    n0 = len(verts)
    if n0 == 0:
        return {"n0": 0, "n1": 0, "n2": 0, "b0": 0, "b1": 0, "tor2_d2": 0, "tor3_d2": 0}

    edges: List[Tuple[int, int]] = []
    e_idx: Dict[Tuple[int, int], int] = {}
    for v in verts:
        for e in range(d):
            if not ((v >> e) & 1):
                u = v | (1 << e)
                if u in v_set:
                    e_idx[(v, e)] = len(edges)
                    edges.append((v, e))
    n1 = len(edges)

    # Exact beta_0 via Union-Find (instant even for huge graphs!)
    parent = list(range(n0))
    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for v, e in edges:
        ra, rb = find(v_idx[v]), find(v_idx[v | (1 << e)])
        if ra != rb:
            parent[ra] = rb
    b0 = len({find(i) for i in range(n0)})
    rk_d1 = n0 - b0

    squares: List[Tuple[int, int, int]] = []
    if max_dim >= 2 and n1 > 0:
        for v in verts:
            # Find all directions e with (v, e) in edges
            dirs = [e for e in range(d) if (v, e) in e_idx]
            for i in range(len(dirs)):
                e1 = dirs[i]
                for j in range(i + 1, len(dirs)):
                    e2 = dirs[j]
                    if (v | (1 << e1) | (1 << e2)) in v_set:
                        squares.append((v, e1, e2))
    n2 = len(squares)
    if n2 == 0 or n1 > 1500 or n2 > 2000:
        # If too large for dense d_2 SNF, still report exact n0, n1, n2, b0, cycle_rank = n1 - rk_d1
        return {
            "n0": n0, "n1": n1, "n2": n2, "b0": b0,
            "b1": (n1 - rk_d1) if n2 == 0 else -1,
            "tor2_d2": 0 if n2 == 0 else -1,
            "tor3_d2": 0 if n2 == 0 else -1,
        }

    # Build exact signed boundary d_2 : C_2 -> C_1
    # d_2(v, e1, e2) = (v|(1<<e1), e2) - (v, e2) - (v|(1<<e2), e1) + (v, e1)
    M2 = np.zeros((n1, n2), dtype=np.int64)
    for col, (v, e1, e2) in enumerate(squares):
        M2[e_idx[(v | (1 << e1), e2)], col] = 1
        M2[e_idx[(v, e2)], col] = -1
        M2[e_idx[(v | (1 << e2), e1)], col] = -1
        M2[e_idx[(v, e1)], col] = 1
    st2 = snf_matrix(lib, M2, primes=(2, 3), dedup=False, check_rk=False)
    b1 = n1 - rk_d1 - st2["rk_Q"]
    return {
        "n0": n0, "n1": n1, "n2": n2,
        "b0": int(b0), "b1": int(b1),
        "tor2_d2": int(st2["tor_2"]), "tor3_d2": int(st2["tor_3"]),
    }


def run_part3a_homology(lib, c: np.ndarray, d: int, do_full_upward: bool = True) -> Dict[str, object]:
    """Compute both upward-closed persistent filtrations (K_r^up, U_r^up) & cubical Cub(V_r), Cub(B_m)."""
    nz = (c != 0)
    # Compute exact v_2(c(S)) for nonzero entries (-1 for zero)
    v2 = np.full(len(c), -1, dtype=np.int32)
    nz_idx = np.nonzero(nz)[0]
    for idx in nz_idx:
        av = abs(int(c[idx]))
        v2[idx] = (av & -av).bit_length() - 1

    res: Dict[str, object] = {}

    if do_full_upward:
        # 1. Crease-thickness upward filtration K_r^up (r = 0, 1, 2)
        kr_out = {}
        for r in (0, 1, 2):
            seed = (v2 >= r).astype(np.uint8)
            U = upward_closure_mask(seed, d)
            kr_out[f"r{r}"] = compute_upward_cohomology(lib, U, d, verify_d2=(r == 0 and d <= 10))
        res["K_up_filtration"] = kr_out

        # 2. Mod-2^r disappearing-ink support filtration U_r^up (r = 1 [F2 ANF], 2 [mod 4], 3 [mod 8], inf [Z])
        ur_out = {}
        for r, label in [(1, "mod2"), (2, "mod4"), (3, "mod8")]:
            mod_mask = (1 << r) - 1
            seed = ((c & mod_mask) != 0).astype(np.uint8)
            U = upward_closure_mask(seed, d)
            ur_out[label] = compute_upward_cohomology(lib, U, d, verify_d2=False)
        ur_out["Z_all"] = kr_out["r0"]
        # Homological birth/death caused by hidden creases: Z_all vs mod2
        b_diff = abs(ur_out["Z_all"]["betti_sum"] - ur_out["mod2"]["betti_sum"])
        e_diff = abs(ur_out["Z_all"]["euler"] - ur_out["mod2"]["euler"])
        t2_diff = ur_out["Z_all"]["tor_2"] - ur_out["mod2"]["tor_2"]
        res["U_mod2r_filtration"] = ur_out
        res["hidden_hom_delta"] = {"betti_sum_diff": int(b_diff), "euler_diff": int(e_diff), "tor2_birth": int(t2_diff)}

    # 3. Direct induced cubical subcomplex Cub(V_r) & amplitude Cub(B_1: |c| >= 2)
    cub_out = {}
    for r in (0, 1, 2):
        V = (v2 >= r).astype(np.uint8)
        cub_out[f"V_r{r}"] = compute_cubical_homology(lib, V, d, max_dim=2)
    B1 = (np.abs(c) >= 2).astype(np.uint8)
    cub_out["B_abs_ge2"] = compute_cubical_homology(lib, B1, d, max_dim=2)
    res["cubical"] = cub_out
    return res


# =============================================================================
# 4. Part 3B — Cut-Free "Game of Life" Crease Wave Dynamics on Q_d
# =============================================================================

def hypercube_adj_step(u: np.ndarray, d: int) -> np.ndarray:
    """Exact integer (A_square u)(S) = sum_{e=0}^{d-1} u(S ^ (1<<e))."""
    out = np.zeros_like(u, dtype=np.int64)
    for e in range(d):
        v = u.reshape(-1, 2, 1 << e)
        o = out.reshape(-1, 2, 1 << e)
        o[:, 0, :] += v[:, 1, :]
        o[:, 1, :] += v[:, 0, :]
    return out


def hypercube_lap_step(u: np.ndarray, d: int) -> np.ndarray:
    """Exact integer (L_square u)(S) = d * u(S) - (A_square u)(S)."""
    return d * u.astype(np.int64) - hypercube_adj_step(u, d)


def mean_v2_nonzero(arr: np.ndarray) -> Tuple[int, float, int]:
    """Return (nnz, mean_v2_on_nonzero, even_nonzero_count)."""
    nz = arr[arr != 0]
    nnz = len(nz)
    if nnz == 0:
        return 0, 0.0, 0
    v_sum = 0
    ev = 0
    for val in nz:
        av = abs(int(val))
        v = (av & -av).bit_length() - 1
        v_sum += v
        if v >= 1:
            ev += 1
    return int(nnz), round(v_sum / float(nnz), 4), int(ev)


def run_part3b_gol_dynamics(lib, tt: np.ndarray, c: np.ndarray, d: int) -> Dict[str, object]:
    """
    Compute ALL FIVE cut-free Game-of-Life crease dynamics invariants directly on c : 2^{[d]} -> Z!
    """
    N = 1 << d
    nnz0, mv2_0, ev0 = mean_v2_nonzero(c)

    # 1. Directed Edge-Toggle Jacobian J_c[e, S] = c(S U {e}) - c(S)  (0 when e in S)
    #    & Symmetric Gradient J_sym[e, S] = c(S ^ {e}) - c(S)
    J_dir = np.zeros((d, N), dtype=np.int64)
    J_sym = np.zeros((d, N), dtype=np.int64)
    odd_to_even_cascades = 0
    for e in range(d):
        v = c.reshape(-1, 2, 1 << e)
        diff = v[:, 1, :] - v[:, 0, :]
        jd = J_dir[e].reshape(-1, 2, 1 << e)
        jd[:, 0, :] = diff
        js = J_sym[e].reshape(-1, 2, 1 << e)
        js[:, 0, :] = diff
        js[:, 1, :] = -diff
        # Count transitions where BOTH c(S) and c(S U {e}) are nonzero odd, creating an EVEN toggle crease!
        both_odd = ((v[:, 0, :] & 1) != 0) & ((v[:, 1, :] & 1) != 0)
        odd_to_even_cascades += int(np.sum(both_odd & (diff != 0)))

    snf_Jdir = snf_matrix(lib, J_dir, primes=(2, 3, 5, 7), dedup=True, check_rk=False)
    snf_Jsym = snf_matrix(lib, J_sym, primes=(2, 3), dedup=True, check_rk=False)
    j_nnz, j_mv2, j_ev = mean_v2_nonzero(J_dir)
    j_ev_frac = round(j_ev / float(j_nnz), 4) if j_nnz else 0.0

    # Pairwise Toggle Gram W_c[e1, e2] = <T_{e1} c, T_{e2} c> (d x d exact integer, 100% cut-free!)
    W_gram = J_dir @ J_dir.T
    snf_Wgram = snf_matrix(lib, W_gram, primes=(2, 3), dedup=False, check_rk=False)

    # 2. Hypercube Laplacian Krylov Wave [c, L c, L^2 c, L^3 c, L^4 c] (5 x 2^d)
    #    Note: for large d, L^4 entries can grow like (2d)^4 * max|c| <= 10^8, well inside int64!
    lap_traj = [c.astype(np.int64)]
    for _ in range(4):
        lap_traj.append(hypercube_lap_step(lap_traj[-1], d))
    M_lap = np.vstack(lap_traj)
    snf_lap = snf_matrix(lib, M_lap, primes=(2, 3), dedup=True, check_rk=False)
    l1_nnz, l1_mv2, l1_ev = mean_v2_nonzero(lap_traj[1])

    # 3. Hypercube Adjacency Wave [c, A c, A^2 c, A^3 c, A^4 c] (5 x 2^d)
    adj_traj = [c.astype(np.int64)]
    for _ in range(4):
        adj_traj.append(hypercube_adj_step(adj_traj[-1], d))
    M_adj = np.vstack(adj_traj)
    snf_adj = snf_matrix(lib, M_adj, primes=(2, 3), dedup=True, check_rk=False)
    a1_nnz, a1_mv2, a1_ev = mean_v2_nonzero(adj_traj[1])
    a2_nnz, a2_mv2, a2_ev = mean_v2_nonzero(adj_traj[2])
    spread_t1 = round(a1_nnz / float(max(1, nnz0)), 3)
    spread_t2 = round(a2_nnz / float(max(1, nnz0)), 3)

    # 4. Disappearing-Ink AND-Fold Squaring Dynamics:
    #    u0 = c mod 2 (ANF lifted to {0,1} subset Z); u1 = u0 *_OR u0 (via Zeta squaring!);
    #    defect = (u1 - c) // 4 (exact integer since u0 == c mod 2 => u0^2 == c^2 = c mod 4!)
    u0 = (c & 1).astype(np.int64)
    a_mult = int_zeta_np(u0, d)  # ANF fold multiplicity at every input x!
    # Check exact identity a_mult % 2 == tt
    assert np.array_equal((a_mult & 1).astype(np.uint8), tt), "Zeta(ANF) mod 2 != tt!"
    u1_zeta = a_mult * a_mult
    u1 = int_mobius_np(u1_zeta, d)
    diff_u1_c = u1 - c
    assert np.all((diff_u1_c & 3) == 0), "Hensel identity u1 == c (mod 4) violated!"
    defect1 = diff_u1_c >> 2
    max_fold_mult = int(np.max(a_mult))
    defect1_nnz, defect1_mv2, defect1_ev = mean_v2_nonzero(defect1)
    # Also Hensel step h1 = 3*u0^2 - 2*u0^3 in Zeta space (converges to c mod 4, exact mod 4)
    h1_zeta = 3 * (a_mult ** 2) - 2 * (a_mult ** 3)
    h1 = int_mobius_np(h1_zeta, d)
    M_fold = np.vstack([u0, u1, h1, c.astype(np.int64)])
    snf_fold = snf_matrix(lib, M_fold, primes=(2, 3), dedup=True, check_rk=False)

    # 5. Nonlinear Mod-16 "Game of Life" Crease Collision CA:
    #    s^{(t+1)}(S) = (s^{(t)}(S) + s^{(t)}(S) * A s^{(t)}(S) + A s^{(t)}(S)) mod 16
    s_cur = (c & 15).astype(np.int64)
    ca_traj = [s_cur]
    for _ in range(3):
        nb = hypercube_adj_step(s_cur, d)
        s_cur = (s_cur + s_cur * nb + nb) & 15
        ca_traj.append(s_cur)
    M_ca = np.vstack(ca_traj)
    snf_ca = snf_matrix(lib, M_ca, primes=(2,), dedup=True, check_rk=False)
    ca3_nnz, ca3_mv2, ca3_ev = mean_v2_nonzero(ca_traj[-1])

    return {
        "c0": {"nnz": nnz0, "mean_v2": mv2_0, "even_nz": ev0, "euler_top": int(c[N - 1])},
        "toggle_Jdir": {
            "rk_F2": snf_Jdir["rk_F2"], "rk_Q": snf_Jdir["rk_Q"],
            "tor_2": snf_Jdir["tor_2"], "sum_v2": snf_Jdir["sum_v2"], "max_v2": snf_Jdir["max_v2"],
            "tor_3": snf_Jdir["tor_3"], "tor_5": snf_Jdir["tor_5"], "tor_7": snf_Jdir["tor_7"],
            "v2_hist": snf_Jdir["v2_hist"],
            "cascade_even_frac": j_ev_frac, "mean_v2": j_mv2, "odd_to_even_cascades": odd_to_even_cascades,
        },
        "toggle_Jsym": {
            "rk_F2": snf_Jsym["rk_F2"], "rk_Q": snf_Jsym["rk_Q"],
            "tor_2": snf_Jsym["tor_2"], "sum_v2": snf_Jsym["sum_v2"], "tor_3": snf_Jsym["tor_3"],
        },
        "toggle_Gram": {
            "rk_F2": snf_Wgram["rk_F2"], "rk_Q": snf_Wgram["rk_Q"],
            "tor_2": snf_Wgram["tor_2"], "sum_v2": snf_Wgram["sum_v2"], "tor_3": snf_Wgram["tor_3"],
        },
        "lap_krylov": {
            "rk_F2": snf_lap["rk_F2"], "rk_Q": snf_lap["rk_Q"],
            "tor_2": snf_lap["tor_2"], "sum_v2": snf_lap["sum_v2"], "max_v2": snf_lap["max_v2"],
            "tor_3": snf_lap["tor_3"], "v2_hist": snf_lap["v2_hist"],
            "t1_mean_v2": l1_mv2, "v2_amp_t1": round(l1_mv2 - mv2_0, 4),
        },
        "adj_wave": {
            "rk_F2": snf_adj["rk_F2"], "rk_Q": snf_adj["rk_Q"],
            "tor_2": snf_adj["tor_2"], "sum_v2": snf_adj["sum_v2"], "max_v2": snf_adj["max_v2"],
            "tor_3": snf_adj["tor_3"], "v2_hist": snf_adj["v2_hist"],
            "spread_t1": spread_t1, "spread_t2": spread_t2,
            "t1_mean_v2": a1_mv2, "v2_amp_t1": round(a1_mv2 - mv2_0, 4),
        },
        "andfold_hensel": {
            "max_anf_mult": max_fold_mult,
            "defect1_nnz": defect1_nnz, "defect1_mean_v2": defect1_mv2,
            "traj_rk_F2": snf_fold["rk_F2"], "traj_rk_Q": snf_fold["rk_Q"],
            "traj_tor_2": snf_fold["tor_2"], "traj_sum_v2": snf_fold["sum_v2"],
            "traj_v2_hist": snf_fold["v2_hist"],
        },
        "nl_ca_mod16": {
            "rk_F2": snf_ca["rk_F2"], "rk_Q": snf_ca["rk_Q"],
            "tor_2": snf_ca["tor_2"], "sum_v2": snf_ca["sum_v2"],
            "t3_nnz_frac": round(ca3_nnz / float(N), 4), "t3_mean_v2": ca3_mv2,
        },
    }


# =============================================================================
# 5. Main Runner
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 114)
    print("WAVE 32A / SKETCH 34 — EXP 3: PAUL'S CUT-FREE 'GAME OF LIFE' CREASE DYNAMICS & 2-ADIC HOMOLOGY")
    print("=" * 114, flush=True)

    lib = compile_snf_lib()
    rng = random.Random(20263203)
    graphs = build_6_multiring_graphs()
    all_out: Dict[str, object] = {"graphs": {}, "tiny_circuits_d12": {}}

    # 1. Run across ALL 6 Multi-Ring Graphs
    for gname, n, edges in graphs:
        d = len(edges)
        N = 1 << d
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs = enumerate_2factor_and_hc_masks(n, edges)
        tt_pm = build_tt_exists(d, pms)
        tt_2f = build_tt_exists(d, twofs)
        tt_hc = build_tt_exists(d, hcs)

        dens_hc = float(np.mean(tt_hc))
        tt_ru = np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8)
        tt_rd = np.array([1 if rng.random() < dens_hc else 0 for _ in range(N)], dtype=np.uint8)
        rand_w = set()
        while len(rand_w) < len(hcs):
            rand_w.add(sum(1 << i for i in rng.sample(range(d), n)))
        tt_rm = build_tt_exists(d, sorted(rand_w))

        do_hom = (d <= 12)
        print(f"\n--- {gname} (n={n}, d={d}e, 3A_homology={'FULL' if do_hom else '3B_only'}) ---", flush=True)
        print(
            f"  {'Predicate':<12} | {'Jdir t2/sv2/t3':>14} {'cas%':>5} | {'Gram t2/sv2':>11} | "
            f"{'Lap t2/sv2':>10} | {'Adj t2/sv2 sp1':>15} | {'Fold m/t2/sv2':>13} | {'Hom K0(b/t2/t3) K1(b/t2)':>24}",
            flush=True,
        )
        print("  " + "-" * 112, flush=True)

        g_out = {}
        for pname, tt in [
            ("ExistsPM", tt_pm), ("Exists2F", tt_2f), ("ExistsHC", tt_hc),
            ("Rand_Unif", tt_ru), ("Rand_DensHC", tt_rd), ("Rand_MonoHC", tt_rm),
        ]:
            c = int_mobius_np(tt, d)
            dyn = run_part3b_gol_dynamics(lib, tt, c, d)
            hom = run_part3a_homology(lib, c, d, do_full_upward=do_hom) if do_hom else None
            g_out[pname] = {"part3B_dynamics": dyn, "part3A_homology": hom}

            jd = dyn["toggle_Jdir"]; wg = dyn["toggle_Gram"]
            lp = dyn["lap_krylov"]; aj = dyn["adj_wave"]; fl = dyn["andfold_hensel"]
            j_str = f"{jd['tor_2']}/{jd['sum_v2']}/{jd['tor_3']}"
            g_str = f"{wg['tor_2']}/{wg['sum_v2']}"
            l_str = f"{lp['tor_2']}/{lp['sum_v2']}"
            a_str = f"{aj['tor_2']}/{aj['sum_v2']} {aj['spread_t1']:.1f}x"
            f_str = f"{fl['max_anf_mult']}/{fl['traj_tor_2']}/{fl['traj_sum_v2']}"
            if hom is not None:
                k0 = hom["K_up_filtration"]["r0"]
                k1 = hom["K_up_filtration"]["r1"]
                h_str = f"{k0['betti_sum']}/{k0['tor_2']}/{k0['tor_3']}  {k1['betti_sum']}/{k1['tor_2']}"
            else:
                h_str = "(d>12)"
            print(
                f"  {pname:<12} | {j_str:>14} {100*jd['cascade_even_frac']:>4.0f}% | {g_str:>11} | "
                f"{l_str:>10} | {a_str:>15} | {f_str:>13} | {h_str:>24}",
                flush=True,
            )
        all_out["graphs"][gname] = g_out

    # 2. Matched d = 12 Tiny P/poly Circuits (direct apples-to-apples comparison vs Octahedron_6 & Cube_8!)
    print("\n--- MATCHED d = 12 TINY P/poly CIRCUITS (Apples-to-Apples vs Octahedron_6 & Cube_8!) ---", flush=True)
    print(
        f"  {'Circuit':<16} | {'Jdir t2/sv2/t3':>14} {'cas%':>5} | {'Gram t2/sv2':>11} | "
        f"{'Lap t2/sv2':>10} | {'Adj t2/sv2 sp1':>15} | {'Fold m/t2/sv2':>13} | {'Hom K0(b/t2/t3) K1(b/t2)':>24}",
        flush=True,
    )
    print("  " + "-" * 116, flush=True)
    for cname, tt in build_tiny_circuits(12, rng):
        c = int_mobius_np(tt, 12)
        dyn = run_part3b_gol_dynamics(lib, tt, c, 12)
        hom = run_part3a_homology(lib, c, 12, do_full_upward=True)
        all_out["tiny_circuits_d12"][cname] = {"part3B_dynamics": dyn, "part3A_homology": hom}

        jd = dyn["toggle_Jdir"]; wg = dyn["toggle_Gram"]
        lp = dyn["lap_krylov"]; aj = dyn["adj_wave"]; fl = dyn["andfold_hensel"]
        k0 = hom["K_up_filtration"]["r0"]; k1 = hom["K_up_filtration"]["r1"]
        j_str = f"{jd['tor_2']}/{jd['sum_v2']}/{jd['tor_3']}"
        g_str = f"{wg['tor_2']}/{wg['sum_v2']}"
        l_str = f"{lp['tor_2']}/{lp['sum_v2']}"
        a_str = f"{aj['tor_2']}/{aj['sum_v2']} {aj['spread_t1']:.1f}x"
        f_str = f"{fl['max_anf_mult']}/{fl['traj_tor_2']}/{fl['traj_sum_v2']}"
        h_str = f"{k0['betti_sum']}/{k0['tor_2']}/{k0['tor_3']}  {k1['betti_sum']}/{k1['tor_2']}"
        print(
            f"  {cname:<16} | {j_str:>14} {100*jd['cascade_even_frac']:>4.0f}% | {g_str:>11} | "
            f"{l_str:>10} | {a_str:>15} | {f_str:>13} | {h_str:>24}",
            flush=True,
        )

    payload = {
        "meta": {"experiment": "exp3_cutfree_gol_crease_dynamics", "elapsed_s": round(time.time() - t0, 2)},
        "results": all_out,
    }
    out_path = "/content/exp3_results.json"
    if os.path.isdir("/content"):
        with open(out_path, "w") as f:
            json.dump(payload, f, separators=(",", ":"))
        print(f"\nSaved {out_path} ({os.path.getsize(out_path)} bytes)", flush=True)
    print(f"Total Exp 3 elapsed: {payload['meta']['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
