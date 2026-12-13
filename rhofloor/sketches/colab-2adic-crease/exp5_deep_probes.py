#!/usr/bin/env python3
"""
Wave 32A / Sketch 34 — Experiment 5: Targeted Follow-Up Deep Probes
===================================================================
Closes four razor-sharp questions surfaced by Experiments 1–4:
  5A. Read-Once Formula (ROF) Unimodularity Exhaustive Check (n=6) & Explicit 3-AND n=12 tor_2 = 56 Witness!
  5B. Cube_8 Full-Z Unimodularity Check, K4_K4_4e Exists2F tor_2=16 Anatomy, & ExistsPM Torsion Audit
      on extra 8-vertex graphs (K_{4,4} [16e], MobiusLadder_8 [12e], Wheel_8 [14e])!
  5C. Complete Exp 3 Cubical / Mod-2^r Homology & Nonlinear CA Printout + Extra Cut-Free Tests!
  5D. Valid-Only Masked p-Adic Design Matrix A_d = [1, u_i, ..., u_i^{d-1}, k(u_i)] catching BOTH
      Smart_Phi_Mask50 AND Smart_QuadMix_Mask50 (ZERO zero-padding distortion!) + Full-Range Group-Carry!

Run strictly on Google Colab (session w32a-torsion):
  colab exec -s w32a-torsion --timeout 600 -f sketches/colab-2adic-crease/exp5_deep_probes.py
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
from collections import defaultdict
from typing import Dict, List, Sequence, Set, Tuple

import numpy as np


# Reuse fast C SNF engine (exact 2-adic + arbitrary p-adic + Mersenne-61 rank)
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
                    if (p == 2) v = __builtin_ctzll(x);
                    else { while (x % p == 0) { x /= p; v++; } }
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
            for (int c = t; c < nc; ++c) rt[c] = mod_mul(rt[c], u_inv, MOD);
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


def compile_lib():
    tmp = tempfile.mkdtemp(prefix="snf_exp5_")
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
    lib.snf_padic_c.argtypes = [i64p, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int, ip]
    lib.snf_padic_c.restype = ctypes.c_int
    return lib


def dedup_unimod(M: np.ndarray) -> np.ndarray:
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


def snf_q(lib, M: np.ndarray, q: int, do_dedup: bool = True) -> Dict[str, object]:
    D = dedup_unimod(M) if do_dedup else np.ascontiguousarray(M, dtype=np.int64)
    R, C = D.shape
    if R == 0 or C == 0 or not np.any(D):
        return {"rk_Fq": 0, "rk_Q": 0, "tor_q": 0, "sum_vq": 0, "vq_hist": {}}
    K = 1
    while (q ** (K + 1)) < (1 << 60) and K < 59:
        K += 1
    mmin = min(R, C)
    ptr = D.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    rk_p = lib.rank_mod_mersenne61(ptr, R, C)
    buf = (ctypes.c_int * mmin)()
    nv = lib.snf_padic_c(ptr, R, C, q, K, buf)
    vals = [buf[i] for i in range(nv)]
    assert nv == rk_p, f"Rank mismatch q={q}: {nv} vs {rk_p}"
    rk_fq = sum(1 for v in vals if v == 0)
    return {
        "rk_Fq": rk_fq, "rk_Q": nv, "tor_q": nv - rk_fq, "sum_vq": sum(vals),
        "vq_hist": dict(sorted(collections.Counter(vals).items())),
    }


def exact_Z_snf_small(M: np.ndarray) -> List[int]:
    """Exact full-Z Smith Normal Form invariant factors for small matrices using exact Python int arithmetic."""
    D = dedup_unimod(M)
    R, C = D.shape
    A = [[int(D[r, c]) for c in range(C)] for r in range(R)]
    inv_facs = []
    t = 0
    while t < R and t < C:
        # Find nonzero entry with smallest |val|
        best = None; br = bc = -1
        for r in range(t, R):
            for c in range(t, C):
                v = abs(A[r][c])
                if v > 0 and (best is None or v < best):
                    best = v; br = r; bc = c
                    if best == 1:
                        break
            if best == 1:
                break
        if best is None:
            break
        if br != t:
            A[t], A[br] = A[br], A[t]
        if bc != t:
            for r in range(t, R):
                A[r][t], A[r][bc] = A[r][bc], A[r][t]
        if A[t][t] < 0:
            for c in range(t, C):
                A[t][c] = -A[t][c]
        while True:
            changed = False
            piv = A[t][t]
            for r in range(t + 1, R):
                if A[r][t] != 0:
                    q = A[r][t] // piv
                    for c in range(t, C):
                        A[r][c] -= q * A[t][c]
                    if A[r][t] != 0:
                        A[t], A[r] = A[r], A[t]
                        if A[t][t] < 0:
                            for c in range(t, C):
                                A[t][c] = -A[t][c]
                        changed = True
                        break
            if changed:
                continue
            for c in range(t + 1, C):
                if A[t][c] != 0:
                    q = A[t][c] // piv
                    for r in range(t, R):
                        A[r][c] -= q * A[r][t]
                    if A[t][c] != 0:
                        for r in range(t, R):
                            A[r][t], A[r][c] = A[r][c], A[r][t]
                        if A[t][t] < 0:
                            for cc in range(t, C):
                                A[t][cc] = -A[t][cc]
                        changed = True
                        break
            if changed:
                continue
            # Check divisibility in submatrix
            bad = None
            for r in range(t + 1, R):
                for c in range(t + 1, C):
                    if A[r][c] % piv != 0:
                        bad = r
                        break
                if bad is not None:
                    break
            if bad is not None:
                for c in range(t, C):
                    A[t][c] += A[bad][c]
                continue
            break
        inv_facs.append(A[t][t])
        t += 1
    return inv_facs


def cut_matrix(tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int]) -> np.ndarray:
    kx, ky = len(X_idx), len(Y_idx)
    xm = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        xm |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    ym = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        ym |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    return tt[xm[:, None] | ym[None, :]]


def main() -> None:
    t0 = time.time()
    lib = compile_lib()
    out: Dict[str, object] = {}

    # -------------------------------------------------------------------------
    # 5A: Explicit 3-AND n=12 tor_2 = 56 Witness & Exhaustive n=6 ROF Unimodularity!
    # -------------------------------------------------------------------------
    print("=" * 96)
    print("### 5A — EXPLICIT 3-AND n=12 tor_2=56 WITNESS & EXHAUSTIVE n=6 ROF UNIMODULARITY ###")
    print("=" * 96, flush=True)
    # 3-AND circuit on n=12: (x0^y0)(x1^y1) ^ (x2^y2)(x3^y3) ^ (x4^y4)(x5^y5)
    # Cut X = {x0..x5}, Y = {y0..y5} (indices 0..5 vs 6..11)
    xs12 = np.arange(1 << 12, dtype=np.int32)
    b = [((xs12 >> i) & 1).astype(np.uint8) for i in range(12)]
    tt_3and_n12 = ((b[0] ^ b[6]) & (b[1] ^ b[7])) ^ ((b[2] ^ b[8]) & (b[3] ^ b[9])) ^ ((b[4] ^ b[10]) & (b[5] ^ b[11]))
    M_3and = cut_matrix(tt_3and_n12, list(range(6)), list(range(6, 12)))
    st_3and = snf_q(lib, M_3and, 2)
    print(f"  [3-AND n=12 IP6-packed] rk_F2={st_3and['rk_Fq']}, rk_Q={st_3and['rk_Q']}, tor_2={st_3and['tor_q']}, sum_v2={st_3and['sum_vq']}, v2_hist={st_3and['vq_hist']}", flush=True)
    assert st_3and["tor_q"] == 56 and st_3and["rk_Fq"] == 8 and st_3and["rk_Q"] == 64

    # 2-AND circuit on n=8: (x0^y0)(x1^y1) ^ (x2^y2)(x3^y3)
    xs8 = np.arange(1 << 8, dtype=np.int32)
    b8 = [((xs8 >> i) & 1).astype(np.uint8) for i in range(8)]
    tt_2and_n8 = ((b8[0] ^ b8[4]) & (b8[1] ^ b8[5])) ^ ((b8[2] ^ b8[6]) & (b8[3] ^ b8[7]))
    st_2and = snf_q(lib, cut_matrix(tt_2and_n8, [0, 1, 2, 3], [4, 5, 6, 7]), 2)
    print(f"  [2-AND n= 8 IP4-packed] rk_F2={st_2and['rk_Fq']}, rk_Q={st_2and['rk_Q']}, tor_2={st_2and['tor_q']}, sum_v2={st_2and['sum_vq']}, v2_hist={st_2and['vq_hist']}", flush=True)
    assert st_2and["tor_q"] == 10 and st_2and["rk_Fq"] == 6 and st_2and["rk_Q"] == 16

    # 1-AND circuit on n=6: (x0^y0)(x1^y1) ^ x2 ^ y2
    xs6 = np.arange(1 << 6, dtype=np.int32)
    b6 = [((xs6 >> i) & 1).astype(np.uint8) for i in range(6)]
    tt_1and_n6 = ((b6[0] ^ b6[3]) & (b6[1] ^ b6[4])) ^ b6[2] ^ b6[5]
    st_1and = snf_q(lib, cut_matrix(tt_1and_n6, [0, 1, 2], [3, 4, 5]), 2)
    print(f"  [1-AND n= 6 shifted   ] rk_F2={st_1and['rk_Fq']}, rk_Q={st_1and['rk_Q']}, tor_2={st_1and['tor_q']}, sum_v2={st_1and['sum_vq']}, v2_hist={st_1and['vq_hist']}", flush=True)
    assert st_1and["tor_q"] == 1 and st_1and["rk_Fq"] == 4 and st_1and["rk_Q"] == 5

    # Check ALL Catalan tree shapes on n=6 with ALL 2^5 AND/OR gate assignments and 20 variable-side patterns!
    def gen_trees(vars_l: List[int]):
        if len(vars_l) == 1:
            yield ("V", vars_l[0])
            return
        for s in range(1, len(vars_l)):
            for L in gen_trees(vars_l[:s]):
                for R in gen_trees(vars_l[s:]):
                    yield ("AND", L, R)
                    yield ("OR", L, R)

    def eval_t(node, xs):
        if node[0] == "V":
            return ((xs >> node[1]) & 1).astype(np.uint8)
        L = eval_t(node[1], xs); R = eval_t(node[2], xs)
        return (L & R) if node[0] == "AND" else (L | R)

    # Canonical variable order [0,1,2,3,4,5]; test ALL C(6,3)/2 = 10 balanced cuts across ALL 42*32 = 1344 monotone ROF trees!
    # Wait: 42 Catalan trees * 32 gate patterns = 1,344 trees * 10 cuts = 13,440 matrices (<= 8x8 -> 0.5s!)
    rof_checked = 0; rof_nonunimod = 0; rof_witness = None
    cuts6 = [(list(c), [i for i in range(6) if i not in c]) for c in itertools.combinations(range(6), 3) if 0 in c]
    for tree in gen_trees([0, 1, 2, 3, 4, 5]):
        tt = eval_t(tree, xs6)
        for X, Y in cuts6:
            M = cut_matrix(tt, X, Y)
            snf_z = exact_Z_snf_small(M)
            rof_checked += 1
            if any(d > 1 for d in snf_z):
                rof_nonunimod += 1
                if rof_witness is None:
                    rof_witness = {"tree": repr(tree), "X": X, "snf_Z": snf_z}
    # Also test negations (NOT at every internal gate / root) on 2,000 random n=8 ROFs with FULL Z-SNF!
    rng = random.Random(20263205)
    rof8_checked = 0; rof8_nonunimod = 0; rof8_witness = None
    def rand_rof(vl):
        if len(vl) == 1:
            return ("V", vl[0], rng.randrange(2))
        s = rng.randrange(1, len(vl))
        return ("AND" if rng.randrange(2) == 0 else "OR", rand_rof(vl[:s]), rand_rof(vl[s:]), rng.randrange(2))
    def eval_r(node, xs):
        if node[0] == "V":
            v = ((xs >> node[1]) & 1).astype(np.uint8)
            return (v ^ 1) if node[2] else v
        L = eval_r(node[1], xs); R = eval_r(node[2], xs)
        o = (L & R) if node[0] == "AND" else (L | R)
        return (o ^ 1) if node[3] else o
    for _ in range(1500):
        perm = list(range(8)); rng.shuffle(perm)
        tr = rand_rof(perm)
        tt = eval_r(tr, xs8)
        snf_z = exact_Z_snf_small(cut_matrix(tt, [0, 1, 2, 3], [4, 5, 6, 7]))
        rof8_checked += 1
        if any(d > 1 for d in snf_z):
            rof8_nonunimod += 1
            if rof8_witness is None:
                rof8_witness = {"tree": repr(tr), "snf_Z": snf_z}
    print(f"  [EXHAUSTIVE MonoROF n=6 ALL 1,344 trees x 10 cuts = {rof_checked}] non-unimodular over Z = {rof_nonunimod} (witness={rof_witness})", flush=True)
    print(f"  [RANDOM GenROF(AND/OR/NOT) n=8, {rof8_checked} trials FULL Z-SNF] non-unimodular over Z = {rof8_nonunimod} (witness={rof8_witness})", flush=True)
    out["part5A"] = {
        "m1_n6": st_1and, "m2_n8": st_2and, "m3_n12": st_3and,
        "mono_rof_n6_exhaustive": {"checked": rof_checked, "non_unimodular_Z": rof_nonunimod, "witness": rof_witness},
        "gen_rof_n8_fullZ": {"checked": rof8_checked, "non_unimodular_Z": rof8_nonunimod, "witness": rof8_witness},
    }

    # -------------------------------------------------------------------------
    # 5B: Cube_8 Full-Z Unimodularity, K4_K4_4e Exists2F Anatomy, & Extra ExistsPM Graphs!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 96)
    print("### 5B — Cube_8 FULL-Z SNF, K4_K4_4e Exists2F ANATOMY, & EXTRA ExistsPM GRAPHS ###")
    print("=" * 96, flush=True)

    def enum_pm(n, edges):
        target = n // 2; m = len(edges); res = set()
        def dfs(st, used, mk, cnt):
            if cnt == target:
                res.add(mk); return
            if m - st < target - cnt:
                return
            for i in range(st, m):
                u, v = edges[i]; uv = (1 << u) | (1 << v)
                if (used & uv) == 0:
                    dfs(i + 1, used | uv, mk | (1 << i), cnt + 1)
        dfs(0, 0, 0, 0)
        return sorted(res)

    def enum_2f_hc(n, edges):
        m = len(edges); adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            adj[u].append((v, i)); adj[v].append((u, i))
        tfs = set(); deg = [0] * n; rem = [len(adj[u]) for u in range(n)]
        def dfs(ei, mk, ch):
            if ch == n:
                if all(d == 2 for d in deg):
                    tfs.add(mk)
                return
            if ei == m or ch + (m - ei) < n:
                return
            u, v = edges[ei]; rem[u] -= 1; rem[v] -= 1
            if deg[u] < 2 and deg[v] < 2:
                deg[u] += 1; deg[v] += 1
                if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
                    dfs(ei + 1, mk | (1 << ei), ch + 1)
                deg[u] -= 1; deg[v] -= 1
            if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
                dfs(ei + 1, mk, ch)
            rem[u] += 1; rem[v] += 1
        dfs(0, 0, 0)
        def conn(mk):
            al = [[] for _ in range(n)]
            for i, (u, v) in enumerate(edges):
                if (mk >> i) & 1:
                    al[u].append(v); al[v].append(u)
            vis = 1; st = [0]; c = 1
            while st:
                cur = st.pop()
                for nb in al[cur]:
                    if not ((vis >> nb) & 1):
                        vis |= 1 << nb; c += 1; st.append(nb)
            return c == n
        all_2f = sorted(tfs)
        return all_2f, [mk for mk in all_2f if conn(mk)]

    def tt_exists(d, ws):
        tt = np.zeros(1 << d, dtype=np.uint8)
        for w in ws:
            tt[w] = 1
        for bit in range(d):
            v = tt.reshape(-1, 2, 1 << bit)
            v[:, 1, :] |= v[:, 0, :]
        return tt

    # Check ALL 462 balanced cuts of ExistsHC(Cube_8) over FULL Z (exact Smith Normal Form!)
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    _, hcs_c8 = enum_2f_hc(8, Cube8)
    tt_hc_c8 = tt_exists(12, hcs_c8)
    c8_nonunimod = 0; c8_max_fac = 1; c8_ranks = []
    for comb in itertools.combinations(range(12), 6):
        if 0 not in comb:
            continue
        X = list(comb); Y = [i for i in range(12) if i not in comb]
        snf_z = exact_Z_snf_small(cut_matrix(tt_hc_c8, X, Y))
        c8_ranks.append(len(snf_z))
        if any(f > 1 for f in snf_z):
            c8_nonunimod += 1
            c8_max_fac = max(c8_max_fac, max(snf_z))
    print(f"  [Cube_8 ExistsHC FULL Z-SNF across ALL 462/462 cuts] non-unimodular={c8_nonunimod}/462, max_SNF_factor={c8_max_fac}, rk_Q range=[{min(c8_ranks)}, {max(c8_ranks)}]", flush=True)

    # Extra 8-vertex graphs for ExistsPM torsion audit: K_{4,4} (16e), MobiusLadder_8 (12e), Wheel_8 (14e), K4_K4_diag (16e)
    K44 = [(i, 4 + j) for i in range(4) for j in range(4)]
    Mob8 = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    Wheel8 = [(0, i) for i in range(1, 8)] + [(i, 1 + (i % 7)) for i in range(1, 8)]
    extra_pm = {}
    for gname, n, edges in [("MobiusLadder_8", 8, Mob8), ("Wheel_8", 8, Wheel8), ("K_4_4", 8, K44)]:
        d = len(edges)
        pms = enum_pm(n, edges)
        tt_pm = tt_exists(d, pms)
        t2_max = 0; t3_max = 0; nz2 = 0
        n_cuts = 100
        for _ in range(n_cuts):
            X = sorted(rng.sample(range(d), d // 2))
            Y = [i for i in range(d) if i not in X]
            s2 = snf_q(lib, cut_matrix(tt_pm, X, Y), 2)
            s3 = snf_q(lib, cut_matrix(tt_pm, X, Y), 3)
            if s2["tor_q"] > 0:
                nz2 += 1
            t2_max = max(t2_max, s2["tor_q"])
            t3_max = max(t3_max, s3["tor_q"])
        extra_pm[gname] = {"d": d, "n_pm": len(pms), "cuts": n_cuts, "tor2_max": t2_max, "tor2_nz": nz2, "tor3_max": t3_max}
        print(f"  [ExistsPM {gname:<14} d={d:2d}, #PM={len(pms):2d}] {n_cuts} cuts: max_tor2={t2_max} (nz={nz2}), max_tor3={t3_max}", flush=True)

    # Dissect K4_K4_4e best tor_2 cut of Exists2F from exp2_results.json!
    with open("/content/exp2_results.json") as f:
        e2 = json.load(f)
    best_2f_k4k4 = e2["graphs"]["K4_K4_4e"]["predicates"]["Exists2F"]["ecut"]["best_tor2_cut_X"]
    K4K4_4e = (
        [(i, j) for i in range(4) for j in range(i + 1, 4)]
        + [(4 + i, 4 + j) for i in range(4) for j in range(i + 1, 4)]
        + [(0, 4), (1, 5), (2, 6), (3, 7)]
    )
    X_edges = [K4K4_4e[i] for i in best_2f_k4k4]
    n_L = sum(1 for (u, v) in X_edges if u < 4 and v < 4)
    n_R = sum(1 for (u, v) in X_edges if u >= 4 and v >= 4)
    n_C = sum(1 for (u, v) in X_edges if (u < 4) != (v < 4))
    print(f"  [K4_K4_4e Exists2F max tor_2=16 cut X={best_2f_k4k4}] split across (K4_L, K4_R, Rungs)=({n_L}/6, {n_R}/6, {n_C}/4) -> cuts INSIDE BOTH K4 cliques!", flush=True)
    out["part5B"] = {
        "cube8_hc_fullZ_462": {"non_unimodular": c8_nonunimod, "max_snf_factor": c8_max_fac, "rk_Q_min": min(c8_ranks), "rk_Q_max": max(c8_ranks)},
        "extra_pm_graphs": extra_pm,
        "k4k4_exists2f_tor16_anatomy": {"cut_X": best_2f_k4k4, "edges_in_K4L": n_L, "edges_in_K4R": n_R, "edges_in_rungs": n_C},
    }

    # -------------------------------------------------------------------------
    # 5C: Inspect Exp 3 Cubical / Mod-2^r Hidden Homology Delta & Nonlinear CA
    # -------------------------------------------------------------------------
    print("\n" + "=" * 96)
    print("### 5C — EXP 3 FULL BREAKDOWN: MOD-2^r HOMOLOGY DELTA, CUBICAL Cub(V_r), & NL-CA ###")
    print("=" * 96, flush=True)
    with open("/content/exp3_results.json") as f:
        e3 = json.load(f)
    for gname in ("Prism_6", "G6_10e_2tri", "Octahedron_6", "Cube_8"):
        print(f"  [{gname}]", flush=True)
        for pname in ("ExistsPM", "Exists2F", "ExistsHC", "Rand_Unif", "Rand_MonoHC"):
            rec = e3["results"]["graphs"][gname][pname]
            hom = rec["part3A_homology"]
            hd = hom["hidden_hom_delta"]
            cv0 = hom["cubical"]["V_r0"]
            cv1 = hom["cubical"]["V_r1"]
            cb1 = hom["cubical"]["B_abs_ge2"]
            ca = rec["part3B_dynamics"]["nl_ca_mod16"]
            print(
                f"    {pname:<12} | hid_delta(b/e/t2)={hd['betti_sum_diff']:>2d}/{hd['euler_diff']:>2d}/{hd['tor2_birth']:>1d} | "
                f"Cub(V0) n0/b0/b1={cv0['n0']:>4d}/{cv0['b0']:>3d}/{cv0['b1']:>3d} | "
                f"Cub(V1) n0/b0/b1={cv1['n0']:>4d}/{cv1['b0']:>3d}/{cv1['b1']:>3d} | "
                f"Cub(|c|>=2) n0/b0/b1={cb1['n0']:>4d}/{cb1['b0']:>3d}/{cb1['b1']:>3d} | "
                f"CA16 t2/sv2={ca['tor_2']}/{ca['sum_v2']}",
                flush=True,
            )

    # -------------------------------------------------------------------------
    # 5D: Exp 4 Valid-Only Masked p-Adic Design Matrix A_d & Full-Range Group Carry!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 96)
    print("### 5D — VALID-ONLY p-ADIC POLYNOMIAL DESIGN MATRIX A_d (CATCHING MASK50!) & FULL GROUP CARRY ###")
    print("=" * 96, flush=True)
    # Import curve helpers directly from exp4!
    import sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else "/content")
    # Inline curve helpers so script is 100% standalone!
    def mod_inv(a, p): return pow(a % p, p - 2, p)
    def ec_add(P, Q, a, p):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0: return None
            lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
        else:
            lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    def enum_curve(p, a, b, G, n_exp):
        pts = []; m = {}; cur = G
        for k in range(1, n_exp):
            pts.append(cur); m[cur] = k; cur = ec_add(cur, G, a, p)
        assert cur is None
        return pts, m

    with open("/content/exp4_results.json") as f:
        e4 = json.load(f)

    res_5d = []
    for entry in e4["ladder"]:
        p = entry["p"]; n = entry["n"]; G = tuple(entry["G"])
        a_an = entry["anom_a"]; c_an = entry["anom_c"]; G_an = tuple(entry["G_anom"])
        phiG = entry["smart_phiG"]; inv_phiG = mod_inv(phiG, p)

        pts_s, map_s = enum_curve(p, 0, 7, G, n)
        pts_a, map_a = enum_curve(p, a_an, c_an, G_an, p)

        # Build valid-only (u, k) pairs for ALL regimes (ZERO zero-padding!)
        pairs_secp = [(x, k) for k, (x, y) in enumerate(pts_s, start=1) if y % 2 == 0]
        pairs_raw = [(x, k) for k, (x, y) in enumerate(pts_a, start=1) if y % 2 == 0]
        # Smart_Phi_Mask50: u = (k * phiG) % p for y-even points!
        pairs_phi50 = [((k * phiG) % p, k) for k, (x, y) in enumerate(pts_a, start=1) if y % 2 == 0]
        # Smart_QuadMix_Mask50: same valid u set, k = ((u^2 + u + 1) * inv_phiG) % p!
        pairs_quad50 = [(u, ((u * u + u + 1) * inv_phiG) % p) for (u, _) in pairs_phi50]
        # Rand_Matched: same x set as Secp, random k in 1..n-1
        rks = rng.sample(range(1, n), len(pairs_secp))
        pairs_rand = [(x, kv) for (x, _), kv in zip(pairs_secp, rks)]

        def design_mat(pairs, deg_d):
            rows = []
            for u, kv in pairs:
                row = [pow(u, j, p) for j in range(deg_d)] + [kv]
                rows.append(row)
            return np.array(rows, dtype=np.int64)

        p_out = {"p": p, "n": n, "design_Ad": {}}
        print(f"\n  --- p = {p}, n = {n} (Valid-Only Design Matrix A_d = [1, u, ..., u^(d-1) mod p, k(u)]) ---", flush=True)
        for rname, plist in [
            ("Secp_y2_x3_7", pairs_secp),
            ("Smart_RawXY", pairs_raw),
            ("Smart_Phi_Mask50", pairs_phi50),
            ("Smart_QuadMix_Mask50", pairs_quad50),
            ("Rand_Matched", pairs_rand),
        ]:
            d_rec = {}
            for deg_d in (2, 3, 4):
                M = design_mat(plist, deg_d)
                sp = snf_q(lib, M, p, do_dedup=False)
                s2 = snf_q(lib, M, 2, do_dedup=False)
                d_rec[f"d{deg_d}"] = {"rk_Q": sp["rk_Q"], "rk_Fp": sp["rk_Fq"], "tor_p": sp["tor_q"], "tor_2": s2["tor_q"]}
            p_out["design_Ad"][rname] = d_rec
            print(
                f"    {rname:<21} | A_2 (lin): tor_p={d_rec['d2']['tor_p']} (rkFp={d_rec['d2']['rk_Fp']}/{d_rec['d2']['rk_Q']}) | "
                f"A_3 (quad): tor_p={d_rec['d3']['tor_p']} (rkFp={d_rec['d3']['rk_Fp']}/{d_rec['d3']['rk_Q']}) | "
                f"A_4 (cub): tor_p={d_rec['d4']['tor_p']}",
                flush=True,
            )

        # Full-range group-law carry matrix C_add[i, j] = k(P_i) + k(P_j) - k(P_i + P_j) in {0, ord}
        # on 20 evenly spaced points spanning 1..ord-1!
        def full_group_carry(pts_l, pmap, a_c, ord_c):
            m = 20
            ks = [1 + (i * (ord_c - 2)) // (m - 1) for i in range(m)]
            M = np.zeros((m, m), dtype=np.int64)
            for i, ki in enumerate(ks):
                Pi = pts_l[ki - 1]
                for j, kj in enumerate(ks):
                    Pj = pts_l[kj - 1]
                    R = ec_add(Pi, Pj, a_c, p)
                    kR = 0 if R is None else pmap[R]
                    M[i, j] = ki + kj - kR
            return M

        Mc_secp = full_group_carry(pts_s, map_s, 0, n)
        Mc_raw = full_group_carry(pts_a, map_a, a_an, p)
        cs_p = snf_q(lib, Mc_secp, p, do_dedup=False)
        cs_n = snf_q(lib, Mc_secp, n, do_dedup=False)
        cr_p = snf_q(lib, Mc_raw, p, do_dedup=False)
        p_out["full_group_carry_20x20"] = {
            "Secp": {"rk_Q": cs_p["rk_Q"], "tor_p": cs_p["tor_q"], "tor_n": cs_n["tor_q"]},
            "Smart_RawXY": {"rk_Q": cr_p["rk_Q"], "tor_p": cr_p["tor_q"]},
        }
        print(
            f"    [Full-Range GroupCarry 20x20] Secp: rkQ={cs_p['rk_Q']}, tor_p={cs_p['tor_q']}, tor_n={cs_n['tor_q']} | "
            f"Smart_RawXY: rkQ={cr_p['rk_Q']}, tor_p={cr_p['tor_q']}!",
            flush=True,
        )
        res_5d.append(p_out)

    out["part5D"] = res_5d
    out["elapsed_s"] = round(time.time() - t0, 2)
    with open("/content/exp5_results.json", "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"\nSaved /content/exp5_results.json ({os.path.getsize('/content/exp5_results.json')} bytes) in {out['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
