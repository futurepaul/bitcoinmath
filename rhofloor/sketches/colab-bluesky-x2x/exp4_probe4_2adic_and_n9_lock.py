#!/usr/bin/env python3
"""
Wave 30C / Sketch 31 — Experiment 4 (Probe 4: 2-Adic Color-Gradient Fold Creases + n=9 3x3 Pure-Quartic Lock!)
==============================================================================================================
Part 4A — Paul's "Color-Gradient Fold Crease" (Exact Integer Mobius Lift Z[x]/<x_i^2 - x_i>):
  - Exact integer Mobius transform f_tilde(x) = sum_S c_S x^S in Z[x] across all 9 graphs
    (K_4, Prism_6, K_{3,3}, G6_9e_blos, G6_10e_2tri, W_6, Octahedron_6, Cube_8, K_6) and all
    predicates (ExistsPM, Exists2F, ExistsHC, ParityPM, Parity2F, ParityHC, Rand_Unif, Rand_DensHC, Rand_MonoHC)!
  - Measures:
      1. Disappearing-ink degree gap (deg_Z - deg_F2) & hidden even-nonzero monomial ratio!
      2. Exact 2-adic valuation spectrum v_2(c_S), max_v2, max|c_S|, L1_Z, L2_Z, top Euler char c_E!
      3. Hamming-layer spectral gradient & Fourier total influence I(f) / noise sensitivity NS_0.1(f)!
      4. EXACT 2-adic Smith Normal Form (SNF) invariant factors of cut matrix M_f over Z/2^60 Z:
         gives EXACT rank_{F_2}, rank_{Z/4}, rank_{Z/8}, rank_{Z/16}, rank_Q, and 2-adic torsion count!
      5. EXACT bit-plane cut-matrix ranks rk_{F_2}(B^{(k)}) for k = 0, 1, 2, 3 of c_S (Paul's fold creases!)!

Part 4B — Sketch 25's Sharp n = 9 3x3 Tic-Tac-Toe Pure-Quartic Ghost Cliff Prediction:
  - Directly tests f_9^{lock}(x) = e_2^{(3)}(r_0, r_1, r_2) * e_2^{(3)}(c_0, c_1, c_2) on the 3x3 grid!
  - Uses 100%-SOUND, SELF-ASSERTING Lazy-CEGAR CaDiCaL195 out_deg_k solver on the exact tautological
    partition (Depth-2 [~use_z0_in_z1] V Depth-3 [use_z0_in_z1]) PLUS unrestricted m=3, k=3!
  - Computes full 6-rung ghost ladder (bool, k=4, k=3, k=2, formal, synML) and tests companion 3x3 variants!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-bluesky-x2x/exp4_probe4_2adic_and_n9_lock.py
"""

from __future__ import annotations

import collections
import itertools
import json
import math
import multiprocessing
import os
import pickle
import random
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


def ensure_deps() -> None:
    for mod, pkg in [("numpy", "numpy"), ("pysat", "python-sat")]:
        try:
            __import__(mod)
        except ImportError:
            print(f"[setup] Installing {pkg}...", flush=True)
            subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", pkg])


ensure_deps()
import numpy as np  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 1. Graphs, Witness Enumeration, & Integer Mobius Lift
# =============================================================================

def build_graphs() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    G6_9e_blos = K33[:-1] + [(0, 1)]
    G6_10e_2tri = Prism6 + [(0, 4)]
    W6 = [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    K6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    return [
        ("K_4", 4, K4),
        ("Prism_6", 6, Prism6),
        ("K_3_3", 6, K33),
        ("G6_9e_blos", 6, G6_9e_blos),
        ("G6_10e_2tri", 6, G6_10e_2tri),
        ("W_6", 6, W6),
        ("Octahedron_6", 6, Oct6),
        ("Cube_8", 8, Cube8),
        ("K_6", 6, K6),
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


def anf_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    a = tt.astype(np.uint8).copy()
    for bit in range(d):
        a = a.reshape(-1, 2, 1 << bit)
        a[:, 1, :] ^= a[:, 0, :]
    return a.reshape(-1)


def int_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    """Exact multilinear integer polynomial lift f_tilde in Z[x] / <x_i^2 - x_i>."""
    c = tt.astype(np.int64).copy()
    for bit in range(d):
        v = c.reshape(-1, 2, 1 << bit)
        v[:, 1, :] -= v[:, 0, :]
    return c.reshape(-1)


def build_tt_from_witnesses(d: int, masks: Sequence[int], mode: str) -> np.ndarray:
    npts = 1 << d
    if mode == "parity":
        anf = np.zeros(npts, dtype=np.uint8)
        for mk in masks:
            anf[mk] ^= 1
        return anf_mobius_np(anf, d)
    else:
        tt = np.zeros(npts, dtype=np.uint8)
        for mk in masks:
            tt[mk] = 1
        for bit in range(d):
            v = tt.reshape(-1, 2, 1 << bit)
            v[:, 1, :] |= v[:, 0, :]
        return tt


# =============================================================================
# 2. Exact 2-Adic Smith Normal Form (Z/2^60 Z), Bit-Plane Ranks, & Gradients
# =============================================================================

def gf2_rank_int(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def gf2_rank_matrix(M: np.ndarray) -> int:
    R, C = M.shape
    A = M if R <= C else M.T
    rows = []
    for r in range(A.shape[0]):
        v = 0
        row = A[r]
        for c in range(A.shape[1]):
            if row[c]:
                v |= 1 << c
        rows.append(v)
    return gf2_rank_int(rows)


def snf_2adic_valuations(M: np.ndarray, K: int = 60) -> List[int]:
    """
    Compute EXACT 2-adic Smith Normal Form elementary divisor valuations (v_2(d_1) <= ... <= v_2(d_r))
    of integer matrix M over Z / 2^K Z using pure exact Python modular arithmetic.
    Every valuation < K is 100% exact!
    """
    MOD = 1 << K
    MASK = MOD - 1
    R, C = M.shape
    A_np = M if R <= C else M.T
    R, C = A_np.shape
    A = [[int(A_np[r, c]) & MASK for c in range(C)] for r in range(R)]
    vals: List[int] = []
    for t in range(min(R, C)):
        # Find entry with minimum 2-adic valuation in A[t:, t:]
        best_v = K + 1
        br, bc = -1, -1
        for r in range(t, R):
            row = A[r]
            for c in range(t, C):
                x = row[c]
                if x:
                    v = (x & -x).bit_length() - 1
                    if v < best_v:
                        best_v = v
                        br, bc = r, c
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if br == -1:
            break
        if br != t:
            A[t], A[br] = A[br], A[t]
        if bc != t:
            for r in range(t, R):
                A[r][t], A[r][bc] = A[r][bc], A[r][t]
        piv = A[t][t]
        v = best_v
        vals.append(v)
        # Scale row t by odd-part inverse so A[t][t] == 2^v (mod 2^K)
        u = piv >> v
        if u != 1:
            u_inv = pow(u, -1, 1 << (K - v))
            row_t = A[t]
            for c in range(t, C):
                row_t[c] = (row_t[c] * u_inv) & MASK
        # Eliminate column t below row t!
        # Note: after zeroing A[r][t] for all r > t, zeroing A[t][c] for c > t via column ops
        # does NOT modify A[t+1:, t+1:]!
        row_t = A[t]
        for r in range(t + 1, R):
            x = A[r][t]
            if x:
                q = x >> v
                row_r = A[r]
                for c in range(t, C):
                    row_r[c] = (row_r[c] - q * row_t[c]) & MASK
    return vals


def canonical_balanced_vcut(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int]]:
    d = len(edges)
    tx = d // 2
    best = None
    for rest in itertools.combinations(range(1, n), n // 2 - 1):
        VL = {0} | set(rest)
        EL, ER, EC = [], [], []
        for idx, (u, v) in enumerate(edges):
            if u in VL and v in VL:
                EL.append(idx)
            elif u not in VL and v not in VL:
                ER.append(idx)
            else:
                EC.append(idx)
        key = (len(EC), abs(len(EL) - len(ER)), sorted(VL))
        if best is None or key < best[0]:
            need = max(0, min(len(EC), tx - len(EL)))
            X = EL + EC[:need]
            Y = ER + EC[need:]
            if len(X) > tx:
                Y = X[tx:] + Y
                X = X[:tx]
            best = (key, X, Y)
    assert best is not None
    return best[1], best[2]


def build_cut_matrix_any(arr: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int]) -> np.ndarray:
    kx, ky = len(X_idx), len(Y_idx)
    xm = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        xm |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    ym = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        ym |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    return arr[xm[:, None] | ym[None, :]]


def analyze_2adic_fold_crease(d: int, tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int], do_snf: bool = True) -> Dict[str, object]:
    c = int_mobius_np(tt, d)
    # Self-check Mobius mod 2 == ANF
    anf = anf_mobius_np(tt, d)
    assert np.array_equal((c & 1).astype(np.uint8), anf), "Integer Mobius mod 2 != F2 ANF!"

    pop = np.array([x.bit_count() for x in range(1 << d)], dtype=np.int32)
    nz_mask = (c != 0)
    odd_mask = ((c & 1) != 0)
    even_nz_mask = nz_mask & (~odd_mask)

    deg_z = int(np.max(pop[nz_mask])) if np.any(nz_mask) else 0
    deg_f2 = int(np.max(pop[odd_mask])) if np.any(odd_mask) else 0
    nnz_z = int(np.sum(nz_mask))
    nnz_f2 = int(np.sum(odd_mask))
    nnz_hidden = int(np.sum(even_nz_mask))
    crease_frac = round(nnz_hidden / float(nnz_z), 4) if nnz_z > 0 else 0.0

    # Exact 2-adic valuation histogram of nonzero integer coefficients
    v2_hist: Dict[str, int] = collections.Counter()
    max_v2 = -1
    for val in c[nz_mask]:
        av = abs(int(val))
        v = (av & -av).bit_length() - 1
        if v > max_v2:
            max_v2 = v
        kstr = str(v) if v <= 4 else ">=5"
        v2_hist[kstr] += 1

    abs_c = np.abs(c)
    max_abs_c = int(np.max(abs_c)) if len(abs_c) else 0
    l1_z = int(np.sum(abs_c))
    l2_z = round(float(np.sqrt(np.sum(c.astype(np.float64) ** 2))), 2)
    euler_top = int(c[(1 << d) - 1])

    # Hamming-weight L1 gradient & Fourier total influence I(f) & noise sensitivity NS_0.1
    # Total influence = sum_i Pr[f(x) != f(x ^ 2^i)]
    npts = 1 << d
    tot_inf = 0.0
    for i in range(d):
        bit = 1 << i
        # Compare adjacent pairs across bit i
        v = tt.reshape(-1, 2, bit)
        tot_inf += float(np.mean(v[:, 0, :] != v[:, 1, :]))

    # Fourier weights W_k = sum_{|S|=k} f_hat(S)^2 on {0,1}-valued or {-1,+1}-valued f
    # Using {-1,+1}: f_hat(S) = (1/2^d) sum_x (-1)^{f(x) + S.x}, sum f_hat(S)^2 = 1.
    w = (1 - 2 * tt.astype(np.float64)).copy()
    for bit in range(d):
        v = w.reshape(-1, 2, 1 << bit)
        a = v[:, 0, :].copy()
        b = v[:, 1, :].copy()
        v[:, 0, :] = a + b
        v[:, 1, :] = a - b
    fhat = w.reshape(-1) / float(npts)
    fhat2 = fhat ** 2
    # Noise sensitivity at eps = 0.1: NS_eps = (1/2)(1 - sum_S (1-2eps)^|S| fhat(S)^2)
    ns_01 = 0.5 * (1.0 - float(np.sum((0.8 ** pop) * fhat2)))
    # Spectral gradient = sum_{k=1}^d |W_k - W_{k-1}| (total variation of Fourier weight across Hamming layers!)
    layer_w = [float(np.sum(fhat2[pop == k])) for k in range(d + 1)]
    spec_tv = sum(abs(layer_w[k] - layer_w[k - 1]) for k in range(1, d + 1))

    # Cut matrix 2-adic SNF + bit-plane cut ranks!
    M_tt = build_cut_matrix_any(tt, X_idx, Y_idx)
    C_mat = build_cut_matrix_any(c, X_idx, Y_idx)
    rk_f2 = gf2_rank_matrix(M_tt)

    snf_info: Dict[str, object] = {}
    if do_snf:
        vals = snf_2adic_valuations(M_tt, K=60)
        rk_mod2 = sum(1 for v in vals if v == 0)
        rk_mod4 = sum(1 for v in vals if v <= 1)
        rk_mod8 = sum(1 for v in vals if v <= 2)
        rk_mod16 = sum(1 for v in vals if v <= 3)
        rk_q = len(vals)
        assert rk_mod2 == rk_f2, f"SNF mod2 {rk_mod2} != gf2 {rk_f2}!"
        snf_info = {
            "rk_F2": rk_mod2,
            "rk_Z4": rk_mod4,
            "rk_Z8": rk_mod8,
            "rk_Z16": rk_mod16,
            "rk_Q": rk_q,
            "n_2torsion": rk_q - rk_mod2,
            "max_snf_v2": max(vals) if vals else -1,
            "snf_v2_hist": dict(sorted(collections.Counter(vals).items())),
        }
    else:
        snf_info = {"rk_F2": rk_f2, "rk_Z4": -1, "rk_Z8": -1, "rk_Q": -1, "n_2torsion": -1}

    # Entrywise bit-plane cut ranks of |c_S| and exact v2-layer cut ranks!
    abs_C = np.abs(C_mat)
    bp_rks = []
    for k in range(4):
        Bk = ((abs_C >> k) & 1).astype(np.uint8)
        bp_rks.append(gf2_rank_matrix(Bk))
    # Also exact crease-indicator matrix: [c_S != 0 and c_S even]
    crease_mat = ((C_mat != 0) & ((C_mat & 1) == 0)).astype(np.uint8)
    rk_crease_ind = gf2_rank_matrix(crease_mat)

    return {
        "deg_F2": deg_f2,
        "deg_Z": deg_z,
        "deg_gap": deg_z - deg_f2,
        "nnz_F2": nnz_f2,
        "nnz_Z": nnz_z,
        "nnz_hidden": nnz_hidden,
        "crease_frac": crease_frac,
        "max_v2": max_v2,
        "v2_hist": dict(sorted(v2_hist.items())),
        "max_abs_c": max_abs_c,
        "L1_Z": l1_z,
        "L2_Z": l2_z,
        "euler_top": euler_top,
        "tot_inf": round(tot_inf, 4),
        "NS_01": round(ns_01, 4),
        "spec_TV": round(spec_tv, 4),
        "snf": snf_info,
        "bitplane_rkF2": bp_rks,
        "rk_crease_ind": rk_crease_ind,
    }


# =============================================================================
# 3. Part 4B — 100%-SOUND, SELF-ASSERTING Lazy-CEGAR CaDiCaL195 Solver for n=9!
# =============================================================================

GF2R_MOD = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}


class GF2Ext:
    def __init__(self, r: int):
        self.r = r
        self.size = 1 << r
        mod = GF2R_MOD[r]
        self.mul_tbl = [[0] * self.size for _ in range(self.size)]
        for a in range(self.size):
            for b in range(self.size):
                res, aa, bb = 0, a, b
                while bb:
                    if bb & 1:
                        res ^= aa
                    aa <<= 1
                    if aa & self.size:
                        aa ^= mod
                    bb >>= 1
                self.mul_tbl[a][b] = res
        self.inv_tbl = [0] * self.size
        for a in range(1, self.size):
            self.inv_tbl[a] = self.pow(a, self.size - 2)

    def pow(self, a: int, e: int) -> int:
        res, base = 1, a
        while e > 0:
            if e & 1:
                res = self.mul_tbl[res][base]
            base = self.mul_tbl[base][base]
            e >>= 1
        return res


GF2_FIELDS = {r: GF2Ext(r) for r in range(1, 7)}
Poly2 = Set[Tuple[int, ...]]


def poly2_mul(a: Poly2, b: Poly2) -> Poly2:
    if not a or not b:
        return set()
    out: Poly2 = set()
    for m1 in a:
        for m2 in b:
            m = tuple(x + y for x, y in zip(m1, m2))
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def poly2_reduce_bool(p: Poly2) -> Poly2:
    out: Poly2 = set()
    for m in p:
        mr = tuple(1 if e >= 1 else 0 for e in m)
        if mr in out:
            out.remove(mr)
        else:
            out.add(mr)
    return out


def poly2_eval_gf2r(p: Poly2, pt: Sequence[int], r: int) -> int:
    F = GF2_FIELDS[r]
    mul = F.mul_tbl
    acc = 0
    for m in p:
        term = 1
        for i, e in enumerate(m):
            if e:
                val = pt[i]
                if val == 0:
                    term = 0
                    break
                term = mul[term][val if e == 1 else F.pow(val, e)]
        acc ^= term
    return acc


def poly2_max_deg(p: Poly2) -> int:
    return max((sum(m) for m in p), default=0)


def poly2_max_ind_deg(p: Poly2) -> int:
    return max((max(m) for m in p), default=0)


def circuit_expand_formal(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int]
) -> Tuple[List[Poly2], List[Poly2]]:
    wires: List[Poly2] = [{tuple(1 if j == i else 0 for j in range(N))} for i in range(N)]
    gates: List[Poly2] = []
    for t in range(m):
        lp: Poly2 = set(); rp: Poly2 = set()
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lp ^= wires[w]
            if (rm >> w) & 1:
                rp ^= wires[w]
        gp = poly2_mul(lp, rp)
        gates.append(gp)
        wires.append(gp)
    outs: List[Poly2] = []
    zero_m = (0,) * N
    for k, om in enumerate(O_masks):
        op: Poly2 = {zero_m} if c0[k] else set()
        for w in range(N + m):
            if (om >> w) & 1:
                op ^= wires[w]
        outs.append(op)
    return gates, outs


def eval_circuit_bool_bitmask(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_mask: int, c0: int, var_tt_bits: Sequence[int]
) -> int:
    all_ones = (1 << (1 << N)) - 1
    wires = list(var_tt_bits)
    for t in range(m):
        lv = 0; rv = 0
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lv ^= wires[w]
            if (rm >> w) & 1:
                rv ^= wires[w]
        wires.append(lv & rv)
    out = all_ones if c0 else 0
    for w in range(N + m):
        if (O_mask >> w) & 1:
            out ^= wires[w]
    return out


def format_circuit(N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int], var_names: Optional[Sequence[str]] = None) -> str:
    def wstr(mask: int) -> str:
        terms = [var_names[i] if var_names else f"x{i}" for i in range(N) if (mask >> i) & 1]
        terms += [f"z{s}" for s in range(m) if (mask >> (N + s)) & 1]
        return " + ".join(terms) if terms else "0"
    lines = [f"z{t} = ({wstr(L_masks[t])}) * ({wstr(R_masks[t])})" for t in range(m)]
    for k, om in enumerate(O_masks):
        s = wstr(om)
        if c0[k]:
            s = ("1 + " + s) if s != "0" else "1"
        lines.append(f"y{k} = {s}")
    return " ; ".join(lines)


def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]) -> None:
    cur = list(lits)
    while len(cur) > 3:
        a, b, c = cur[0], cur[1], cur[2]
        t = next_var[0]; next_var[0] += 1
        clauses.append([-t, a, b, c]); clauses.append([-t, a, -b, -c])
        clauses.append([-t, -a, b, -c]); clauses.append([-t, -a, -b, c])
        clauses.append([t, -a, -b, -c]); clauses.append([t, -a, b, c])
        clauses.append([t, a, -b, c]); clauses.append([t, a, b, -c])
        cur = [t] + cur[3:]
    n = len(cur)
    if n == 0:
        if rhs:
            clauses.append([])
    elif n == 1:
        clauses.append([cur[0] if rhs else -cur[0]])
    elif n == 2:
        a, b = cur
        if rhs == 0:
            clauses.append([-a, b]); clauses.append([a, -b])
        else:
            clauses.append([a, b]); clauses.append([-a, -b])
    else:
        a, b, c = cur
        if rhs == 0:
            clauses.append([-a, -b, -c]); clauses.append([-a, b, c])
            clauses.append([a, -b, c]); clauses.append([a, b, -c])
        else:
            clauses.append([a, b, c]); clauses.append([a, -b, -c])
            clauses.append([-a, b, -c]); clauses.append([-a, -b, c])


def add_lex_order_bits(clauses: List[List[int]], va: List[int], vb: List[int], strict: bool, next_var: List[int]) -> None:
    W = len(va)
    eq_prev = None
    for w in range(W):
        a, b = va[w], vb[w]
        if eq_prev is None:
            clauses.append([-a, b])
            if w < W - 1 or strict:
                eq_cur = next_var[0]; next_var[0] += 1
                clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, -a, -b]); clauses.append([eq_cur, a, b])
                eq_prev = eq_cur
        else:
            clauses.append([-eq_prev, -a, b])
            if w < W - 1:
                eq_cur = next_var[0]; next_var[0] += 1
                clauses.append([-eq_cur, eq_prev])
                clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, -eq_prev, -a, -b]); clauses.append([eq_cur, -eq_prev, a, b])
                eq_prev = eq_cur
            elif strict:
                clauses.append([-eq_prev, -a]); clauses.append([-eq_prev, b])


def add_cond_lex_le(clauses: List[List[int]], cond_lit: int, va: List[int], vb: List[int], next_var: List[int]) -> None:
    W = len(va)
    eq_prev = cond_lit
    for w in range(W):
        a, b = va[w], vb[w]
        clauses.append([-eq_prev, -a, b])
        if w < W - 1:
            eq_cur = next_var[0]; next_var[0] += 1
            clauses.append([-eq_cur, eq_prev])
            clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
            clauses.append([eq_cur, -eq_prev, -a, -b]); clauses.append([eq_cur, -eq_prev, a, b])
            eq_prev = eq_cur


def lagrange_weights_gf2r(F: GF2Ext, pts: Sequence[int]) -> List[int]:
    ws = []
    for a in pts:
        denom = 1
        for b in pts:
            if b != a:
                denom = F.mul_tbl[denom][a ^ b]
        ws.append(F.inv_tbl[denom])
    return ws


def _n9_cadical_worker(
    N: int,
    tt_arr: List[int],
    target_poly: Poly2,
    m: int,
    mode: str,
    k_deg: Optional[int],
    topo: str,
    seed: int,
    out_path: str,
) -> None:
    """
    topo in {'any', 'depth2_z1_indep', 'depth3_z1_uses_z0'}:
      For m == 3, depth2_z1_indep (NOT L_1[z0] AND NOT R_1[z0]) and depth3_z1_uses_z0 (L_1[z0] OR R_1[z0])
      form a 100% tautological excluded-middle partition of ALL m=3 circuits!
    """
    t0 = time.time()
    npts = 1 << N
    c0 = tt_arr[0]
    tt_nc = [v ^ c0 for v in tt_arr]
    zero_m = (0,) * N
    targ_nc = target_poly - {zero_m}

    targ_bits = 0
    for x, b in enumerate(tt_nc):
        if b:
            targ_bits |= 1 << x
    var_tt_bits = []
    for i in range(N):
        blk = ((1 << (1 << i)) - 1) << (1 << i)
        v = blk
        step = 1 << (i + 1)
        while step < npts:
            v |= v << step
            step <<= 1
        var_tt_bits.append(v)

    next_v = [1]

    def new_var() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    R_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    O_v = [new_var() for _ in range(N + m)]
    base_clauses: List[List[int]] = []

    strict_lr = mode in ("bool", "syntactic_ml")
    for t in range(m):
        base_clauses.append(L_v[t])
        base_clauses.append(R_v[t])
        add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    base_clauses.append([O_v[N + m - 1]])
    for s in range(m - 1):
        uses_s = [O_v[N + s]]
        for t in range(s + 1, m):
            uses_s.append(L_v[t][N + s])
            uses_s.append(R_v[t][N + s])
        base_clauses.append(uses_s)
    for t in range(m - 1):
        indep = new_var()
        lt1, rt1 = L_v[t + 1][N + t], R_v[t + 1][N + t]
        base_clauses.append([-indep, -lt1])
        base_clauses.append([-indep, -rt1])
        base_clauses.append([indep, lt1, rt1])
        add_cond_lex_le(base_clauses, indep, L_v[t] + R_v[t], L_v[t + 1][:N + t] + R_v[t + 1][:N + t], next_v)

    if topo == "depth2_z1_indep" and m >= 2:
        base_clauses.append([-L_v[1][N + 0]])
        base_clauses.append([-R_v[1][N + 0]])
    elif topo == "depth3_z1_uses_z0" and m >= 2:
        base_clauses.append([L_v[1][N + 0], R_v[1][N + 0]])

    if mode == "syntactic_ml":
        uses_gate: List[List[int]] = []
        for t in range(m):
            uL = [new_var() for _ in range(N)]
            uR = [new_var() for _ in range(N)]
            uZ = [new_var() for _ in range(N)]
            for i in range(N):
                base_clauses.append([-L_v[t][i], uL[i]])
                base_clauses.append([-R_v[t][i], uR[i]])
                for s in range(t):
                    base_clauses.append([-L_v[t][N + s], -uses_gate[s][i], uL[i]])
                    base_clauses.append([-R_v[t][N + s], -uses_gate[s][i], uR[i]])
                base_clauses.append([-uL[i], -uR[i]])
                base_clauses.append([-uL[i], uZ[i]])
                base_clauses.append([-uR[i], uZ[i]])
            uses_gate.append(uZ)

    def eval_clauses_bool(x_int: int) -> List[List[int]]:
        cls: List[List[int]] = []
        z_v: List[int] = []
        for t in range(m):
            lv = new_var(); rv = new_var()
            l_lits = [lv]; r_lits = [rv]
            for i in range(N):
                if (x_int >> i) & 1:
                    l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
            for s in range(t):
                pl = new_var()
                cls.append([-pl, L_v[t][N + s]]); cls.append([-pl, z_v[s]]); cls.append([-L_v[t][N + s], -z_v[s], pl])
                l_lits.append(pl)
                pr = new_var()
                cls.append([-pr, R_v[t][N + s]]); cls.append([-pr, z_v[s]]); cls.append([-R_v[t][N + s], -z_v[s], pr])
                r_lits.append(pr)
            add_xor_clauses(cls, l_lits, 0, next_v)
            add_xor_clauses(cls, r_lits, 0, next_v)
            zt = new_var()
            cls.append([-zt, lv]); cls.append([-zt, rv]); cls.append([-lv, -rv, zt])
            z_v.append(zt)
        o_lits = [O_v[i] for i in range(N) if (x_int >> i) & 1]
        for t in range(m):
            po = new_var()
            cls.append([-po, O_v[N + t]]); cls.append([-po, z_v[t]]); cls.append([-O_v[N + t], -z_v[t], po])
            o_lits.append(po)
        add_xor_clauses(cls, o_lits, tt_nc[x_int], next_v)
        return cls

    def eval_clauses_ext(pt: Sequence[int], r: int, enforce: bool) -> Tuple[List[List[int]], List[int]]:
        cls: List[List[int]] = []
        F = GF2_FIELDS[r]
        mul_tbl = F.mul_tbl
        z_bits: List[List[int]] = []
        for t in range(m):
            lv_b = [new_var() for _ in range(r)]
            rv_b = [new_var() for _ in range(r)]
            for b in range(r):
                l_lits = [lv_b[b]]; r_lits = [rv_b[b]]
                for i in range(N):
                    if (pt[i] >> b) & 1:
                        l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
                for s in range(t):
                    pl = new_var()
                    a, zb = L_v[t][N + s], z_bits[s][b]
                    cls.append([-pl, a]); cls.append([-pl, zb]); cls.append([-a, -zb, pl])
                    l_lits.append(pl)
                    pr = new_var()
                    a2 = R_v[t][N + s]
                    cls.append([-pr, a2]); cls.append([-pr, zb]); cls.append([-a2, -zb, pr])
                    r_lits.append(pr)
                add_xor_clauses(cls, l_lits, 0, next_v)
                add_xor_clauses(cls, r_lits, 0, next_v)
            out_acc: List[List[int]] = [[] for _ in range(r)]
            for a in range(r):
                for b in range(r):
                    pab = new_var()
                    cls.append([-pab, lv_b[a]]); cls.append([-pab, rv_b[b]]); cls.append([-lv_b[a], -rv_b[b], pab])
                    rm = mul_tbl[1 << a][1 << b]
                    for c in range(r):
                        if (rm >> c) & 1:
                            out_acc[c].append(pab)
            zb_cur = []
            for c in range(r):
                zc = new_var()
                add_xor_clauses(cls, [zc] + out_acc[c], 0, next_v)
                zb_cur.append(zc)
            z_bits.append(zb_cur)
        rhs_val = poly2_eval_gf2r(targ_nc, pt, r) if enforce else 0
        ob = []
        for b in range(r):
            o_lits = [O_v[i] for i in range(N) if (pt[i] >> b) & 1]
            for t in range(m):
                po = new_var()
                a, zb = O_v[N + t], z_bits[t][b]
                cls.append([-po, a]); cls.append([-po, zb]); cls.append([-a, -zb, po])
                o_lits.append(po)
            if enforce:
                add_xor_clauses(cls, o_lits, (rhs_val >> b) & 1, next_v)
            else:
                ov = new_var()
                add_xor_clauses(cls, [ov] + o_lits, 0, next_v)
                ob.append(ov)
        return cls, ob

    rng = random.Random(seed)

    def find_ext_diff(diff: Poly2, zero_idx: Optional[int] = None) -> Tuple[int, Tuple[int, ...]]:
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0 and i != zero_idx]
        pt0 = [0] * N
        for i in supp:
            pt0[i] = 1
        if poly2_eval_gf2r(diff, pt0, 1) != 0:
            return 1, tuple(pt0)
        for _ in range(50):
            pt = [0 if i == zero_idx else rng.getrandbits(1) for i in range(N)]
            if poly2_eval_gf2r(diff, pt, 1) != 0:
                return 1, tuple(pt)
        for r in range(2, 7):
            sz = 1 << r
            for _ in range(150):
                pt = [0] * N
                for i in supp:
                    pt[i] = rng.randrange(1, sz)
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
            for _ in range(300):
                pt = [0 if i == zero_idx else rng.randrange(sz) for i in range(N)]
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
        raise RuntimeError("No ext diff up to GF(2^6)")

    # Smart seed points (all weight-1, weight-2 sample, minimal 1-points, random)
    init_xs: List[int] = []
    seen_x: Set[int] = {0}
    def add_x(x: int) -> None:
        if x not in seen_x and 0 < x < npts:
            seen_x.add(x); init_xs.append(x)

    for i in range(N):
        add_x(1 << i)
    add_x(npts - 1)
    ones = [x for x in range(1, npts) if tt_nc[x] == 1]
    ones.sort(key=lambda x: x.bit_count())
    for x in ones[:14]:
        add_x(x)
    while len(init_xs) < 40:
        add_x(rng.randrange(1, npts))

    rounds = 0; bool_pts = 0; ext_cuts = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for x in init_xs:
            for cl in eval_clauses_bool(x):
                solver.add_clause(cl)
            bool_pts += 1

        while True:
            if not solver.solve():
                with open(out_path, "wb") as f:
                    pickle.dump(("UNSAT", None, time.time() - t0, rounds, bool_pts, ext_cuts), f)
                return
            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = sum((1 << w) for w in range(N + m) if O_v[w] in model)

            cand_bits = eval_circuit_bool_bitmask(N, m, L_sol, R_sol, O_sol, 0, var_tt_bits)
            diff_bits = cand_bits ^ targ_bits
            if diff_bits:
                diffs = []
                tmp = diff_bits
                while tmp:
                    lsb = tmp & -tmp
                    diffs.append(lsb.bit_length() - 1)
                    tmp ^= lsb
                diffs.sort(key=lambda x: x.bit_count())
                pick = [diffs[0]]
                if len(diffs) > 1:
                    pick.append(diffs[-1])
                if len(diffs) > 2:
                    pick.append(rng.choice(diffs[1:-1]))
                for xp in pick:
                    if xp not in seen_x:
                        seen_x.add(xp)
                        for cl in eval_clauses_bool(xp):
                            solver.add_clause(cl)
                        bool_pts += 1
                continue

            gates_f, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, [O_sol], [c0])
            out_f = outs_f[0]
            out_nc = out_f - {zero_m}
            assert poly2_reduce_bool(out_f) == target_poly

            if mode == "bool":
                ghost = out_f ^ target_poly
                sol = {
                    "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                    "D_formal": poly2_max_deg(out_f), "D_ind": poly2_max_ind_deg(out_f),
                    "n_ghost": len(ghost), "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                }
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts, ext_cuts), f)
                return

            if mode == "syntactic_ml":
                assert out_nc == targ_nc and all(poly2_max_ind_deg(g) <= 1 for g in gates_f)
                sol = {
                    "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                    "D_formal": poly2_max_deg(out_f), "D_ind": 1, "n_ghost": 0, "syn_ml": True,
                }
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts, ext_cuts), f)
                return

            if mode == "formal":
                diff_p = out_nc ^ targ_nc
                if not diff_p:
                    sol = {
                        "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                        "D_formal": poly2_max_deg(out_f), "D_ind": poly2_max_ind_deg(out_f),
                        "n_ghost": 0, "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                    }
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts, ext_cuts), f)
                    return
                r_w, pt_w = find_ext_diff(diff_p)
                p_cls, _ = eval_clauses_ext(pt_w, r_w, enforce=True)
                for cl in p_cls:
                    solver.add_clause(cl)
                ext_cuts += 1

            elif mode == "out_deg_k":
                assert k_deg is not None
                viol = None
                for i in range(N):
                    di = max((mon[i] for mon in out_nc), default=0)
                    if di > k_deg:
                        viol = (i, di); break
                if viol is None:
                    ghost = out_f ^ target_poly
                    sol = {
                        "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                        "D_formal": poly2_max_deg(out_f), "D_ind": poly2_max_ind_deg(out_f),
                        "n_ghost": len(ghost), "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                    }
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts, ext_cuts), f)
                    return
                vi, D = viol
                P_D: Poly2 = {tuple(0 if j == vi else e for j, e in enumerate(mon)) for mon in out_nc if mon[vi] == D}
                r_a, pt_a = find_ext_diff(P_D, zero_idx=vi)
                s = 2
                while (1 << s) < max(D + 1, k_deg + 2):
                    s += 1
                r_use = max(s, r_a)
                F = GF2_FIELDS[r_use]

                chosen_S, chosen_W = None, None
                cand_sets = [list(range(k_deg + 2))]
                if F.size > k_deg + 2:
                    for _ in range(12):
                        cand_sets.append(sorted(rng.sample(range(F.size), k_deg + 2)))
                cand_sets.append(list(range(D + 1)))
                for S_pts in cand_sets:
                    ws = lagrange_weights_gf2r(F, S_pts)
                    chk = 0
                    for u, w in zip(S_pts, ws):
                        pt_full = list(pt_a); pt_full[vi] = u
                        val = poly2_eval_gf2r(out_nc, pt_full, r_use)
                        chk ^= F.mul_tbl[w][val]
                    if chk != 0:
                        chosen_S, chosen_W = S_pts, ws; break
                assert chosen_S is not None and chosen_W is not None
                # MANDATORY RUNTIME SOUNDNESS ASSERTION!
                for j in range(k_deg + 1):
                    acc = 0
                    for u, w in zip(chosen_S, chosen_W):
                        acc ^= F.mul_tbl[w][1 if j == 0 else F.pow(u, j)]
                    assert acc == 0, f"UNSOUND out_deg_k cut at j={j}!"

                obs_list = []
                for u in chosen_S:
                    pt_full = list(pt_a); pt_full[vi] = u
                    p_cls, ob = eval_clauses_ext(pt_full, r_use, enforce=False)
                    for cl in p_cls:
                        solver.add_clause(cl)
                    obs_list.append(ob)
                for c in range(r_use):
                    xor_lits: List[int] = []
                    for idx_u, w in enumerate(chosen_W):
                        ob = obs_list[idx_u]
                        for b in range(r_use):
                            if (F.mul_tbl[w][1 << b] >> c) & 1:
                                xor_lits.append(ob[b])
                    tmp_cls: List[List[int]] = []
                    add_xor_clauses(tmp_cls, xor_lits, 0, next_v)
                    for cl in tmp_cls:
                        solver.add_clause(cl)
                ext_cuts += 1


def solve_n9_cadical(
    N: int, tt_np: np.ndarray, target_poly: Poly2, m: int, mode: str,
    timeout_s: float = 45.0, k_deg: Optional[int] = None, topo: str = "any", seed: int = 31,
) -> Tuple[str, Optional[Dict[str, object]], float, int, int, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="bs4_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(
        target=_n9_cadical_worker,
        args=(N, [int(x) for x in tt_np], target_poly, m, mode, k_deg, topo, seed, path),
    )
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try:
            os.remove(path)
        except OSError:
            pass
        return "TIMEOUT", None, time.time() - t0, -1, -1, -1
    try:
        with open(path, "rb") as f:
            res = pickle.load(f)
    except Exception as ex:
        res = (f"ERROR:{ex}", None, time.time() - t0, -1, -1, -1)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return res


def build_f9_lock_tt(variant: str = "canonical") -> Tuple[np.ndarray, Poly2, List[str]]:
    """
    Build the 3x3 Tic-Tac-Toe Pigeonhole Saturation Lock function on N = 9 variables x_{a,b} (idx = 3a + b):
      r_a = x_{a,0} ^ x_{a,1} ^ x_{a,2}
      c_b = x_{0,b} ^ x_{1,b} ^ x_{2,b}
      canonical: e_2^{(3)}(r_0, r_1, r_2) * e_2^{(3)}(c_0, c_1, c_2)
      shifted:   (e_2^{(3)}(r) ^ 1) * (e_2^{(3)}(c) ^ 1)
      raw_prod:  ((r_0 ^ r_1) & (r_1 ^ r_2)) * ((c_0 ^ c_1) & (c_1 ^ c_2))
    """
    names = [f"x{a}{b}" for a in range(3) for b in range(3)]
    tt = np.zeros(512, dtype=np.uint8)
    for x in range(512):
        g = [[(x >> (3 * a + b)) & 1 for b in range(3)] for a in range(3)]
        r = [g[a][0] ^ g[a][1] ^ g[a][2] for a in range(3)]
        c = [g[0][b] ^ g[1][b] ^ g[2][b] for b in range(3)]
        e2r = (r[0] & r[1]) ^ (r[0] & r[2]) ^ (r[1] & r[2])
        e2c = (c[0] & c[1]) ^ (c[0] & c[2]) ^ (c[1] & c[2])
        if variant == "canonical":
            tt[x] = e2r & e2c
        elif variant == "shifted":
            tt[x] = (e2r ^ 1) & (e2c ^ 1)
        elif variant == "raw_prod":
            tt[x] = ((r[0] ^ r[1]) & (r[1] ^ r[2])) & ((c[0] ^ c[1]) & (c[1] ^ c[2]))
        else:
            raise ValueError(variant)
    anf = anf_mobius_np(tt, 9)
    poly = {tuple((int(mk) >> i) & 1 for i in range(9)) for mk in np.nonzero(anf)[0]}
    return tt, poly, names


# =============================================================================
# 4. Main Execution
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 108, flush=True)
    print("WAVE 30C / SKETCH 31 — EXP 4 (PROBE 4A: 2-ADIC FOLD CREASES & PROBE 4B: n=9 3x3 QUARTIC GHOST CLIFF)", flush=True)
    print("=" * 108, flush=True)

    results: Dict[str, object] = {"part4A_2adic": {}, "part4B_n9_lock": {}}

    # -------------------------------------------------------------------------
    # PART 4A: 2-Adic Color-Gradient Fold Creases Across All 9 Graphs
    # -------------------------------------------------------------------------
    print("\n### PART 4A — 2-ADIC COLOR-GRADIENT FOLD CREASES & 2-ADIC SNF CUT-RANK TOWER ###", flush=True)
    graphs = build_graphs()

    for gname, n, edges in graphs:
        tg = time.time()
        d = len(edges)
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs = enumerate_2factor_and_hc_masks(n, edges)
        n_multi = len(twofs) - len(hcs)
        X_idx, Y_idx = canonical_balanced_vcut(n, edges)
        print(f"\n--- {gname} (n={n}, d={d}e, cut {len(X_idx)}|{len(Y_idx)}): #PM={len(pms)}, #2F={len(twofs)}, #HC={len(hcs)}, #MultiRing={n_multi} ---", flush=True)

        tt_epm = build_tt_from_witnesses(d, pms, "exists")
        tt_e2f = build_tt_from_witnesses(d, twofs, "exists")
        tt_ehc = build_tt_from_witnesses(d, hcs, "exists")
        tt_ppm = build_tt_from_witnesses(d, pms, "parity")
        tt_p2f = build_tt_from_witnesses(d, twofs, "parity")
        tt_phc = build_tt_from_witnesses(d, hcs, "parity")

        dens_hc = float(np.mean(tt_ehc))
        rng_np = np.random.default_rng(3400 + d * 19)
        tt_ru = rng_np.integers(0, 2, size=1 << d, dtype=np.uint8)
        tt_rd = (rng_np.random(1 << d) < dens_hc).astype(np.uint8)
        py_rng = random.Random(4400 + d * 19)
        all_ns = list(itertools.combinations(range(d), n))
        rmasks = [sum(1 << e for e in sub) for sub in py_rng.sample(all_ns, min(len(hcs), len(all_ns)))]
        tt_rm = build_tt_from_witnesses(d, rmasks, "exists")

        preds = [
            ("ExistsPM", tt_epm),
            ("Exists2F", tt_e2f),
            ("ExistsHC", tt_ehc),
            ("ParityPM", tt_ppm),
            ("Parity2F", tt_p2f),
            ("ParityHC", tt_phc),
            ("Rand_Unif", tt_ru),
            ("Rand_DensHC", tt_rd),
            ("Rand_MonoHC", tt_rm),
        ]

        g_rec: Dict[str, object] = {"n": n, "d": d, "n_MultiRing": n_multi, "predicates": {}}

        hdr = (
            f"  {'Predicate':<11} | {'dF2':>3} {'dZ':>3} {'gap':>3} | {'nnzF2':>5} {'hid':>5} {'cr%':>5} | "
            f"{'mxV2':>4} {'mx|c|':>5} {'c_E':>5} | {'rk2':>3} {'rk4':>3} {'rk8':>3} {'rkQ':>3} {'tor':>3} | "
            f"{'bp0/1/2/3':>15} {'rkCr':>4} | {'Inf':>5} {'sTV':>5}"
        )
        print(hdr, flush=True)
        print("  " + "-" * (len(hdr) - 2), flush=True)

        for pname, tt in preds:
            # Exact SNF on ALL d <= 12 AND all 6 graph predicates on K_6 (128x256 -> fast enough for graph preds!)
            do_snf = (d <= 12) or (not pname.startswith("Rand_"))
            st = analyze_2adic_fold_crease(d, tt, X_idx, Y_idx, do_snf=do_snf)
            g_rec["predicates"][pname] = st
            sn = st["snf"]
            bp_s = "/".join(str(x) for x in st["bitplane_rkF2"])
            print(
                f"  {pname:<11} | {st['deg_F2']:>3d} {st['deg_Z']:>3d} {st['deg_gap']:>3d} | "
                f"{st['nnz_F2']:>5d} {st['nnz_hidden']:>5d} {100*st['crease_frac']:>5.1f} | "
                f"{st['max_v2']:>4d} {st['max_abs_c']:>5d} {st['euler_top']:>5d} | "
                f"{sn['rk_F2']:>3d} {sn['rk_Z4']:>3d} {sn['rk_Z8']:>3d} {sn['rk_Q']:>3d} {sn['n_2torsion']:>3d} | "
                f"{bp_s:>15} {st['rk_crease_ind']:>4d} | {st['tot_inf']:>5.2f} {st['spec_TV']:>5.2f}",
                flush=True,
            )

        results["part4A_2adic"][gname] = g_rec
        print(f"  [{gname} 4A done in {time.time() - tg:.2f}s]", flush=True)

    # -------------------------------------------------------------------------
    # PART 4B: n = 9 3x3 Tic-Tac-Toe Pure-Quartic Ghost Cliff Test!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 108, flush=True)
    print("### PART 4B — SKETCH 25'S n = 9 3x3 TIC-TAC-TOE LOCK TEST: f_9^{lock} = e_2^{(3)}(r) * e_2^{(3)}(c) ###", flush=True)
    print("=" * 108, flush=True)

    for variant in ("canonical", "shifted", "raw_prod"):
        tt9, poly9, names9 = build_f9_lock_tt(variant)
        deg9 = poly2_max_deg(poly9)
        print(f"\n--- Variant '{variant}': N=9, wt={int(np.sum(tt9))}/512, deg={deg9}, |ANF|={len(poly9)}, deg_bound MC_bool >= {deg9 - 1} ---", flush=True)

        # Verify explicit 3-gate quartic-ghost circuit for canonical f_9^{lock}
        if variant == "canonical":
            # r0=0,1,2; r1=3,4,5; r2=6,7,8; c0=0,3,6; c1=1,4,7; c2=2,5,8
            r0 = 0b000000111; r1 = 0b000111000; r2 = 0b111000000
            c0_m = 0b001001001; c1_m = 0b010010010; c2_m = 0b100100100
            L_exp = [r0 ^ r1, c0_m ^ c1_m, (1 << 9) | r1]
            R_exp = [r1 ^ r2, c1_m ^ c2_m, (1 << 10) | c1_m]
            O_exp = [1 << 11]
            gates_e, outs_e = circuit_expand_formal(9, 3, L_exp, R_exp, O_exp, [0])
            assert poly2_reduce_bool(outs_e[0]) == poly9, "Explicit 3-gate f9_lock circuit mismatch!"
            g_exp = outs_e[0] ^ poly9
            quartic_vars = [names9[i] for i in range(9) if max(m[i] for m in outs_e[0]) >= 4]
            print(
                f"  [Explicit 3-gate witness VERIFIED!] m=3, D_formal={poly2_max_deg(outs_e[0])}, "
                f"D_ind={poly2_max_ind_deg(outs_e[0])}, |G|={len(g_exp)}, quartic_vars={quartic_vars}",
                flush=True,
            )

        v_res: Dict[str, object] = {
            "weight": int(np.sum(tt9)),
            "deg": deg9,
            "n_anf": len(poly9),
            "runs": [],
        }

        if variant == "canonical":
            # Exhaustive tautological partition of ALL m=3 circuits: Depth-2 + Depth-3, plus unrestricted!
            # Plus full 6-rung ladder at m = 4, 5!
            jobs = [
                ("bool", None, 3, "any", 20.0),
                ("out_deg_k", 3, 3, "depth2_z1_indep", 90.0),
                ("out_deg_k", 3, 3, "depth3_z1_uses_z0", 90.0),
                ("out_deg_k", 3, 3, "any", 60.0),
                ("out_deg_k", 3, 4, "any", 25.0),
                ("out_deg_k", 2, 4, "any", 35.0),
                ("formal", None, 4, "any", 35.0),
                ("formal", None, 5, "any", 35.0),
                ("syntactic_ml", None, 5, "any", 25.0),
            ]
        else:
            # Companion lock tests at m = 3, k = 3 (depth2 & depth3)
            jobs = [
                ("bool", None, 3, "any", 15.0),
                ("out_deg_k", 3, 3, "depth2_z1_indep", 45.0),
                ("out_deg_k", 3, 3, "depth3_z1_uses_z0", 45.0),
            ]

        for mode, kd, m, topo, tmo in jobs:
            st, sol, dt, rds, bpts, ecuts = solve_n9_cadical(9, tt9, poly9, m, mode, timeout_s=tmo, k_deg=kd, topo=topo)
            tag = f"{mode}(k={kd})" if kd is not None else mode
            cstr = None
            info = ""
            if st == "SAT" and sol is not None:
                cstr = format_circuit(9, m, sol["L"], sol["R"], sol["O"], sol["c0"], names9)
                info = f"D_form={sol['D_formal']}, D_ind={sol['D_ind']}, |G|={sol['n_ghost']}, synML={sol['syn_ml']} | {cstr}"
            print(
                f"  [{variant}] {tag:<15} m={m} topo={topo:<17}: {st:<7} ({dt:5.2f}s, rds={rds}, bpts={bpts}, ecuts={ecuts}) {info}",
                flush=True,
            )
            v_res["runs"].append({
                "mode": tag, "m": m, "topo": topo, "status": st, "time_s": round(dt, 3),
                "rounds": rds, "bool_pts": bpts, "ext_cuts": ecuts,
                "D_formal": sol["D_formal"] if sol else None,
                "D_ind": sol["D_ind"] if sol else None,
                "n_ghost": sol["n_ghost"] if sol else None,
                "circuit": cstr,
            })

        results["part4B_n9_lock"][variant] = v_res

    print(f"\nTotal elapsed: {time.time() - t_start:.2f}s", flush=True)
    print("===JSON_RESULT_START===", flush=True)
    print(json.dumps(results, separators=(",", ":")), flush=True)
    print("===JSON_RESULT_END===", flush=True)


if __name__ == "__main__":
    main()
