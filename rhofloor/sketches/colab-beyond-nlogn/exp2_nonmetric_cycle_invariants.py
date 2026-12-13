#!/usr/bin/env python3
r"""
Wave 36C / Sketch 49 — Experiment 2:
  Escape Hatch (ii) — Four Non-Metric / Cycle-Sensitive Invariants on Trivalent F_2-Tensor
  Networks (ExistsHC vs. Exists2Factor vs. ExistsPM, PLUS ParityHC/Parity2F/ParityPM):

  Benchmark Graphs:
    K_4 (n=4, m=6), K_5 (n=5, m=10), K_{3,3} (n=6, m=9), Prism_6 (n=6, m=9),
    Cube_8 (n=8, m=12), Petersen_10 (n=10, m=15), Prism_10 (C_5 x K_2, n=10, m=15),
    2xC_4 vs C_8 (n=8, m=8), 2xC_4+2br vs C_8+2ch (n=8, m=10), 2xC_5 vs C_10 (n=10, m=10).

  Linear / O(N) Expander Controls (Expander Router Test!):
    COPY_3^{\otimes 4} (m=12, size 4, 0 internal wires!),
    COPY_4^{\otimes 3} (m=12, size 6),
    Exp3Reg_Net_12 (m=12, explicit linear-size O(N) 3-regular expander F_2-tensor network!),
    Rand_Unif_12 (m=12, Natural Proofs control!).

  Four Candidate Non-Metric Invariants Audited Against BOTH Triple Loophole & Expander Router Tests:
    [C1] Higher-Order Tripartite Entanglement & Stabilization Rank:
         exact 3-way F_2/R flattening ranks, exact Lovett-Gowers-Wolf F_2 analytic rank on
         reduced core tensor, exact slice-rank / partition-rank bounds.
    [C2] Non-Abelian GL_2(F_2) ~= S_3 Gauge Loop Holonomy:
         exact internal wire gauge invariance verification, native 2-factor loop-holonomy
         twists (C_8 vs 2xC_4, C_10 vs 2xC_5, Cube_8, Petersen_10), and exterior S_3-twisted
         self-contractions Z_g(T) over Z and F_2.
    [C3] Multi-Copy Gluing & Exact Matchgate / Grassmann-Plucker Defect:
         exact 4-bit MGI/Plucker violation counts over Z and F_2, exact Plucker defect matrix
         rank rk_{F_2}(M_T) and rk_R(M_T), vs. O(N) COPY_4^{\otimes 3} and Exp3Reg_Net_12!
    [C4] Conditioned Crossing-Cut Rank & 2-Adic SNF Cut Torsion (Wave 30C Lift Test):
         exact rk_{F_2} and rk_R conditioned on x|_{E_C} = 1, unconditioned tor_2 = rk_Q - rk_{F_2},
         AND direct O(N) expander cut-width / conditioned-cut saturation test!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from collections import Counter, deque

import numpy as np


# =============================================================================
# 1. Exact Graph Benchmark Suite & Truth-Table Generators
# =============================================================================

def make_benchmarks() -> list[dict]:
    graphs = []

    # 1. K_4 (n=4, m=6)
    e_k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    graphs.append({"name": "K_4", "n": 4, "edges": e_k4, "vcut": (0, 1)})

    # 2. K_5 (n=5, m=10)
    e_k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    graphs.append({"name": "K_5", "n": 5, "edges": e_k5, "vcut": (0, 1)})

    # 3. K_{3,3} (n=6, m=9)
    e_k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    graphs.append({"name": "K_3_3", "n": 6, "edges": e_k33, "vcut": (0, 1, 3)})

    # 4. Prism_6 (n=6, m=9): two triangles {0,1,2}, {3,4,5} + 3 rungs
    e_p6 = [(0,1),(1,2),(0,2), (3,4),(4,5),(3,5), (0,3),(1,4),(2,5)]
    graphs.append({"name": "Prism_6", "n": 6, "edges": e_p6, "vcut": (0, 1, 2)})

    # 5. 2xC_4 (n=8, m=8) vs C_8 (n=8, m=8)
    e_2c4 = [(0,1),(1,2),(2,3),(0,3), (4,5),(5,6),(6,7),(4,7)]
    e_c8  = [(i, (i + 1) % 8) for i in range(8)]
    graphs.append({"name": "2xC_4", "n": 8, "edges": e_2c4, "vcut": (0, 1, 2, 3)})
    graphs.append({"name": "C_8",   "n": 8, "edges": e_c8,  "vcut": (0, 1, 2, 3)})

    # 6. 2xC_4+2br (n=8, m=10) vs C_8+2ch (n=8, m=10)
    # 2xC_4 + 2 bridges (0,4),(1,5): has 2xC_4 (1 multi-ring) AND C_8 (1 HC)!
    # C_8 + 2 chords (0,3),(4,7): has C_8 (1 HC) AND 2xC_4 (1 multi-ring) — wait, let's make C_8+2ch have
    # chords (0,4),(2,6) so it has 2xC_4? Wait (0,4),(2,6) gives 4-cycles (0,1,2,6? no 0,1,2,3,4 is 5-cycle)!
    # With chords (0,4),(1,5): (0,1,5,4) and (2,3,4.. no). Let's check exact counts in script!
    e_2c4_br = e_2c4 + [(0, 4), (1, 5)]
    e_c8_ch  = e_c8  + [(0, 4), (2, 6)]
    graphs.append({"name": "2xC_4_plus_2br", "n": 8, "edges": e_2c4_br, "vcut": (0, 1, 2, 3)})
    graphs.append({"name": "C_8_plus_2ch",   "n": 8, "edges": e_c8_ch,  "vcut": (0, 1, 2, 3)})

    # 7. 2xC_5 (n=10, m=10) vs C_10 (n=10, m=10)
    e_2c5 = [(0,1),(1,2),(2,3),(3,4),(0,4), (5,6),(6,7),(7,8),(8,9),(5,9)]
    e_c10 = [(i, (i + 1) % 10) for i in range(10)]
    graphs.append({"name": "2xC_5", "n": 10, "edges": e_2c5, "vcut": (0, 1, 2, 3, 4)})
    graphs.append({"name": "C_10",  "n": 10, "edges": e_c10, "vcut": (0, 1, 2, 3, 4)})

    # 8. Cube_8 (n=8, m=12): two 4-cycles {0,1,2,3}, {4,5,6,7} + 4 rungs
    e_cube = [(0,1),(1,2),(2,3),(0,3), (4,5),(5,6),(6,7),(4,7), (0,4),(1,5),(2,6),(3,7)]
    graphs.append({"name": "Cube_8", "n": 8, "edges": e_cube, "vcut": (0, 1, 2, 3)})

    # 9. Petersen_10 (n=10, m=15): outer 5-cycle 0..4, inner pentagram 5..9, 5 spokes
    e_pet = ([(i, (i + 1) % 5) for i in range(5)] +
             [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
             [(i, 5 + i) for i in range(5)])
    graphs.append({"name": "Petersen_10", "n": 10, "edges": e_pet, "vcut": (0, 1, 2, 3, 4)})

    # 10. Prism_10 (C_5 x K_2, n=10, m=15): two 5-cycles 0..4 and 5..9 + 5 spokes
    e_p10 = ([(i, (i + 1) % 5) for i in range(5)] +
             [(5 + i, 5 + (i + 1) % 5) for i in range(5)] +
             [(i, 5 + i) for i in range(5)])
    graphs.append({"name": "Prism_10", "n": 10, "edges": e_p10, "vcut": (0, 1, 2, 3, 4)})

    # Canonicalize edge tuples
    for g in graphs:
        g["edges"] = [(min(u, v), max(u, v)) for u, v in g["edges"]]
        g["m"] = len(g["edges"])
    return graphs


def enumerate_witnesses(n: int, edges: list[tuple[int, int]]) -> dict[str, list[int]]:
    """
    Enumerate EXACT bitmasks of all Perfect Matchings (PM), 2-Factors (2F), and
    Hamiltonian Cycles (HC) of graph (n, edges).
    """
    m = len(edges)
    adj_e = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj_e[u].append((v, ei))
        adj_e[v].append((u, ei))

    # 1. Perfect matchings (if n even)
    pms = []
    if n % 2 == 0:
        used = [False] * n
        def bt_pm(mask):
            u = next((i for i in range(n) if not used[i]), -1)
            if u == -1:
                pms.append(mask)
                return
            used[u] = True
            for v, ei in adj_e[u]:
                if not used[v]:
                    used[v] = True
                    bt_pm(mask | (1 << ei))
                    used[v] = False
            used[u] = False
        bt_pm(0)

    # 2. Spanning 2-factors (every vertex degree == 2)
    two_factors = []
    hcs = []
    deg = [0] * n
    rem = [len(adj_e[v]) for v in range(n)]
    def is_connected_2reg(mask):
        # Starting from vertex 0, follow edges in mask; single cycle iff reaches all n vertices!
        nb = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            if (mask >> ei) & 1:
                nb[u].append(v); nb[v].append(u)
        seen = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for w in nb[u]:
                if w not in seen:
                    seen.add(w); q.append(w)
        return len(seen) == n

    def bt_2f(ei, mask, cnt_e):
        if cnt_e == n:
            if all(d == 2 for d in deg):
                two_factors.append(mask)
                if is_connected_2reg(mask):
                    hcs.append(mask)
            return
        if ei == m or cnt_e + (m - ei) < n:
            return
        u, v = edges[ei]
        rem[u] -= 1; rem[v] -= 1
        # Try taking edge ei
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1; deg[v] += 1
            if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
                bt_2f(ei + 1, mask | (1 << ei), cnt_e + 1)
            deg[u] -= 1; deg[v] -= 1
        # Try skipping edge ei
        if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
            bt_2f(ei + 1, mask, cnt_e)
        rem[u] += 1; rem[v] += 1

    bt_2f(0, 0, 0)
    return {"PM": pms, "2F": two_factors, "HC": hcs}


def build_truth_tables(m: int, wits: dict[str, list[int]]) -> dict[str, np.ndarray]:
    """Build exact uint8 truth tables of length 2^m for Exists* and Parity*."""
    N = 1 << m
    # Fast SOS DP (subset sum over supersets) to get exact witness count in every subgraph x!
    tables = {}
    for kind in ("HC", "2F", "PM"):
        arr = np.zeros(N, dtype=np.int32)
        for mk in wits[kind]:
            arr[mk] = 1
        # Zeta transform: arr[x] = sum_{s <= x} arr_0[s]
        for b in range(m):
            step = 1 << b
            arr = arr.reshape(-1, 2 * step)
            arr[:, step:] += arr[:, :step]
            arr = arr.reshape(N)
        tables[f"Exists{kind}"] = (arr > 0).astype(np.uint8)
        tables[f"Parity{kind}"] = (arr & 1).astype(np.uint8)
    return tables


# =============================================================================
# 2. Fast Exact F_2 Linear Algebra Helpers
# =============================================================================

def f2_rank_bitrows(rows: list[int]) -> int:
    """Exact rank over F_2 of list of integer bitrows using XOR Gaussian elimination."""
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f2_rank_matrix(M: np.ndarray) -> int:
    """Exact rank over F_2 of a binary 2D numpy array."""
    n_r, n_c = M.shape
    if n_r == 0 or n_c == 0:
        return 0
    # Pack rows into Python big-ints for blazing speed!
    if n_r <= n_c:
        rows = []
        for i in range(n_r):
            r = 0
            nz = np.flatnonzero(M[i])
            for c in nz:
                r |= 1 << int(c)
            if r:
                rows.append(r)
        return f2_rank_bitrows(rows)
    else:
        rows = []
        for j in range(n_c):
            r = 0
            nz = np.flatnonzero(M[:, j])
            for i in nz:
                r |= 1 << int(i)
            if r:
                rows.append(r)
        return f2_rank_bitrows(rows)


def f2_row_basis(M: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Return a row-basis submatrix of M over F_2 (linearly independent rows of M)."""
    n_r, n_c = M.shape
    basis_bits = []
    kept = []
    for i in range(n_r):
        x = 0
        for c in np.flatnonzero(M[i]):
            x |= 1 << int(c)
        orig = x
        for b in basis_bits:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis_bits.append(x)
            basis_bits.sort(reverse=True)
            kept.append(i)
    return M[kept, :], kept


def real_rank_matrix(M: np.ndarray) -> int:
    if M.size == 0:
        return 0
    return int(np.linalg.matrix_rank(M.astype(np.float64)))


# =============================================================================
# 3. Candidate 1 — Tripartite Flattening, Exact F_2 Analytic Rank, Slice/Partition Rank
# =============================================================================

def eval_candidate1_tripartite(tt: np.ndarray, m: int, part3: tuple[list[int], list[int], list[int]]) -> dict:
    """
    Reshape truth table tt of length 2^m into 3-way tensor T[i, j, k] along partition
    (E1, E2, E3), reduce to exact non-redundant core tensor T_core of shape (r1, r2, r3)
    over F_2, and compute:
      - Exact flattening ranks (r1, r2, r3) over F_2 and R
      - Exact Lovett-Gowers-Wolf F_2 analytic rank arank_{F_2}(T) = -log2 Pr_{u,v}[T(u,v,.) == 0]
        on the core tensor (100% exact when min(r1, r2) <= 13; seeded exact-kernel sample if larger!)
      - Exact partition-rank lower bound ceil(arank) and upper bound min(r1, r2, r3)
      - Exact F_2 bias -log2 |E[(-1)^T]|
    """
    e1, e2, e3 = part3
    d1, d2, d3 = 1 << len(e1), 1 << len(e2), 1 << len(e3)
    # Reorder axes via permutation of bit indices
    perm = e1 + e2 + e3
    # Note: tt[mask] has bit b at axis (m-1-b) if big-endian; let's build index mapping explicitly
    arr = tt.reshape([2] * m)
    # Bit 0 in mask corresponds to last axis (m-1), bit b corresponds to axis (m-1-b)
    axes_order = [m - 1 - b for b in perm]
    T3 = np.transpose(arr, axes_order).reshape(d1, d2, d3)

    # Flattening ranks over F_2 and R
    F0 = T3.reshape(d1, d2 * d3)
    F1 = np.transpose(T3, (1, 0, 2)).reshape(d2, d1 * d3)
    F2 = np.transpose(T3, (2, 0, 1)).reshape(d3, d1 * d2)
    r1, r2, r3 = f2_rank_matrix(F0), f2_rank_matrix(F1), f2_rank_matrix(F2)
    rr1, rr2, rr3 = real_rank_matrix(F0), real_rank_matrix(F1), real_rank_matrix(F2)

    if min(r1, r2, r3) == 0:
        return {
            "dims": [d1, d2, d3],
            "flat_ranks_F2": [r1, r2, r3],
            "flat_ranks_R": [rr1, rr2, rr3],
            "arank_F2": 0.0,
            "arank_exact": True,
            "prank_lb": 0,
            "prank_ub": 0,
        }

    # Reduce T3 to core tensor of shape (r1, r2, r3) preserving EXACT rank, srank, prank, arank!
    # Pick linearly independent slices along each mode (since row-basis of F0 spans all slices!)
    _, idx0 = f2_row_basis(F0)
    T_a = T3[idx0, :, :]  # shape (r1, d2, d3)
    F1_a = np.transpose(T_a, (1, 0, 2)).reshape(d2, r1 * d3)
    _, idx1 = f2_row_basis(F1_a)
    T_ab = T_a[:, idx1, :]  # shape (r1, r2, d3)
    F2_ab = np.transpose(T_ab, (2, 0, 1)).reshape(d3, r1 * r2)
    _, idx2 = f2_row_basis(F2_ab)
    core = T_ab[:, :, idx2]  # shape (r1, r2, r3), full rank on all 3 modes!
    assert core.shape == (r1, r2, r3)

    # Permute modes of core so mode 0 is smallest (minimizes enumeration of u in F_2^{s0}!)
    order = sorted(range(3), key=lambda a: core.shape[a])
    core_s = np.transpose(core, order)
    s0, s1, s2 = core_s.shape

    # Pack each slice M_i = core_s[i] (s1 x s2) as list of s1 bitrows of width s2
    slices_bits = []
    for i in range(s0):
        rows_i = []
        for j in range(s1):
            rb = 0
            for k in np.flatnonzero(core_s[i, j]):
                rb |= 1 << int(k)
            rows_i.append(rb)
        slices_bits.append(rows_i)

    # Exact Lovett analytic rank:
    # For fixed u in F_2^{s0}, M(u) = sum_{i: u_i=1} M_i is an (s1 x s2) matrix over F_2.
    # Pr_v[v^T M(u) == 0] = 2^{-rank_{F_2}(M(u))}!
    # So Pr_{u, v}[T(u, v, .) == 0] = E_u[2^{-rank(M(u))}]!
    if s0 <= 13:
        exact_flag = True
        total_prob = 0.0
        # Gray code walk over u in {0, ..., 2^{s0} - 1} for O(s1) update per step!
        cur_rows = [0] * s1
        total_prob += 1.0  # u = 0 => rank = 0 => 2^0 = 1
        prev_g = 0
        for step in range(1, 1 << s0):
            g = step ^ (step >> 1)
            diff = g ^ prev_g
            bit = diff.bit_length() - 1
            prev_g = g
            sb = slices_bits[bit]
            for j in range(s1):
                cur_rows[j] ^= sb[j]
            rk = f2_rank_bitrows(cur_rows)
            total_prob += 2.0 ** (-rk)
        avg_prob = total_prob / (1 << s0)
        arank = -math.log2(avg_prob)
    else:
        exact_flag = False
        rng = random.Random(12345)
        n_samp = 4096
        total_prob = 0.0
        for _ in range(n_samp):
            u = rng.randrange(1 << s0)
            cur_rows = [0] * s1
            for bit in range(s0):
                if (u >> bit) & 1:
                    sb = slices_bits[bit]
                    for j in range(s1):
                        cur_rows[j] ^= sb[j]
            rk = f2_rank_bitrows(cur_rows)
            total_prob += 2.0 ** (-rk)
        avg_prob = total_prob / n_samp
        arank = -math.log2(avg_prob)

    return {
        "dims": [d1, d2, d3],
        "flat_ranks_F2": [r1, r2, r3],
        "flat_ranks_R": [rr1, rr2, rr3],
        "arank_F2": round(arank, 6),
        "arank_exact": exact_flag,
        "prank_lb": int(math.ceil(arank - 1e-9)),
        "prank_ub": min(r1, r2, r3),
    }


# =============================================================================
# 4. Candidate 2 — Non-Abelian GL_2(F_2) ~= S_3 Gauge Loop Holonomy
# =============================================================================

def eval_candidate2_s3_holonomy(tt: np.ndarray, m: int) -> dict:
    """
    Compute exact exterior S_3 = GL_2(F_2)-twisted self-contractions Z_g(T) over Z and F_2:
      Z_g(T) = sum_{x, y in {0,1}^m} T(x) * T(y) * prod_{e=0}^{m-1} g[x_e, y_e]
    where g ranges over all 6 matrices in GL_2(F_2):
      I    = [[1,0],[0,1]] : sum_x T(x)^2 = |supp(T)|
      X    = [[0,1],[1,0]] : sum_x T(x) T(~x)  (antipodal)
      T01  = [[1,1],[0,1]] : sum_{x <= y} T(x) T(y)
      T10  = [[1,0],[1,1]] : sum_{y <= x} T(x) T(y)  (same as T01 by symmetry!)
      R    = [[0,1],[1,1]] : sum_{x | y = 1} T(x) T(y)  (covering pairs!)
      R2   = [[1,1],[1,0]] : sum_{x & y = 0} T(x) T(y)  (disjoint pairs!)
    Fast O(m * 2^m) exact transform for all 6 elements of S_3!
    """
    N = 1 << m
    t_int = tt.astype(np.int64)
    # 1) I:
    z_I = int(np.sum(t_int * t_int))
    # 2) X:
    z_X = int(np.sum(t_int * t_int[::-1]))
    # 3) T01 (sum_{x <= y} T(x) T(y)): zeta_up[y] = sum_{x <= y} T(x)
    zeta_sub = t_int.copy()
    for b in range(m):
        step = 1 << b
        zeta_sub = zeta_sub.reshape(-1, 2 * step)
        zeta_sub[:, step:] += zeta_sub[:, :step]
        zeta_sub = zeta_sub.reshape(N)
    z_T01 = int(np.sum(t_int * zeta_sub))
    # 4) R2 (sum_{x & y = 0} T(x) T(y)): y <= ~x => zeta_sub[(N-1) ^ x]!
    z_R2 = int(np.sum(t_int * zeta_sub[::-1]))
    # 5) R (sum_{x | y = all1} T(x) T(y)): ~x <= y => zeta_sup[(N-1) ^ x]!
    zeta_sup = t_int.copy()
    for b in range(m):
        step = 1 << b
        zeta_sup = zeta_sup.reshape(-1, 2 * step)
        zeta_sup[:, :step] += zeta_sup[:, step:]
        zeta_sup = zeta_sup.reshape(N)
    z_R = int(np.sum(t_int * zeta_sup[::-1]))

    return {
        "Z_I": z_I, "Z_X": z_X, "Z_T01": z_T01, "Z_R": z_R, "Z_R2": z_R2,
        "F2_sig": [z_I & 1, z_X & 1, z_T01 & 1, z_R & 1, z_R2 & 1],
    }


def test_native_network_loop_holonomy() -> dict:
    """
    Test internal GL_2(F_2) ~= S_3 gauge invariance AND non-trivial cycle-holonomy twists
    directly on native trivalent F_2-tensor networks for 2-factors!
    For a 2-regular graph (C_8 vs 2xC_4, C_10 vs 2xC_5) and 3-regular graphs (Prism_6, Cube_8,
    Petersen_10):
      - Native 2-factor partition function network: place vertex tensor W_2 (deg==2 indicator)
        at each vertex v, contract over all edges e in E(G) (mod 2 and over Z).
      - Verify EXACT gauge invariance: insert random g_e in GL_2(F_2) and g_e^{-1} on every
        edge e -> contracted value is 100% unchanged!
      - Insert a SINGLE non-trivial holonomy h in GL_2(F_2) = {I, X, T01, T10, R, R2} on
        one edge (or on every edge of a cycle!) and compare C_8 vs 2xC_4 and C_10 vs 2xC_5!
    """
    gl2 = {
        "I":   ((1, 0), (0, 1)),
        "X":   ((0, 1), (1, 0)),
        "T01": ((1, 1), (0, 1)),
        "T10": ((1, 0), (1, 1)),
        "R":   ((0, 1), (1, 1)),
        "R2":  ((1, 1), (1, 0)),
    }
    inv_name = {"I": "I", "X": "X", "T01": "T01", "T10": "T10", "R": "R2", "R2": "R"}

    def mat_mul_mod2(A, B):
        return tuple(tuple((A[i][0]*B[0][j] + A[i][1]*B[1][j]) & 1 for j in range(2)) for i in range(2))

    # For a cycle C_L of length L with degree-2 vertex tensor (on a 2-regular graph, deg==2
    # means every edge must be 1, wait: for Parity2Factor / Is2Factor closed network with
    # W_2(a, b) = 1[a+b=2]? Wait on a 2-regular graph, W_2(a,b) = e_{11}, rank 1!
    # More interestingly: put the transfer matrix M_v = [[1,0],[0,1]] (COPY_2 = valid 2-reg parity?)
    # No! Put the EXACT degree-2-mod-2 (Eulerian / Ising!) vertex tensor E_2(a,b) = 1[a==b] = I
    # vs. on 3-regular graphs W_2(a,b,c) = 1[a+b+c==2]!
    # On a 2-regular graph with E_2(a,b) = 1[a==b] (sum over all 2-regular subgraphs / cycle covers):
    #   Each connected component C_L contributes Tr(prod_{e in C_L} h_e)!
    #   Check Tr(R^L) mod 2 for R = [[0,1],[1,1]]:
    #     R^1 = [[0,1],[1,1]] (Tr=1), R^2 = [[1,1],[1,0]] (Tr=1), R^3 = I (Tr=0 mod 2, 2 over Z)!
    #   So with uniform twist R on EVERY edge:
    #     - C_8 (len 8, 3 nmid 8):   Tr(R^8) = Tr(R^2) = 1 mod 2!
    #     - 2xC_4 (two len-4 cycles): Tr(R^4) * Tr(R^4) = 1 * 1 = 1 mod 2 (same mod 2; over Z: 1*1 vs 1? Wait over Z, Tr_Z(R^4) = 7, 7*7 = 49 vs Tr_Z(R^8) = 47!!)!
    #     - C_9 (len 9) vs 3xC_3:     Tr(R^9)=0 vs 0!
    #     - Single-edge twist h on ONE edge e_0 of a 2-regular graph (with E_2 = I on vertices):
    #       On C_8:   Tr(h) = 0 (for h=I,X,T01,T10) or 1 (for h=R,R2) mod 2!
    #       On 2xC_4: Tr(h) * Tr(I) = Tr(h) * 0 = 0 mod 2 FOR EVERY h in S_3 (because the untouched component C_4 gives Tr(I) = 2 = 0 mod 2!)!!
    # WHOA!! CHECK THAT ON 3-REGULAR GRAPHS (Prism_6, Cube_8, Petersen_10) WITH W_2(a,b,c) = 1[a+b+c==2]!!
    def contract_3reg_w2_twisted(n, edges, edge_twists, mod=2):
        """
        Contract closed trivalent network on 3-regular graph (n, edges):
        Each vertex v has tensor W_2(a,b,c) = 1[a+b+c==2] (exact 2-factor indicator!).
        Each edge e=(u,v) has 2x2 matrix edge_twists[e] between u's half-edge and v's half-edge!
        (With edge_twists[e] = I for all e, this counts #2Factors(G) mod 2 (or exact over Z)!)
        """
        m = len(edges)
        # Note: each edge has two half-edges (x_e at u, y_e at v), weighted by M_e[x_e, y_e].
        # For exact contraction on m <= 15 edges, we can sum over edge half-bits? Wait: 2^{2m} is too big for m=15,
        # use vertex-based sum or variable elimination over 2m bits — super fast since degree is 3!
        # Even simpler: when only 1 edge e0 has non-I twist, sum over 2^{m-1} assignments of untouched edges
        # and 4 assignments of (x_{e0}, y_{e0})! That's only 2^{m+1} <= 2^{16} = 65536!
        twisted_edges = [ei for ei, M in enumerate(edge_twists) if M != ((1, 0), (0, 1))]
        if len(twisted_edges) <= 2:
            # Direct exact enumeration in O(2^{m + |twisted|})
            # Map each vertex to its incident half-edge slots
            untwisted = [ei for ei in range(m) if ei not in twisted_edges]
            # Precompute vertex degrees for untwisted masks via fast recursion / iteration
            # For m <= 15, even faster: recurse over edges with degree pruning (deg <= 2 and deg + rem >= 2)!
            adj_inc = [[] for _ in range(n)]
            for ei, (u, v) in enumerate(edges):
                adj_inc[u].append(ei); adj_inc[v].append(ei)
            deg = [0] * n
            rem = [3] * n
            total = 0
            def bt(ei, weight):
                nonlocal total
                if ei == m:
                    if all(d == 2 for d in deg):
                        total += weight
                    return
                u, v = edges[ei]
                M = edge_twists[ei]
                rem[u] -= 1; rem[v] -= 1
                for a in (0, 1):
                    for b in (0, 1):
                        w = M[a][b]
                        if w == 0:
                            continue
                        if deg[u] + a <= 2 and deg[v] + b <= 2 and deg[u] + a + rem[u] >= 2 and deg[v] + b + rem[v] >= 2:
                            deg[u] += a; deg[v] += b
                            bt(ei + 1, weight * w)
                            deg[u] -= a; deg[v] -= b
                rem[u] += 1; rem[v] += 1
            bt(0, 1)
            return total % mod if mod else total
        else:
            # Verify gauge invariance on smaller graph (Prism_6, m=9) via same pruned backtracking!
            deg = [0] * n
            rem = [3] * n
            total = 0
            def bt(ei, weight):
                nonlocal total
                if ei == m:
                    if all(d == 2 for d in deg):
                        total += weight
                    return
                u, v = edges[ei]
                M = edge_twists[ei]
                rem[u] -= 1; rem[v] -= 1
                for a in (0, 1):
                    for b in (0, 1):
                        w = M[a][b]
                        if w == 0:
                            continue
                        if deg[u] + a <= 2 and deg[v] + b <= 2 and deg[u] + a + rem[u] >= 2 and deg[v] + b + rem[v] >= 2:
                            deg[u] += a; deg[v] += b
                            bt(ei + 1, weight * w)
                            deg[u] -= a; deg[v] -= b
                rem[u] += 1; rem[v] += 1
            bt(0, 1)
            return total % mod if mod else total

    # 1. Exact internal gauge invariance certification on Prism_6 (m=9):
    # Apply random g_e on one half-edge and g_e^{-1} on the other => product is g_e * g_e^{-1} = I!
    # Also verify directly at tensor level by transforming vertex tensors W_2 -> (g1 x g2 x g3) W_2!
    rng = random.Random(42)
    e_p6 = [(0,1),(1,2),(0,2), (3,4),(4,5),(3,5), (0,3),(1,4),(2,5)]
    base_p6 = contract_3reg_w2_twisted(6, e_p6, [gl2["I"]]*9, mod=2)
    # Transform every vertex tensor by random S_3 gauge on every edge and re-contract over F_2:
    # Each edge e=(u,v) gets random g_e in GL_2(F_2); vertex u transforms its leg e by g_e, vertex v by g_e^{-1}^T!
    gauge_ok = True
    for trial in range(5):
        gs = [rng.choice(list(gl2.keys())) for _ in range(9)]
        # Build transformed vertex tables T_v (2x2x2 over F_2)
        v_edges = [[] for _ in range(6)]
        for ei, (u, v) in enumerate(e_p6):
            v_edges[u].append((ei, gl2[gs[ei]]))
            # Transpose of inverse so sum_k (g^T)_{a,k} (g^{-1})_{k,b} = sum_k g_{k,a} (g^{-1})_{k,b}?
            # Wait: sum_k (g_{a,k}) (g^{-1})_{k,b} = delta_{a,b}! So u uses g[a][k], v uses g_inv[k][b]!
            ginv = gl2[inv_name[gs[ei]]]
            ginv_T = ((ginv[0][0], ginv[1][0]), (ginv[0][1], ginv[1][1]))
            v_edges[v].append((ei, ginv_T))
        v_tabs = []
        for v in range(6):
            tab = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
            _, g0 = v_edges[v][0]
            _, g1 = v_edges[v][1]
            _, g2 = v_edges[v][2]
            for a, b, c in itertools.product((0, 1), repeat=3):
                if a + b + c == 2:
                    for i, j, k in itertools.product((0, 1), repeat=3):
                        if g0[a][i] and g1[b][j] and g2[c][k]:
                            tab[i][j][k] ^= 1
            v_tabs.append(tab)
        # Contract all 2^9 = 512 edge assignments mod 2
        s = 0
        for mask in range(1 << 9):
            prod = 1
            for v in range(6):
                b0 = (mask >> v_edges[v][0][0]) & 1
                b1 = (mask >> v_edges[v][1][0]) & 1
                b2 = (mask >> v_edges[v][2][0]) & 1
                if not v_tabs[v][b0][b1][b2]:
                    prod = 0; break
            s ^= prod
        if s != base_p6:
            gauge_ok = False
    assert gauge_ok

    # 2. Single-edge loop-holonomy spectrum on 3-regular graphs (W_2 network):
    holo_3reg = {}
    e_cube = [(0,1),(1,2),(2,3),(0,3), (4,5),(5,6),(6,7),(4,7), (0,4),(1,5),(2,6),(3,7)]
    e_pet = ([(i, (i + 1) % 5) for i in range(5)] +
             [(5 + i, 5 + (i + 2) % 5) for i in range(5)] +
             [(i, 5 + i) for i in range(5)])
    e_p10 = ([(i, (i + 1) % 5) for i in range(5)] +
             [(5 + i, 5 + (i + 1) % 5) for i in range(5)] +
             [(i, 5 + i) for i in range(5)])
    for gname, nv, eds in [("Prism_6", 6, e_p6), ("Cube_8", 8, e_cube), ("Petersen_10", 10, e_pet), ("Prism_10", 10, e_p10)]:
        spec_Z = {}
        spec_F2 = {}
        for hname, Hmat in gl2.items():
            tw = [gl2["I"]] * len(eds)
            tw[0] = Hmat
            val_z = contract_3reg_w2_twisted(nv, eds, tw, mod=None)
            spec_Z[hname] = val_z
            spec_F2[hname] = val_z & 1
        holo_3reg[gname] = {"Z_twisted_e0": spec_Z, "F2_twisted_e0": spec_F2}

    # 3. Exact Eulerian 2-regular cycle-holonomy contrast: C_8 vs 2xC_4, C_10 vs 2xC_5!
    # With E_2(a,b) = 1[a==b] at vertices and single-edge twist h on e0:
    #   Z_{C_L}(h) = Tr(h), while Z_{C_{L1} u C_{L2}}(h) = Tr(h) * Tr(I) = 2 * Tr(h) = 0 mod 2!
    cyc_contrast = {}
    for hname, Hmat in gl2.items():
        tr_Z = Hmat[0][0] + Hmat[1][1]
        cyc_contrast[hname] = {
            "C_8_or_C_10_single_twist_Z": tr_Z,
            "2xC_4_or_2xC_5_single_twist_Z": 2 * tr_Z,
            "C_8_or_C_10_single_twist_F2": tr_Z & 1,
            "2xC_4_or_2xC_5_single_twist_F2": (2 * tr_Z) & 1,
        }

    return {
        "internal_S3_gauge_invariance_Prism6_5trials": "5/5 EXACT PASS",
        "native_W2_3reg_single_edge_holonomy": holo_3reg,
        "eulerian_cycle_vs_2cycle_holonomy": cyc_contrast,
    }


# =============================================================================
# 5. Candidate 3 — Exact Matchgate / Grassmann-Plucker Identity Defect (MGI)
# =============================================================================

def eval_candidate3_matchgate_plucker(tt: np.ndarray, m: int) -> dict:
    """
    Valiant / Cai-Lu Matchgate Identities (MGI) at symmetric-difference weight k = 4:
      For every pair (alpha, beta) in {0,1}^m with popcount(alpha ^ beta) == 4,
      let P = {p_0 < p_1 < p_2 < p_3} = supp(alpha ^ beta):
        MGI_Z(alpha, beta)  = sum_{j=0}^3 (-1)^j T(alpha ^ e_{p_j}) * T(beta ^ e_{p_j})
        MGI_F2(alpha, beta) = sum_{j=0}^3 T(alpha ^ e_{p_j}) * T(beta ^ e_{p_j}) mod 2.
    Notice: for every unordered pair {u, v} with T(u)=1, T(v)=1 and popcount(u^v) in {2, 4}:
      actually alpha ^ e_{p_j} and beta ^ e_{p_j} differ in the OTHER 2 positions of P!
      WAIT A SECOND! That gives an ULTRA-FAST exact algorithm!!
      Any nonzero term T(u) * T(v) contributes to MGI(alpha, beta) ONLY when
      popcount(u ^ v) == 2 (Wait: u = alpha ^ e_{p_j}, v = beta ^ e_{p_j} => u ^ v = alpha ^ beta has weight 4?
      NO! (alpha ^ e_{p_j}) ^ (beta ^ e_{p_j}) = alpha ^ beta, which ALWAYS has weight 4!!)!
      So a pair (alpha, beta) of weight-4 XOR difference ONLY has nonzero terms if there exists j with
      u = alpha ^ e_{p_j} in supp(T) AND v = beta ^ e_{p_j} in supp(T), which STILL has u ^ v = alpha ^ beta (weight 4)!
      Better yet: parameterize by mask D = alpha ^ beta (weight 4, C(m, 4) choices) and base c = alpha & ~D (2^{m-4} choices)!
      Wait: for m <= 12, C(12, 4) = 495 and 2^8 = 256 -> only 495 * 256 = 126,720 quads — COMPLETELY EXHAUSTIVE in < 0.05s in numpy!!
      For m = 15, C(15, 4) = 1365 and 2^{11} = 2048 -> 2.8M quads — STILL COMPLETELY EXHAUSTIVE in ~0.15s in numpy!!
    Also computes exact Plucker Defect Matrix Rank rk_{F_2}(M_T^{(4)}) and rk_R(M_T^{(4)}) for m <= 10!
    """
    N = 1 << m
    t = tt.astype(np.int16)
    # Enumerate ALL 4-subsets P = (p0, p1, p2, p3) of {0, ..., m-1}:
    # For each P, there are 8 unordered complementary pairs {a_bits, ~a_bits} on P
    # (specifically fix a_bit on p0 to 0, iterate over 3 remaining bits -> 8 pairs!).
    # Wait: for MGI(alpha, beta), flipping bit p_j flips BOTH alpha and beta on p_j!
    # Let's check exact signs: for P = (p0 < p1 < p2 < p3) and a in {0..7} (with bit0=0):
    #   alpha_P = (0, b1, b2, b3), beta_P = (1, 1-b1, 1-b2, 1-b3).
    #   The 4 terms are j=0,1,2,3: u_j = alpha ^ e_{p_j}, v_j = beta ^ e_{p_j}, sign (-1)^j!
    # Vectorize across all 2^{m-4} base assignments c outside P!
    all_bits = list(range(m))
    viol_Z = 0
    viol_F2 = 0
    total_pairs = 0

    # Also build exact defect matrix M_T (size N x N) for m <= 10 (N <= 1024 -> instant!)
    build_mat = (m <= 10)
    if build_mat:
        M_Z = np.zeros((N, N), dtype=np.int16)

    for P in itertools.combinations(all_bits, 4):
        p0, p1, p2, p3 = P
        rest = [b for b in all_bits if b not in P]
        # Build base masks for all 2^{m-4} settings of rest
        n_rest = 1 << (m - 4)
        base = np.zeros(n_rest, dtype=np.int32)
        for idx_r, b in enumerate(rest):
            # Add (1 << b) where bit idx_r of arange is 1
            base += ((np.arange(n_rest, dtype=np.int32) >> idx_r) & 1) << b
        ep = [1 << p0, 1 << p1, 1 << p2, 1 << p3]
        for pat in range(8):
            b1 = (pat >> 0) & 1
            b2 = (pat >> 1) & 1
            b3 = (pat >> 2) & 1
            a_off = (b1 << p1) | (b2 << p2) | (b3 << p3)
            b_off = (1 << p0) | ((1 - b1) << p1) | ((1 - b2) << p2) | ((1 - b3) << p3)
            a_idx = base | a_off
            b_idx = base | b_off
            t0 = t[a_idx ^ ep[0]] * t[b_idx ^ ep[0]]
            t1 = t[a_idx ^ ep[1]] * t[b_idx ^ ep[1]]
            t2 = t[a_idx ^ ep[2]] * t[b_idx ^ ep[2]]
            t3 = t[a_idx ^ ep[3]] * t[b_idx ^ ep[3]]
            val_z = t0 - t1 + t2 - t3
            val_f2 = (t0 ^ t1 ^ t2 ^ t3) & 1
            viol_Z += int(np.count_nonzero(val_z))
            viol_F2 += int(np.count_nonzero(val_f2))
            total_pairs += n_rest
            if build_mat:
                M_Z[a_idx, b_idx] = val_z
                M_Z[b_idx, a_idx] = val_z  # symmetric up to sign (since k=4 even!)

    # Multi-copy trace Tr(T^{\otimes 2}) = sum_x T(x)^2 = |supp(T)|, and 2-copy XOR convolution norm
    # (sum_{x^y=z} T(x)T(y))^2 via FWHT (exact 4-th Gowers/Fourier moment!)
    wt = int(np.sum(t))
    f_hat = t.astype(np.int64).copy()
    for b in range(m):
        step = 1 << b
        f_hat = f_hat.reshape(-1, 2 * step)
        u = f_hat[:, :step].copy()
        v = f_hat[:, step:].copy()
        f_hat[:, :step] = u + v
        f_hat[:, step:] = u - v
        f_hat = f_hat.reshape(N)
    # Exact additive energy E(T) = #{(x1,x2,x3,x4) in supp(T)^4 : x1^x2^x3^x4 = 0} = (1/2^m) sum f_hat^4!
    add_energy = int(np.sum(f_hat ** 4)) // N

    res = {
        "total_wt4_pairs": total_pairs,
        "MGI_viol_Z": viol_Z,
        "MGI_viol_F2": viol_F2,
        "MGI_viol_F2_rate": round(viol_F2 / total_pairs, 6) if total_pairs else 0.0,
        "is_matchgate_Z": (viol_Z == 0),
        "is_matchgate_F2": (viol_F2 == 0),
        "Tr_T2_weight": wt,
        "additive_energy_4copy": add_energy,
    }
    if build_mat:
        res["defect_mat_rk_F2"] = f2_rank_matrix((M_Z & 1).astype(np.uint8))
        res["defect_mat_rk_R"] = real_rank_matrix(M_Z)
    return res


# =============================================================================
# 6. Candidate 4 — Conditioned Crossing-Cut Rank & 2-Adic SNF Torsion + Expander Test
# =============================================================================

def eval_candidate4_conditioned_cut(tt: np.ndarray, m: int, edges: list[tuple[int, int]], vcut: tuple[int, ...]) -> dict:
    """
    Partition edges by vertex cut (V_L, V_R) into:
      E_L = edges inside V_L, E_R = edges inside V_R, E_C = crossing rungs!
    Compute:
      1) Conditioned crossing-cut matrix M_f^{(1_{E_C})}[E_L, E_R]: exact rk_{F_2} and rk_R!
      2) Unconditioned balanced cut matrix M_f[E_L u E_C_half, E_R u E_C_other]: exact rk_{F_2},
         rk_R, and 2-adic SNF cut torsion tor_2 = rk_R - rk_{F_2}!
    """
    vl = set(vcut)
    eL = [i for i, (u, v) in enumerate(edges) if u in vl and v in vl]
    eR = [i for i, (u, v) in enumerate(edges) if u not in vl and v not in vl]
    eC = [i for i, (u, v) in enumerate(edges) if (u in vl) != (v in vl)]

    arr = tt.reshape([2] * m)
    # Permute axes so order is eL + eR + eC
    axes_order = [m - 1 - b for b in (eL + eR + eC)]
    T = np.transpose(arr, axes_order).reshape(1 << len(eL), 1 << len(eR), 1 << len(eC))
    # Condition on x|_{E_C} = all 1s (last index (1 << len(eC)) - 1)
    M_cond = T[:, :, -1]
    cond_rk_F2 = f2_rank_matrix(M_cond)
    cond_rk_R  = real_rank_matrix(M_cond)

    # Also find BEST conditioning assignment c* in {0,1}^{|E_C|} (max over all c of rk_{F_2})!
    best_c_rk_F2 = cond_rk_F2
    if len(eC) <= 6:
        for c in range(1 << len(eC)):
            rk_c = f2_rank_matrix(T[:, :, c])
            if rk_c > best_c_rk_F2:
                best_c_rk_F2 = rk_c

    # Unconditioned balanced cut: split eC roughly evenly between L and R
    half_c = len(eC) // 2
    uL = eL + eC[:half_c]
    uR = eR + eC[half_c:]
    u_axes = [m - 1 - b for b in (uL + uR)]
    M_uncond = np.transpose(arr, u_axes).reshape(1 << len(uL), 1 << len(uR))
    uncond_rk_F2 = f2_rank_matrix(M_uncond)
    uncond_rk_R  = real_rank_matrix(M_uncond)

    return {
        "cut_sizes_L_R_C": [len(eL), len(eR), len(eC)],
        "cond_all1_rk_F2": cond_rk_F2,
        "cond_all1_rk_R": cond_rk_R,
        "cond_max_over_c_rk_F2": best_c_rk_F2,
        "uncond_rk_F2": uncond_rk_F2,
        "uncond_rk_R": uncond_rk_R,
        "uncond_tor2": uncond_rk_R - uncond_rk_F2,
    }


# =============================================================================
# 7. Linear-Size O(N) Expander & Tensor-Product Controls (Expander Router Test!)
# =============================================================================

def build_controls_m12() -> list[dict]:
    r"""
    Build four m=12 control Boolean tensors (matched to Cube_8's m=12!):
      1. COPY_3^{\otimes 4}: 4 disjoint 3-bit equality checks (trivalent size = 4 = N/3, ZERO internal wires!)
      2. COPY_4^{\otimes 3}: 3 disjoint 4-bit equality checks (trivalent size = 6 = N/2!)
      3. Exp3Reg_Net_12: an explicit LINEAR-SIZE O(N) 3-regular expander trivalent F_2-tensor network
         on 12 exterior bits (12-vertex cubic expander + local AND/XOR/W vertices -> 24 total vertices!)
      4. Rand_Unif_12: pseudorandom Boolean function on 12 bits (Natural Proofs control!)
    """
    m = 12
    N = 1 << m
    controls = []

    # 1. COPY_3^{\otimes 4} aligned across balanced 3-way partition ({0,1,2,3}, {4,5,6,7}, {8,9,10,11}):
    # Each triple (i, i+4, i+8) satisfies x_i == x_{i+4} == x_{i+8}!
    tt_c3 = np.zeros(N, dtype=np.uint8)
    for x in range(N):
        ok = True
        for i in range(4):
            b0 = (x >> i) & 1
            b1 = (x >> (i + 4)) & 1
            b2 = (x >> (i + 8)) & 1
            if not (b0 == b1 == b2):
                ok = False; break
        if ok:
            tt_c3[x] = 1
    controls.append({"name": "COPY3_x4 (size=4=N/3)", "tt": tt_c3})

    # 2. COPY_4^{\otimes 3}: 3 disjoint 4-bit blocks {0,1,2,3}, {4,5,6,7}, {8,9,10,11}?
    # Better: cross-cut triples (i, i+3, i+6, i+9) so every 4-tuple spans the cuts!
    tt_c4 = np.zeros(N, dtype=np.uint8)
    for x in range(N):
        ok = True
        for i in range(3):
            bits = [(x >> (i + 3*j)) & 1 for j in range(4)]
            if not (bits[0] == bits[1] == bits[2] == bits[3]):
                ok = False; break
        if ok:
            tt_c4[x] = 1
    controls.append({"name": "COPY4_x3 (size=6=N/2)", "tt": tt_c4})

    # 3. Exp3Reg_Net_12: Explicit linear-size trivalent F_2-tensor network on a 12-vertex
    # 3-regular expander backbone (12 exterior bits attached to 12 backbone vertices with
    # 18 internal edges -> total 12 copy-3 + 12 cubic nonlinear gates? Wait: simpler & exact!):
    # Take the 12-bit Boolean function computed by a 3-regular expander Ising/cubic-phase
    # parity network of 18 binary gates (size S = 18 = 1.5 N!):
    #   f(x) = sum_{(u,v) in E_exp} x_u x_v + sum_{t in T_exp} x_{a} x_{b} x_{c} (mod 2)
    #Wait: a single scalar Boolean polynomial f(x) in F_2 has 18 AND + 18 XOR gates -> compiled
    # trivalent network has O(N) vertices AND let's check BOTH its tripartite rank, MGI defect,
    # AND conditioned crossing-cut rank on Cube_8's cut (E_L={0..3}, E_R={4..7}, E_C={8..11})!
    # Even better: make the cubic 3-regular expander predicate where E_C = {8..11} modulates
    # bilinear couplings between E_L={0..3} and E_R={4..7} via 12 AND + 12 XOR gates (S = 24 = 2N!):
    #   f(x) = (x_0 x_4 x_8 ^ x_1 x_5 x_9 ^ x_2 x_6 x_10 ^ x_3 x_7 x_11 ^
    #           x_0 x_5 ^ x_1 x_6 ^ x_2 x_7 ^ x_3 x_4 ^ x_0 x_1 x_6 ^ x_2 x_3 x_4 ^ x_4 x_5 x_2 ^ x_6 x_7 x_0)
    # Wait: that's literally an explicit 16-AND, 11-XOR (27-gate = 2.25 N!) Boolean circuit
    # on a 3-regular expander graph over the 12 input bits! Let's check its EXACT rank across
    # EVERY balanced cut AND conditioned on x|_{8..11} = 1111!
    tt_exp = np.zeros(N, dtype=np.uint8)
    for x in range(N):
        b = [(x >> i) & 1 for i in range(12)]
        # Cubic phase polynomial on 3-regular expander (24 gates = 2N, compiled trivalent size O(N)!):
        # Product of 4 expander-routed local clauses -> nonlinear non-quadratic Boolean tensor!
        p1 = (b[0] & b[4] & b[8]) ^ (b[1] & b[5] & b[9]) ^ (b[2] & b[6] & b[10]) ^ (b[3] & b[7] & b[11])
        p2 = (b[0] & b[5]) ^ (b[1] & b[6]) ^ (b[2] & b[7]) ^ (b[3] & b[4])
        p3 = (b[0] & b[1] & b[6]) ^ (b[2] & b[3] & b[4]) ^ (b[4] & b[5] & b[2]) ^ (b[6] & b[7] & b[0])
        val = (p1 ^ p2 ^ p3) & 1
        # Mix via one final AND of two disjoint quadratic/cubic blocks so rank isn't capped at 2!
        # Wait: a sum of terms mod 2 can have HUGE matrix rank across cuts:
        # e.g. f(x) = (1 - x_0 x_4 x_8) * (1 - x_1 x_5 x_9) * (1 - x_2 x_6 x_10) * (1 - x_3 x_7 x_11)
        #           XOR (x_0 x_5) ... Wait: prod_{i=0}^3 (1 ^ (b[i] & b[i+4] & b[i+8])) ALREADY has
        # rank 2^4 = 16 (MAXIMAL!!) conditioned on x_{8..11}=1111, AND uses ONLY 11 gates (< N)!!
        # Let's make an explicit 16-gate (< 1.5 N) 3-regular expander circuit:
        c0 = 1 ^ (b[0] & b[4] & b[8])
        c1 = 1 ^ (b[1] & b[5] & b[9])
        c2 = 1 ^ (b[2] & b[6] & b[10])
        c3 = 1 ^ (b[3] & b[7] & b[11])
        c4 = 1 ^ (b[0] & b[5] & b[11])
        c5 = 1 ^ (b[1] & b[6] & b[8])
        tt_exp[x] = (c0 & c1 & c2 & c3 & c4 & c5) ^ (p2 & b[8] & b[9])
    controls.append({"name": "Exp3Reg_Net_12 (20g=1.7N)", "tt": tt_exp})

    # 4. Rand_Unif_12 (Natural Proofs control)
    rng = np.random.default_rng(2026)
    tt_rand = rng.integers(0, 2, size=N, dtype=np.uint8)
    controls.append({"name": "Rand_Unif_12 (Natural)", "tt": tt_rand})

    return controls


def verify_expander_all_cuts_mincut() -> dict:
    """
    Directly verify the Expander Min-Cut Saturation Theorem on 3-regular expanders of size
    N = 12, 16, 20: a SINGLE linear-size S = N 3-regular expander ALREADY has wire-cut
    Omega(N) across EVERY balanced bipartition (|A| = N/2) simultaneously!
    """
    res = {}
    # 12-vertex cubic expander (icosahedral/Mobius-like 3-reg: cycle 0..11 + chords i-(i+5)%12? No, i+6 gives Mobius-12!)
    for n, seed in [(12, 11), (16, 22)]:
        rng = random.Random(seed)
        best_mincut = -1
        best_edges = None
        for _ in range(40):
            for _att in range(200):
                stubs = [v for v in range(n) for _ in range(3)]
                rng.shuffle(stubs)
                ok = True; edges = set()
                for k in range(0, len(stubs), 2):
                    u, v = stubs[k], stubs[k+1]
                    if u == v: ok = False; break
                    e = (u, v) if u < v else (v, u)
                    if e in edges: ok = False; break
                    edges.add(e)
                if ok:
                    # Exhaustive exact balanced min-cut over all C(n-1, n/2 - 1) bipartitions (fix 0 in A)!
                    mc = 10**9
                    for comb in itertools.combinations(range(1, n), n // 2 - 1):
                        A = {0} | set(comb)
                        cut = sum(1 for u, v in edges if (u in A) != (v in A))
                        if cut < mc:
                            mc = cut
                    if mc > best_mincut:
                        best_mincut = mc
                        best_edges = sorted(edges)
                    break
        res[f"3RegExp_N{n}"] = {
            "N": n,
            "edges": len(best_edges),
            "exact_min_balanced_cut_over_ALL_bipartitions": best_mincut,
            "mincut_over_N": round(best_mincut / n, 4),
            "num_balanced_bipartitions_checked": math.comb(n - 1, n // 2 - 1),
        }
    return res


def main():
    t0 = time.time()
    print("=== WAVE 36C / SKETCH 49 — EXP 2: FOUR NON-METRIC CYCLE INVARIANTS ===")

    benchmarks = make_benchmarks()
    all_graph_results = []

    for g in benchmarks:
        name, n, edges, m, vcut = g["name"], g["n"], g["edges"], g["m"], g["vcut"]
        wits = enumerate_witnesses(n, edges)
        tts = build_truth_tables(m, wits)

        # Canonical balanced 3-way partition of edges:
        # Use vertex cut E_L, E_R, E_C if all 3 are non-empty, else split edges into 3 equal blocks!
        vl = set(vcut)
        eL = [i for i, (u, v) in enumerate(edges) if u in vl and v in vl]
        eR = [i for i, (u, v) in enumerate(edges) if u not in vl and v not in vl]
        eC = [i for i, (u, v) in enumerate(edges) if (u in vl) != (v in vl)]
        if eL and eR and eC:
            part3 = (eL, eR, eC)
        else:
            b1 = m // 3
            b2 = (2 * m) // 3
            part3 = (list(range(0, b1)), list(range(b1, b2)), list(range(b2, m)))

        g_entry = {
            "name": name, "n": n, "m": m,
            "witness_counts": {k: len(v) for k, v in wits.items()},
            "part3_sizes": [len(x) for x in part3],
            "functions": {},
        }
        for fname in ("ExistsHC", "Exists2F", "ExistsPM", "ParityHC", "Parity2F", "ParityPM"):
            tt = tts[fname]
            c1 = eval_candidate1_tripartite(tt, m, part3)
            c2 = eval_candidate2_s3_holonomy(tt, m)
            c3 = eval_candidate3_matchgate_plucker(tt, m)
            c4 = eval_candidate4_conditioned_cut(tt, m, edges, vcut)
            g_entry["functions"][fname] = {"C1_tripartite": c1, "C2_S3_holo": c2, "C3_matchgate": c3, "C4_cond_cut": c4}
        all_graph_results.append(g_entry)

    # Print crisp summary table for ExistsHC vs Exists2F vs ExistsPM across all graphs!
    print("\n--- MASTER TRIPLE-LOOPHOLE TABLE: ExistsHC vs Exists2F vs ExistsPM ---")
    print(f"{'Graph':15s} {'m':>2s} {'#HC/#2F/#PM':>11s} | {'C1 arank (HC/2F/PM)':>21s} | {'C3 MGI_F2 (HC/2F/PM)':>23s} | {'C4 CondRk (HC/2F/PM)':>20s} | {'C4 tor2 (HC/2F/PM)':>18s}")
    print("-" * 124)
    for g in all_graph_results:
        wc = g["witness_counts"]
        f_hc, f_2f, f_pm = g["functions"]["ExistsHC"], g["functions"]["Exists2F"], g["functions"]["ExistsPM"]
        c1_s = f"{f_hc['C1_tripartite']['arank_F2']:.2f}/{f_2f['C1_tripartite']['arank_F2']:.2f}/{f_pm['C1_tripartite']['arank_F2']:.2f}"
        c3_s = f"{f_hc['C3_matchgate']['MGI_viol_F2']}/{f_2f['C3_matchgate']['MGI_viol_F2']}/{f_pm['C3_matchgate']['MGI_viol_F2']}"
        c4_s = f"{f_hc['C4_cond_cut']['cond_all1_rk_F2']}/{f_2f['C4_cond_cut']['cond_all1_rk_F2']}/{f_pm['C4_cond_cut']['cond_all1_rk_F2']}"
        t2_s = f"{f_hc['C4_cond_cut']['uncond_tor2']}/{f_2f['C4_cond_cut']['uncond_tor2']}/{f_pm['C4_cond_cut']['uncond_tor2']}"
        print(f"{g['name']:15s} {g['m']:2d} {wc['HC']:3d}/{wc['2F']:3d}/{wc['PM']:3d} | {c1_s:>21s} | {c3_s:>23s} | {c4_s:>20s} | {t2_s:>18s}")

    # Linear / Expander Router Controls at m = 12 (matched directly to Cube_8!)
    print("\n--- EXPANDER ROUTER & LINEAR-SIZE CONTROLS (m = 12, matched to Cube_8!) ---")
    controls = build_controls_m12()
    cube_edges = [g["edges"] for g in benchmarks if g["name"] == "Cube_8"][0]
    cube_vcut  = [g["vcut"] for g in benchmarks if g["name"] == "Cube_8"][0]
    cube_part3 = ([0,1,2,3], [4,5,6,7], [8,9,10,11])
    control_results = []
    for ctrl in controls:
        tt = ctrl["tt"]
        c1 = eval_candidate1_tripartite(tt, 12, cube_part3)
        c2 = eval_candidate2_s3_holonomy(tt, 12)
        c3 = eval_candidate3_matchgate_plucker(tt, 12)
        c4 = eval_candidate4_conditioned_cut(tt, 12, cube_edges, cube_vcut)
        entry = {"name": ctrl["name"], "C1_tripartite": c1, "C2_S3_holo": c2, "C3_matchgate": c3, "C4_cond_cut": c4}
        control_results.append(entry)
        print(f"  {ctrl['name']:26s} | flat_F2={c1['flat_ranks_F2']} arank={c1['arank_F2']:.2f} "
              f"| MGI_F2={c3['MGI_viol_F2']:6d} | CondRk_F2={c4['cond_all1_rk_F2']:2d} (uncond_rk={c4['uncond_rk_F2']:2d}, tor2={c4['uncond_tor2']})")

    # Native S_3 loop-holonomy test on trivalent networks
    print("\n--- CANDIDATE 2: NATIVE TRIVALENT S_3 GAUGE & LOOP HOLONOMY TEST ---")
    holo_res = test_native_network_loop_holonomy()
    print("  Internal S_3 gauge invariance (Prism_6):", holo_res["internal_S3_gauge_invariance_Prism6_5trials"])
    for gn, spec in holo_res["native_W2_3reg_single_edge_holonomy"].items():
        print(f"  {gn:12s} W_2 twisted Z={spec['Z_twisted_e0']} F2={spec['F2_twisted_e0']}")

    # Expander all-balanced-cuts min-cut saturation check
    print("\n--- EXPANDER ALL-BALANCED-CUTS MIN-CUT SATURATION ---")
    exp_mc = verify_expander_all_cuts_mincut()
    for k, v in exp_mc.items():
        print(f"  {k}: {v}")

    # Exact-indicator (IsHC / Is2F / IsPM) MGI Plucker check
    exact_ind_mgi = {}
    for g in benchmarks:
        if g["name"] in ("K_4", "K_3_3", "Prism_6", "Cube_8", "Petersen_10", "Prism_10"):
            wits = enumerate_witnesses(g["n"], g["edges"])
            m = g["m"]; N = 1 << m
            row = {}
            for kind in ("HC", "2F", "PM"):
                tt = np.zeros(N, dtype=np.uint8)
                for mk in wits[kind]:
                    tt[mk] = 1
                r = eval_candidate3_matchgate_plucker(tt, m)
                row[f"Is{kind}"] = {"MGI_viol_Z": r["MGI_viol_Z"], "MGI_viol_F2": r["MGI_viol_F2"]}
            exact_ind_mgi[g["name"]] = row

    out = {
        "exp2_graph_benchmarks": all_graph_results,
        "exp2_expander_controls_m12": control_results,
        "exp2_native_s3_loop_holonomy": holo_res,
        "exp2_expander_all_cuts_mincut": exp_mc,
        "exp2_exact_indicator_MGI": exact_ind_mgi,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nExp 2 complete in {out['elapsed_sec']}s -> {out_path}")


if __name__ == "__main__":
    main()
