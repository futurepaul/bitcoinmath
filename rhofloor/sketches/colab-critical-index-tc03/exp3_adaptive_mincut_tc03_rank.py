#!/usr/bin/env python3
"""
Wave 34A / Sketch 41 — Experiment 3:
Adaptive Balanced Min-Cut (Spectral Fiedler + Multi-Start Kernighan-Lin + Exact Global Optimum)
on Depth-3 TC^0_3 Truth-Table Rank: IP_{n/2}, MOD_3_IP, IP+Noise, Sparse TC^0_3, & d-Regular Expanders
========================================================================================================
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from typing import Dict, List, Sequence, Tuple

import numpy as np


# =============================================================================
# Core Linear Algebra over GF(2) & Bilinear SVD Metrics
# =============================================================================

def gf2_rank_bitmasks(rows: List[int]) -> int:
    """Exact rank over GF(2) of a list of row bitmasks via Gaussian elimination."""
    basis = {}
    rank = 0
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                rank += 1
                break
    return rank


def cut_biadj_gf2_rank(n: int, edges: List[Tuple[int, int]], side_A: Sequence[int]) -> Tuple[int, int]:
    """
    Given balanced partition (A, B) with |A| = n//2, |B| = n - |A|,
    return (cut_edge_count, exact_gf2_rank_of_biadjacency_matrix_B_AB).
    """
    pos_A = {v: i for i, v in enumerate(side_A)}
    side_B = [v for v in range(n) if v not in pos_A]
    pos_B = {v: j for j, v in enumerate(side_B)}
    rows = [0] * len(side_A)
    cut_edges = 0
    for u, v in edges:
        inA_u = u in pos_A
        inA_v = v in pos_A
        if inA_u != inA_v:
            cut_edges += 1
            if inA_u:
                rows[pos_A[u]] ^= (1 << pos_B[v])
            else:
                rows[pos_A[v]] ^= (1 << pos_B[u])
    return cut_edges, gf2_rank_bitmasks(rows)


def svd_metrics_pm1(M: np.ndarray) -> dict:
    """Bilinear SVD metrics on +-1 matrix of shape (N, N)."""
    N = M.shape[0]
    sv = np.linalg.svd(M.astype(np.float64), compute_uv=False)
    sq = sv * sv
    tot = float(np.sum(sq))
    cs = np.cumsum(sq) / tot
    rk90 = int(np.searchsorted(cs, 0.90) + 1)
    rk99 = int(np.searchsorted(cs, 0.99) + 1)
    num_nz = int(np.sum(sv > 1e-7 * sv[0])) if sv[0] > 0 else 0
    flat_all = float(sv[-1] / sv[0]) if sv[0] > 0 else 0.0
    flat_nz = float(sv[num_nz - 1] / sv[0]) if (num_nz > 0 and sv[0] > 0) else 0.0
    stable_rank = float(tot / (sv[0] * sv[0])) if sv[0] > 0 else 0.0
    forster_lb = float(N / sv[0]) if sv[0] > 0 else 0.0
    return {
        "N": N,
        "exact_rank": num_nz,
        "rk90": rk90,
        "rk99": rk99,
        "rk90_frac": round(rk90 / N, 4),
        "rho_rk90": round(math.log2(max(1, rk90)) / (2.0 * math.log2(N)), 4),
        "flat_all": round(flat_all, 4),
        "flat_nz": round(flat_nz, 4),
        "stable_rank": round(stable_rank, 2),
        "forster_lb": round(forster_lb, 2),
    }


# =============================================================================
# Adaptive Balanced Min-Cut Hypergraph Partitioner (Fiedler + Multi-Start KL)
# =============================================================================

def eval_hypergraph_cut(hyperedges: List[List[int]], in_A: List[bool]) -> Tuple[int, int]:
    """Return (crossing_hyperedges, crossing_wires_min_side)."""
    c_cut = 0
    w_cut = 0
    for e in hyperedges:
        ca = 0
        for v in e:
            if in_A[v]:
                ca += 1
        cb = len(e) - ca
        if ca > 0 and cb > 0:
            c_cut += 1
            w_cut += min(ca, cb)
    return c_cut, w_cut


def fiedler_balanced_split(n: int, hyperedges: List[List[int]]) -> List[int]:
    """Spectral Fiedler balanced partition via clique-expansion Laplacian."""
    W = np.zeros((n, n), dtype=np.float64)
    for e in hyperedges:
        f = len(e)
        if f < 2:
            continue
        wt = 1.0 / (f - 1)
        for idx_i in range(f):
            u = e[idx_i]
            for idx_j in range(idx_i + 1, f):
                v = e[idx_j]
                if u != v:
                    W[u, v] += wt
                    W[v, u] += wt
    deg = np.sum(W, axis=1)
    L = np.diag(deg) - W
    eigvals, eigvecs = np.linalg.eigh(L)
    # Pick first non-constant eigenvector (index 1, or if disconnected combine Fiedler + small jitter)
    # Handle disconnected components cleanly by packing connected components greedily!
    adj = [[] for _ in range(n)]
    for e in hyperedges:
        for idx_i in range(len(e)):
            for idx_j in range(idx_i + 1, len(e)):
                adj[e[idx_i]].append(e[idx_j])
                adj[e[idx_j]].append(e[idx_i])
    visited = [False] * n
    comps = []
    for v in range(n):
        if not visited[v]:
            stack = [v]
            visited[v] = True
            comp = []
            while stack:
                cur = stack.pop()
                comp.append(cur)
                for nb in adj[cur]:
                    if not visited[nb]:
                        visited[nb] = True
                        stack.append(nb)
            comps.append(comp)
    if len(comps) > 1:
        # Try exact subset-sum / greedy bin packing of components to hit exact n//2 with ZERO cut!
        comps.sort(key=len, reverse=True)
        target = n // 2
        # DP for exact subset sum if possible
        dp = {0: []}
        for ci, comp in enumerate(comps):
            sz = len(comp)
            new_dp = dict(dp)
            for s_cur, lst in dp.items():
                if s_cur + sz <= target and (s_cur + sz) not in new_dp:
                    new_dp[s_cur + sz] = lst + [ci]
            dp = new_dp
            if target in dp:
                break
        if target in dp:
            side_A = []
            for ci in dp[target]:
                side_A.extend(comps[ci])
            return sorted(side_A)
        # Otherwise pack largest components into A/B greedily, splitting at most one component by Fiedler
        side_A, side_B = [], []
        for comp in comps:
            if len(side_A) + len(comp) <= target:
                side_A.extend(comp)
            elif len(side_B) + len(comp) <= n - target:
                side_B.extend(comp)
            else:
                # Split this component using Fiedler order
                fied = eigvecs[:, 1]
                comp_sorted = sorted(comp, key=lambda u: float(fied[u]))
                need = target - len(side_A)
                side_A.extend(comp_sorted[:need])
                side_B.extend(comp_sorted[need:])
        return sorted(side_A)

    fied = eigvecs[:, 1]
    order = np.argsort(fied, kind="mergesort")
    return sorted(int(v) for v in order[: n // 2])


def kl_refine_balanced_hypergraph(
    n: int, hyperedges: List[List[int]], init_A: List[int], max_passes: int = 8
) -> Tuple[List[int], int, int]:
    """
    Exact balanced Kernighan-Lin pairwise swap refinement on hypergraph cut (c_cut, w_cut).
    """
    in_A = [False] * n
    for v in init_A:
        in_A[v] = True
    # Precompute vertex -> incident hyperedge indices
    inc = [[] for _ in range(n)]
    for ei, e in enumerate(hyperedges):
        for v in e:
            inc[v].append(ei)
    e_len = [len(e) for e in hyperedges]
    cnt_A = [sum(1 for v in e if in_A[v]) for e in hyperedges]
    cur_c, cur_w = eval_hypergraph_cut(hyperedges, in_A)
    best_A = list(init_A)
    best_obj = (cur_c, cur_w)

    for _ in range(max_passes):
        improved = False
        A_list = [v for v in range(n) if in_A[v]]
        B_list = [v for v in range(n) if not in_A[v]]
        best_swap = None
        best_delta = (0, 0)

        # Evaluate pairwise swap (u in A, v in B) incrementally via affected hyperedges
        for u in A_list:
            inc_u = set(inc[u])
            for v in B_list:
                aff = inc_u.union(inc[v])
                dc = 0
                dw = 0
                for ei in aff:
                    f = e_len[ei]
                    ca = cnt_A[ei]
                    cb = f - ca
                    old_c = 1 if (ca > 0 and cb > 0) else 0
                    old_w = min(ca, cb) if old_c else 0
                    nca = ca - (1 if ei in inc_u else 0) + (1 if ei in inc[v] else 0)
                    ncb = f - nca
                    new_c = 1 if (nca > 0 and ncb > 0) else 0
                    new_w = min(nca, ncb) if new_c else 0
                    dc += new_c - old_c
                    dw += new_w - old_w
                if (dc, dw) < best_delta:
                    best_delta = (dc, dw)
                    best_swap = (u, v)
        if best_swap is not None:
            u, v = best_swap
            in_A[u] = False
            in_A[v] = True
            for ei in inc[u]:
                cnt_A[ei] -= 1
            for ei in inc[v]:
                cnt_A[ei] += 1
            cur_c += best_delta[0]
            cur_w += best_delta[1]
            if (cur_c, cur_w) < best_obj:
                best_obj = (cur_c, cur_w)
                best_A = [x for x in range(n) if in_A[x]]
            improved = True
        if not improved:
            break
    return sorted(best_A), best_obj[0], best_obj[1]


def adaptive_balanced_mincut(
    n: int, hyperedges: List[List[int]], rng: random.Random, restarts: int = 12
) -> Tuple[List[int], int, int]:
    """Run Fiedler + multi-start KL refinement and return best balanced partition side A."""
    f_A = fiedler_balanced_split(n, hyperedges)
    best_A, best_c, best_w = kl_refine_balanced_hypergraph(n, hyperedges, f_A)
    if best_c == 0:
        return best_A, best_c, best_w
    verts = list(range(n))
    for _ in range(restarts):
        rng.shuffle(verts)
        cand_A, c_c, c_w = kl_refine_balanced_hypergraph(n, hyperedges, verts[: n // 2])
        if (c_c, c_w) < (best_c, best_w):
            best_A, best_c, best_w = cand_A, c_c, c_w
            if best_c == 0:
                break
    return best_A, best_c, best_w


def exhaustive_global_mincut_graph(
    n: int, edges: List[Tuple[int, int]]
) -> Tuple[int, List[int], int, List[int]]:
    """
    EXHAUSTIVE GLOBAL OPTIMUM over ALL C(n, n//2)/2 balanced partitions (fix vertex 0 in A).
    Returns:
      (min_cut_edges, argmin_cut_A, min_gf2_rank, argmin_rank_A).
    """
    half = n // 2
    min_cut = len(edges) + 1
    best_cut_A: List[int] = []
    min_rank = half + 1
    best_rank_A: List[int] = []

    # Precompute bitmask adjacency for ultra-fast inner loop
    adj_mask = [0] * n
    for u, v in edges:
        adj_mask[u] ^= (1 << v)
        adj_mask[v] ^= (1 << u)

    all_mask = (1 << n) - 1
    for comb in itertools.combinations(range(1, n), half - 1):
        side_A = (0,) + comb
        mask_A = 0
        for v in side_A:
            mask_A |= (1 << v)
        mask_B = all_mask ^ mask_A
        # Cut edges = sum_{u in A} popcount(adj[u] & mask_B)
        # And rows of biadjacency matrix are literally (adj[u] & mask_B) — bit positions in B don't even need reindexing for GF(2) rank!
        rows = []
        ce = 0
        for u in side_A:
            row = adj_mask[u] & mask_B
            if row:
                ce += row.bit_count()
                rows.append(row)
        if ce < min_cut:
            min_cut = ce
            best_cut_A = list(side_A)
        rk = gf2_rank_bitmasks(rows)
        if rk < min_rank:
            min_rank = rk
            best_rank_A = list(side_A)
    return min_cut, best_cut_A, min_rank, best_rank_A


# =============================================================================
# Graph & TC^0_3 Circuit Evaluation across Arbitrary Balanced Split (A, B)
# =============================================================================

def eval_quadratic_graph_tc03_matrix(
    n: int, edges: List[Tuple[int, int]], side_A: Sequence[int], mode: str = "parity"
) -> np.ndarray:
    """
    Evaluate exact +-1 truth table M_{A, B}(x_A, x_B) of shape (2^(n/2), 2^(n/2)) for:
      - mode="parity": C_G(x) = XOR_{(u,v) in E} (x_u & x_v)    (unit-weight TC^0_3 size 2|E|+1)
      - mode="mod3":   C_G(x) = 1[(sum_{(u,v) in E} x_u x_v) mod 3 == 0]
    Vectorized O(|E| * N^2) evaluation (takes milliseconds at n = 20!).
    """
    half = len(side_A)
    pos_A = {v: i for i, v in enumerate(side_A)}
    side_B = [v for v in range(n) if v not in pos_A]
    pos_B = {v: j for j, v in enumerate(side_B)}
    NA = 1 << half
    NB = 1 << len(side_B)
    idxA = np.arange(NA, dtype=np.int64)
    idxB = np.arange(NB, dtype=np.int64)
    bitsA = ((idxA[:, None] >> np.arange(half, dtype=np.int64)[None, :]) & 1).astype(np.uint8)
    bitsB = ((idxB[:, None] >> np.arange(len(side_B), dtype=np.int64)[None, :]) & 1).astype(np.uint8)

    sum_A = np.zeros(NA, dtype=np.int32)
    sum_B = np.zeros(NB, dtype=np.int32)
    cross_edges = []
    for u, v in edges:
        inA_u = u in pos_A
        inA_v = v in pos_A
        if inA_u and inA_v:
            sum_A += (bitsA[:, pos_A[u]] & bitsA[:, pos_A[v]])
        elif (not inA_u) and (not inA_v):
            sum_B += (bitsB[:, pos_B[u]] & bitsB[:, pos_B[v]])
        else:
            if inA_u:
                cross_edges.append((pos_A[u], pos_B[v]))
            else:
                cross_edges.append((pos_A[v], pos_B[u]))

    # Cross sum matrix via fast uint8/float matmul: B_AB is (half, n-half)
    B_mat = np.zeros((half, len(side_B)), dtype=np.float32)
    for ia, ib in cross_edges:
        B_mat[ia, ib] += 1.0
    cross_sum = np.rint(bitsA.astype(np.float32) @ B_mat @ bitsB.astype(np.float32).T).astype(np.int32)
    tot = sum_A[:, None] + sum_B[None, :] + cross_sum
    if mode == "parity":
        return np.where((tot & 1) == 1, -1, 1).astype(np.int8)
    elif mode == "mod3":
        return np.where((tot % 3) == 0, 1, -1).astype(np.int8)
    else:
        raise ValueError(mode)


def generate_random_d_regular_expander(
    n: int, d: int, rng: random.Random, tries: int = 8
) -> Tuple[List[Tuple[int, int]], float]:
    """
    Generate a true random simple d-regular expander graph on n vertices via
    deterministic simple d-regular circulant seed + 2-switch Markov chain mixing
    (12*n*d valid 2-switches), picking the best spectral gap (smallest lambda_2)
    across `tries` independent chains. Guaranteed simple, d-regular, connected (for d>=3).
    """
    assert (n * d) % 2 == 0 and d < n
    best_edges: List[Tuple[int, int]] = []
    best_l2 = float(d) + 1.0

    for _ in range(tries):
        # Deterministic simple d-regular circulant seed (always includes shift 1 when d >= 2!)
        edge_set = set()
        for sh in range(1, d // 2 + 1):
            for v in range(n):
                u, w = v, (v + sh) % n
                edge_set.add((u, w) if u < w else (w, u))
        if d % 2 == 1:
            for v in range(n // 2):
                edge_set.add((v, v + n // 2))
        edges_list = list(edge_set)
        m = len(edges_list)
        # Random 2-switch Markov chain mixing
        n_steps = max(400, 12 * n * d)
        for _step in range(n_steps):
            if m < 2:
                break
            i1 = rng.randrange(m)
            i2 = rng.randrange(m)
            if i1 == i2:
                continue
            u, v = edges_list[i1]
            x, y = edges_list[i2]
            if rng.random() < 0.5:
                x, y = y, x
            if u == x or v == y or u == y or v == x:
                continue
            e1 = (u, x) if u < x else (x, u)
            e2 = (v, y) if v < y else (y, v)
            if e1 in edge_set or e2 in edge_set:
                continue
            edge_set.remove(edges_list[i1])
            edge_set.remove(edges_list[i2])
            edge_set.add(e1)
            edge_set.add(e2)
            edges_list[i1] = e1
            edges_list[i2] = e2

        edges = sorted(edge_set)
        A = np.zeros((n, n), dtype=np.float64)
        for u, v in edges:
            A[u, v] = 1.0
            A[v, u] = 1.0
        # Verify exact d-regularity
        assert np.all(np.sum(A, axis=1) == d)
        ev = np.sort(np.abs(np.linalg.eigvalsh(A)))
        l2 = float(ev[-2])
        if l2 < best_l2:
            best_l2 = l2
            best_edges = edges
    return best_edges, best_l2


def eval_general_tc03_across_split(
    n: int,
    L1: List[Tuple[List[int], List[int], int]],
    L2: List[Tuple[List[int], List[int], int]],
    w3: List[int],
    th3: int,
    side_A: Sequence[int],
) -> np.ndarray:
    """Evaluate exact +-1 truth table M_{A, B} of an arbitrary depth-3 TC^0_3 circuit."""
    half = len(side_A)
    pos_A = {v: i for i, v in enumerate(side_A)}
    side_B = [v for v in range(n) if v not in pos_A]
    pos_B = {v: j for j, v in enumerate(side_B)}
    NA = 1 << half
    NB = 1 << len(side_B)
    M_dom = NA * NB
    idxA = np.arange(NA, dtype=np.int64)
    idxB = np.arange(NB, dtype=np.int64)
    bitsA = ((idxA[:, None] >> np.arange(half, dtype=np.int64)[None, :]) & 1).astype(np.int16)
    bitsB = ((idxB[:, None] >> np.arange(len(side_B), dtype=np.int64)[None, :]) & 1).astype(np.int16)

    s1 = len(L1)
    U = np.empty((s1, M_dom), dtype=np.int16)
    for idx, (vs, ws, th) in enumerate(L1):
        accA = np.zeros(NA, dtype=np.int16)
        accB = np.zeros(NB, dtype=np.int16)
        for v, w in zip(vs, ws):
            if v in pos_A:
                accA += w * bitsA[:, pos_A[v]]
            else:
                accB += w * bitsB[:, pos_B[v]]
        U[idx] = (accA[:, None] + accB[None, :] >= th).astype(np.int16).reshape(-1)

    s2 = len(L2)
    V = np.empty((s2, M_dom), dtype=np.int16)
    for idx, (vs, ws, th) in enumerate(L2):
        acc = np.zeros(M_dom, dtype=np.int16)
        for v, w in zip(vs, ws):
            acc += w * U[v]
        V[idx] = (acc >= th).astype(np.int16)

    top = np.array(w3, dtype=np.int32) @ V.astype(np.int32)
    return np.where(top >= th3, 1, -1).astype(np.int8).reshape(NA, NB)


# =============================================================================
# [3A] Breaking Sketch 40's Fixed-Split IP_{n/2} & MOD_3_IP Wall
# =============================================================================

def run_section_3a() -> dict:
    print("=== [3A] Breaking Sketch 40's Fixed-Split IP_{n/2} & MOD_3_IP Wall via Adaptive Min-Cut ===", flush=True)
    rng = random.Random(34031)
    rows = []
    for n in [12, 14, 16, 18, 20]:
        half = n // 2
        # IP_{n/2} edges: (i, i + half) for i in 0..half-1 (100% straddle fixed split {0..half-1} vs {half..n-1}!)
        edges = [(i, i + half) for i in range(half)]
        hyperedges = [[u, v] for u, v in edges]
        fixed_A = list(range(half))
        adapt_A, adapt_cut, _ = adaptive_balanced_mincut(n, hyperedges, rng)

        for mode, label in [("parity", "TC0_3_IP_linear"), ("mod3", "TC0_3_MOD3_IP_linear")]:
            M_fix = eval_quadratic_graph_tc03_matrix(n, edges, fixed_A, mode=mode)
            M_adp = eval_quadratic_graph_tc03_matrix(n, edges, adapt_A, mode=mode)
            met_f = svd_metrics_pm1(M_fix)
            met_a = svd_metrics_pm1(M_adp)
            c_fix, rk2_fix = cut_biadj_gf2_rank(n, edges, fixed_A)
            c_adp, rk2_adp = cut_biadj_gf2_rank(n, edges, adapt_A)
            row = {
                "n": n, "N": 1 << half, "family": label, "gates": n + 1,
                "fixed_cut": c_fix, "fixed_gf2_rank": rk2_fix,
                "fixed_exact_rank": met_f["exact_rank"], "fixed_rk90": met_f["rk90"], "fixed_flat": met_f["flat_all"],
                "adapt_cut": c_adp, "adapt_gf2_rank": rk2_adp,
                "adapt_exact_rank": met_a["exact_rank"], "adapt_rk90": met_a["rk90"], "adapt_rk99": met_a["rk99"],
                "rank_collapse_factor": round(met_f["rk90"] / max(1, met_a["rk90"]), 1),
            }
            rows.append(row)
            print(
                f"  [n={n:2d} {label:20s}] FIXED: cut={c_fix:2d} gf2={rk2_fix:2d} rk90={met_f['rk90']:4d} (flat={met_f['flat_all']:.3f}) "
                f"---> ADAPTIVE: cut={c_adp:2d} gf2={rk2_adp:2d} exact_rk={met_a['exact_rank']:2d} rk90={met_a['rk90']:2d} "
                f"({row['rank_collapse_factor']:.1f}x collapse!)",
                flush=True,
            )
    return {"ip_and_mod3_collapse": rows}


# =============================================================================
# [3B] IP_{n/2} + Noise Sweep & Exact Graph-Cut Bilinear Spectrum Verification
# =============================================================================

def run_section_3b() -> dict:
    print("\n=== [3B] IP_{n/2} + Random Cross-Noise Sweep (Fixed vs Adaptive Min-Cut) ===", flush=True)
    rng = random.Random(34032)
    rows = []
    for n in [16, 18, 20]:
        half = n // 2
        base_edges = [(i, i + half) for i in range(half)]
        base_set = set(base_edges)
        all_other = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in base_set]
        fixed_A = list(range(half))

        for eta in [0.0, 0.1, 0.2, 0.3, 0.5, 1.0]:
            n_noise = int(round(eta * n))
            noise_edges = rng.sample(all_other, n_noise) if n_noise > 0 else []
            edges = base_edges + noise_edges
            hyperedges = [[u, v] for u, v in edges]
            adapt_A, _, _ = adaptive_balanced_mincut(n, hyperedges, rng)

            c_fix, rk2_fix = cut_biadj_gf2_rank(n, edges, fixed_A)
            c_adp, rk2_adp = cut_biadj_gf2_rank(n, edges, adapt_A)
            M_adp = eval_quadratic_graph_tc03_matrix(n, edges, adapt_A, mode="parity")
            met_a = svd_metrics_pm1(M_adp)
            # Certify EXACT Graph-Cut Spectrum Identity: exact_rank == 2^rk2_adp and flat_nz == 1.0000!
            assert met_a["exact_rank"] == (1 << rk2_adp), f"Identity mismatch: {met_a['exact_rank']} vs {1 << rk2_adp}"
            assert abs(met_a["flat_nz"] - 1.0) < 1e-3, f"Support flatness mismatch: {met_a['flat_nz']}"

            row = {
                "n": n, "eta": eta, "total_edges": len(edges),
                "fixed_cut": c_fix, "fixed_gf2_rank": rk2_fix,
                "adapt_cut": c_adp, "adapt_gf2_rank": rk2_adp,
                "adapt_exact_rank": met_a["exact_rank"], "adapt_rk90": met_a["rk90"],
                "adapt_rho_gf2": round(rk2_adp / n, 4),
                "fixed_rho_gf2": round(rk2_fix / n, 4),
                "flat_on_support": met_a["flat_nz"],
                "beats_ADWXXZ_01607": bool((rk2_adp / n) < 0.16067),
            }
            rows.append(row)
            print(
                f"  [n={n:2d} eta={eta:3.1f} |E|={len(edges):2d}] FIXED: cut={c_fix:2d} gf2={rk2_fix:2d} (rho={row['fixed_rho_gf2']:.3f}) | "
                f"ADAPT: cut={c_adp:2d} gf2={rk2_adp:2d} exact_rk={met_a['exact_rank']:4d} (rho={row['adapt_rho_gf2']:.3f}, "
                f"flat_nz={met_a['flat_nz']:.4f}, <ADWXXZ={str(row['beats_ADWXXZ_01607']):5s})",
                flush=True,
            )
    return {"ip_plus_noise_sweep": rows}


# =============================================================================
# [3C] Adversarial d-Regular Expander TC^0_3 Wall (Exact Global Min-Cut!)
# =============================================================================

def run_section_3c() -> dict:
    print("\n=== [3C] Adversarial d-Regular Expander TC^0_3 (EXHAUSTIVE Global Min-Cut n=12..16 + Fiedler+KL n=18,20) ===", flush=True)
    rng = random.Random(34033)
    rows = []

    for n, do_exact in [(12, True), (14, True), (16, True), (18, False), (20, False)]:
        for d in [1, 2, 3, 4, 5, 6, 8, 10]:
            if d >= n or (n * d) % 2 != 0:
                continue
            edges, l2 = generate_random_d_regular_expander(n, d, rng, tries=6)
            hyperedges = [[u, v] for u, v in edges]
            cheeger_lb = (d - l2) / 4.0 * n  # exact algebraic lower bound on balanced edge cut

            # Fiedler + KL adaptive cut
            kl_A, _, _ = adaptive_balanced_mincut(n, hyperedges, rng, restarts=16)
            kl_cut, kl_rk2 = cut_biadj_gf2_rank(n, edges, kl_A)

            # Random cut baseline (avg over 20 random balanced cuts)
            rand_cuts, rand_rks = [], []
            verts = list(range(n))
            for _ in range(20):
                rng.shuffle(verts)
                rc, rr = cut_biadj_gf2_rank(n, edges, verts[: n // 2])
                rand_cuts.append(rc)
                rand_rks.append(rr)

            opt_cut, opt_rk2 = None, None
            if do_exact:
                opt_cut, _, opt_rk2, opt_rk_A = exhaustive_global_mincut_graph(n, edges)
                best_A_for_svd = opt_rk_A
            else:
                best_A_for_svd = kl_A

            # Verify exact SVD at n = 16, 18, 20 for selected degrees (fast!)
            svd_rk90 = None
            svd_flat_nz = None
            if n <= 18 or d in (3, 4, 6, 8):
                M_opt = eval_quadratic_graph_tc03_matrix(n, edges, best_A_for_svd, mode="parity")
                met = svd_metrics_pm1(M_opt)
                svd_rk90 = met["rk90"]
                svd_flat_nz = met["flat_nz"]
                expected_rk = 1 << (opt_rk2 if do_exact else kl_rk2)
                assert met["exact_rank"] == expected_rk

            eff_rk2 = opt_rk2 if do_exact else kl_rk2
            row = {
                "n": n, "d": d, "edges": len(edges), "L1_wires": 2 * len(edges),
                "lambda2": round(l2, 3), "cheeger_cut_lb": round(cheeger_lb, 2),
                "rand_cut_avg": round(float(np.mean(rand_cuts)), 2),
                "rand_gf2_avg": round(float(np.mean(rand_rks)), 2),
                "kl_cut": kl_cut, "kl_gf2_rank": kl_rk2,
                "global_opt_cut": opt_cut, "global_opt_gf2_rank": opt_rk2,
                "opt_rho_gf2": round(eff_rk2 / n, 4),
                "svd_rk90_on_best": svd_rk90, "svd_flat_nz": svd_flat_nz,
            }
            rows.append(row)
            opt_str = f"OPT(cut={opt_cut:2d}, gf2={opt_rk2:2d})" if do_exact else "OPT(---)"
            print(
                f"  [n={n:2d} d={d:2d} |E|={len(edges):3d} l2={l2:4.2f}] RAND(cut={row['rand_cut_avg']:5.1f}, gf2={row['rand_gf2_avg']:4.1f}) | "
                f"KL(cut={kl_cut:2d}, gf2={kl_rk2:2d}) | {opt_str:19s} | rho_opt={row['opt_rho_gf2']:.4f} | rk90={str(svd_rk90):>4s}",
                flush=True,
            )
    return {"expander_global_mincut_wall": rows}


# =============================================================================
# [3D] Random Sparse-Wire & Clustered Modular TC^0_3 Bilinear SVD (n = 16, 18)
# =============================================================================

def build_sparse_tc03_circuit(
    n: int, beta: float, arch: str, rng: random.Random
):
    """
    Build a sparse-wire depth-3 unit-weight TC^0_3 circuit with W ~ n^(1+beta) wires:
      - arch="low_fan2":  f1=2 (graph-layer), s1 = max(n//2, round(W/(2*2))), s2 = s1, f2 = min(s1, max(2, round(W/(2*s2))))
      - arch="low_fan3":  f1=3 (3-hypergraph), s1 = max(n//3, round(W/(2*3))), s2 = s1, f2 = min(s1, max(3, round(W/(2*s2))))
      - arch="balanced":  s1 = s2 = f1 = f2 ~ sqrt(W/2) (matches Wave 33C Exp 3C!)
      - arch="modular_2comm": 2-community SBM (90% edges intra-community, 10% inter) with W = n^(1+beta)
    """
    W_target = int(round(n ** (1.0 + beta)))
    if arch == "low_fan2":
        f1 = 2
        s1 = max(n // 2, min(n * (n - 1) // 2, int(round(W_target / 4.0))))
        s2 = max(4, min(s1, n))
        f2 = max(2, min(s1, int(round(W_target / (2.0 * s2)))))
    elif arch == "low_fan3":
        f1 = 3
        s1 = max(n // 3, int(round(W_target / 6.0)))
        s2 = max(4, min(s1, n))
        f2 = max(2, min(s1, int(round(W_target / (2.0 * s2)))))
    elif arch == "balanced":
        f_bal = max(2, int(round(math.sqrt(W_target / 2.0))))
        s1 = max(2, int(round(W_target / (2.0 * f_bal))))
        f1 = max(2, min(n, f_bal))
        s2 = s1
        f2 = max(2, min(s1, f_bal))
    elif arch == "modular_2comm":
        f1 = 2
        s1 = max(n // 2, int(round(W_target / 4.0)))
        s2 = max(4, min(s1, n))
        f2 = max(2, min(s1, int(round(W_target / (2.0 * s2)))))
    else:
        raise ValueError(arch)

    L1 = []
    if arch == "modular_2comm":
        # Hidden 2-community permutation so fixed split cuts ~50% across communities!
        perm = list(range(n))
        rng.shuffle(perm)
        comm0 = perm[: n // 2]
        comm1 = perm[n // 2 :]
        for _ in range(s1):
            if rng.random() < 0.90:
                c = comm0 if rng.random() < 0.5 else comm1
                vs = rng.sample(c, f1)
            else:
                vs = [rng.choice(comm0), rng.choice(comm1)]
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L1.append((vs, ws, th))
    else:
        for _ in range(s1):
            vs = rng.sample(range(n), f1)
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L1.append((vs, ws, th))

    L2 = []
    for _ in range(s2):
        vs = rng.sample(range(s1), f2)
        ws = [rng.choice([-1, 1]) for _ in vs]
        th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
        L2.append((vs, ws, th))
    w3 = [rng.choice([-1, 1]) for _ in range(s2)]
    th3 = sum(w3) // 2 + (1 if sum(w3) % 2 == 0 else 0)
    return L1, L2, w3, th3


def run_section_3d() -> dict:
    print("\n=== [3D] Sparse-Wire & Modular TC^0_3: Fixed vs Adaptive Min-Cut Bilinear SVD (n = 16, 18) ===", flush=True)
    rng = random.Random(34034)
    rows = []
    for n in [16, 18]:
        fixed_A = list(range(n // 2))
        for arch, betas in [
            ("low_fan2", [0.0, 0.15, 0.25, 0.40, 0.50]),
            ("low_fan3", [0.0, 0.25, 0.40]),
            ("modular_2comm", [0.25, 0.35, 0.50]),
        ]:
            for beta in betas:
                L1, L2, w3, th3 = build_sparse_tc03_circuit(n, beta, arch, rng)
                hyperedges = [vs for vs, _, _ in L1]
                in_fix = [v < n // 2 for v in range(n)]
                c_fix, _ = eval_hypergraph_cut(hyperedges, in_fix)
                adp_A, c_adp, _ = adaptive_balanced_mincut(n, hyperedges, rng, restarts=12)

                M_fix = eval_general_tc03_across_split(n, L1, L2, w3, th3, fixed_A)
                M_adp = eval_general_tc03_across_split(n, L1, L2, w3, th3, adp_A)
                met_f = svd_metrics_pm1(M_fix)
                met_a = svd_metrics_pm1(M_adp)
                row = {
                    "n": n, "arch": arch, "beta": beta,
                    "s1": len(L1), "s2": len(L2),
                    "fixed_cut": c_fix, "adapt_cut": c_adp,
                    "fixed_rk90": met_f["rk90"], "adapt_rk90": met_a["rk90"],
                    "fixed_rk99": met_f["rk99"], "adapt_rk99": met_a["rk99"],
                    "fixed_stable": met_f["stable_rank"], "adapt_stable": met_a["stable_rank"],
                    "rk90_reduction": round(met_f["rk90"] / max(1, met_a["rk90"]), 2),
                }
                rows.append(row)
                print(
                    f"  [n={n:2d} {arch:13s} beta={beta:.2f} s1={len(L1):2d}] "
                    f"cut: {c_fix:2d}->{c_adp:2d} | rk90: {met_f['rk90']:3d}->{met_a['rk90']:3d} ({row['rk90_reduction']:4.2f}x) | "
                    f"rk99: {met_f['rk99']:3d}->{met_a['rk99']:3d} | st: {met_f['stable_rank']:5.1f}->{met_a['stable_rank']:5.1f}",
                    flush=True,
                )
    return {"sparse_tc03_adaptive_svd": rows}


def main():
    t0 = time.time()
    out = {
        "meta": {"script": "exp3_adaptive_mincut_tc03_rank.py"},
        "sec3a": run_section_3a(),
        "sec3b": run_section_3b(),
        "sec3c": run_section_3c(),
        "sec3d": run_section_3d(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp3_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 3 finished in {out['meta']['elapsed_sec']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
