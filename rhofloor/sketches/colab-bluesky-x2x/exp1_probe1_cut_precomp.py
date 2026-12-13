#!/usr/bin/env python3
"""
Wave 30C / Sketch 31 — Experiment 1 (Probe 1: "Pre-Computation Before Disappearing Ink")
=======================================================================================
Cut-Factorized Basis Complexity Across Balanced Vertex Cuts (X, Y) exploiting:
    F_2[X, Y] / <x_i^2 - x_i, y_j^2 - y_j>  ~=  (F_2[X]/<x^2-x>) (x) (F_2[Y]/<y^2-y>)
("x^2 = x NEVER acts across a cut (X, Y)!")

TRIPLE LOOPHOLE TEST + NATURAL PROOFS CONTROLS:
  - ExistsPM      (in P, Edmonds Blossom)
  - Exists2Factor (in P, Tutte/Edmonds local degree-2!)
  - ExistsHC      (NP-complete, global 1-cycle donut!)
  - ParityPM      (in P, Pfaffian mod 2)
  - Parity2Factor
  - ParityHC
  - Rand_Unif     (Natural Proofs control: uniform Bernoulli(0.5), 5 seeds)
  - Rand_DensHC   (Density-matched Bernoulli(p = density(ExistsHC)), 5 seeds)
  - Rand_MonoHC   (Monotone-matched OR of #HC random n-edge subsets, 5 seeds)

Graphs tested:
  1. K_4          (4v,  6e) — control (2F == HC)
  2. Prism_6      (6v,  9e) — 2F != HC (1 K_3+K_3, 3 HCs)
  3. K_{3,3}      (6v,  9e) — bipartite control (2F == HC)
  4. G6_9e_blos   (6v,  9e) — non-bipartite K_{3,3}-(2,5)+(0,1)
  5. G6_10e_2tri  (6v, 10e) — Prism_6 + (0,4): irregular 10e with 2F != HC!
  6. W_6          (6v, 10e) — wheel control (2F == HC)
  7. Octahedron_6 (6v, 12e) — K_{2,2,2}, 4-regular, rich 2F != HC (4 K_3+K_3, 16 HCs)
  8. Cube_8       (8v, 12e) — Q_3, 3-regular bipartite, EVEN two-rings (3 C_4+C_4, 6 HCs)!
  9. K_6          (6v, 15e) — complete graph, rich 2F != HC (10 K_3+K_3, 60 HCs)

Metrics across balanced vertex cuts (V_L, V_R) + Internal-vs-Crossing + Conditioned E_L/E_R:
  - rk_F2(M_f), rk_R(M_f) (exact mod-prime verified!)
  - uniq_X, uniq_Y, 1-way West comm D^-> = ceil(log2(uniq_X))
  - NLWestDim_F2 = dim((colspace(M_f) + Aff(X)) / Aff(X))  [nonlinear West basis dim!]
  - NLEastDim_F2 = dim((rowspace(M_f) + Aff(Y)) / Aff(Y))
  - Schmidt stable_rank & entanglement entropy H(sigma^2)
  - Exact Boolean OR-rank rk_OR(M_f) (CaDiCaL195 SAT on M_red!) & 1-independent fooling set LB
  - Bihomogeneous ANF cut-rank sum & max!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-bluesky-x2x/exp1_probe1_cut_precomp.py
"""

from __future__ import annotations

import collections
import itertools
import json
import math
import random
import subprocess
import sys
import threading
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
# 1. Graph Suite & Exact Witness Enumeration (PM, 2Factor, HC)
# =============================================================================

def build_graphs() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    G6_9e_blos = K33[:-1] + [(0, 1)]
    G6_10e_2tri = Prism6 + [(0, 4)]
    W6 = [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    # Cube_8 (Q_3): vertices 0..7 as 3-bit strings; faces {0,1,2,3} and {4,5,6,7}
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    # K4_K4_4e (8v, 16e): two complete K_4s {0,1,2,3} and {4,5,6,7} joined by 4 parallel rungs!
    K4K4_4e = (
        [(i, j) for i in range(4) for j in range(i + 1, 4)]
        + [(4 + i, 4 + j) for i in range(4) for j in range(i + 1, 4)]
        + [(0, 4), (1, 5), (2, 6), (3, 7)]
    )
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
        ("K4_K4_4e", 8, K4K4_4e),
    ]


def enumerate_pm_masks(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    assert n % 2 == 0
    target = n // 2
    m = len(edges)
    out: Set[int] = set()

    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.add(mask)
            return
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
    """Enumerate ALL spanning 2-factors (every vertex deg == 2) and split into HCs (1 comp) vs multi-ring."""
    m = len(edges)
    adj_inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj_inc[u].append((v, idx))
        adj_inc[v].append((u, idx))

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
        # Prune if any vertex cannot reach deg 2
        rem_deg[u] -= 1
        rem_deg[v] -= 1
        # Branch 1: include edge eidx
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1
            deg[v] += 1
            if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
                dfs(eidx + 1, mask | (1 << eidx), chosen + 1)
            deg[u] -= 1
            deg[v] -= 1
        # Branch 2: exclude edge eidx
        if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
            dfs(eidx + 1, mask, chosen)
        rem_deg[u] += 1
        rem_deg[v] += 1

    dfs(0, 0, 0)

    def is_connected_2factor(mask: int) -> bool:
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u].append(v)
                adj[v].append(u)
        vis = 1
        stack = [0]
        cnt = 1
        while stack:
            cur = stack.pop()
            for nb in adj[cur]:
                if not ((vis >> nb) & 1):
                    vis |= 1 << nb
                    cnt += 1
                    stack.append(nb)
        return cnt == n

    all_2f = sorted(two_factors)
    hcs = [mk for mk in all_2f if is_connected_2factor(mk)]
    return all_2f, hcs


def anf_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    a = tt.astype(np.uint8).copy()
    for bit in range(d):
        a = a.reshape(-1, 2, 1 << bit)
        a[:, 1, :] ^= a[:, 0, :]
    return a.reshape(-1)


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
# 2. Exact Linear Algebra (GF(2), Exact Prime/R Rank, Nonlinear West Dim, SVD)
# =============================================================================

def gf2_rank_rows_int(rows: Sequence[int]) -> int:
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


def mat_to_int_rows(M: np.ndarray) -> List[int]:
    R, C = M.shape
    rows = []
    for r in range(R):
        val = 0
        row = M[r]
        # Pack bits cleanly
        for c in range(C):
            if row[c]:
                val |= 1 << c
        rows.append(val)
    return rows


def gf2_rank_matrix(M: np.ndarray) -> int:
    R, C = M.shape
    if R <= C:
        return gf2_rank_rows_int(mat_to_int_rows(M))
    else:
        return gf2_rank_rows_int(mat_to_int_rows(M.T))


def mod_prime_rank(M: np.ndarray, p: int = 1000000007) -> int:
    """Exact matrix rank over F_p (matches rank_Q with overwhelming probability; double-checked vs SVD)."""
    A = M.astype(np.int64) % p
    R, C = A.shape
    if R > C:
        A = A.T.copy()
        R, C = C, R
    rank = 0
    for col in range(C):
        if rank == R:
            break
        piv = -1
        for r in range(rank, R):
            if A[r, col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            A[[rank, piv]] = A[[piv, rank]]
        inv = pow(int(A[rank, col]), p - 2, p)
        A[rank, col:] = (A[rank, col:] * inv) % p
        factors = A[rank + 1 :, col]
        nz = np.nonzero(factors)[0]
        if len(nz) > 0:
            rows_idx = rank + 1 + nz
            A[rows_idx, col:] = (A[rows_idx, col:] - np.outer(factors[nz], A[rank, col:])) % p
        rank += 1
    return rank


def nonlinear_side_dim_f2(M: np.ndarray, k_bits: int) -> int:
    """
    Given M of shape (2^k_bits, 2^m_bits), compute:
      dim_{F_2}((colspace(M) + Aff(X)) / Aff(X))
    = rank([Aff_X | M]) - (k_bits + 1), where Aff_X are the k_bits+1 affine columns (1, x_0, ..., x_{k-1}).
    """
    R = 1 << k_bits
    assert M.shape[0] == R
    # Build affine basis as column bitmasks (length R) -> equivalently transpose so rows are vectors in F_2^R!
    aff_rows = [(1 << R) - 1]
    for b in range(k_bits):
        v = 0
        for x in range(R):
            if (x >> b) & 1:
                v |= 1 << x
        aff_rows.append(v)
    # Build basis from Aff(X) first, then count how many columns of M expand it!
    basis: Dict[int, int] = {}
    for r in aff_rows:
        x = r
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    aff_dim = len(basis)
    assert aff_dim == k_bits + 1
    MT = M.T
    for c in range(MT.shape[0]):
        col = MT[c]
        x = 0
        for r in range(R):
            if col[r]:
                x |= 1 << r
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis) - aff_dim


def schmidt_stats(M: np.ndarray) -> Tuple[int, float, float]:
    """Return (svd_rank, stable_rank, entanglement_entropy_bits)."""
    Mf = M.astype(np.float64)
    s = np.linalg.svd(Mf, compute_uv=False)
    if len(s) == 0 or s[0] < 1e-12:
        return 0, 0.0, 0.0
    tol = max(M.shape) * 1e-10 * s[0]
    rk = int(np.sum(s > tol))
    s2 = s[:rk] ** 2
    tot = float(np.sum(s2))
    stable_rk = tot / float(s2[0])
    p = s2 / tot
    ent = float(-np.sum(p * np.log2(np.maximum(p, 1e-300))))
    return rk, stable_rk, ent


def deduplicate_bool_matrix(M: np.ndarray) -> Tuple[np.ndarray, int, int]:
    """Return (M_red_nonzero, uniq_rows_total, uniq_cols_total)."""
    # Exact distinct rows & cols (including all-zero)
    rows_b = [row.tobytes() for row in M]
    uniq_rows_total = len(set(rows_b))
    cols_b = [col.tobytes() for col in M.T]
    uniq_cols_total = len(set(cols_b))

    # Deduplicate & strip zero rows/cols for OR-rank / fooling-set
    seen_r: Set[bytes] = set()
    keep_r = []
    for i, b in enumerate(rows_b):
        if b not in seen_r and M[i].any():
            seen_r.add(b)
            keep_r.append(i)
    if not keep_r:
        return np.zeros((0, 0), dtype=np.uint8), uniq_rows_total, uniq_cols_total
    M1 = M[keep_r, :]
    seen_c: Set[bytes] = set()
    keep_c = []
    for j in range(M1.shape[1]):
        col = M1[:, j]
        b = col.tobytes()
        if b not in seen_c and col.any():
            seen_c.add(b)
            keep_c.append(j)
    return M1[:, keep_c], uniq_rows_total, uniq_cols_total


def max_fooling_set_1indep(M_red: np.ndarray) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Find a large (often exact!) 1-independent set of 1-entries in M_red:
    two 1-entries (r1, c1) and (r2, c2) are incompatible (cannot share a 1-rectangle)
    iff M_red[r1, c2] == 0 or M_red[r2, c1] == 0.
    Every 1-independent set size F is an UNCONDITIONAL lower bound: F <= rk_OR(M) <= rank_+(M)!
    """
    R, C = M_red.shape
    if R == 0 or C == 0:
        return 0, []
    ones = [(r, c) for r in range(R) for c in range(C) if M_red[r, c] == 1]
    n1 = len(ones)
    if n1 == 0:
        return 0, []
    # Fast greedy fallback when n1 > 450 (avoids O(n1^2) Python loop on dense K_6 / K4_K4_4e!)
    if n1 > 450:
        rng = random.Random(31)
        best: List[Tuple[int, int]] = []
        # Fast greedy with row/col-subsampled candidates (still 100% certified valid 1-independent set!)
        for trial in range(15):
            cand = list(ones)
            rng.shuffle(cand)
            clq: List[Tuple[int, int]] = []
            for r2, c2 in cand:
                ok = True
                for r1, c1 in clq:
                    if M_red[r1, c2] == 1 and M_red[r2, c1] == 1:
                        ok = False
                        break
                if ok:
                    clq.append((r2, c2))
            if len(clq) > len(best):
                best = clq
        return len(best), best
    # Build incompatibility bitmasks
    incompat = [0] * n1
    for i in range(n1):
        r1, c1 = ones[i]
        mk = 0
        for j in range(n1):
            if i != j:
                r2, c2 = ones[j]
                if M_red[r1, c2] == 0 or M_red[r2, c1] == 0:
                    mk |= 1 << j
        incompat[i] = mk

    # Multi-start greedy clique + exact branch-and-bound if n1 <= 120
    best_clique: List[int] = []

    def greedy_from(order: List[int]) -> List[int]:
        clq: List[int] = []
        avail = (1 << n1) - 1
        for v in order:
            if (avail >> v) & 1:
                clq.append(v)
                avail &= incompat[v]
        return clq

    # Degree-based orders + random restarts
    degs = [m.bit_count() for m in incompat]
    orders = [
        sorted(range(n1), key=lambda i: -degs[i]),
        sorted(range(n1), key=lambda i: degs[i]),
    ]
    rng = random.Random(31)
    for _ in range(15):
        ord_r = list(range(n1))
        rng.shuffle(ord_r)
        orders.append(ord_r)
    for ord_cur in orders:
        c = greedy_from(ord_cur)
        if len(c) > len(best_clique):
            best_clique = c

    # Exact branch-and-bound with tight node budget for small n1
    if n1 <= 120:
        nodes = [0]
        max_nodes = 15000

        def bnb(cand: int, cur: List[int]) -> None:
            nonlocal best_clique
            if len(cur) > len(best_clique):
                best_clique = list(cur)
            if cand == 0 or len(cur) + cand.bit_count() <= len(best_clique):
                return
            nodes[0] += 1
            if nodes[0] > max_nodes:
                return
            # Pick vertex in cand with fewest compatible neighbors in cand (pivot / min-rem)
            # Standard Tomita pivot: pick u in cand maximizing (cand & incompat[u]).bit_count()
            best_u = -1
            best_d = -1
            tmp = cand
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                d = (cand & incompat[u]).bit_count()
                if d > best_d:
                    best_d = d
                    best_u = u
                tmp ^= lsb
            # Branch on vertices NOT adjacent to best_u (including best_u itself)
            branch_set = cand & ~incompat[best_u]
            while branch_set:
                lsb = branch_set & -branch_set
                v = lsb.bit_length() - 1
                branch_set ^= lsb
                cand ^= lsb
                cur.append(v)
                bnb(cand & incompat[v], cur)
                cur.pop()
                if len(cur) + cand.bit_count() <= len(best_clique) or nodes[0] > max_nodes:
                    return

        bnb((1 << n1) - 1, [])

    return len(best_clique), [ones[i] for i in best_clique]


def exact_or_rank_sat(M_red: np.ndarray, fool_pairs: List[Tuple[int, int]], timeout_s: float = 1.0) -> Tuple[int, int, str]:
    """
    Compute exact Boolean OR-rank rk_OR(M_red) via CaDiCaL195 SAT.
    Returns (lb, ub, status) where lb == ub if EXACT.
    """
    R, C = M_red.shape
    if R == 0 or C == 0:
        return 0, 0, "EXACT"
    lb = len(fool_pairs)
    ub = min(R, C)
    if lb >= ub:
        return lb, ub, "EXACT"
    if R * C > 450:
        return lb, ub, "SKIP_LARGE"

    def test_k(k: int) -> str:
        # Variables: u_{r, t} for r in [R], t in [k]; v_{c, t} for c in [C], t in [k];
        # w_{r, c, t} for M_red[r, c] == 1, t in [k].
        nv = 1
        u_var = [[0] * k for _ in range(R)]
        for r in range(R):
            for t in range(k):
                u_var[r][t] = nv; nv += 1
        v_var = [[0] * k for _ in range(C)]
        for c in range(C):
            for t in range(k):
                v_var[c][t] = nv; nv += 1
        clauses: List[List[int]] = []
        # Pin the fooling set into rectangles 0 .. len(fool_pairs)-1!
        for t, (rf, cf) in enumerate(fool_pairs):
            clauses.append([u_var[rf][t]])
            clauses.append([v_var[cf][t]])
        for r in range(R):
            for c in range(C):
                if M_red[r, c] == 0:
                    for t in range(k):
                        clauses.append([-u_var[r][t], -v_var[c][t]])
                else:
                    cover_lits = []
                    for t in range(k):
                        w = nv; nv += 1
                        clauses.append([-w, u_var[r][t]])
                        clauses.append([-w, v_var[c][t]])
                        cover_lits.append(w)
                    clauses.append(cover_lits)
        with Solver(name="cadical195", bootstrap_with=clauses) as solver:
            timed_out = [False]

            def killer() -> None:
                timed_out[0] = True
                solver.interrupt()

            timer = threading.Timer(timeout_s, killer)
            timer.start()
            try:
                sat = solver.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if sat is None or timed_out[0]:
                return "TIMEOUT"
            return "SAT" if sat else "UNSAT"

    # Search upward from lb to ub-1
    for k in range(lb, ub):
        st = test_k(k)
        if st == "SAT":
            return k, k, "EXACT"
        elif st == "UNSAT":
            lb = k + 1
        else:
            return lb, ub, "TIMEOUT"
    return ub, ub, "EXACT"


def bihomogeneous_anf_cut_ranks(tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int], d: int) -> Tuple[int, int]:
    """
    Reindex ANF according to X_idx (|X| vars) and Y_idx (|Y| vars),
    and compute (sum_{a,b} rk_{F2}(ANF_{a,b}), max_{a,b} rk_{F2}(ANF_{a,b}))
    across all bihomogeneous degree slices (a, b) with a >= 1, b >= 1!
    """
    anf = anf_mobius_np(tt, d)
    kx, ky = len(X_idx), len(Y_idx)
    # Build reindexed matrix A[mx, my] = anf[orig_mask]
    # Fast vectorized bit-mapping!
    x_masks = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        x_masks |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    y_masks = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        y_masks |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    A = anf[x_masks[:, None] | y_masks[None, :]]

    x_pop = np.array([m.bit_count() for m in range(1 << kx)])
    y_pop = np.array([m.bit_count() for m in range(1 << ky)])
    total_rk = 0
    max_rk = 0
    for a in range(1, kx + 1):
        rx = np.nonzero(x_pop == a)[0]
        for b in range(1, ky + 1):
            ry = np.nonzero(y_pop == b)[0]
            sub = A[np.ix_(rx, ry)]
            if sub.any():
                rk = gf2_rank_matrix(sub)
                total_rk += rk
                if rk > max_rk:
                    max_rk = rk
    return total_rk, max_rk


# =============================================================================
# 3. Cut Generators (Balanced Vertex Cuts, Internal vs Crossing, Conditioned)
# =============================================================================

def build_cut_matrix(tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int]) -> np.ndarray:
    kx, ky = len(X_idx), len(Y_idx)
    x_masks = np.zeros(1 << kx, dtype=np.int32)
    for b, ei in enumerate(X_idx):
        x_masks |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
    y_masks = np.zeros(1 << ky, dtype=np.int32)
    for b, ei in enumerate(Y_idx):
        y_masks |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
    return tt[x_masks[:, None] | y_masks[None, :]]


def enumerate_balanced_vcuts(n: int, edges: List[Tuple[int, int]]) -> List[Dict[str, object]]:
    """Enumerate balanced vertex cuts (V_L, V_R) with 0 in V_L, |V_L| == n//2."""
    d = len(edges)
    target_x = d // 2
    cuts = []
    for rest_L in itertools.combinations(range(1, n), n // 2 - 1):
        V_L = {0} | set(rest_L)
        E_L, E_R, E_C = [], [], []
        for idx, (u, v) in enumerate(edges):
            inL_u = u in V_L
            inL_v = v in V_L
            if inL_u and inL_v:
                E_L.append(idx)
            elif not inL_u and not inL_v:
                E_R.append(idx)
            else:
                E_C.append(idx)
        # Split E_C to balance |X| == floor(d/2), keeping E_L in X and E_R in Y when possible
        need_from_C = max(0, min(len(E_C), target_x - len(E_L)))
        X = E_L + E_C[:need_from_C]
        Y = E_R + E_C[need_from_C:]
        # If E_L itself > target_x or E_R > d - target_x (impossible on small graphs, guard anyway)
        if len(X) > target_x:
            Y = X[target_x:] + Y
            X = X[:target_x]
        cuts.append({
            "V_L": sorted(V_L),
            "E_L": E_L,
            "E_R": E_R,
            "E_C": E_C,
            "X": X,
            "Y": Y,
        })
    # Sort by smallest crossing cut |E_C| first (canonical min-cut first!)
    cuts.sort(key=lambda c: (len(c["E_C"]), abs(len(c["E_L"]) - len(c["E_R"])), c["V_L"]))
    return cuts


def analyze_cut_matrix(
    tt: np.ndarray, X_idx: Sequence[int], Y_idx: Sequence[int], d: int, do_or_rank: bool = True
) -> Dict[str, object]:
    M = build_cut_matrix(tt, X_idx, Y_idx)
    rk_f2 = gf2_rank_matrix(M)
    rk_svd, stable_rk, ent_h = schmidt_stats(M)
    rk_p = mod_prime_rank(M)
    # Cross-check exact prime rank vs SVD rank
    assert rk_p == rk_svd or abs(rk_p - rk_svd) == 0, f"Rank mismatch prime={rk_p} vs svd={rk_svd}"
    nl_west = nonlinear_side_dim_f2(M, len(X_idx))
    nl_east = nonlinear_side_dim_f2(M.T, len(Y_idx))
    M_red, uniq_x, uniq_y = deduplicate_bool_matrix(M)
    w_comm = 0 if uniq_x <= 1 else math.ceil(math.log2(uniq_x))
    e_comm = 0 if uniq_y <= 1 else math.ceil(math.log2(uniq_y))
    res: Dict[str, object] = {
        "rk_F2": rk_f2,
        "rk_R": rk_p,
        "uniq_X": uniq_x,
        "uniq_Y": uniq_y,
        "W_comm": w_comm,
        "E_comm": e_comm,
        "NLWest_F2": nl_west,
        "NLEast_F2": nl_east,
        "stable_rk": round(stable_rk, 3),
        "schmidt_H": round(ent_h, 3),
        "M_red_shape": [int(M_red.shape[0]), int(M_red.shape[1])],
    }
    if do_or_rank:
        fool_sz, fool_pairs = max_fooling_set_1indep(M_red)
        or_lb, or_ub, or_st = exact_or_rank_sat(M_red, fool_pairs, timeout_s=2.0)
        res["fool_LB"] = fool_sz
        res["rk_OR_lb"] = or_lb
        res["rk_OR_ub"] = or_ub
        res["rk_OR_status"] = or_st
    return res


def analyze_conditioned_internal(tt: np.ndarray, E_L: Sequence[int], E_R: Sequence[int], E_C: Sequence[int]) -> Dict[str, float]:
    """Fix each assignment c of crossing edges E_C; measure max, mean, and c=all-1s rk_F2 and rk_R of M_f^{(c)}[E_L, E_R]."""
    if not E_L or not E_R:
        return {
            "cond_max_F2": 0.0, "cond_mean_F2": 0.0, "cond_max_R": 0.0, "cond_mean_R": 0.0,
            "cond_all1_F2": 0.0, "cond_all1_R": 0.0, "cond_nz_frac": 0.0,
        }
    kL, kR, kC = len(E_L), len(E_R), len(E_C)
    l_masks = np.zeros(1 << kL, dtype=np.int32)
    for b, ei in enumerate(E_L):
        l_masks |= (((np.arange(1 << kL, dtype=np.int32) >> b) & 1) << ei)
    r_masks = np.zeros(1 << kR, dtype=np.int32)
    for b, ei in enumerate(E_R):
        r_masks |= (((np.arange(1 << kR, dtype=np.int32) >> b) & 1) << ei)
    base = l_masks[:, None] | r_masks[None, :]
    c_masks = np.zeros(1 << kC, dtype=np.int32)
    for b, ei in enumerate(E_C):
        c_masks |= (((np.arange(1 << kC, dtype=np.int32) >> b) & 1) << ei)
    rks_f2 = []
    rks_r = []
    nz = 0
    for cm in c_masks:
        M = tt[base | int(cm)]
        if not M.any():
            rks_f2.append(0)
            rks_r.append(0)
            continue
        nz += 1
        rks_f2.append(gf2_rank_matrix(M))
        rks_r.append(mod_prime_rank(M))
    return {
        "cond_max_F2": float(max(rks_f2)),
        "cond_mean_F2": round(float(np.mean(rks_f2)), 3),
        "cond_max_R": float(max(rks_r)),
        "cond_mean_R": round(float(np.mean(rks_r)), 3),
        "cond_all1_F2": float(rks_f2[-1]),
        "cond_all1_R": float(rks_r[-1]),
        "cond_nz_frac": round(nz / float(len(c_masks)), 3),
    }


# =============================================================================
# 4. Main Experiment Runner
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 96, flush=True)
    print("WAVE 30C / SKETCH 31 — EXP 1 (PROBE 1: CUT PRE-COMPUTATION BASIS COMPLEXITY)", flush=True)
    print("=" * 96, flush=True)

    graphs = build_graphs()
    all_results: Dict[str, object] = {}

    for gname, n, edges in graphs:
        tg = time.time()
        d = len(edges)
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs = enumerate_2factor_and_hc_masks(n, edges)
        n_disj = len(twofs) - len(hcs)
        print(f"\n--- {gname} (n={n}, d={d} edges): #PM={len(pms)}, #2F={len(twofs)}, #HC={len(hcs)}, #MultiRing={n_disj} ---", flush=True)

        # Build all 6 deterministic graph predicates
        tts: Dict[str, np.ndarray] = {
            "ExistsPM": build_tt_from_witnesses(d, pms, "exists"),
            "Exists2F": build_tt_from_witnesses(d, twofs, "exists"),
            "ExistsHC": build_tt_from_witnesses(d, hcs, "exists"),
            "ParityPM": build_tt_from_witnesses(d, pms, "parity"),
            "Parity2F": build_tt_from_witnesses(d, twofs, "parity"),
            "ParityHC": build_tt_from_witnesses(d, hcs, "parity"),
        }
        dens_hc = float(np.mean(tts["ExistsHC"]))

        # Build 3 Natural Proofs random controls (5 seeds each)
        n_seeds = 5 if d <= 12 else 3
        rand_suites: Dict[str, List[np.ndarray]] = {
            "Rand_Unif": [],
            "Rand_DensHC": [],
            "Rand_MonoHC": [],
        }
        for sd in range(n_seeds):
            rng = np.random.default_rng(3100 + d * 100 + sd)
            rand_suites["Rand_Unif"].append(rng.integers(0, 2, size=1 << d, dtype=np.uint8))
            rand_suites["Rand_DensHC"].append((rng.random(1 << d) < dens_hc).astype(np.uint8))
            # Monotone OR of #HC random n-edge subsets
            py_rng = random.Random(4100 + d * 100 + sd)
            all_n_subs = list(itertools.combinations(range(d), n))
            chosen = py_rng.sample(all_n_subs, min(len(hcs), len(all_n_subs)))
            rmasks = [sum(1 << e for e in sub) for sub in chosen]
            rand_suites["Rand_MonoHC"].append(build_tt_from_witnesses(d, rmasks, "exists"))

        cuts = enumerate_balanced_vcuts(n, edges)
        if d >= 15:
            cuts_use = cuts[:5]
        elif len(cuts) > 10:
            cuts_use = cuts[:6] + cuts[len(cuts) // 2 : len(cuts) // 2 + 4]
        else:
            cuts_use = cuts
        canon_cut = cuts_use[0]
        print(
            f"  Canonical min-cut V_L={canon_cut['V_L']}: |E_L|={len(canon_cut['E_L'])}, "
            f"|E_R|={len(canon_cut['E_R'])}, |E_C|={len(canon_cut['E_C'])}, |X|={len(canon_cut['X'])}, |Y|={len(canon_cut['Y'])} "
            f"(evaluating {len(cuts_use)} balanced cuts)",
            flush=True,
        )

        g_res: Dict[str, object] = {
            "n": n,
            "d": d,
            "n_PM": len(pms),
            "n_2F": len(twofs),
            "n_HC": len(hcs),
            "n_MultiRing": n_disj,
            "same_2F_HC": (len(twofs) == len(hcs)),
            "canon_cut": {
                "V_L": canon_cut["V_L"],
                "n_EL": len(canon_cut["E_L"]),
                "n_ER": len(canon_cut["E_R"]),
                "n_EC": len(canon_cut["E_C"]),
                "n_X": len(canon_cut["X"]),
                "n_Y": len(canon_cut["Y"]),
            },
            "predicates": {},
        }

        header = (
            f"  {'Predicate':<12} | {'dens':>6} | {'rkF2_mn':>7} {'rkF2_mx':>7} | "
            f"{'rkR_mn':>7} | {'NLW_mn':>6} {'NLW_mx':>6} | {'Wcm':>3} | "
            f"{'c_F2':>4} {'c_OR':>9} {'fool':>4} | {'IntC_F2':>7} | {'bihom':>6} | {'cMx2/R':>7} {'c1_2/R':>7}"
        )
        print(header, flush=True)
        print("  " + "-" * (len(header) - 2), flush=True)

        pred_order = list(tts.keys()) + list(rand_suites.keys())
        for pname in pred_order:
            is_rand = pname in rand_suites
            tt_list = rand_suites[pname] if is_rand else [tts[pname]]

            # Evaluate across cuts_use (for random controls on d>=15, evaluate canonical + 1 more cut for speed)
            cuts_here = cuts_use[:2] if (is_rand and d >= 15) else cuts_use
            all_f2, all_r, all_nlw, all_nle, all_ux, all_wc, all_sr, all_h = [], [], [], [], [], [], [], []
            canon_stats_list = []
            intc_f2_list, intc_r_list = [], []
            bihom_sum_list, bihom_max_list = [], []
            cond_max_f2_list, cond_max_r_list, cond_mean_f2_list = [], [], []
            cond_all1_f2_list, cond_all1_r_list = [], []

            for tt in tt_list:
                # Canonical cut with exact OR-rank (skip OR-rank on d>=15 random)
                do_or = (d <= 12) or (not is_rand)
                cs = analyze_cut_matrix(tt, canon_cut["X"], canon_cut["Y"], d, do_or_rank=do_or)
                canon_stats_list.append(cs)
                # Internal vs Crossing cut (E_L + E_R vs E_C)
                X_int = canon_cut["E_L"] + canon_cut["E_R"]
                Y_crs = canon_cut["E_C"]
                if X_int and Y_crs:
                    M_ic = build_cut_matrix(tt, X_int, Y_crs)
                    intc_f2_list.append(gf2_rank_matrix(M_ic))
                    intc_r_list.append(mod_prime_rank(M_ic))
                else:
                    intc_f2_list.append(0)
                    intc_r_list.append(0)
                # Bihomogeneous ANF cut rank on canonical cut (skip d>=15 random)
                if d <= 12 or not is_rand:
                    bsum, bmax = bihomogeneous_anf_cut_ranks(tt, canon_cut["X"], canon_cut["Y"], d)
                    bihom_sum_list.append(bsum)
                    bihom_max_list.append(bmax)
                # Conditioned E_L vs E_R over crossing assignments (always compute for graph predicates + d<=12 & K4K4!)
                if d <= 12 or not is_rand or len(canon_cut["E_C"]) <= 4:
                    cstats = analyze_conditioned_internal(tt, canon_cut["E_L"], canon_cut["E_R"], canon_cut["E_C"])
                    cond_max_f2_list.append(cstats["cond_max_F2"])
                    cond_max_r_list.append(cstats["cond_max_R"])
                    cond_mean_f2_list.append(cstats["cond_mean_F2"])
                    cond_all1_f2_list.append(cstats["cond_all1_F2"])
                    cond_all1_r_list.append(cstats["cond_all1_R"])

                # Across balanced vertex cuts
                for ci, ct in enumerate(cuts_here):
                    if ci == 0:
                        st = cs
                    else:
                        st = analyze_cut_matrix(tt, ct["X"], ct["Y"], d, do_or_rank=False)
                    all_f2.append(st["rk_F2"])
                    all_r.append(st["rk_R"])
                    all_nlw.append(st["NLWest_F2"])
                    all_nle.append(st["NLEast_F2"])
                    all_ux.append(st["uniq_X"])
                    all_wc.append(st["W_comm"])
                    all_sr.append(st["stable_rk"])
                    all_h.append(st["schmidt_H"])

            dens = float(np.mean([float(np.mean(tt)) for tt in tt_list]))
            c0 = canon_stats_list[0]
            if not is_rand:
                or_str = f"{c0['rk_OR_lb']}" if c0["rk_OR_lb"] == c0["rk_OR_ub"] else f"[{c0['rk_OR_lb']},{c0['rk_OR_ub']}]"
                fool_val = c0["fool_LB"]
            else:
                if "rk_OR_lb" in c0:
                    or_lb_mn = round(float(np.mean([x["rk_OR_lb"] for x in canon_stats_list])), 1)
                    or_ub_mn = round(float(np.mean([x["rk_OR_ub"] for x in canon_stats_list])), 1)
                    or_str = f"{or_lb_mn}" if or_lb_mn == or_ub_mn else f"[{or_lb_mn},{or_ub_mn}]"
                    fool_val = round(float(np.mean([x["fool_LB"] for x in canon_stats_list])), 1)
                else:
                    or_str = "-"
                    fool_val = -1

            rec = {
                "density": round(dens, 4),
                "vcut_rkF2_mean": round(float(np.mean(all_f2)), 2),
                "vcut_rkF2_max": int(max(all_f2)),
                "vcut_rkF2_min": int(min(all_f2)),
                "vcut_rkR_mean": round(float(np.mean(all_r)), 2),
                "vcut_rkR_max": int(max(all_r)),
                "NLWest_F2_mean": round(float(np.mean(all_nlw)), 2),
                "NLWest_F2_max": int(max(all_nlw)),
                "NLEast_F2_mean": round(float(np.mean(all_nle)), 2),
                "uniq_X_mean": round(float(np.mean(all_ux)), 2),
                "W_comm_mean": round(float(np.mean(all_wc)), 2),
                "W_comm_max": int(max(all_wc)),
                "stable_rk_mean": round(float(np.mean(all_sr)), 2),
                "schmidt_H_mean": round(float(np.mean(all_h)), 2),
                "canon_rkF2": round(float(np.mean([x["rk_F2"] for x in canon_stats_list])), 2),
                "canon_rkR": round(float(np.mean([x["rk_R"] for x in canon_stats_list])), 2),
                "canon_NLWest_F2": round(float(np.mean([x["NLWest_F2"] for x in canon_stats_list])), 2),
                "canon_fool_LB": fool_val,
                "canon_rkOR_str": or_str,
                "canon_M_red": c0["M_red_shape"],
                "int_vs_cross_F2": round(float(np.mean(intc_f2_list)), 2),
                "int_vs_cross_R": round(float(np.mean(intc_r_list)), 2),
                "bihom_sum_F2": round(float(np.mean(bihom_sum_list)), 2) if bihom_sum_list else -1,
                "bihom_max_F2": round(float(np.mean(bihom_max_list)), 2) if bihom_max_list else -1,
                "cond_EL_ER_maxF2": round(float(np.mean(cond_max_f2_list)), 2) if cond_max_f2_list else -1,
                "cond_EL_ER_maxR": round(float(np.mean(cond_max_r_list)), 2) if cond_max_r_list else -1,
                "cond_EL_ER_meanF2": round(float(np.mean(cond_mean_f2_list)), 2) if cond_mean_f2_list else -1,
                "cond_all1_F2": round(float(np.mean(cond_all1_f2_list)), 2) if cond_all1_f2_list else -1,
                "cond_all1_R": round(float(np.mean(cond_all1_r_list)), 2) if cond_all1_r_list else -1,
            }
            if not is_rand and "rk_OR_lb" in c0:
                rec["canon_rkOR_lb"] = c0["rk_OR_lb"]
                rec["canon_rkOR_ub"] = c0["rk_OR_ub"]
                rec["canon_rkOR_status"] = c0["rk_OR_status"]
            g_res["predicates"][pname] = rec

            bih_s = f"{rec['bihom_sum_F2']:>6.1f}" if rec["bihom_sum_F2"] >= 0 else "     -"
            cmx_s = f"{rec['cond_EL_ER_maxF2']:.0f}/{rec['cond_EL_ER_maxR']:.0f}" if rec["cond_EL_ER_maxF2"] >= 0 else "-"
            c1_s = f"{rec['cond_all1_F2']:.0f}/{rec['cond_all1_R']:.0f}" if rec["cond_all1_F2"] >= 0 else "-"
            print(
                f"  {pname:<12} | {dens:>6.4f} | {rec['vcut_rkF2_mean']:>7.2f} {rec['vcut_rkF2_max']:>7d} | "
                f"{rec['vcut_rkR_mean']:>7.2f} | {rec['NLWest_F2_mean']:>6.2f} {rec['NLWest_F2_max']:>6d} | "
                f"{rec['W_comm_max']:>3d} | {rec['canon_rkF2']:>4.0f} {or_str:>9} {str(fool_val):>4} | "
                f"{rec['int_vs_cross_F2']:>7.1f} | {bih_s} | {cmx_s:>7} {c1_s:>7}",
                flush=True,
            )

        all_results[gname] = g_res
        print(f"  [{gname} done in {time.time() - tg:.2f}s]", flush=True)

    # Summary Scorecard for Probe 1: Where does ExistsHC beat BOTH ExistsPM AND Exists2F?
    print("\n" + "=" * 96, flush=True)
    print("PROBE 1 BRUTAL HONESTY SCORECARD: ExistsHC vs Exists2F (in P) vs ExistsPM (in P) vs Random", flush=True)
    print("=" * 96, flush=True)
    for gname in [g[0] for g in graphs]:
        gr = all_results[gname]
        if gr["same_2F_HC"]:
            continue
        p = gr["predicates"]
        print(f"  {gname} (#MultiRing={gr['n_MultiRing']}, #HC={gr['n_HC']}):", flush=True)
        for metric in ["vcut_rkF2_mean", "vcut_rkF2_max", "vcut_rkR_mean", "NLWest_F2_mean", "int_vs_cross_F2", "bihom_sum_F2", "cond_EL_ER_maxF2", "cond_EL_ER_maxR", "cond_all1_F2", "cond_all1_R"]:
            v_pm = p["ExistsPM"][metric]
            v_2f = p["Exists2F"][metric]
            v_hc = p["ExistsHC"][metric]
            v_ru = p["Rand_Unif"][metric]
            v_rd = p["Rand_DensHC"][metric]
            v_rm = p["Rand_MonoHC"][metric]
            beats_p = "HC > BOTH P!" if (v_hc > v_2f and v_hc > v_pm) else ("HC > 2F only" if v_hc > v_2f else ("HC == 2F" if v_hc == v_2f else "2F > HC!"))
            print(
                f"    {metric:<18}: PM={v_pm:>6}  2F={v_2f:>6}  HC={v_hc:>6}  | {beats_p:<13} | "
                f"RandU={v_ru:>6}  RandD={v_rd:>6}  RandM={v_rm:>6}",
                flush=True,
            )

    print(f"\nTotal elapsed: {time.time() - t_start:.2f}s", flush=True)
    print("===JSON_RESULT_START===", flush=True)
    print(json.dumps(all_results, separators=(",", ":")), flush=True)
    print("===JSON_RESULT_END===", flush=True)


if __name__ == "__main__":
    main()
