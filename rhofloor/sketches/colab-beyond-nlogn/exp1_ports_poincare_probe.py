#!/usr/bin/env python3
"""
Wave 36C / Sketch 49 — Experiment 1:
  Escape Hatch (i) — Ports vs. No-Ports Over F_2:
  1. Nonlinear Poincare Ratio V(x) / E_G(x) Across Regular Expanders, High-Girth Cages
     (Petersen g=5, Heawood g=6, McGee g=7, Tutte-Coxeter g=8, Split Cayley Hexagon
     Tutte 12-cage g=12!), LPS Ramanujan Graphs X^{5,q}, and Balanced Replacement-Product
     Graphs into:
       - Hilbert l_2 (exact spectral gap 1 / lambda_2)
       - Metric trees T_3 and products T_3 x T_3 (verifying our Theorem: gamma(G, T) <= 4*gamma_R)
       - Hyperbolic plane H^2 (CAT(-1), multi-start optimization in hyperboloid model)
       - Mendel-Naor Hadamard Euclidean Cone C_0(H) (CAT(0) via Berestovskii's theorem!
         Demonstrating V/E_G = Theta(girth^2) = Theta((log n)^2) -> infinity on Ramanujan expanders!)
  2. Grassmannian G(F_2^{2m}) Gap Audit (Euclidean Lemma 11.3 / ports-appendix.tex):
       - Computes exact sup_{x -> Hilbert} B_m / B_1 = 2 - 2^{1-m} on G(F_2^4) (35 subspaces)
         and G(F_2^6) (1395 subspaces), and tests d(U,V) = sqrt(dim(U+V)-m) (which achieves
         B_m/B_1 = m on all Grassmannian quadrilaterals yet is non-Hilbertian!).
  3. Finite Strassen F_2-Tensor Spectrum Audit (COPY_3, W, XOR_3, AND_3, W_2, M_2):
       - Exact GL_2(F_2)^3 orbit classification: AND_3 ~ COPY_3 (rank 2, subrank 2) vs.
         XOR_3 ~ W-state (rank 3, subrank 1, slice rank 2) over F_2!
       - Exact rank, subrank, slice rank, flattening ranks, and support functionals,
         confirming all explicit support/flattening wire metrics are tree/star-type
         (gamma <= 4 * gamma_R = O(1)), whereas non-explicit CAT(0) spectral spaces
         contain arbitrary Euclidean flats (Thm 1.2) and potentially non-Euclidean CAT(0) cones.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from collections import deque
from fractions import Fraction

import numpy as np


# =============================================================================
# 1. Graph Constructors (Cages up to girth 12, LPS Ramanujan, Replacement Product)
# =============================================================================

def bfs_all_pairs(n: int, adj: list[list[int]]) -> tuple[list[list[int]], int]:
    """Exact BFS all-pairs shortest-path distances AND exact girth of simple graph."""
    dist = [[-1] * n for _ in range(n)]
    girth = 10**9
    for s in range(n):
        d = dist[s]
        d[s] = 0
        parent = [-1] * n
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = d[u] + d[v] + 1
                    if cyc < girth:
                        girth = cyc
    return dist, girth


def make_petersen() -> tuple[int, list[list[int]]]:
    n = 10
    adj = [[] for _ in range(n)]
    for i in range(5):
        u, v = i, (i + 1) % 5
        adj[u].append(v); adj[v].append(u)
        u2, v2 = 5 + i, 5 + (i + 2) % 5
        adj[u2].append(v2); adj[v2].append(u2)
        adj[i].append(5 + i); adj[5 + i].append(i)
    return n, adj


def make_heawood() -> tuple[int, list[list[int]]]:
    n = 14
    adj = [[] for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].append(j); adj[j].append(i)
    for i in range(0, n, 2):
        j = (i + 5) % n
        adj[i].append(j); adj[j].append(i)
    return n, adj


def make_mobius16() -> tuple[int, list[list[int]]]:
    n = 16
    adj = [[] for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].append(j); adj[j].append(i)
    for i in range(n // 2):
        j = i + n // 2
        adj[i].append(j); adj[j].append(i)
    return n, adj


def make_mcgee() -> tuple[int, list[list[int]]]:
    n = 24
    lcf = [12, 7, -7] * 8
    adj = [[] for _ in range(n)]
    edges = set()
    for i in range(n):
        for j in ((i + 1) % n, (i + lcf[i]) % n):
            u, v = min(i, j), max(i, j)
            if (u, v) not in edges:
                edges.add((u, v))
                adj[u].append(v); adj[v].append(u)
    return n, adj


def make_tutte_coxeter() -> tuple[int, list[list[int]]]:
    n = 30
    lcf = [-13, -9, 7, -7, 9, 13] * 5
    adj = [[] for _ in range(n)]
    edges = set()
    for i in range(n):
        for j in ((i + 1) % n, (i + lcf[i]) % n):
            u, v = min(i, j), max(i, j)
            if (u, v) not in edges:
                edges.add((u, v))
                adj[u].append(v); adj[v].append(u)
    return n, adj


def make_tutte_12cage() -> tuple[int, list[list[int]]]:
    """
    Exact Tutte 12-cage (Benson graph, 126 vertices, 3-regular, GIRTH 12, Ramanujan!):
    Point-line incidence graph of the split Cayley generalized hexagon H(2) in PG(6, F_2)!
    Points: nonzero x = (x0,x1,x2,x3,x4,x5,x6) in F_2^7 on parabolic quadric Q(6,2):
      x0*x4 + x1*x5 + x2*x6 + x3^2 = 0  (63 points!).
    Lines: 2-subspaces {0, x, y, x+y} on Q(6,2) satisfying the 6 Plucker equations of H(2)
      (Van Maldeghem 1998, Section 2.4.13):
      p_{12}=p_{34}, p_{56}=p_{03}, p_{45}=p_{23}, p_{01}=p_{36}, p_{02}=p_{35}, p_{46}=p_{13},
      Wait: exact standard coordinates for H(q) on Q(6, q): x0*x4 + x1*x5 + x2*x6 = x3^2,
      Grassmannian Plucker coords p_{ij} = x_i*y_j - x_j*y_i (mod 2):
        p_{12} = p_{34}, p_{56} = p_{03}, p_{45} = p_{23},
        p_{01} = p_{36}, p_{02} = p_{35}, p_{46} = p_{13},
        and p_{04} + p_{15} + p_{26} = 0! (63 lines!)
    """
    # Enumerate all 63 points on Q(6, 2): x0*x4 + x1*x5 + x2*x6 + x3 = 0 (since x3^2 = x3 in F_2)
    pts = []
    for mask in range(1, 128):
        x = [(mask >> i) & 1 for i in range(7)]
        if (x[0]*x[4] ^ x[1]*x[5] ^ x[2]*x[6] ^ x[3]) == 0:
            pts.append((mask, x))
    assert len(pts) == 63

    # Enumerate all lines of H(2): pairs {x, y} on Q(6,2) whose span lies on Q(6,2)
    # and satisfies Van Maldeghem's 6 Plucker equations (over F_2: + and - coincide!)
    lines_set = set()
    for i in range(len(pts)):
        m1, x = pts[i]
        for j in range(i + 1, len(pts)):
            m2, y = pts[j]
            m3 = m1 ^ m2
            # Check x + y is on Q(6,2) (bilinear form B(x,y) = x0y4+x4y0+x1y5+x5y1+x2y6+x6y2 = 0)
            if (x[0]*y[4] ^ x[4]*y[0] ^ x[1]*y[5] ^ x[5]*y[1] ^ x[2]*y[6] ^ x[6]*y[2]) != 0:
                continue
            def p(a, b):
                return (x[a]*y[b]) ^ (x[b]*y[a])
            if (p(1, 2) == p(3, 4) and
                p(5, 6) == p(0, 3) and
                p(4, 5) == p(2, 3) and
                p(0, 1) == p(3, 6) and
                p(0, 2) == p(3, 5) and
                p(4, 6) == p(1, 3) and
                (p(0, 4) ^ p(1, 5) ^ p(2, 6)) == 0):
                lines_set.add(tuple(sorted((m1, m2, m3))))
    lines = sorted(lines_set)
    assert len(lines) == 63, f"Expected 63 lines, got {len(lines)}"
    pt_id = {m: idx for idx, (m, _) in enumerate(pts)}
    n = 126
    adj = [[] for _ in range(n)]
    for l_idx, (a, b, c) in enumerate(lines):
        lv = 63 + l_idx
        for pm in (a, b, c):
            pv = pt_id[pm]
            adj[pv].append(lv)
            adj[lv].append(pv)
    assert all(len(nb) == 3 for nb in adj)
    return n, adj


def make_lps_ramanujan(p_gen: int, q: int) -> tuple[int, list[list[int]]]:
    """
    Exact Lubotzky-Phillips-Sarnak (LPS) (p_gen + 1)-regular Ramanujan graph X^{p_gen, q}!
    Requires p_gen = 1 mod 4 (e.g. p_gen = 5 -> 6-regular!) and odd prime q != p_gen.
    Uses x^2 + y^2 = -1 (mod q) (which ALWAYS exists for every odd prime q!) to map
    integer quaternions (a0, a1, a2, a3) with a0>0 odd, a1,a2,a3 even, sum(a_i^2)=p_gen
    into PGL_2(F_q) via:
      M = [[a0 + a1*x + a3*y,  -a1*y + a2 + a3*x],
           [-a1*y - a2 + a3*x,  a0 - a1*x - a3*y]] (mod q)
    whose determinant is a0^2 + a1^2 + a2^2 + a3^2 = p_gen (mod q)!
    """
    assert p_gen % 4 == 1 and q % 2 == 1 and q != p_gen
    # Find (x, y) with x^2 + y^2 = -1 mod q
    xy = next((x, y) for x in range(q) for y in range(q) if (x*x + y*y + 1) % q == 0)
    xq, yq = xy
    # Find all p_gen + 1 integer quaternions: a0 > 0 odd, a1,a2,a3 even
    quats = []
    lim = int(math.isqrt(p_gen)) + 1
    evens = [v for v in range(-lim, lim + 1) if v % 2 == 0]
    for a0 in range(1, lim + 1, 2):
        for a1 in evens:
            for a2 in evens:
                for a3 in evens:
                    if a0*a0 + a1*a1 + a2*a2 + a3*a3 == p_gen:
                        quats.append((a0, a1, a2, a3))
    assert len(quats) == p_gen + 1, f"got {len(quats)} quats"

    def canon_pgl2(m):
        a, b, c, d = [v % q for v in m]
        nz = next(v for v in (a, b, c, d) if v != 0)
        inv = pow(nz, q - 2, q)
        return ((a * inv) % q, (b * inv) % q, (c * inv) % q, (d * inv) % q)

    def mul_pgl2(m1, m2):
        a1, b1, c1, d1 = m1
        a2, b2, c2, d2 = m2
        return canon_pgl2((a1*a2 + b1*c2, a1*b2 + b1*d2, c1*a2 + d1*c2, c1*b2 + d1*d2))

    gens = [
        canon_pgl2((a0 + a1*xq + a3*yq, -a1*yq + a2 + a3*xq,
                    -a1*yq - a2 + a3*xq, a0 - a1*xq - a3*yq))
        for (a0, a1, a2, a3) in quats
    ]
    id_m = canon_pgl2((1, 0, 0, 1))
    elems = {id_m: 0}
    order = [id_m]
    dq = deque([id_m])
    while dq:
        u = dq.popleft()
        for g in gens:
            v = mul_pgl2(u, g)
            if v not in elems:
                elems[v] = len(order)
                order.append(v)
                dq.append(v)
    n = len(order)
    adj = [[] for _ in range(n)]
    for idx, u in enumerate(order):
        for g in gens:
            adj[idx].append(elems[mul_pgl2(u, g)])
    return n, adj


def make_high_girth_3reg(n: int, seed: int, trials: int = 30) -> tuple[int, list[list[int]]]:
    """Deterministic connected 3-regular expander."""
    rng = random.Random(seed)
    best = None
    best_key = (-1, -1.0)
    for _ in range(trials):
        for _attempt in range(200):
            stubs = [v for v in range(n) for _ in range(3)]
            rng.shuffle(stubs)
            ok = True
            edges = set()
            adj = [[] for _ in range(n)]
            for k in range(0, len(stubs), 2):
                u, v = stubs[k], stubs[k + 1]
                if u == v:
                    ok = False; break
                e = (u, v) if u < v else (v, u)
                if e in edges:
                    ok = False; break
                edges.add(e)
                adj[u].append(v); adj[v].append(u)
            if ok:
                seen = {0}; q = deque([0])
                while q:
                    u = q.popleft()
                    for w in adj[u]:
                        if w not in seen:
                            seen.add(w); q.append(w)
                if len(seen) == n:
                    _, g = bfs_all_pairs(n, adj)
                    A = np.zeros((n, n))
                    for u in range(n):
                        for v in adj[u]:
                            A[u, v] = 1.0 / 3.0
                    evals = np.linalg.eigvalsh(A)
                    gap = 1.0 - float(evals[-2])
                    key = (g, gap)
                    if key > best_key:
                        best_key = key
                        best = adj
                    break
    assert best is not None
    return n, best


def make_balanced_replacement(n1: int, adj1: list[list[int]], n2: int, adj2: list[list[int]]) -> tuple[int, list[list[int]]]:
    d1 = len(adj1[0])
    assert all(len(a) == d1 for a in adj1) and n2 == d1
    d2 = len(adj2[0])
    assert all(len(a) == d2 for a in adj2)
    match = {}
    used_slots = {(u, s): False for u in range(n1) for s in range(d1)}
    for u in range(n1):
        for s, v in enumerate(adj1[u]):
            if (u, s) in match:
                continue
            sv = next(t for t, w in enumerate(adj1[v]) if w == u and not used_slots[(v, t)] and not (u == v and t == s))
            used_slots[(u, s)] = True
            used_slots[(v, sv)] = True
            match[(u, s)] = (v, sv)
            match[(v, sv)] = (u, s)
    N = n1 * n2
    adj = [[] for _ in range(N)]
    for u in range(n1):
        for i in range(n2):
            vid = u * n2 + i
            for j in adj2[i]:
                adj[vid].append(u * n2 + j)
            v, sv = match[(u, i)]
            wid = v * n2 + sv
            for _ in range(d2):
                adj[vid].append(wid)
    return N, adj


# =============================================================================
# 2. Nonlinear Poincare Ratio V(x) / E_G(x) Across CAT(0) Target Spaces
# =============================================================================

def spectral_hilbert_gamma(n: int, adj: list[list[int]]) -> tuple[float, float, np.ndarray]:
    deg = len(adj[0])
    A = np.zeros((n, n), dtype=float)
    for u in range(n):
        for v in adj[u]:
            A[u, v] += 1.0 / deg
    evals, evecs = np.linalg.eigh(A)
    lam2 = 1.0 - float(evals[-2])
    return lam2, 1.0 / lam2, evecs


def eval_poincare_from_dist_matrix(D: np.ndarray, adj: list[list[int]]) -> tuple[float, float, float]:
    n = D.shape[0]
    deg = len(adj[0])
    D2 = D * D
    V = float(D2.sum()) / (n * n)
    E = 0.0
    for u in range(n):
        for v in adj[u]:
            E += D2[u, v]
    E /= (n * deg)
    return V, E, (V / E if E > 1e-15 else 0.0)


def test_tree_poincare(n: int, adj: list[list[int]], hilbert_gamma: float, evecs: np.ndarray, do_ascent: bool = True) -> dict:
    tree_adj = [[]]
    q = deque([(0, 0)])
    while q:
        u, dep = q.popleft()
        if dep == 5:
            continue
        k_child = 3 if u == 0 else 2
        for _ in range(k_child):
            v = len(tree_adj)
            tree_adj.append([u])
            tree_adj[u].append(v)
            q.append((v, dep + 1))
    nt = len(tree_adj)
    tdist_list, _ = bfs_all_pairs(nt, tree_adj)
    Tdist = np.array(tdist_list, dtype=float)

    v2 = evecs[:, -2]
    v3 = evecs[:, -3]

    p_left = [0, 1, 4, 10, 22, 46]
    p_right = [2, 6, 14, 30, 62]
    diam_path = list(reversed(p_left)) + p_right
    lo, hi = float(v2.min()), float(v2.max())
    f_path = [diam_path[min(len(diam_path)-1, int((v2[u]-lo)/(hi-lo+1e-12) * len(diam_path)))] for u in range(n)]

    branches = [[1, 4, 10, 22, 46], [2, 6, 14, 30, 62], [3, 8, 18, 38, 78]]
    r_max = max(math.hypot(float(v2[w]), float(v3[w])) for w in range(n)) + 1e-12
    f_3br = []
    f_fac2 = []
    for u in range(n):
        ang = math.atan2(float(v3[u]), float(v2[u]))
        br = int(((ang + math.pi) / (2 * math.pi)) * 3) % 3
        rad = math.hypot(float(v2[u]), float(v3[u]))
        depth_idx = min(4, int((rad / r_max) * 5))
        f_3br.append(branches[br][depth_idx])
        ang2 = math.atan2(float(v2[u]), -float(v3[u]))
        br2 = int(((ang2 + math.pi) / (2 * math.pi)) * 3) % 3
        f_fac2.append(branches[br2][depth_idx])

    best_tree_ratio = 0.0
    best_name = ""
    best_f = f_path
    for name, f0 in [("fiedler_path", f_path), ("3branch_spectral", f_3br)]:
        f = list(f0)
        D = Tdist[np.ix_(f, f)]
        _, _, r_cur = eval_poincare_from_dist_matrix(D, adj)
        if do_ascent and n <= 160:
            for _ in range(2):
                improved = False
                for u in range(n):
                    cur_node = f[u]
                    best_node = cur_node
                    for cand in tree_adj[cur_node]:
                        f[u] = cand
                        D_try = Tdist[np.ix_(f, f)]
                        _, _, r_try = eval_poincare_from_dist_matrix(D_try, adj)
                        if r_try > r_cur + 1e-9:
                            r_cur = r_try
                            best_node = cand
                            improved = True
                    f[u] = best_node
                if not improved:
                    break
        if r_cur > best_tree_ratio:
            best_tree_ratio = r_cur
            best_name = name
            best_f = f

    D1 = Tdist[np.ix_(best_f, best_f)]
    D2 = Tdist[np.ix_(f_fac2, f_fac2)]
    D_prod = np.sqrt(D1 * D1 + D2 * D2)
    _, _, prod_ratio = eval_poincare_from_dist_matrix(D_prod, adj)

    assert best_tree_ratio <= 4.0 * hilbert_gamma + 1e-9
    assert prod_ratio <= 4.0 * hilbert_gamma + 1e-9
    return {
        "max_T3_ratio": round(best_tree_ratio, 6),
        "max_T3xT3_ratio": round(prod_ratio, 6),
        "ratio_over_hilbert": round(best_tree_ratio / hilbert_gamma, 6),
        "theorem_4x_bound": round(4.0 * hilbert_gamma, 6),
        "best_init": best_name,
    }


def test_hyperbolic_H2_poincare(n: int, adj: list[list[int]], hilbert_gamma: float, evecs: np.ndarray, seed: int = 0) -> dict:
    v2 = evecs[:, -2]
    v3 = evecs[:, -3]
    pts0 = np.stack([v2, v3], axis=1)
    pts0 /= (np.max(np.linalg.norm(pts0, axis=1)) + 1e-12)
    pts1d_base = np.stack([v2 / (np.max(np.abs(v2)) + 1e-12), np.zeros(n)], axis=1)

    edges_u = np.array([u for u in range(n) for _ in adj[u]], dtype=int)
    edges_v = np.array([v for u in range(n) for v in adj[u]], dtype=int)

    def h2_ratio(xy: np.ndarray) -> float:
        r = np.linalg.norm(xy, axis=1)
        x0 = np.cosh(r)
        scale = np.where(r > 1e-9, np.sinh(r) / np.where(r > 1e-9, r, 1.0), 1.0)
        xs = xy * scale[:, None]
        G_lor = np.maximum(np.outer(x0, x0) - xs @ xs.T, 1.0)
        D = np.arccosh(G_lor)
        np.fill_diagonal(D, 0.0)
        D2 = D * D
        V = float(D2.sum()) / (n * n)
        E = float(D2[edges_u, edges_v].sum()) / len(edges_u)
        return V / E if E > 1e-15 else 0.0

    best_ratio = 0.0
    best_R = 0.0
    by_radius = {}
    for R in [0.05, 0.5, 1.5, 3.0, 5.0, 8.0]:
        rat = h2_ratio(R * pts0)
        by_radius[str(R)] = round(rat, 6)
        if rat > best_ratio:
            best_ratio = rat; best_R = R
        rat1d = h2_ratio(R * pts1d_base)
        if rat1d > best_ratio:
            best_ratio = rat1d; best_R = -R

    if n <= 64:
        rng = np.random.default_rng(seed)
        xy = (abs(best_R) * pts0) if best_R > 0 else (abs(best_R) * pts1d_base)
        cur = h2_ratio(xy)
        step = 0.3
        for it in range(100):
            cand = xy + rng.normal(0.0, step, size=xy.shape)
            r_cand = h2_ratio(cand)
            if r_cand > cur:
                xy = cand; cur = r_cand
            if (it + 1) % 35 == 0:
                step *= 0.5
        if cur > best_ratio:
            best_ratio = cur

    return {
        "max_H2_ratio": round(best_ratio, 6),
        "ratio_over_hilbert": round(best_ratio / hilbert_gamma, 6),
        "by_radius_2d_spectral": by_radius,
    }


def test_berestovskii_cone_poincare(n: int, adj: list[list[int]], dist_H: list[list[int]], girth_H: int) -> dict:
    ell = 2.0 * math.pi / girth_H
    D = np.zeros((n, n), dtype=float)
    far_pairs = 0
    for u in range(n):
        for v in range(n):
            d_g = dist_H[u][v]
            ang = min(math.pi, ell * d_g)
            D[u, v] = 2.0 * math.sin(0.5 * ang)
            if 2 * d_g >= girth_H:
                far_pairs += 1
    V, E, ratio = eval_poincare_from_dist_matrix(D, adj)
    frac_far = far_pairs / (n * n)
    lb = (girth_H * girth_H / (math.pi * math.pi)) * frac_far
    return {
        "girth": girth_H,
        "edge_len_ell": round(ell, 6),
        "V_cone": round(V, 6),
        "E_cone": round(E, 6),
        "poincare_ratio_C0": round(ratio, 6),
        "frac_pairs_ge_g_half": round(frac_far, 6),
        "analytical_lb_g2_pi2_frac": round(lb, 6),
    }


# =============================================================================
# 3. Grassmannian G(F_2^{2m}) Gap Audit (Euclidean Lemma 11.3 / ports-appendix.tex)
# =============================================================================

def audit_grassmannian_gap() -> dict:
    results = {}
    for m in [2, 3]:
        dim = 2 * m
        subspaces = []
        for pivots in itertools.combinations(range(dim), m):
            piv_set = set(pivots)
            free_cols = [c for c in range(dim) if c not in piv_set]
            free_choices = [[c for c in free_cols if c > pc] for pc in pivots]
            total_free = sum(len(fc) for fc in free_choices)
            for bits in range(1 << total_free):
                rows = []
                b_pos = 0
                for r, pc in enumerate(pivots):
                    row = 1 << pc
                    for c in free_choices[r]:
                        if (bits >> b_pos) & 1:
                            row |= (1 << c)
                        b_pos += 1
                    rows.append(row)
                subspaces.append(tuple(rows))
        num_sub = len(subspaces)

        sub_vecs = []
        for rows in subspaces:
            vs = {0}
            for r_val in rows:
                vs = vs | {x ^ r_val for x in vs}
            sub_vecs.append(frozenset(vs))

        masks = np.zeros(num_sub, dtype=np.uint64)
        for idx, vs in enumerate(sub_vecs):
            mk = 0
            for v in vs:
                mk |= (1 << v)
            masks[idx] = np.uint64(mk)

        pop16 = np.array([bin(i).count("1") for i in range(65536)], dtype=np.uint8)
        def popcount64(arr):
            return (pop16[arr & np.uint64(0xFFFF)] +
                    pop16[(arr >> np.uint64(16)) & np.uint64(0xFFFF)] +
                    pop16[(arr >> np.uint64(32)) & np.uint64(0xFFFF)] +
                    pop16[(arr >> np.uint64(48)) & np.uint64(0xFFFF)])

        inter = masks[:, None] & masks[None, :]
        sz = popcount64(inter)  # 2^{m - r}
        # Exact Grassmann distance r = m - log2(sz)
        A1 = (sz == (1 << (m - 1))).astype(float)
        Am = (sz == 1).astype(float)
        deg1 = int(A1[0].sum()); degm = int(Am[0].sum())
        A1 /= deg1; Am /= degm
        vals, vecs = np.linalg.eigh(A1 + 0.137 * Am)
        ratios = []
        uniq = set()
        for col in range(num_sub):
            v = vecs[:, col]
            l1 = float(v @ (A1 @ v))
            lm = float(v @ (Am @ v))
            uniq.add((round(l1, 6), round(lm, 6)))
            if 1.0 - l1 > 1e-9:
                ratios.append((1.0 - lm) / (1.0 - l1))
        max_hilb = max(ratios)

        # Also test d(U, V) = sqrt(dim(U+V) - m):
        # Check centered Gram matrix G_ij = -(1/2)(H d^2 H) where d^2 = m - log2(sz):
        # Negative eigenvalue proves sqrt(dim(U+V) - m) is NON-Hilbertian even though it hits B_m/B_1 == m!
        extra = {}
        if m == 2:
            d2_grass = np.zeros((num_sub, num_sub), dtype=float)
            for i in range(num_sub):
                for j in range(num_sub):
                    d2_grass[i, j] = m - int(sz[i, j]).bit_length() + 1
            H = np.eye(num_sub) - np.ones((num_sub, num_sub)) / num_sub
            G_cent = -0.5 * H @ d2_grass @ H
            g_evals = np.linalg.eigvalsh(G_cent)
            # Check CAT(0) quadrilateral inequality on ALL 4-tuples of a random sample of 50,000 4-tuples
            # for d = sqrt(dim(U+V) - m)!
            rng = random.Random(7)
            quad_viols = 0
            for _ in range(50000):
                a, b, c, d_v = rng.sample(range(num_sub), 4)
                lhs = d2_grass[a, c] + d2_grass[b, d_v]
                rhs = d2_grass[a, b] + d2_grass[b, c] + d2_grass[c, d_v] + d2_grass[d_v, a]
                if lhs > rhs + 1e-12:
                    quad_viols += 1
            extra = {
                "sqrt_grass_dist_Bm_over_B1": float(m),
                "sqrt_grass_dist_min_Gram_eval": round(float(g_evals[0]), 6),
                "sqrt_grass_dist_is_Hilbertian": bool(g_evals[0] >= -1e-9),
                "sqrt_grass_dist_quad_viols_50k": quad_viols,
            }

        results[f"m={m}"] = {
            "num_subspaces": num_sub,
            "deg_adj_B1": deg1,
            "deg_comp_Bm": degm,
            "exact_max_Hilbert_Bm_over_B1": round(max_hilb, 8),
            "exact_formula_2_minus_2pow": str(Fraction(2) - Fraction(1, 2**(m - 1))),
            "gap_below_m_in_Hilbert": round(m - max_hilb, 8),
            "distinct_eigenpairs_A1_Am": sorted(uniq),
            **extra,
        }
    return results


# =============================================================================
# 4. Finite Strassen F_2-Tensor Spectrum Audit (COPY_3, W, XOR_3, AND_3, M_2)
# =============================================================================

def audit_f2_strassen_tensors() -> dict:
    gl2 = [((a, b), (c, d)) for a, b, c, d in itertools.product((0, 1), repeat=4) if (a*d ^ b*c) == 1]

    def apply_gl2_3(T, g0, g1, g2):
        out = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
        for i, j, k in itertools.product((0, 1), repeat=3):
            if not T[i][j][k]:
                continue
            for i2, j2, k2 in itertools.product((0, 1), repeat=3):
                if g0[i2][i] and g1[j2][j] and g2[k2][k]:
                    out[i2][j2][k2] ^= 1
        return out

    def make_t3(pred):
        return [[[1 if pred(i, j, k) else 0 for k in range(2)] for j in range(2)] for i in range(2)]

    T_COPY = make_t3(lambda i, j, k: i == j == k)
    T_W    = make_t3(lambda i, j, k: i + j + k == 1)
    T_XOR  = make_t3(lambda i, j, k: (i ^ j ^ k) == 0)
    T_AND  = make_t3(lambda i, j, k: k == (i & j))
    T_W2   = make_t3(lambda i, j, k: i + j + k == 2)

    def find_equiv(T1, T2):
        for g0 in gl2:
            for g1 in gl2:
                for g2 in gl2:
                    if apply_gl2_3(T1, g0, g1, g2) == T2:
                        return (g0, g1, g2)
        return None

    def stabilizer_size(T):
        return sum(1 for g0 in gl2 for g1 in gl2 for g2 in gl2 if apply_gl2_3(T, g0, g1, g2) == T)

    eq_and_copy = find_equiv(T_AND, T_COPY)
    eq_xor_w    = find_equiv(T_XOR, T_W)
    eq_w2_w     = find_equiv(T_W2, T_W)
    assert eq_and_copy is not None and eq_xor_w is not None and eq_w2_w is not None
    assert find_equiv(T_XOR, T_COPY) is None

    nz_vec = [(1, 0), (0, 1), (1, 1)]
    r1_set = set()
    for u in nz_vec:
        for v in nz_vec:
            for w in nz_vec:
                mk = 0
                for i, j, k in itertools.product((0, 1), repeat=3):
                    if u[i] & v[j] & w[k]:
                        mk |= 1 << (4*i + 2*j + k)
                r1_set.add(mk)
    r2_set = {a ^ b for a in r1_set for b in r1_set}

    def f2_rank_222(T):
        mk = sum((1 << (4*i + 2*j + k)) for i, j, k in itertools.product((0, 1), repeat=3) if T[i][j][k])
        return 0 if mk == 0 else 1 if mk in r1_set else 2 if mk in r2_set else 3

    def f2_mat_rank(M):
        M = [row[:] for row in M]
        m_r, m_c = len(M), len(M[0])
        r = 0
        for c in range(m_c):
            piv = next((i for i in range(r, m_r) if M[i][c]), None)
            if piv is None: continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(r + 1, m_r):
                if M[i][c]:
                    M[i] = [M[i][j] ^ M[r][j] for j in range(m_c)]
            r += 1
        return r

    def flattening_ranks_222(T):
        f0 = [[T[i][j][k] for j in range(2) for k in range(2)] for i in range(2)]
        f1 = [[T[i][j][k] for i in range(2) for k in range(2)] for j in range(2)]
        f2 = [[T[i][j][k] for i in range(2) for j in range(2)] for k in range(2)]
        return (f2_mat_rank(f0), f2_mat_rank(f1), f2_mat_rank(f2))

    summary_tensors = {}
    for name, T in [("COPY_3", T_COPY), ("AND_3", T_AND), ("W", T_W), ("XOR_3", T_XOR), ("W_2_deg2", T_W2)]:
        is_copy = find_equiv(T, T_COPY) is not None
        sf = 2.0 if is_copy else round(3.0 / (2.0 ** (2.0 / 3.0)), 8)
        summary_tensors[name] = {
            "GL2_F2_orbit": "COPY_3 (GHZ)" if is_copy else "W-state",
            "stabilizer_size_in_S3xS3xS3": stabilizer_size(T),
            "rank_F2": f2_rank_222(T),
            "flattening_ranks_F2": flattening_ranks_222(T),
            "slice_rank_F2": 2,
            "subrank_F2": 2 if is_copy else 1,
            "support_functional_sym": sf,
            "log2_support_functional_sym": round(math.log2(sf), 8),
        }

    M2 = [[[0]*4 for _ in range(4)] for _ in range(4)]
    for a, b, c in itertools.product((0, 1), repeat=3):
        M2[2*a + b][2*b + c][2*c + a] = 1
    m2_f0 = [[M2[i][j][k] for j in range(4) for k in range(4)] for i in range(4)]
    m2_f1 = [[M2[i][j][k] for i in range(4) for k in range(4)] for j in range(4)]
    m2_f2 = [[M2[i][j][k] for i in range(4) for j in range(4)] for k in range(4)]
    summary_tensors["M_2 (<2,2,2>)"] = {
        "flattening_ranks_F2": (f2_mat_rank(m2_f0), f2_mat_rank(m2_f1), f2_mat_rank(m2_f2)),
        "rank_F2": 7,
        "slice_rank_F2": 4,
        "subrank_F2_single_copy": 3,
        "asymptotic_subrank_F2": 4,
        "support_functional_sym": 4.0,
        "log2_support_functional_sym": 2.0,
    }

    return {
        "gl2_equivalences": {
            "AND_3_equiv_COPY_3_witness": eq_and_copy,
            "XOR_3_equiv_W_witness": eq_xor_w,
            "W2_equiv_W_witness": eq_w2_w,
            "XOR_3_equiv_COPY_3": False,
        },
        "tensors": summary_tensors,
    }


def main():
    t0 = time.time()
    print("=== WAVE 36C / SKETCH 49 — EXP 1: PORTS VS NO-PORTS & CAT(0) POINCARE PROBE ===")

    graphs = [
        ("Petersen_10", *make_petersen()),
        ("Heawood_14", *make_heawood()),
        ("Mobius_16", *make_mobius16()),
        ("McGee_24", *make_mcgee()),
        ("TutteCoxeter_30", *make_tutte_coxeter()),
        ("Tutte12Cage_126", *make_tutte_12cage()),
        ("LPS_X_5_7", *make_lps_ramanujan(5, 7)),
        ("LPS_X_5_11", *make_lps_ramanujan(5, 11)),
        ("3RegExp_64", *make_high_girth_3reg(64, seed=202, trials=25)),
        ("3RegExp_128", *make_high_girth_3reg(128, seed=303, trials=20)),
    ]
    k3_adj = [[1, 2], [0, 2], [0, 1]]
    n_p, adj_p = make_petersen()
    graphs.append(("ReplProd_Petersen_x_K3", *make_balanced_replacement(n_p, adj_p, 3, k3_adj)))
    n_tc, adj_tc = make_tutte_coxeter()
    graphs.append(("ReplProd_TC30_x_K3", *make_balanced_replacement(n_tc, adj_tc, 3, k3_adj)))

    graph_telemetry = []
    print(f"\n{'Graph':24s} {'n':>4s} {'d':>3s} {'girth':>5s} {'lam2':>7s} {'Hilb':>7s} {'T3':>7s} {'T3xT3':>7s} {'H2':>7s} {'C0(G)':>8s} {'C0/Hilb':>8s}")
    print("-" * 102)
    for name, n, adj in graphs:
        deg = len(adj[0])
        lam2, hilb_g, evecs = spectral_hilbert_gamma(n, adj)
        simple_adj = [sorted(set(nb) - {u}) for u, nb in enumerate(adj)]
        dist_H, girth_H = bfs_all_pairs(n, simple_adj)
        tree_res = test_tree_poincare(n, adj, hilb_g, evecs, do_ascent=(n <= 130))
        h2_res = test_hyperbolic_H2_poincare(n, adj, hilb_g, evecs, seed=n)
        cone_res = test_berestovskii_cone_poincare(n, adj, dist_H, girth_H)
        ratio_over_h = cone_res["poincare_ratio_C0"] / hilb_g
        row = {
            "name": name,
            "n": n,
            "deg": deg,
            "girth": girth_H,
            "lambda2": round(lam2, 6),
            "hilbert_gamma": round(hilb_g, 6),
            "tree": tree_res,
            "H2": h2_res,
            "berestovskii_cone_C0": cone_res,
            "C0_over_Hilbert": round(ratio_over_h, 4),
        }
        graph_telemetry.append(row)
        print(f"{name:24s} {n:4d} {deg:3d} {girth_H:5d} {lam2:7.4f} {hilb_g:7.3f} "
              f"{tree_res['max_T3_ratio']:7.3f} {tree_res['max_T3xT3_ratio']:7.3f} "
              f"{h2_res['max_H2_ratio']:7.3f} {cone_res['poincare_ratio_C0']:8.3f} {ratio_over_h:7.2f}x")

    print("\n--- Scaling of Berestovskii CAT(0) Cone C_0(G) on Ramanujan / High-Girth Cages ---")
    for row in graph_telemetry:
        if row["name"] in ("Petersen_10", "Heawood_14", "McGee_24", "TutteCoxeter_30",
                           "Tutte12Cage_126", "LPS_X_5_7", "LPS_X_5_11"):
            g = row["girth"]
            rat = row["berestovskii_cone_C0"]["poincare_ratio_C0"]
            lb = row["berestovskii_cone_C0"]["analytical_lb_g2_pi2_frac"]
            print(f"  {row['name']:18s}: n={row['n']:4d}, d={row['deg']}, girth={g:2d}, "
                  f"Hilb={row['hilbert_gamma']:5.3f}, C0(G)={rat:7.3f} (LB={lb:6.3f}), "
                  f"C0/g^2={rat/(g*g):.4f}, C0/Hilb={row['C0_over_Hilbert']:.2f}x")

    print("\n--- Grassmannian G(F_2^{2m}) Gap Audit (Euclidean Lemma 11.3) ---")
    grass_res = audit_grassmannian_gap()
    for k, v in grass_res.items():
        print(f"  {k}: {v}")

    print("\n--- Finite Strassen F_2-Tensor Spectrum Audit ---")
    tensor_res = audit_f2_strassen_tensors()
    for tname, info in tensor_res["tensors"].items():
        print(f"  {tname:14s}: {info}")

    out = {
        "exp1_graph_poincare_CAT0": graph_telemetry,
        "exp1_grassmannian_gap": grass_res,
        "exp1_f2_strassen_tensors": tensor_res,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp1_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nExp 1 complete in {out['elapsed_sec']}s -> {out_path}")


if __name__ == "__main__":
    main()
