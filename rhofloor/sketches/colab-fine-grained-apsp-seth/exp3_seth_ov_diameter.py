"""
Wave 43C (Sketch 72) — Experiment 3:
Live End-to-End Verification of:
  1. Williams (2005) Split-and-List SETH -> OV exact equivalence across SAT & UNSAT 3-CNF formulas.
  2. Roditty-Vassilevska Williams (STOC 2013) OV -> Unweighted Graph Diameter (2 vs 3)
     on exact (2N + m + 2)-vertex graphs with <= 2Nm + 2N + 2m + 1 edges, verifying exact BFS
     diameter == 3 iff HasOrthogonalPair iff SAT, and diameter == 2 iff !HasOrthogonalPair iff UNSAT.
  3. Structural synthesis contrasting Waves 38A/38C/39A against Wave 43C.
"""

from __future__ import annotations

from collections import deque
import random
from typing import Dict, List, Tuple

Literal = Tuple[int, bool]  # (var_idx, polarity)
Clause = List[Literal]
CNF = List[Clause]


def eval_cnf(n: int, cnf: CNF, assign_bits: int) -> bool:
    for clause in cnf:
        sat = False
        for var, pol in clause:
            val = bool((assign_bits >> var) & 1)
            if val == pol:
                sat = True
                break
        if not sat:
            return False
    return True


def brute_force_sat(n: int, cnf: CNF) -> bool:
    for mask in range(1 << n):
        if eval_cnf(n, cnf, mask):
            return True
    return False


def seth_to_ov_balanced(n: int, cnf: CNF) -> Tuple[List[List[int]], List[List[int]]]:
    """Exact balanced split-and-list reduction matching Lean's `sethToOV_U` / `sethToOV_V`."""
    n1 = n // 2
    n2 = n - n1
    m = len(cnf)
    N1 = 1 << n1
    N2 = 1 << n2

    U_raw: List[List[int]] = []
    for mask in range(N1):
        vec = []
        for clause in cnf:
            left_sat = False
            for var, pol in clause:
                if var < n1 and bool((mask >> var) & 1) == pol:
                    left_sat = True
                    break
            vec.append(0 if left_sat else 1)
        U_raw.append(vec)

    # Pad U to N2 by duplicating U_raw[0] (matching Lean's `padIndex`)
    U = [U_raw[i] if i < N1 else list(U_raw[0]) for i in range(N2)]

    V: List[List[int]] = []
    for mask in range(N2):
        vec = []
        for clause in cnf:
            right_sat = False
            for var, pol in clause:
                if var >= n1 and bool((mask >> (var - n1)) & 1) == pol:
                    right_sat = True
                    break
            vec.append(0 if right_sat else 1)
        V.append(vec)

    return U, V


def has_orthogonal_pair(U: List[List[int]], V: List[List[int]]) -> bool:
    m = len(U[0]) if U else 0
    for u in U:
        for v in V:
            orth = True
            for c in range(m):
                if u[c] == 1 and v[c] == 1:
                    orth = False
                    break
            if orth:
                return True
    return False


def build_ov_graph(U: List[List[int]], V: List[List[int]]) -> Tuple[List[List[int]], int, int]:
    """
    Exact Roditty-Vassilevska Williams unweighted graph matching Lean's `ovGraph`:
      0 .. N-1             : vA[a]
      N .. 2N-1            : vB[b]
      2N .. 2N+m-1         : vC[c]
      2N+m                 : hubA
      2N+m+1               : hubB
    Returns (adjacency_list, num_vertices, num_undirected_edges).
    """
    N = len(U)
    m = len(U[0]) if U else 0
    num_verts = 2 * N + m + 2
    hubA = 2 * N + m
    hubB = 2 * N + m + 1
    adj: List[List[int]] = [[] for _ in range(num_verts)]
    edge_count = 0

    def add_edge(x: int, y: int) -> None:
        nonlocal edge_count
        adj[x].append(y)
        adj[y].append(x)
        edge_count += 1

    add_edge(hubA, hubB)
    for a in range(N):
        add_edge(hubA, a)
    for b in range(N):
        add_edge(hubB, N + b)
    for c in range(m):
        add_edge(hubA, 2 * N + c)
        add_edge(hubB, 2 * N + c)
    for a in range(N):
        for c in range(m):
            if U[a][c] == 1:
                add_edge(a, 2 * N + c)
    for b in range(N):
        for c in range(m):
            if V[b][c] == 1:
                add_edge(N + b, 2 * N + c)

    return adj, num_verts, edge_count


def exact_bfs_diameter(adj: List[List[int]]) -> int:
    """Compute exact unweighted graph diameter via all-pairs BFS."""
    n = len(adj)
    diam = 0
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q: deque[int] = deque([src])
        while q:
            u = q.popleft()
            du = dist[u]
            if du > diam:
                diam = du
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    q.append(v)
        if any(d == -1 for d in dist):
            return -1  # disconnected
    return diam


def random_3cnf(rng: random.Random, n: int, m: int) -> CNF:
    cnf: CNF = []
    for _ in range(m):
        vars_chosen = rng.sample(range(n), 3)
        cnf.append([(v, bool(rng.randint(0, 1))) for v in vars_chosen])
    return cnf


def run_exp3(seed: int = 4303) -> Dict[str, object]:
    rng = random.Random(seed)
    records = []
    for n, m, trials in [(6, 26, 8), (8, 34, 8), (10, 43, 6), (12, 52, 4)]:
        sat_count = 0
        unsat_count = 0
        ov_matches = 0
        diam_matches = 0
        edge_bound_ok = True
        vert_exact_ok = True
        max_edges = 0
        expected_verts = 2 * (1 << (n - n // 2)) + m + 2
        edge_ceiling = 2 * (1 << (n - n // 2)) * m + 2 * (1 << (n - n // 2)) + 2 * m + 1

        for _ in range(trials):
            cnf = random_3cnf(rng, n, m)
            is_sat = brute_force_sat(n, cnf)
            if is_sat:
                sat_count += 1
            else:
                unsat_count += 1

            U, V = seth_to_ov_balanced(n, cnf)
            is_ov = has_orthogonal_pair(U, V)
            if is_ov == is_sat:
                ov_matches += 1

            adj, num_verts, num_edges = build_ov_graph(U, V)
            if num_verts != expected_verts:
                vert_exact_ok = False
            if num_edges > edge_ceiling:
                edge_bound_ok = False
            if num_edges > max_edges:
                max_edges = num_edges

            diam = exact_bfs_diameter(adj)
            expected_diam = 3 if is_sat else 2
            if diam == expected_diam:
                diam_matches += 1

        records.append(
            {
                "n": n,
                "m": m,
                "N_balanced": 1 << (n - n // 2),
                "trials": trials,
                "sat_instances": sat_count,
                "unsat_instances": unsat_count,
                "ov_exact_matches": ov_matches,
                "diameter_2_vs_3_exact_matches": diam_matches,
                "graph_vertices": expected_verts,
                "vert_count_exact": vert_exact_ok,
                "max_edges_observed": max_edges,
                "edge_ceiling": edge_ceiling,
                "edge_bound_always_holds": edge_bound_ok,
            }
        )

    wave_synthesis = [
        {
            "wave": "Wave 38A / 38C (SWAP & Cut-and-Count)",
            "algebra": "ZMod 2 / ring cancellation + bounded-degree locality",
            "structural_barrier_broken": "Expander treewidth tw = Theta(n) -> 2^{o(n)} via SWAP/Free-Fermion",
            "why_apsp_and_seth_resist": "Dense weighted tropical APSP lacks -1; arbitrary-width CNF/OV lacks bounded-degree locality",
        },
        {
            "wave": "Wave 39A (CrossingDecompositionRateFloor)",
            "algebra": "Nonnegative vs. signed rank (rho_{>=0} = 1 vs. rho_{signed} < 1)",
            "structural_barrier_broken": "Unconditional N^4 <= P^2 * M wall for nonnegative crossing decompositions",
            "why_apsp_and_seth_resist": "Exact structural twin of Part 1's ring-negation cliff: tropical/monotone MM is locked at n^3 while ring negation drops 2x2 to 7 < 8 (7^k < 8^k)",
        },
        {
            "wave": "Wave 43C (FineGrainedApspSethAndTropicalFloor)",
            "algebra": "Tropical (min, +) / Monotone (+, *) vs. CommRing (Strassen) + Fine-Grained Reductions",
            "structural_barrier_broken": "Exact n^3 monotone/tropical wall + APSP <-> MinPlusMM <-> NegTri web + SETH -> OV -> Diameter(2 vs 3)",
            "why_apsp_and_seth_resist": "APSP inherits the tropical no-negation obstruction; Diameter(2 vs 3) inherits the quadratic OV/SETH barrier",
        },
    ]

    return {
        "seth_ov_diameter_live_verification": records,
        "cross_wave_synthesis": wave_synthesis,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_exp3(), indent=2))
