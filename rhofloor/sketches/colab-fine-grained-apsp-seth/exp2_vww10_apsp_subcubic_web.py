"""
Wave 43C (Sketch 72) — Experiment 2:
Live End-to-End Verification of the Vassilevska Williams-Williams (FOCS 2010 / JACM 2018)
Subcubic Equivalence Web: APSP <-> MinPlusMM <-> NegativeTriangle.

Includes:
  1. MinPlusMM -> APSP via exact 3n-vertex directed tripartite graph.
  2. APSP -> MinPlusMM via repeated squaring (ceil(log2(n-1)) calls).
  3. APSP -> MinPlusMM via exact O(1)-factor 2x2 block-Schur recursion (2 APSP + 6 MinPlusMM).
  4. MinPlusMM -> NegativeTriangle (VWW10 Theorem 1.1 LIVE execution):
     block partition + parallel binary search + witness-peeling mask + 8-octant witness finder
     using ONLY a NegativeTriangle decision oracle!
"""

from __future__ import annotations

import random
from typing import Dict, List, Optional, Tuple

TropVal = Optional[int]  # None represents +infinity (WithTop Int.top)
TropMat = List[List[TropVal]]


def trop_add(a: TropVal, b: TropVal) -> TropVal:
    if a is None or b is None:
        return None
    return a + b


def trop_min(a: TropVal, b: TropVal) -> TropVal:
    if a is None:
        return b
    if b is None:
        return a
    return a if a <= b else b


def min_plus_mm_trop(A: TropMat, B: TropMat) -> TropMat:
    r = len(A)
    m = len(A[0])
    c = len(B[0])
    out: TropMat = [[None] * c for _ in range(r)]
    for i in range(r):
        for k in range(c):
            best: TropVal = None
            for j in range(m):
                cand = trop_add(A[i][j], B[j][k])
                best = trop_min(best, cand)
            out[i][k] = best
    return out


def apsp_floyd_warshall(W: TropMat) -> TropMat:
    n = len(W)
    D: TropMat = [[W[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        D[i][i] = trop_min(D[i][i], 0)
    for k in range(n):
        for i in range(n):
            dik = D[i][k]
            if dik is None:
                continue
            for j in range(n):
                dkj = D[k][j]
                if dkj is not None:
                    D[i][j] = trop_min(D[i][j], dik + dkj)
    return D


def tripartite_min_plus_via_apsp(A: TropMat, B: TropMat) -> TropMat:
    """Exact 3n-vertex directed tripartite graph reduction (MinPlusMM <=_3 APSP)."""
    n = len(A)
    W: TropMat = [[None] * (3 * n) for _ in range(3 * n)]
    for i in range(n):
        for j in range(n):
            W[i][n + j] = A[i][j]
            W[n + i][2 * n + j] = B[i][j]
    D = apsp_floyd_warshall(W)
    return [[D[i][2 * n + k] for k in range(n)] for i in range(n)]


def apsp_repeated_squaring(W: TropMat) -> Tuple[TropMat, int]:
    """Exact repeated-squaring APSP via ceil(log2(n-1)) MinPlusMM squarings."""
    n = len(W)
    M: TropMat = [[W[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        M[i][i] = trop_min(M[i][i], 0)
    calls = 0
    span = 1
    while span < max(1, n - 1):
        M = min_plus_mm_trop(M, M)
        calls += 1
        span *= 2
    return M, calls


def apsp_block_schur(W: TropMat) -> Tuple[TropMat, int, int]:
    """
    Exact 2x2 block-Schur APSP matching Lean's `blockAPSP`:
    2 recursive APSP calls + 6 MinPlusMM calls per level (ZERO log n overhead!).
    Returns (apsp_matrix, recursive_apsp_calls, min_plus_mm_calls).
    """
    n = len(W)
    if n == 1:
        return [[trop_min(W[0][0], 0)]], 1, 0
    h = n // 2
    A = [row[:h] for row in W[:h]]
    B = [row[h:] for row in W[:h]]
    C = [row[:h] for row in W[h:]]
    D = [row[h:] for row in W[h:]]

    E, ap1, mm1 = apsp_block_schur(A)
    P1 = min_plus_mm_trop(E, B)
    P2 = min_plus_mm_trop(C, E)
    CP1 = min_plus_mm_trop(C, P1)
    F = [[trop_min(D[i][j], CP1[i][j]) for j in range(n - h)] for i in range(n - h)]
    H, ap2, mm2 = apsp_block_schur(F)
    X12 = min_plus_mm_trop(P1, H)
    X21 = min_plus_mm_trop(H, P2)
    X12P2 = min_plus_mm_trop(X12, P2)
    X11 = [[trop_min(E[i][j], X12P2[i][j]) for j in range(h)] for i in range(h)]

    res = [r0 + r1 for r0, r1 in zip(X11, X12)] + [r0 + r1 for r0, r1 in zip(X21, H)]
    return res, 1 + ap1 + ap2, 6 + mm1 + mm2


class NegTriangleOracle:
    """Decision oracle for tripartite Negative Triangle with exact call telemetry."""

    def __init__(self) -> None:
        self.decision_calls = 0

    def has_neg_triangle(
        self,
        A: List[List[int]],
        B: List[List[int]],
        C: List[List[int]],
        rows_i: List[int],
        rows_j: List[int],
        rows_k: List[int],
    ) -> bool:
        self.decision_calls += 1
        for i in rows_i:
            Ai = A[i]
            for j in rows_j:
                aij = Ai[j]
                Bj = B[j]
                for k in rows_k:
                    if aij + Bj[k] + C[k][i] < 0:
                        return True
        return False

    def find_witness_8octant(
        self,
        A: List[List[int]],
        B: List[List[int]],
        C: List[List[int]],
        rows_i: List[int],
        rows_j: List[int],
        rows_k: List[int],
    ) -> Optional[Tuple[int, int, int]]:
        """Exact 8-octant self-reduction finding (i, j, k) using ONLY the decision oracle."""
        if not self.has_neg_triangle(A, B, C, rows_i, rows_j, rows_k):
            return None
        cur_i, cur_j, cur_k = rows_i, rows_j, rows_k
        while len(cur_i) > 1 or len(cur_j) > 1 or len(cur_k) > 1:
            i_halves = [cur_i[: len(cur_i) // 2], cur_i[len(cur_i) // 2 :]] if len(cur_i) > 1 else [cur_i]
            j_halves = [cur_j[: len(cur_j) // 2], cur_j[len(cur_j) // 2 :]] if len(cur_j) > 1 else [cur_j]
            k_halves = [cur_k[: len(cur_k) // 2], cur_k[len(cur_k) // 2 :]] if len(cur_k) > 1 else [cur_k]
            found = False
            for hi in i_halves:
                if found:
                    break
                for hj in j_halves:
                    if found:
                        break
                    for hk in k_halves:
                        if self.has_neg_triangle(A, B, C, hi, hj, hk):
                            cur_i, cur_j, cur_k = hi, hj, hk
                            found = True
                            break
        return (cur_i[0], cur_j[0], cur_k[0])


def vww10_min_plus_mm_via_neg_triangle(
    A: List[List[int]], B: List[List[int]], block_size: int
) -> Tuple[List[List[int]], Dict[str, object]]:
    """
    LIVE end-to-end VWW10 Theorem 1.1 reduction:
    Computes exact integer MinPlusMM(A, B) using ONLY a NegativeTriangle decision oracle!
    """
    n = len(A)
    assert n % block_size == 0
    b = n // block_size
    s = block_size
    M = max(
        max(abs(A[i][j]) for i in range(n) for j in range(n)),
        max(abs(B[j][k]) for j in range(n) for k in range(n)),
    )
    M_mask = 2 * M + 1

    # Compute exact round count R with 2^R > 4*M (matching Lean's `vww10_binary_search_exact_convergence`)
    R = 0
    while (1 << R) <= 4 * M:
        R += 1

    L = [[-2 * M for _ in range(n)] for _ in range(n)]
    U = [[2 * M for _ in range(n)] for _ in range(n)]
    oracle = NegTriangleOracle()
    max_find_calls_per_round = 0
    total_find_calls = 0

    for _rnd in range(R):
        # Midpoint matrix T matching Lean's `vwwMid L U = L + (U - L + 1) // 2`
        T = [[L[i][k] + (U[i][k] - L[i][k] + 1) // 2 for k in range(n)] for i in range(n)]
        lt_flag = [[False] * n for _ in range(n)]
        # Negated transposed threshold matrix C_mat[k][i] = -T[i][k]
        C_mat = [[-T[i][k] for i in range(n)] for k in range(n)]

        round_find_calls = 0
        for p in range(b):
            rows_p = list(range(p * s, (p + 1) * s))
            for q in range(b):
                rows_q = list(range(q * s, (q + 1) * s))
                # Make a local maskable view of block (p, q) in C_mat
                for ell in range(b):
                    rows_ell = list(range(ell * s, (ell + 1) * s))
                    while True:
                        round_find_calls += 1
                        wit = oracle.find_witness_8octant(A, B, C_mat, rows_p, rows_ell, rows_q)
                        if wit is None:
                            break
                        i0, _j0, k0 = wit
                        lt_flag[i0][k0] = True
                        # Exact witness-peeling mask matching Lean's `vww10_mask_peels_witness`
                        C_mat[k0][i0] = M_mask

        total_find_calls += round_find_calls
        if round_find_calls > max_find_calls_per_round:
            max_find_calls_per_round = round_find_calls

        for i in range(n):
            for k in range(n):
                if lt_flag[i][k]:
                    U[i][k] = T[i][k] - 1
                else:
                    L[i][k] = T[i][k]

    assert L == U, "Binary search intervals must converge to singletons!"
    stats = {
        "n": n,
        "block_size_s": s,
        "num_blocks_b": b,
        "entry_bound_M": M,
        "rounds_R": R,
        "max_find_calls_per_round": max_find_calls_per_round,
        "theoretical_round_budget_b3_plus_n2": (b ** 3) + (n ** 2),
        "within_theoretical_budget": max_find_calls_per_round <= (b ** 3) + (n ** 2),
        "total_find_calls": total_find_calls,
        "total_decision_oracle_calls": oracle.decision_calls,
    }
    return L, stats


def random_no_neg_cycle_graph(rng: random.Random, n: int) -> TropMat:
    """Generate weighted directed graph WITH negative edges guaranteed to have NO negative cycles
    via Johnson node potentials: w(u, v) = nonneg_w(u, v) + pi[u] - pi[v]."""
    pi = [rng.randint(-15, 15) for _ in range(n)]
    W: TropMat = [[None] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                W[u][v] = 0
            elif rng.random() < 0.65:
                W[u][v] = rng.randint(0, 20) + pi[u] - pi[v]
    return W


def run_exp2(seed: int = 4302) -> Dict[str, object]:
    rng = random.Random(seed)
    apsp_mm_results = []
    for n in [4, 8, 12, 16]:
        tri_ok = True
        sq_ok = True
        schur_ok = True
        sq_calls = 0
        schur_ap_calls = 0
        schur_mm_calls = 0
        neg_edges_seen = 0
        for _ in range(5):
            # Test tripartite MinPlusMM -> APSP (including +inf and negative weights)
            A: TropMat = [[None if rng.random() < 0.2 else rng.randint(-30, 30) for _ in range(n)] for _ in range(n)]
            B: TropMat = [[None if rng.random() < 0.2 else rng.randint(-30, 30) for _ in range(n)] for _ in range(n)]
            if tripartite_min_plus_via_apsp(A, B) != min_plus_mm_trop(A, B):
                tri_ok = False

            # Test APSP -> MinPlusMM (both repeated squaring AND 2x2 block-Schur) with negative edges
            W = random_no_neg_cycle_graph(rng, n)
            neg_edges_seen += sum(1 for u in range(n) for v in range(n) if W[u][v] is not None and W[u][v] < 0)
            ref = apsp_floyd_warshall(W)
            got_sq, sq_calls = apsp_repeated_squaring(W)
            got_schur, schur_ap_calls, schur_mm_calls = apsp_block_schur(W)
            if got_sq != ref:
                sq_ok = False
            if got_schur != ref:
                schur_ok = False

        apsp_mm_results.append(
            {
                "n": n,
                "tripartite_exact": tri_ok,
                "repeated_squaring_exact": sq_ok,
                "repeated_squaring_calls": sq_calls,
                "block_schur_exact": schur_ok,
                "block_schur_apsp_calls": schur_ap_calls,
                "block_schur_mm_calls": schur_mm_calls,
                "negative_edges_tested": neg_edges_seen,
            }
        )

    vww10_live_results = []
    for n, s, M_bound in [(4, 2, 10), (8, 2, 15), (8, 4, 15), (12, 4, 20), (16, 4, 25)]:
        A_int = [[rng.randint(-M_bound, M_bound) for _ in range(n)] for _ in range(n)]
        B_int = [[rng.randint(-M_bound, M_bound) for _ in range(n)] for _ in range(n)]
        ref_int = [[min(A_int[i][j] + B_int[j][k] for j in range(n)) for k in range(n)] for i in range(n)]
        got_int, stats = vww10_min_plus_mm_via_neg_triangle(A_int, B_int, block_size=s)
        stats["exact_match_with_min_plus_mm"] = got_int == ref_int
        vww10_live_results.append(stats)

    return {
        "apsp_and_min_plus_mm_equivalence": apsp_mm_results,
        "vww10_live_min_plus_mm_via_neg_triangle_oracle": vww10_live_results,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_exp2(), indent=2))
