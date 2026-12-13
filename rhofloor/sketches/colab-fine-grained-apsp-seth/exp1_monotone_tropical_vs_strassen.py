"""
Wave 43C (Sketch 72) — Experiment 1:
Exact n^3 Tropical (min, +) & Monotone Arithmetic (+, *) Circuit Lower Bounds,
Schoolbook Sharpness, Monotone Boolean Absorption Counterexamples, and
Strassen's 7-Mul (7^k < 8^k) Ring-Negation Separation over Z and F_2.
"""

from __future__ import annotations

import random
from typing import Dict, List, Tuple


def schoolbook_mm_ring(A: List[List[int]], B: List[List[int]], mod: int | None = None) -> List[List[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            acc = 0
            for j in range(n):
                acc += A[i][j] * B[j][k]
            C[i][k] = acc % mod if mod is not None else acc
    return C


def min_plus_mm(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n = len(A)
    return [
        [min(A[i][j] + B[j][k] for j in range(n)) for k in range(n)]
        for i in range(n)
    ]


def eval_schoolbook_tropical_circuit(A: List[List[int]], B: List[List[int]]) -> Tuple[List[List[int]], int, int]:
    """Explicit schoolbook Tropical (min, +) straight-line circuit matching Lean's `schoolbookTropicalCircuit`."""
    n = len(A)
    add_gates = 0
    min_gates = 0
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            terms = []
            for j in range(n):
                terms.append(A[i][j] + B[j][k])
                add_gates += 1
            cur = terms[0]
            for j in range(1, n):
                cur = cur if cur <= terms[j] else terms[j]
                min_gates += 1
            out[i][k] = cur
    return out, add_gates, min_gates


def mat_add(X: List[List[int]], Y: List[List[int]], mod: int | None = None) -> List[List[int]]:
    n = len(X)
    if mod is None:
        return [[X[i][j] + Y[i][j] for j in range(n)] for i in range(n)]
    return [[(X[i][j] + Y[i][j]) % mod for j in range(n)] for i in range(n)]


def mat_sub(X: List[List[int]], Y: List[List[int]], mod: int | None = None) -> List[List[int]]:
    n = len(X)
    if mod is None:
        return [[X[i][j] - Y[i][j] for j in range(n)] for i in range(n)]
    return [[(X[i][j] - Y[i][j]) % mod for j in range(n)] for i in range(n)]


def split_blocks(M: List[List[int]]) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[List[int]]]:
    h = len(M) // 2
    M00 = [row[:h] for row in M[:h]]
    M01 = [row[h:] for row in M[:h]]
    M10 = [row[:h] for row in M[h:]]
    M11 = [row[h:] for row in M[h:]]
    return M00, M01, M10, M11


def join_blocks(C00: List[List[int]], C01: List[List[int]], C10: List[List[int]], C11: List[List[int]]) -> List[List[int]]:
    return [r0 + r1 for r0, r1 in zip(C00, C01)] + [r0 + r1 for r0, r1 in zip(C10, C11)]


def strassen_rec(A: List[List[int]], B: List[List[int]], mod: int | None = None) -> Tuple[List[List[int]], int]:
    """Exact recursive Strassen matching Lean's `strassenRec`, returning (product, scalar_mul_count)."""
    n = len(A)
    if n == 1:
        val = A[0][0] * B[0][0]
        return [[val % mod if mod is not None else val]], 1
    A00, A01, A10, A11 = split_blocks(A)
    B00, B01, B10, B11 = split_blocks(B)

    P1, c1 = strassen_rec(mat_add(A00, A11, mod), mat_add(B00, B11, mod), mod)
    P2, c2 = strassen_rec(mat_add(A10, A11, mod), B00, mod)
    P3, c3 = strassen_rec(A00, mat_sub(B01, B11, mod), mod)
    P4, c4 = strassen_rec(A11, mat_sub(B10, B00, mod), mod)
    P5, c5 = strassen_rec(mat_add(A00, A01, mod), B11, mod)
    P6, c6 = strassen_rec(mat_sub(A10, A00, mod), mat_add(B00, B01, mod), mod)
    P7, c7 = strassen_rec(mat_sub(A01, A11, mod), mat_add(B10, B11, mod), mod)

    C00 = mat_add(mat_sub(mat_add(P1, P4, mod), P5, mod), P7, mod)
    C01 = mat_add(P3, P5, mod)
    C10 = mat_add(P2, P4, mod)
    C11 = mat_add(mat_add(mat_sub(P1, P2, mod), P3, mod), P6, mod)
    return join_blocks(C00, C01, C10, C11), (c1 + c2 + c3 + c4 + c5 + c6 + c7)


def verify_boolean_absorption_counterexamples() -> Dict[str, object]:
    """
    Explicit finite verifications of the 4 Boolean absorption phenomena explaining
    why naive lower-bound strategies fail for unrestricted Boolean BMM_n even though
    Tropical (min, +) and Monotone Arithmetic (+, *) have unrestricted n^3 floors.
    """
    # 1. Bounded-weight |A|, |B| <= 1 circuit: M = OR_j (r_col_j AND c_row_j), out[i][k] = M AND rowA[i] AND colB[k]
    n = 3
    and_count_bw = n + 2 * n * n  # 3 + 18 = 21 < 27 = 3^3
    bw_ok = True
    # Enumerate ALL (A, B) with |A| <= 1 and |B| <= 1 (10 * 10 = 100 pairs)
    mats_wt_le_1: List[List[List[int]]] = [[[0] * n for _ in range(n)]]
    for i in range(n):
        for j in range(n):
            M = [[0] * n for _ in range(n)]
            M[i][j] = 1
            mats_wt_le_1.append(M)
    for A in mats_wt_le_1:
        for B in mats_wt_le_1:
            rowA = [1 if any(A[i][j] for j in range(n)) else 0 for i in range(n)]
            colA = [1 if any(A[i][j] for i in range(n)) else 0 for j in range(n)]
            rowB = [1 if any(B[j][k] for k in range(n)) else 0 for j in range(n)]
            colB = [1 if any(B[j][k] for j in range(n)) else 0 for k in range(n)]
            M_bit = 1 if any(colA[j] & rowB[j] for j in range(n)) else 0
            for i in range(n):
                for k in range(n):
                    circuit_val = M_bit & rowA[i] & colB[k]
                    true_val = 1 if any(A[i][j] & B[j][k] for j in range(n)) else 0
                    if circuit_val != true_val:
                        bw_ok = False

    # 2. CNF(IP_2) has NO gate computing A0*B0 alone, yet computes (A0&B0)|(A1&B1) exactly
    cnf_ip2_ok = True
    for mask in range(16):
        a0, a1, b0, b1 = [(mask >> bit) & 1 for bit in range(4)]
        cnf_val = (a0 | a1) & (a0 | b1) & (b0 | a1) & (b0 | b1)
        ip2_val = (a0 & b0) | (a1 & b1)
        if cnf_val != ip2_val:
            cnf_ip2_ok = False

    # 3. Single shared gate g = (A00 | B11) & (B00 | A11) contains BOTH A00*B00 and A11*B11 as prime implicants
    #    Check truth table of g vs (A00&B00)|(A11&B11)|(A00&A11)|(B00&B11)
    shared_gate_ok = True
    for mask in range(16):
        a00, b00, a11, b11 = [(mask >> bit) & 1 for bit in range(4)]
        g = (a00 | b11) & (b00 | a11)
        expanded = (a00 & b00) | (a11 & b11) | (a00 & a11) | (b00 & b11)
        if g != expanded:
            shared_gate_ok = False

    return {
        "bounded_weight_n3_and_count": and_count_bw,
        "bounded_weight_n3_cube": n ** 3,
        "bounded_weight_n3_exact_on_all_100_pairs": bw_ok,
        "cnf_ip2_exact_on_all_16_inputs": cnf_ip2_ok,
        "shared_gate_prime_implicant_identity": shared_gate_ok,
    }


def run_exp1(seed: int = 4301) -> Dict[str, object]:
    rng = random.Random(seed)
    tropical_sharpness = []
    for n in range(1, 7):
        all_ok = True
        add_cnt = 0
        min_cnt = 0
        for _ in range(10):
            A = [[rng.randint(-50, 50) for _ in range(n)] for _ in range(n)]
            B = [[rng.randint(-50, 50) for _ in range(n)] for _ in range(n)]
            got, add_cnt, min_cnt = eval_schoolbook_tropical_circuit(A, B)
            exp = min_plus_mm(A, B)
            if got != exp:
                all_ok = False
        tropical_sharpness.append(
            {
                "n": n,
                "add_gates": add_cnt,
                "lower_bound_n3": n ** 3,
                "min_gates": min_cnt,
                "lower_bound_n2_n_minus_1": n * n * (n - 1),
                "total_gates": add_cnt + min_cnt,
                "lower_bound_total": 2 * (n ** 3) - (n ** 2),
                "all_exact": all_ok,
            }
        )

    strassen_separation = []
    for k in range(1, 5):
        dim = 2 ** k
        ok_Z = True
        ok_F2 = True
        muls_Z = 0
        muls_F2 = 0
        for _ in range(5):
            AZ = [[rng.randint(-20, 20) for _ in range(dim)] for _ in range(dim)]
            BZ = [[rng.randint(-20, 20) for _ in range(dim)] for _ in range(dim)]
            gotZ, muls_Z = strassen_rec(AZ, BZ, mod=None)
            if gotZ != schoolbook_mm_ring(AZ, BZ, mod=None):
                ok_Z = False
            AF = [[rng.randint(0, 1) for _ in range(dim)] for _ in range(dim)]
            BF = [[rng.randint(0, 1) for _ in range(dim)] for _ in range(dim)]
            gotF, muls_F2 = strassen_rec(AF, BF, mod=2)
            if gotF != schoolbook_mm_ring(AF, BF, mod=2):
                ok_F2 = False
        strassen_separation.append(
            {
                "k": k,
                "dim": dim,
                "strassen_muls": muls_Z,
                "expected_7_pow_k": 7 ** k,
                "tropical_monotone_floor_8_pow_k": 8 ** k,
                "strict_gap": (8 ** k) - muls_Z,
                "exact_Z": ok_Z,
                "exact_F2": ok_F2 and (muls_F2 == 7 ** k),
            }
        )

    return {
        "tropical_schoolbook_sharpness": tropical_sharpness,
        "strassen_vs_monotone_separation": strassen_separation,
        "boolean_absorption_counterexamples": verify_boolean_absorption_counterexamples(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_exp1(), indent=2))
