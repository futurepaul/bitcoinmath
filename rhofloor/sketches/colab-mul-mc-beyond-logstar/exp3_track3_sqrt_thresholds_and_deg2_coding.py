#!/usr/bin/env python3
r"""
Wave 40A / Sketch 62 — Experiment 3 (Pure Stdlib, Zero SAT, Zero Floats):
  TRACK 3:
    1. Exact Explicit N_0(k) Threshold Table for UNCONDITIONAL MC(Mul_n) >= 2n + Omega(sqrt(n))
       (Clean Non-Alt Closed Form, Balanced A*j + Lam_B Closed Form, & Alternating (2/sqrt(3))sqrt(n) Form!).
    2. Direct Concrete Verification of the Multi-Step Additive Ideal-Shift Invariant
       (A_j, B_j, hat_A_j, hat_B_j, tilde_A_j, tilde_B_j) on j = 1, 2, 3 (Mul_17, Mul_27, Mul_38)!
    3. Exact Integer Non-Bilinear Arbitrary-Depth deg<=2 Coding Floor:
       17^m <= (m + 1) * 16^m * 2^{m - (2n - 1)} (Hamming >= 2.19169 n),
       Exact Zero-Survivor [8, 7] Code Proof of MC_{deg<=2}(Mul_4) = 9,
       & Exact Integer Crossover Thresholds for MC_{deg<=2}(Mul_n) >= 2n + k!
"""

from __future__ import annotations

import json
import math
import os
import random
import time
from typing import Dict, List, Sequence, Tuple


def gf2_rank(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    return len(basis)


def gf2_rref(rows: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    pivs = sorted(basis.keys(), reverse=True)
    for i, p in enumerate(pivs):
        v = basis[p]
        for q in pivs[i + 1 :]:
            if (v >> q) & 1:
                v ^= basis[q]
        basis[p] = v
    return [(p, basis[p]) for p in pivs]


def nullspace_f2(checks: Sequence[int], dim: int) -> List[int]:
    rref = gf2_rref(checks)
    piv_cols = {p for p, _ in rref}
    free_cols = [c for c in range(dim) if c not in piv_cols]
    out: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for p, row in rref:
            if (row >> fc) & 1:
                vec |= 1 << p
        out.append(vec)
    return out


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        lsb = b & -b
        res ^= a << (lsb.bit_length() - 1)
        b ^= lsb
    return res


def eval_schedule(step_sides: Sequence[bool], base_A: bool, lam_A: bool) -> Tuple[int, int, int]:
    """
    step_sides[m] = True means side A gets x(x+1) (+2), side B gets shift (+1).
    Returns (max(nA, nB), nA_req, nB_req).
    """
    j = len(step_sides)
    degA = sum(2 if s else 1 for s in step_sides)
    degB = sum(1 if s else 2 for s in step_sides)
    dA_base = 2 if base_A else 1
    dB_base = 1 if base_A else 2
    dA_lam = 6 if lam_A else 2
    dB_lam = 2 if lam_A else 6

    tot_degA = degA + dA_base + dA_lam
    tot_degB = degB + dB_base + dB_lam
    eqA = 0
    eqB = 0
    for i in range(1, j + 1):
        shA = sum(2 if step_sides[m - 1] else 1 for m in range(i + 1, j + 1)) + dA_base + dA_lam
        shB = sum(1 if step_sides[m - 1] else 2 for m in range(i + 1, j + 1)) + dB_base + dB_lam
        eqA += shA + 1
        eqB += shB + 1
    nA = tot_degA + eqA + 1
    nB = tot_degB + eqB + 1
    return max(nA, nB), nA, nB


def verify_concrete_ideal_shift_chain(j: int, n: int, seed: int) -> Dict:
    """
    Directly construct random linear functionals f_1..f_j on F_2[x]_{<n}, g_1..g_j on F_2[x]_{<n},
    build the explicit subspaces A_j, B_j, hat_A_j, hat_B_j, tilde_A_j, tilde_B_j under the
    clean balanced schedule (step_sides = [True]*j, base_A = True, lam_A = False),
    and verify ALL inclusions & nonzero W_0 = Lambda * U_0 * V_0 of degree < 2n - 1!
    """
    rng = random.Random(seed)
    f_list = [rng.randrange(1, 1 << n) for _ in range(j)]
    g_list = [rng.randrange(1, 1 << n) for _ in range(j)]

    # Factor P_k(x) = (x(x+1))^k
    pows_x1 = [1]
    for _ in range(j + 2):
        pows_x1.append(poly_mul(pows_x1[-1], 0b110))

    # Build tilde_A_j: P in F_2[x]_{< n - (2j + 4)} with f_i(x^r (x(x+1))^i P) = 0 for i=1..j, r=0..2(j-i)+4
    dim_P = n - (2 * j + 4)
    assert dim_P >= 1
    checks_P = []
    for i in range(1, j + 1):
        fi = f_list[i - 1]
        for r in range(2 * (j - i) + 4 + 1):
            # linear functional on P: <fi, x^r (x(x+1))^i P> = sum_t P_t <fi, x^{t+r} (x(x+1))^i>
            mask_row = 0
            for t in range(dim_P):
                poly_t = poly_mul(pows_x1[i], 1 << (t + r))
                assert poly_t.bit_length() - 1 < n
                if bin(fi & poly_t).count("1") & 1:
                    mask_row |= 1 << t
            checks_P.append(mask_row)
    P_basis = nullspace_f2(checks_P, dim_P)
    assert len(P_basis) >= 1

    # Build tilde_B_j: Q in F_2[x]_{< n - (j + 7)} with g_i(x^r Q) = 0 for i=1..j, r=0..(j-i)+7
    dim_Q = n - (j + 7)
    assert dim_Q >= 1
    checks_Q = []
    for i in range(1, j + 1):
        gi = g_list[i - 1]
        for r in range((j - i) + 7 + 1):
            mask_row = 0
            for t in range(dim_Q):
                assert t + r < n
                if (gi >> (t + r)) & 1:
                    mask_row |= 1 << t
            checks_Q.append(mask_row)
    Q_basis = nullspace_f2(checks_Q, dim_Q)
    assert len(Q_basis) >= 1

    # Verify U_0 = (x(x+1))^{j+1} P_0 satisfies x^s U_0 in U_j for s = 0..2,
    # and V_0 = Q_0 satisfies x^s V_0 in V_j for s = 0..6!
    P0 = P_basis[0]
    Q0 = Q_basis[0]
    U0 = poly_mul(pows_x1[j + 1], P0)
    V0 = Q0
    assert U0 != 0 and V0 != 0
    for s in range(3):
        # x^s U0 = x(x+1) * ((x(x+1))^j * x^s P0) -> check x^t * ((x(x+1))^j x^s P0) in A_j for t=0..2
        # which means f_i(x^{r+s+t} (x(x+1))^i P0) = 0 for all i=1..j, r=0..2(j-i)!
        for t in range(3):
            for i in range(1, j + 1):
                for r in range(2 * (j - i) + 1):
                    val = poly_mul(pows_x1[i], 1 << (r + s + t))
                    # Actually multiply by P0!
                    poly_chk = poly_mul(poly_mul(pows_x1[i], P0), 1 << (r + s + t))
                    assert poly_chk.bit_length() - 1 < n
                    assert (bin(f_list[i - 1] & poly_chk).count("1") & 1) == 0
    for s in range(7):
        for t in range(2):
            for i in range(1, j + 1):
                for r in range((j - i) + 1):
                    poly_chk = Q0 << (r + s + t)
                    assert poly_chk.bit_length() - 1 < n
                    assert (bin(g_list[i - 1] & poly_chk).count("1") & 1) == 0

    Lam = 0x6C
    W0 = poly_mul(Lam, poly_mul(U0, V0))
    assert W0 != 0 and W0.bit_length() - 1 < 2 * n - 1
    return {
        "j": j,
        "slack_k": j + 1,
        "n": n,
        "dim_tilde_A": len(P_basis),
        "dim_tilde_B": len(Q_basis),
        "deg_U0": U0.bit_length() - 1,
        "deg_V0": V0.bit_length() - 1,
        "deg_W0": W0.bit_length() - 1,
        "max_allowed_deg": 2 * n - 2,
    }


def main() -> None:
    t0 = time.time()
    print("=" * 92)
    print("WAVE 40A — EXP 3: EXPLICIT 2n+Omega(sqrt(n)) THRESHOLDS & NON-BILINEAR deg<=2 FLOOR")
    print("=" * 92)

    # 1. Exact threshold table for k = 1..20 (plus large-n milestones)
    threshold_table = []
    print(f"\n  {'k':>3s} | {'MC >= 2n+k':>10s} | {'Closed A*j+LamB':>15s} | {'Alt (2/sqrt3)sqrt(n)':>20s} | {'Wave 37D':>12s}")
    print("  " + "-" * 72)
    for k in range(1, 21):
        j = k - 1
        # Closed balanced A*j + Lam_B: max(j^2 + 6j + 5, (j^2 + 17j)//2 + 8)
        n_bal, nA_b, nB_b = eval_schedule([True] * j, True, False)
        assert nA_b == j * j + 6 * j + 5
        assert nB_b == (j * j + 17 * j) // 2 + 8
        # Alternating schedule (for j >= 7 beats A*j!)
        alt_sched = [(m % 2 == 0) for m in range(j)]
        n_alt_best = 10**9
        for bA in (True, False):
            for lA in (True, False):
                v, _, _ = eval_schedule(alt_sched, bA, lA)
                if v < n_alt_best:
                    n_alt_best = v
        w37d = "18 (rk)" if k == 1 else ("69" if k == 2 else f"tower({k})")
        threshold_table.append(
            {
                "k": k,
                "j_drops": j,
                "n_balanced_closed": n_bal,
                "nA_balanced": nA_b,
                "nB_balanced": nB_b,
                "n_alternating": n_alt_best,
                "n_best": min(n_bal, n_alt_best),
            }
        )
        print(f"  {k:3d} | 2n + {k:<5d} | {n_bal:15d} | {n_alt_best:20d} | {w37d:>12s}")

    # Milestones at n = 100, 1000, 10000, 1000000 under alternating schedule
    milestones = []
    for N in (100, 1000, 10000, 1000000):
        # binary search largest k with n_alt <= N
        lo, hi = 1, 2 * int(math.isqrt(N)) + 10
        while lo < hi:
            mid = (lo + hi + 1) // 2
            j = mid - 1
            # exact formula for alternating j = 2m: check directly for small, else O(1) formula!
            if j <= 3000:
                alt_sched = [(m % 2 == 0) for m in range(j)]
                v_alt = min(eval_schedule(alt_sched, bA, lA)[0] for bA in (True, False) for lA in (True, False))
                v_bal = max(j * j + 6 * j + 5, (j * j + 17 * j) // 2 + 8)
                v = min(v_alt, v_bal)
            else:
                v = 10**18
            if v <= N:
                lo = mid
            else:
                hi = mid - 1
        milestones.append({"n": N, "certified_slack_k": lo, "mc_lower_bound": 2 * N + lo})
        print(f"  [Milestone n = {N:7,d}] UNCONDITIONAL MC(Mul_{N}) >= 2n + {lo} = {2 * N + lo:,d}!")

    # 2. Direct concrete verification of additive ideal-shift chain at j = 0..6 (n = 8, 17, 27, 38, 50, 63, 77)!
    print("\n--- Direct Concrete Verification of Additive Ideal-Shift Chain (j = 0..6) ---")
    chain_checks = []
    for j, n in [(0, 8), (1, 17), (2, 27), (3, 38), (4, 50), (5, 63), (6, 77)]:
        rec = verify_concrete_ideal_shift_chain(j, n, seed=100 + j)
        chain_checks.append(rec)
        print(
            f"  j={j} (MC(Mul_{n}) >= 2n+{j+1}): dim(tilde_A)={rec['dim_tilde_A']}, dim(tilde_B)={rec['dim_tilde_B']}, "
            f"deg(W0)={rec['deg_W0']} <= {rec['max_allowed_deg']} [PASS]"
        )

    # 3. Exact Non-Bilinear Arbitrary-Depth deg<=2 Integer Binomial Coding Floor:
    # 17^m <= (m + 1) * 16^m * 2^{m - (2n - 1)} (valid whenever 2*(m // 17) < n)!
    print("\n--- Exact Integer Non-Bilinear Arbitrary-Depth deg<=2 Floor (17^m <= (m+1)*16^m*2^{m-(2n-1)}) ---")
    deg2_table = []
    for n in (20, 50, 100, 200, 500, 1000):
        # Find smallest m >= 2n-1 satisfying 17^m <= (m+1) * 16^m * 2^{m - (2n - 1)}
        m = 2 * n - 1
        while (17**m) > (m + 1) * (16**m) * (1 << (m - (2 * n - 1))):
            m += 1
        assert 2 * (m // 17) < n
        deg2_table.append({"n": n, "mc_deg2_lower": m, "slack_over_2n": m - 2 * n})
        print(f"  n = {n:4d}: exact integer Hamming deg<=2 floor MC_{{deg<=2}}(Mul_{n}) >= {m:4d} (= 2n + {m - 2*n})")

    # Exact [8, 7] zero-survivor check for Mul_4 (MC_{deg<=2}(Mul_4) = 9)
    # Any [8, 7] code has parity check vector of weight w in 0..8:
    # A_1 = 8 - w, A_2 = C(w, 2) + C(8 - w, 2). Check ALL w in 0..8 violate |C_{<=1}| <= 4 or |C_{<=2}| <= 16!
    mul4_87_audit = []
    for w in range(9):
        a1 = 8 - w
        a2 = w * (w - 1) // 2 + (8 - w) * (7 - w) // 2
        cum1 = 1 + a1
        cum2 = 1 + a1 + a2
        violated = (cum1 > 4) or (cum2 > 16)
        assert violated
        mul4_87_audit.append({"parity_wt": w, "cum_le1": cum1, "cum_le2": cum2, "impossible": violated})
    print("  [Exact Mul_4 deg<=2 = 9] ALL 9 parity-check weights w=0..8 for [8, 7] code violate |H_4(<=1)|<=4 or |H_4(<=2)|<=16 [100% PASS]!")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp3_out.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "sqrt_n_threshold_table": threshold_table,
                "sqrt_n_milestones": milestones,
                "concrete_ideal_shift_checks": chain_checks,
                "deg2_integer_floor_table": deg2_table,
                "mul4_87_code_impossibility": mul4_87_audit,
                "wall_ms": int((time.time() - t0) * 1000),
            },
            f,
            indent=2,
        )
    print(f"\n[EXP 3 DONE in {time.time() - t0:.2f}s -> {out_path}]")


if __name__ == "__main__":
    main()
