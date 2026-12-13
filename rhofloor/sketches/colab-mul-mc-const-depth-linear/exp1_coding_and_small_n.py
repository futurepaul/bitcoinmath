#!/usr/bin/env python3
"""
Wave 42A (Sketch 66) — Experiment 1:
Track 1 exact integer / Fraction coding bounds for arbitrary-depth non-bilinear `deg <= 2`
circuits computing `Mul_n`:
  1. Random-subcode distance extraction (`exists_high_distance_subcode`) + Elias-Bassalygo (`>= 2.2439 n`).
  2. Elementary Samorodnitsky-Navon MRRW1 quadratic-shell sub-eigenfunction (`>= 2.3508 n`).
  3. Five-line MacWilliams Moment (`5^m * 2^{2n+1} <= (3n+3) * 8^m`, matching exact GV ceiling `2.94954 n`).
  4. Exact rational Daykin-Delsarte LP dual certificates (`den = 100`) for `n = 4..10, 15`.
  5. Exhaustive `[10, 9]`, `[11, 9]`, `[9, 7]` binary linear Daykin-code classification.
"""

import json
import math
import os
import random
from fractions import Fraction
import numpy as np


def krawtchouk_int(m):
    K = [[0] * (m + 1) for _ in range(m + 1)]
    for x in range(m + 1):
        K[0][x] = 1
        if m >= 1:
            K[1][x] = m - 2 * x
        for i in range(1, m):
            K[i + 1][x] = ((m - 2 * x) * K[i][x] - (m - i + 1) * K[i - 1][x]) // (i + 1)
    return K


def krawtchouk_norm(m):
    K = np.zeros((m + 1, m + 1), dtype=np.float64)
    for j in range(m + 1):
        K[0, j] = 1.0
        if m >= 1:
            K[1, j] = (m - 2 * j) / m
        for i in range(1, m):
            K[i + 1, j] = ((m - 2 * j) * K[i, j] - i * K[i - 1, j]) / (m - i)
    return K


def solve_daykin_delsarte_lp(m, n):
    """Row-scaled single-phase simplex for max |C| subject to Daykin + MacWilliams constraints."""
    K = krawtchouk_norm(m)
    num_r = min(n - 1, m)
    num_rows = num_r + m
    num_vars = m
    scales = [float(4 ** r - 1) for r in range(1, num_r + 1)] + [1.0] * m
    T = np.zeros((num_rows + 1, num_vars + num_rows + 1), dtype=np.float64)
    for r in range(1, num_r + 1):
        row = r - 1
        T[row, :r] = 1.0 / scales[row]
        T[row, num_vars + row] = 1.0
        T[row, -1] = 1.0
    for i in range(1, m + 1):
        row = num_r + (i - 1)
        for j in range(1, m + 1):
            T[row, j - 1] = -K[i, j]
        T[row, num_vars + row] = 1.0
        T[row, -1] = 1.0
    T[-1, :num_vars] = -1.0
    for _ in range(8000):
        obj = T[-1, :-1]
        col = int(np.argmin(obj))
        if obj[col] >= -1e-9:
            break
        col_vals = T[:-1, col]
        rhs = T[:-1, -1]
        pos = col_vals > 1e-9
        if not np.any(pos):
            return float("inf"), None
        ratios = np.where(pos, np.maximum(rhs, 0.0) / np.where(pos, col_vals, 1.0), np.inf)
        row = int(np.argmin(ratios))
        piv = T[row, col]
        T[row, :] /= piv
        factors = T[:, col].copy()
        factors[row] = 0.0
        T -= np.outer(factors, T[row, :])
    dual_scaled = T[-1, num_vars : num_vars + num_rows]
    dual = [max(0.0, float(dual_scaled[idx] / scales[idx])) for idx in range(num_rows)]
    return 1.0 + float(T[-1, -1]), dual


def extract_rational_dual_certificate(n, m):
    opt, dual = solve_daykin_delsarte_lp(m, n)
    num_r = min(n - 1, m)
    K_int = krawtchouk_int(m)
    max_d = max(dual) if dual else 1.0
    if max_d <= 0:
        max_d = 1.0
    dual_norm = [v / max_d for v in dual]
    for den in [100, 1000, 10000, 100000, 1000000, 10000000, 100000000]:
        lam_num = [max(0, round(dual_norm[r - 1] * den)) for r in range(1, num_r + 1)]
        mu_num = [max(0, round(dual_norm[num_r + i - 1] * den)) for i in range(1, m + 1)]
        lam = [Fraction(v, den) for v in lam_num]
        mu = [Fraction(v, den) for v in mu_num]
        min_lhs = min(
            sum(lam[r - 1] for r in range(j, num_r + 1))
            - sum(mu[i - 1] * Fraction(K_int[i][j], math.comb(m, i)) for i in range(1, m + 1))
            for j in range(1, m + 1)
        )
        if min_lhs > 0:
            ub = 1 + (sum(lam[r - 1] * (4 ** r - 1) for r in range(1, num_r + 1)) + sum(mu)) / min_lhs
            if ub < 2 ** (2 * n - 1):
                return {
                    "n": n,
                    "ruled_out_m": m,
                    "certified_lb": m + 1,
                    "den": den,
                    "lam_num": lam_num,
                    "mu_num": mu_num,
                    "min_lhs_str": f"{min_lhs.numerator}/{min_lhs.denominator}",
                    "ub_floor": int(ub),
                    "target_2pow": 2 ** (2 * n - 1),
                }
    raise RuntimeError(f"Failed to certify n={n}, m={m}")


def weight_enum_from_col_mults(c, mults):
    m = sum(mults)
    tot = [0] * (m + 1)
    for u in range(1 << c):
        poly = [1]
        for v in range(1 << c):
            cnt = mults[v]
            if cnt == 0:
                continue
            sgn = -1 if ((u & v).bit_count() & 1) else 1
            new_poly = [0] * (len(poly) + cnt)
            for i, a in enumerate(poly):
                if a == 0:
                    continue
                for j in range(cnt + 1):
                    new_poly[i + j] += a * math.comb(cnt, j) * (sgn ** j)
            poly = new_poly
        for i in range(m + 1):
            tot[i] += poly[i]
    assert all(x % (1 << c) == 0 for x in tot)
    return [x // (1 << c) for x in tot]


def is_daykin(A, n):
    cum = 0
    for r in range(n):
        cum += A[r] if r < len(A) else 0
        if cum > 4 ** r:
            return False
    return True


def run_exp1():
    out = {}

    # 1. Exact integer certificates used in Lean 4
    certs = {
        "eb_92_over_41": {
            "lhs": "(2^68 * 9^45)^23",
            "rhs": "(10^50)^23 * 2^1025",
            "holds": (2 ** 68 * 9 ** 45) ** 23 <= (10 ** 50) ** 23 * (2 ** 1025),
            "slope_num": 92,
            "slope_den": 41,
        },
        "mrrw1_23_pow_368": {
            "lhs": "23^368",
            "rhs": "2^95 * 22^352",
            "holds": 23 ** 368 <= (2 ** 95) * (22 ** 352),
            "R_num": 8453,
            "R_den": 9936,
            "slope_num": 19872,
            "slope_den": 8453,
            "lean_slope_num": 47,
            "lean_slope_den": 20,
        },
        "macwilliams_174_over_59": {
            "lhs": "2^202",
            "rhs": "5^87",
            "holds": 2 ** 202 <= 5 ** 87,
            "slope_num": 174,
            "slope_den": 59,
        },
        "macwilliams_step_33_over_8": {
            "lhs": "2^8 * 4^25",
            "rhs": "5^25",
            "holds": (2 ** 8) * (4 ** 25) <= 5 ** 25,
            "B_num": 33,
            "B_den": 8,
        },
        "tradeoff_33_pow_10": {
            "lhs": "33^10",
            "rhs": "2^21 * 8^10",
            "holds": 33 ** 10 <= (2 ** 21) * (8 ** 10),
        },
    }
    assert all(v["holds"] for v in certs.values())
    out["lean_integer_certificates"] = certs

    # 2. Exact verification of MacWilliams moment identity on random binary linear codes (m = 1..10)
    rng = random.Random(202642)
    mw_checks = 0
    for m in range(1, 11):
        for k in range(0, m + 1):
            gens = [rng.randint(0, (1 << m) - 1) for _ in range(k)]
            code = {0}
            for g in gens:
                code |= {c ^ g for c in code}
            dual = [u for u in range(1 << m) if all(((u & c).bit_count() & 1) == 0 for c in code)]
            lhs = len(code) * sum((3 ** u.bit_count()) * (5 ** (m - u.bit_count())) for u in dual)
            rhs = (2 ** m) * sum(4 ** (m - c.bit_count()) for c in code)
            assert lhs == rhs
            assert (5 ** m) * len(code) <= rhs
            mw_checks += 1
    out["macwilliams_random_code_exact_checks"] = mw_checks

    # 3. Concrete finite-n floors for deg <= 2 across all 4 bounds (Hamming 17/16, EB, MacWilliams 5/4)
    finite_deg2 = []
    for n in [4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50, 100, 200, 500, 1000, 10000]:
        # Wave 40A Hamming (17/16): 17^m * 2^(2n-1) <= (m+1) * 32^m (while 2*(m/17) < n)
        m_ham = 2 * n - 1
        while 2 * (m_ham // 17) < n and (17 ** m_ham) * (2 ** (2 * n - 1)) > (m_ham + 1) * (32 ** m_ham):
            m_ham += 1
        # Track 1A EB (w=m/10, r=9m/50): 10^m * 2^(2n-1) <= (m+1)*m*(r+1)*2^(m+2r)*9^(m-w)
        m_eb = 2 * n - 1
        while (9 * m_eb) // 50 < n:
            w = m_eb // 10
            r = (9 * m_eb) // 50
            if (10 ** m_eb) * (2 ** (2 * n - 1)) > (m_eb + 1) * m_eb * (r + 1) * (2 ** (m_eb + 2 * r)) * (9 ** (m_eb - w)):
                m_eb += 1
            else:
                break
        # Track 1C MacWilliams Moment (5/4): 5^m * 2^(2n+1) <= (3n+3) * 8^m
        m_mw = 2 * n - 1
        while (5 ** m_mw) * (2 ** (2 * n + 1)) > (3 * n + 3) * (8 ** m_mw):
            m_mw += 1
        finite_deg2.append({
            "n": n,
            "wave40a_17_16": m_ham,
            "eb_10_9": m_eb,
            "macwilliams_5_4": m_mw,
        })
    out["finite_n_deg2_floors"] = finite_deg2

    # 4. Exact rational Daykin-Delsarte LP dual certificates for small n
    lp_certs = []
    for n, m in [(4, 8), (5, 10), (6, 13), (7, 16), (8, 19), (9, 21), (10, 24), (15, 39)]:
        lp_certs.append(extract_rational_dual_certificate(n, m))
    out["daykin_delsarte_lp_certificates"] = lp_certs

    # 5. Exhaustive small-n binary Daykin code classification (proving 11 is sharp for Mul_5!)
    valid_10_9 = 0
    for c0 in range(11):
        c1 = 10 - c0
        if c1 == 0:
            continue
        if is_daykin(weight_enum_from_col_mults(1, [c0, c1]), 5):
            valid_10_9 += 1

    valid_11_9 = []
    for c0 in range(12):
        for c1 in range(12 - c0):
            for c2 in range(min(c1, 11 - c0 - c1) + 1):
                c3 = 11 - c0 - c1 - c2
                if c3 > c2 or c2 == 0:
                    continue
                A = weight_enum_from_col_mults(2, [c0, c1, c2, c3])
                if is_daykin(A, 5):
                    valid_11_9.append({"col_mults": [c0, c1, c2, c3], "A_prefix": A[:6]})

    valid_9_7 = []
    for c0 in range(10):
        for c1 in range(10 - c0):
            for c2 in range(min(c1, 9 - c0 - c1) + 1):
                c3 = 9 - c0 - c1 - c2
                if c3 > c2 or c2 == 0:
                    continue
                A = weight_enum_from_col_mults(2, [c0, c1, c2, c3])
                if is_daykin(A, 4):
                    valid_9_7.append({"col_mults": [c0, c1, c2, c3], "A_prefix": A[:5]})

    out["exhaustive_small_daykin_codes"] = {
        "mul5_10_9_count": valid_10_9,
        "mul5_11_9_count": len(valid_11_9),
        "mul5_11_9_example": valid_11_9[0],
        "mul4_9_7_count": len(valid_9_7),
        "mul4_9_7_example": valid_9_7[0],
    }

    return out


if __name__ == "__main__":
    res = run_exp1()
    print("Exp 1 completed successfully:")
    print("  Lean integer certificates:", list(res["lean_integer_certificates"].keys()))
    print("  MacWilliams random code exact checks:", res["macwilliams_random_code_exact_checks"])
    print("  Daykin-Delsarte LP certified LBs:", [(c["n"], c["certified_lb"]) for c in res["daykin_delsarte_lp_certificates"]])
    print("  Mul_5 [10,9] valid:", res["exhaustive_small_daykin_codes"]["mul5_10_9_count"],
          "[11,9] valid:", res["exhaustive_small_daykin_codes"]["mul5_11_9_count"])
