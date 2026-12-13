#!/usr/bin/env python3
"""
Wave 34A / Sketch 41 — Experiment 2:
Polytope Sign-Pattern Cell Saturation (Zaslavsky-Schlafli Wall), Anti-Concentration Scaling,
Servedio + Quantile-Bucket + FMM Asymptotic Crossovers, & Bilinear SVD of Adversarial Gadgets
=============================================================================================
"""

from __future__ import annotations

import json
import math
import os
import random
import time

import numpy as np

from exp1_servedio_thrthr_working_and_gadgets import (
    build_hard_micro_circuit,
    eval_ltf_split_arrays,
    eval_ltf_truth_matrix,
    generate_muroga_bottom_ltfs,
)


def schlafli_bound(s: int, n: int) -> int:
    """Exact Schlafli hyperplane-arrangement upper bound sum_{k=0}^n C(s, k)."""
    if s <= n:
        return 1 << s
    return sum(math.comb(s, k) for k in range(n + 1))


def count_unique_patterns(G: np.ndarray) -> int:
    """Count exact number of distinct columns of binary matrix G of shape (s, M)."""
    s, M = G.shape
    # Pack bits into uint64 rows (handle s up to 128 cleanly via structured view)
    n_words = (s + 63) // 64
    packed = np.zeros((M, n_words), dtype=np.uint64)
    for i in range(s):
        w_idx = i >> 6
        b_idx = i & 63
        packed[:, w_idx] |= G[i].astype(np.uint64) << np.uint64(b_idx)
    if n_words == 1:
        return int(len(np.unique(packed[:, 0])))
    # Contiguous structured byte view for fast exact unique
    view = np.ascontiguousarray(packed).view(np.dtype((np.void, 8 * n_words))).ravel()
    return int(len(np.unique(view)))


def svd_metrics(M_pm1: np.ndarray) -> dict:
    """Bilinear SVD metrics on +-1 matrix of shape (N, N)."""
    N = M_pm1.shape[0]
    sv = np.linalg.svd(M_pm1.astype(np.float64), compute_uv=False)
    sq = sv * sv
    tot = float(np.sum(sq))
    cs = np.cumsum(sq) / tot
    rk90 = int(np.searchsorted(cs, 0.90) + 1)
    rk99 = int(np.searchsorted(cs, 0.99) + 1)
    stable_rank = float(tot / (sv[0] * sv[0])) if sv[0] > 0 else 0.0
    forster_lb = float(N / sv[0]) if sv[0] > 0 else 0.0
    return {
        "N": N,
        "rk90": rk90,
        "rk99": rk99,
        "rk90_frac": round(rk90 / N, 4),
        "stable_rank": round(stable_rank, 2),
        "forster_lb": round(forster_lb, 2),
    }


# =============================================================================
# [2A] Sign-Pattern Cell Count vs Zaslavsky-Schlafli Wall
# =============================================================================

def run_section_2a() -> dict:
    print("=== [2A] Sign-Pattern Polytope Cell Count vs Zaslavsky-Schlafli Wall ===", flush=True)
    rng = random.Random(34021)
    rows = []
    for n in [12, 14, 16, 18]:
        M = 1 << n
        for ratio in [0.25, 0.50, 0.75, 1.0, 1.5, 2.0]:
            s = max(2, int(round(n * ratio)))
            gates = generate_muroga_bottom_ltfs(n, s, rng)
            G = np.empty((s, M), dtype=np.uint8)
            for i, (a, th) in enumerate(gates):
                G[i] = eval_ltf_truth_matrix(n, a, th).reshape(-1)
            cells = count_unique_patterns(G)
            sch = schlafli_bound(s, n)
            row = {
                "n": n, "s": s, "s_over_n": ratio, "domain_2n": M,
                "realized_cells": cells,
                "cells_over_2n": round(cells / M, 4),
                "log2_cells_over_n": round(math.log2(max(1, cells)) / n, 4),
                "schlafli_log2_over_n": round(math.log2(sch) / n, 4),
            }
            rows.append(row)
            print(
                f"  [n={n:2d} s={s:2d} (s/n={ratio:4.2f})] cells={cells:6d}/{M:6d} "
                f"({row['cells_over_2n']*100:5.1f}%, log2/n={row['log2_cells_over_n']:.4f}) | "
                f"Schlafli log2/n={row['schlafli_log2_over_n']:.4f}",
                flush=True,
            )
    return {"polytope_cell_saturation": rows}


# =============================================================================
# [2B] Anti-Concentration Ratio Scaling (Gaussian Random vs G4 & G5 Gadgets)
# =============================================================================

def run_section_2b() -> dict:
    print("\n=== [2B] Anti-Concentration Ratio Scaling (Random Muroga vs G4 & G5) ===", flush=True)
    rng = random.Random(34022)
    n = 16
    M_dom = 1 << n
    r = 10
    micro_gates, u_list, th_u, H_micro = build_hard_micro_circuit(
        n, r, rng, exclude_var0=True, target_q=0.50
    )
    U_sum = sum(u_list)

    nL, nR = n // 2, n - n // 2
    NL, NR = 1 << nL, 1 << nR
    x_bits = []
    for j in range(n):
        if j < nL:
            b = (((np.arange(NL) >> j) & 1)[:, None] * np.ones((1, NR), dtype=np.uint8)).reshape(-1)
        else:
            b = (np.ones((NL, 1), dtype=np.uint8) * ((np.arange(NR) >> (j - nL)) & 1)[None, :]).reshape(-1)
        x_bits.append(b)
    x0 = x_bits[0]

    # Build G4 (3-gate) and G5 (staircase) base matrices once
    G4 = np.empty((3 * r, M_dom), dtype=np.uint8)
    for m in range(r):
        G4[3 * m] = (1 - x0) & H_micro[m].astype(np.uint8)
        G4[3 * m + 1] = (1 - x0) & (1 - H_micro[m].astype(np.uint8))
        G4[3 * m + 2] = x0 & x_bits[(m % (n - 1)) + 1]

    c_axis = np.array([1 << j if j < 8 else (257 + 31 * j) for j in range(n)], dtype=np.int64)
    aL_c, bR_c = eval_ltf_split_arrays(n, c_axis, 0)
    ell_vals = (aL_c[:, None] + bR_c[None, :]).reshape(-1)
    qs = np.linspace(0.04, 0.96, 2 * r)
    ts = [int(np.quantile(ell_vals, q)) for q in qs]
    for idx_t in range(1, len(ts)):
        if ts[idx_t] <= ts[idx_t - 1]:
            ts[idx_t] = ts[idx_t - 1] + 1
    G5 = np.empty((3 * r, M_dom), dtype=np.uint8)
    for k in range(r):
        G5[2 * k] = eval_ltf_truth_matrix(n, c_axis, ts[2 * k]).reshape(-1)
        G5[2 * k + 1] = eval_ltf_truth_matrix(n, -c_axis, -ts[2 * k + 1] + 1).reshape(-1)
    for m in range(r):
        G5[2 * r + m] = H_micro[m]

    # Random dense Muroga control (s = 30, weights ~ M_scale)
    rand_gates = generate_muroga_bottom_ltfs(n, 3 * r, rng)
    G_rand = np.empty((3 * r, M_dom), dtype=np.uint8)
    for i, (a, th) in enumerate(rand_gates):
        G_rand[i] = eval_ltf_truth_matrix(n, a, th).reshape(-1)

    rows = []
    for scale_exp in [2, 4, 6, 8]:
        M_scale = (10 ** scale_exp) * U_sum
        # Control: random Muroga with weights in [M_scale, 2*M_scale]
        w_rand = np.array([float(M_scale + rng.randint(0, M_scale)) for _ in range(3 * r)], dtype=np.float64)
        S_rand = w_rand @ G_rand.astype(np.float64)
        th_rand = float(np.median(S_rand))

        w4 = np.empty(3 * r, dtype=np.float64)
        for m in range(r):
            w4[3 * m] = float(M_scale + u_list[m])
            w4[3 * m + 1] = float(M_scale)
            w4[3 * m + 2] = float(2 * M_scale)
        S4 = w4 @ G4.astype(np.float64)
        th4 = float(r * M_scale + th_u)

        w5 = np.empty(3 * r, dtype=np.float64)
        w5[: 2 * r] = float(M_scale)
        for m in range(r):
            w5[2 * r + m] = float(u_list[m])
        S5 = w5 @ G5.astype(np.float64)
        th5 = float(r * M_scale + th_u)

        for label, S_v, th_v in [
            ("Random_Muroga_Control", S_rand, th_rand),
            ("G4_3Gate_BalMean", S4, th4),
            ("G5_Staircase_SlabUnion", S5, th5),
        ]:
            std_v = float(np.std(S_v))
            p_near = float(np.mean(np.abs(S_v - th_v) <= U_sum))
            be_v = U_sum / std_v
            viol = p_near / max(be_v, 1e-18)
            row = {
                "n": n, "M_over_U": 10 ** scale_exp, "family": label,
                "p_near_th": round(p_near, 5),
                "U_over_std": round(be_v, 10),
                "ac_violation_ratio": round(viol, 2),
            }
            rows.append(row)
            print(
                f"  [M/U=10^{scale_exp} {label:23s}] Pr[|S-th|<=U]={p_near:.5f} | "
                f"U/Std={be_v:.3e} | AC_viol={viol:12.2f}x",
                flush=True,
            )
    return {"anti_concentration_scaling": rows}


# =============================================================================
# [2C] Asymptotic Crossover Analysis for Servedio + Quantile-Bucket + FMM
# =============================================================================

def run_section_2c() -> dict:
    print("\n=== [2C] Asymptotic Crossover: Weakly-Correlated THR_s o THR (Servedio + Bucket + FMM) ===", flush=True)
    # After Servedio Critical Index (tau = O(eps), k* <= K_max = O_eps(1)),
    # Case A reduces arbitrary Muroga top weights to integer weight sum W_round:
    #   - RMS / independent rounding:    W_round = c_rms * s / eps          (c_rms ~ 2)
    #   - Deterministic rounding:        W_round = c_det * s^(3/2) / eps    (c_det ~ 2)
    # Quantile-Bucketing uses B = 2*s / eps buckets -> bilinear rank per gate <= B.
    # Alman-Williams probabilistic polynomial for MAJ_{W_round} has degree:
    #   D = sqrt(W_round * ln(1/eps))
    # Plus k* <= K_max head-gate exact indicator factors (additive O(1) to degree).
    # Total bilinear rank R <= (s * B)^(D + K_max), so log2(R) / n = ((D + K_max) * log2(s * B)) / n.
    # Beats 2^n via Williams FMM when log2(R) / n < alpha / 2!
    #
    # Asymptotic gate ceilings (where D * log(s) = o(n)):
    #   - RMS rounding (W_round = O(s)):       sqrt(s) * log s = o(n)  =>  s = o(n^2 / log^2 n)
    #   - Det rounding (W_round = O(s^(3/2))): s^(3/4) * log s = o(n)  =>  s = o(n^(4/3) / log^(4/3) n)
    eps = 0.08
    K_head = 6
    fmm_caps = {
        "ADWXXZ_2024": 0.321334 / 2.0,
        "BigO2026_opt": 0.50 / 2.0,
        "Ideal_w2": 1.00 / 2.0,
    }
    rows = []
    for mode, w_exp, asym_ceiling in [
        ("RMS_rounding_W_O_s", 1.0, "s = o(n^2 / log^2 n)"),
        ("Det_rounding_W_O_s1.5", 1.5, "s = o(n^(4/3) / log^(4/3) n)"),
    ]:
        for s_exp in [1.0, 1.15, 1.25, 4.0 / 3.0, 1.5, 2.0]:
            def rho_at_n(n_val: float) -> float:
                s_val = n_val ** s_exp
                W_rnd = 2.0 * (s_val ** w_exp) / eps
                D = math.sqrt(W_rnd * math.log(1.0 / eps)) + K_head
                B = 2.0 * s_val / eps
                return (D * math.log2(s_val * B)) / n_val

            cross = {}
            max_exp = 2.0 if w_exp == 1.0 else (4.0 / 3.0)
            for fname, cap in fmm_caps.items():
                if s_exp >= max_exp - 1e-9:
                    cross[fname] = "NEVER"
                else:
                    # Binary search log10(n) in [2, 200]
                    lo, hi = 2.0, 200.0
                    for _ in range(100):
                        mid = 0.5 * (lo + hi)
                        if rho_at_n(10.0 ** mid) < cap:
                            hi = mid
                        else:
                            lo = mid
                    cross[fname] = f"10^{hi:.2f}"
            r6 = round(rho_at_n(1e6), 4) if s_exp < max_exp else round(min(999.0, rho_at_n(1e6)), 4)
            row = {
                "rounding_mode": mode,
                "asymptotic_ceiling": asym_ceiling,
                "s_exp": s_exp,
                "rho_at_n1e6": r6,
                "n0_ADWXXZ_2024": cross["ADWXXZ_2024"],
                "n0_BigO2026_opt": cross["BigO2026_opt"],
                "n0_Ideal_w2": cross["Ideal_w2"],
            }
            rows.append(row)
            print(
                f"  [{mode:21s} s=n^{s_exp:6.4f}] rho(10^6)={r6:7.4f} | "
                f"n0(2024)={cross['ADWXXZ_2024']:>8s} | n0(2026)={cross['BigO2026_opt']:>8s} | n0(w=2)={cross['Ideal_w2']:>8s}",
                flush=True,
            )
    return {"servedio_asymptotic_crossover": rows}


# =============================================================================
# [2D] Bilinear SVD / Shattering Audit of Adversarial Gadgets (G4 & G5)
# =============================================================================

def run_section_2d() -> dict:
    print("\n=== [2D] Bilinear SVD Audit of Adversarial Gadgets G4 & G5 (n = 16, 18) ===", flush=True)
    rng = random.Random(34024)
    M_scale = 1_000_000_000
    rows = []
    for n in [16, 18]:
        N = 1 << (n // 2)
        M_dom = 1 << n
        r = 10
        micro_gates, u_list, th_u, H_micro = build_hard_micro_circuit(
            n, r, rng, exclude_var0=True, target_q=0.50
        )
        nL, nR = n // 2, n - n // 2
        NL, NR = 1 << nL, 1 << nR
        x_bits = []
        for j in range(n):
            if j < nL:
                b = (((np.arange(NL) >> j) & 1)[:, None] * np.ones((1, NR), dtype=np.uint8)).reshape(-1)
            else:
                b = (np.ones((NL, 1), dtype=np.uint8) * ((np.arange(NR) >> (j - nL)) & 1)[None, :]).reshape(-1)
            x_bits.append(b)
        x0 = x_bits[0]

        # G4 output
        S4 = np.zeros(M_dom, dtype=np.float64)
        for m in range(r):
            g0 = ((1 - x0) & H_micro[m].astype(np.uint8)).astype(np.float64)
            g1 = ((1 - x0) & (1 - H_micro[m].astype(np.uint8))).astype(np.float64)
            g2 = (x0 & x_bits[(m % (n - 1)) + 1]).astype(np.float64)
            S4 += float(M_scale + u_list[m]) * g0 + float(M_scale) * g1 + float(2 * M_scale) * g2
        Y4 = (2 * (S4 >= float(r * M_scale + th_u)).astype(np.int8) - 1).reshape(N, N)

        # G5 output
        c_axis = np.array([1 << j if j < 8 else (257 + 31 * j) for j in range(n)], dtype=np.int64)
        aL_c, bR_c = eval_ltf_split_arrays(n, c_axis, 0)
        ell_vals = (aL_c[:, None] + bR_c[None, :]).reshape(-1)
        qs = np.linspace(0.04, 0.96, 2 * r)
        ts = [int(np.quantile(ell_vals, q)) for q in qs]
        for idx_t in range(1, len(ts)):
            if ts[idx_t] <= ts[idx_t - 1]:
                ts[idx_t] = ts[idx_t - 1] + 1
        S5 = np.zeros(M_dom, dtype=np.float64)
        for k in range(r):
            S5 += float(M_scale) * eval_ltf_truth_matrix(n, c_axis, ts[2 * k]).reshape(-1).astype(np.float64)
            S5 += float(M_scale) * eval_ltf_truth_matrix(n, -c_axis, -ts[2 * k + 1] + 1).reshape(-1).astype(np.float64)
        for m in range(r):
            S5 += float(u_list[m]) * H_micro[m].astype(np.float64)
        Y5 = (2 * (S5 >= float(r * M_scale + th_u)).astype(np.int8) - 1).reshape(N, N)

        # Pure micro-circuit C_hard output
        S_u = np.array(u_list, dtype=np.float64) @ H_micro.astype(np.float64)
        Yu = (2 * (S_u >= th_u).astype(np.int8) - 1).reshape(N, N)

        for label, Y in [("C_hard_micro_only", Yu), ("G4_3Gate_BalMean", Y4), ("G5_Staircase_SlabUnion", Y5)]:
            met = svd_metrics(Y)
            met.update({"n": n, "family": label})
            rows.append(met)
            print(
                f"  [n={n:2d} N={N:3d} {label:23s}] rk90={met['rk90']:3d} ({met['rk90_frac']*100:4.1f}%) | "
                f"rk99={met['rk99']:3d} | stable={met['stable_rank']:5.2f} | Forster={met['forster_lb']:5.2f}",
                flush=True,
            )
    return {"gadget_bilinear_svd": rows}


def main():
    t0 = time.time()
    out = {
        "meta": {"script": "exp2_thrthr_polytope_and_asymptotics.py"},
        "sec2a": run_section_2a(),
        "sec2b": run_section_2b(),
        "sec2c": run_section_2c(),
        "sec2d": run_section_2d(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 2 finished in {out['meta']['elapsed_sec']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
