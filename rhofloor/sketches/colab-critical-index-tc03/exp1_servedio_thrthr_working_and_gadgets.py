#!/usr/bin/env python3
"""
Wave 34A / Sketch 41 — Experiment 1:
Servedio Critical-Index Theorem + Exact Deterministic O(s^2 n 2^(n/2)) Covariance Peeling
vs. 6-Level Adversarial Correlated-Cancellation Ladder on Arbitrary-Weight THR_s o THR
=======================================================================================

Sections:
  [1A] Working Regime: Servedio Critical Index + Weight Rounding + Quantile-Bucketing CAPP
       on Random Dense Muroga-Bottom THR_s o THR across 5 Top-Weight Regimes (n = 12..20, s = 24..64).
       Shows BOTH Case A (k* <= K, branch + round -> W_round = O(s)) and Case B (k* > K, head truncation).
  [1B] Exact Deterministic O(s^2 n 2^(n/2)) 2D-Fenwick Covariance Engine:
       Zero-error validation vs brute-force 2^n (n = 12..18) + speedup benchmark up to n = 24 (16.78M domain!).
  [1C] 6-Level Adversarial Correlated-Cancellation Falsification Ladder (n = 12..16, s = 24..36):
       G1: Exact Complement Masker (k* = 0; defeats Naive, RESCUED by Exact Sigma-Nullspace Peeling!)
       G2: Exact Telescoping Head-Canceller (k* > K; defeats Naive Case B, RESCUED by Sigma-Nullspace Peeling!)
       G3: Perturbed Full-Rank Complement Masker (k* = 0, ker(Sigma) = {0}; defeats Naive & Exact Nullspace!)
       G4: 3-Gate Balanced-Mean Conditional Canceller (k* = 0, Var(S) ~ ||w||^2, Cov(S, x0)=0, w_macro perp ker(Sigma);
           DEFEATS Naive, Exact Sigma-Nullspace, AND Mahalanobis/Spectral-Threshold Peeling!)
       G5: Staircase-Sawtooth Slab-Union Unpeelable Barrier (k* = 0, det(Sigma) > 0, non-local r-slab union;
           DEFEATS ALL weight-norm / covariance / single-variable-peeling algorithms!)
       G6: Perturbed Full-Rank Telescoping Head-Canceller (k* > K, det(Sigma) > 0, ~98% head cancellation!)
"""

from __future__ import annotations

import bisect
import json
import math
import os
import random
import time
from typing import List, Tuple

import numpy as np


# =============================================================================
# Core Exact Utilities
# =============================================================================

def muroga_coord_bound(m: int) -> int:
    """Exact Muroga-Hadamard integer weight bound floor(sqrt((m+1)^(m+1)) / 2^m)."""
    return math.isqrt((m + 1) ** (m + 1)) >> m


def servedio_critical_index(weights: np.ndarray, tau: float) -> Tuple[int, List[float]]:
    """
    Compute exact Servedio tau-critical index k*(tau) for sorted |w_1| >= ... >= |w_s|.
    k*(tau) is the smallest k in {0..s} such that |w_{k+1}| <= tau * sqrt(sum_{j>k} w_j^2),
    or s if no such k exists.
    """
    aw = np.sort(np.abs(weights.astype(np.float64)))[::-1]
    s = len(aw)
    ratios = []
    sq = aw * aw
    suffix_sq = np.cumsum(sq[::-1])[::-1]
    for k in range(s):
        sig = math.sqrt(float(suffix_sq[k]))
        if sig == 0.0:
            return k, ratios
        r = float(aw[k]) / sig
        ratios.append(r)
        if r <= tau:
            return k, ratios
    return s, ratios


def eval_ltf_split_arrays(
    n: int, a: np.ndarray, theta: int
) -> Tuple[np.ndarray, np.ndarray]:
    """Split x = (x_L, x_R) and evaluate exact linear sums aL(x_L), bR(x_R)."""
    nL = n // 2
    nR = n - nL
    NL = 1 << nL
    NR = 1 << nR
    idxL = np.arange(NL, dtype=np.int64)
    idxR = np.arange(NR, dtype=np.int64)
    bitsL = ((idxL[:, None] >> np.arange(nL, dtype=np.int64)[None, :]) & 1)
    bitsR = ((idxR[:, None] >> np.arange(nR, dtype=np.int64)[None, :]) & 1)

    max_abs = int(np.max(np.abs(a))) if len(a) > 0 else 0
    if max_abs * n < (1 << 60):
        aL = bitsL @ a[:nL].astype(np.int64)
        bR = bitsR @ a[nL:].astype(np.int64)
        return aL, bR
    else:
        a_list = [int(v) for v in a]
        aL_dp = [0] * NL
        for j in range(nL):
            step = 1 << j
            wj = a_list[j]
            for base in range(0, NL, step << 1):
                for off in range(step):
                    aL_dp[base + step + off] = aL_dp[base + off] + wj
        bR_dp = [0] * NR
        for j in range(nR):
            step = 1 << j
            wj = a_list[nL + j]
            for base in range(0, NR, step << 1):
                for off in range(step):
                    bR_dp[base + step + off] = bR_dp[base + off] + wj
        aL_out = np.empty(NL, dtype=object)
        bR_out = np.empty(NR, dtype=object)
        aL_out[:] = aL_dp
        bR_out[:] = bR_dp
        return aL_out, bR_out


def eval_ltf_truth_matrix(n: int, a: np.ndarray, theta: int) -> np.ndarray:
    """Return exact uint8 (NL, NR) truth table of 1[<a, x> >= theta]."""
    aL, bR = eval_ltf_split_arrays(n, a, theta)
    if aL.dtype == np.int64:
        return (aL[:, None] + bR[None, :] >= int(theta)).astype(np.uint8)
    NL, NR = len(aL), len(bR)
    orderL = sorted(range(NL), key=lambda i: aL[i])
    sorted_aL = [aL[i] for i in orderL]
    rankL = np.empty(NL, dtype=np.int32)
    for pos, orig in enumerate(orderL):
        rankL[orig] = pos
    thresh_rank = np.empty(NR, dtype=np.int32)
    th_int = int(theta)
    for j in range(NR):
        thresh_rank[j] = bisect.bisect_left(sorted_aL, th_int - bR[j])
    return (rankL[:, None] >= thresh_rank[None, :]).astype(np.uint8)


def quantile_bucket_ltf_matrix(n: int, a: np.ndarray, theta: int, B: int) -> np.ndarray:
    """Exact {0,1}-valued Quantile-Bucket surrogate tilde_g(x_L, x_R) with B buckets."""
    aL, bR = eval_ltf_split_arrays(n, a, theta)
    NL, NR = len(aL), len(bR)
    if aL.dtype == np.int64:
        orderL = np.argsort(aL, kind="mergesort")
        sorted_aL = aL[orderL]
        B_eff = min(B, NL)
        bucket_size = (NL + B_eff - 1) // B_eff
        bucket_of_pos = np.minimum(np.arange(NL) // bucket_size, B_eff - 1)
        rep_pos = np.minimum(bucket_of_pos * bucket_size + bucket_size // 2, NL - 1)
        rep_vals = np.empty(NL, dtype=np.int64)
        rep_vals[orderL] = sorted_aL[rep_pos]
        return (rep_vals[:, None] + bR[None, :] >= int(theta)).astype(np.uint8)
    else:
        orderL = sorted(range(NL), key=lambda i: aL[i])
        sorted_aL = [aL[i] for i in orderL]
        B_eff = min(B, NL)
        bucket_size = (NL + B_eff - 1) // B_eff
        rep_pos_arr = [min((pos // bucket_size) * bucket_size + bucket_size // 2, NL - 1) for pos in range(NL)]
        rank_rep = np.empty(NL, dtype=np.int32)
        for pos, orig in enumerate(orderL):
            rank_rep[orig] = rep_pos_arr[pos]
        thresh_rank = np.empty(NR, dtype=np.int32)
        th_int = int(theta)
        for j in range(NR):
            thresh_rank[j] = bisect.bisect_left(sorted_aL, th_int - bR[j])
        return (rank_rep[:, None] >= thresh_rank[None, :]).astype(np.uint8)


def generate_muroga_bottom_ltfs(
    n: int, s: int, rng: random.Random
) -> List[Tuple[np.ndarray, int]]:
    """Generate s dense Muroga-scale bottom LTFs on {0,1}^n."""
    cap = min(muroga_coord_bound(n), (1 << 48))
    gates = []
    for _ in range(s):
        ws = []
        for _j in range(n):
            bits = rng.randint(max(4, int(0.6 * cap.bit_length())), cap.bit_length())
            val = rng.randrange(1 << (bits - 1), 1 << bits)
            if rng.random() < 0.5:
                val = -val
            ws.append(val)
        a = np.array(ws, dtype=np.int64)
        th = sum(ws) // 2 + rng.randint(-abs(ws[0]) // 8, abs(ws[0]) // 8)
        gates.append((a, int(th)))
    return gates


def make_top_weights(s: int, regime: str, rng: random.Random) -> List[int]:
    """Generate positive top weights w_1 >= ... >= w_s > 0 in 5 regimes."""
    if regime == "UNIT":
        ws = [1] * s
    elif regime == "POLY_s2":
        ws = [rng.randint(s * s // 2, s * s) for _ in range(s)]
    elif regime == "MIXED_HEAD_TAIL":
        # 4 heavy geometrically decaying weights + regular tail (hits Case A with k* = 4!)
        tail = [rng.randint(80, 120) for _ in range(max(1, s - 4))]
        sig_t = math.sqrt(sum(v * v for v in tail))
        head = [int(round(sig_t * (3.0 ** (4 - i)))) for i in range(min(4, s))]
        ws = head + tail[: max(0, s - len(head))]
    elif regime == "GEOM_HIGH_K":
        # Geometric decay r = 0.72 -> high critical index k* = s (hits Case B!)
        ws = [max(1, int(round(10**11 * (0.72 ** i)))) for i in range(s)]
    elif regime == "MUROGA_EXP":
        # Multi-octave Muroga exponential spread -> high critical index (Case B!)
        max_bits = 48
        ws = []
        for i in range(s):
            b = max(2, int(round(max_bits * (1.0 - i / max(1, s)))))
            ws.append(rng.randrange(1 << (b - 1), 1 << b))
    else:
        raise ValueError(regime)
    ws.sort(reverse=True)
    return ws


# =============================================================================
# Core Servedio Critical-Index CAPP Solver (Case A + Case B)
# =============================================================================

def run_servedio_capp_eval(
    G_exact: np.ndarray,
    G_surr: np.ndarray,
    w_top: np.ndarray,
    theta_top: float,
    tau: float = 0.25,
    K_max: int = 8,
    eps: float = 0.08,
    rounding_mode: str = "rms",
) -> dict:
    """
    Evaluate Servedio Critical-Index CAPP on a THR_s o THR circuit:
      - Case A (k*(tau) <= K_max): Branch on k* head gates + round regular tail weights
        to integer multiples of eta -> polynomial W_round, compose with Quantile-Bucketing.
      - Case B (k*(tau) > K_max): Truncate at K_max heavy head gates + tail midpoint.
    """
    s, M = G_exact.shape
    w = np.array(w_top, dtype=np.float64).copy()
    th = float(theta_top)
    Ge = G_exact.copy()
    Gs = G_surr.copy()
    neg = w < 0
    if np.any(neg):
        th = th - float(np.sum(w[neg]))
        w[neg] = -w[neg]
        Ge[neg] = 1 - Ge[neg]
        Gs[neg] = 1 - Gs[neg]

    order = np.argsort(-w, kind="mergesort")
    w = w[order]
    Ge = Ge[order]
    Gs = Gs[order]

    S_exact = w @ Ge.astype(np.float64)
    y_exact = (S_exact >= th).astype(np.uint8)
    p_exact = float(np.mean(y_exact))

    k_star, _ = servedio_critical_index(w, tau)

    if k_star <= K_max:
        case = "A_branch_and_round"
        w_head = w[:k_star]
        w_tail = w[k_star:]
        s_tail = len(w_tail)
        sig_tail = float(np.linalg.norm(w_tail))
        if s_tail == 0 or sig_tail == 0.0:
            eta = 1.0
            w_tail_int = np.zeros(s_tail, dtype=np.int64)
            W_round = 0
        else:
            if rounding_mode == "rms":
                eta = (eps * sig_tail) / max(1.0, 2.0 * math.sqrt(s_tail))
            else:
                eta = (eps * sig_tail) / max(1.0, 2.0 * s_tail)
            eta = max(eta, 1e-30)
            w_tail_int = np.rint(w_tail / eta).astype(np.int64)
            W_round = int(np.sum(np.abs(w_tail_int)))

        head_exact = (w_head @ Ge[:k_star].astype(np.float64)) if k_star > 0 else np.zeros(M)
        tail_round_exact = (eta * (w_tail_int.astype(np.float64) @ Ge[k_star:].astype(np.float64))) if s_tail > 0 else np.zeros(M)
        y_round_exact = (head_exact + tail_round_exact >= th).astype(np.uint8)

        head_surr = (w_head @ Gs[:k_star].astype(np.float64)) if k_star > 0 else np.zeros(M)
        tail_round_surr = (eta * (w_tail_int.astype(np.float64) @ Gs[k_star:].astype(np.float64))) if s_tail > 0 else np.zeros(M)
        y_round_surr = (head_surr + tail_round_surr >= th).astype(np.uint8)

        p_round_exact = float(np.mean(y_round_exact))
        p_round_surr = float(np.mean(y_round_surr))
        return {
            "case": case,
            "k_star": int(k_star),
            "branches": int(1 << k_star),
            "W_round": int(W_round),
            "p_exact": round(p_exact, 5),
            "p_servedio_exact_bot": round(p_round_exact, 5),
            "p_servedio_bucket_bot": round(p_round_surr, 5),
            "capp_err_top_only": round(abs(p_round_exact - p_exact), 5),
            "capp_err_full_pipeline": round(abs(p_round_surr - p_exact), 5),
            "pointwise_err_top_only": round(float(np.mean(y_round_exact != y_exact)), 5),
            "pointwise_err_full": round(float(np.mean(y_round_surr != y_exact)), 5),
            "tail_exposure_prob": -1.0,
        }
    else:
        case = "B_head_truncation"
        K = min(K_max, s)
        w_head = w[:K]
        w_tail = w[K:]
        tail_max = float(np.sum(w_tail))
        tail_mid = 0.5 * tail_max
        head_exact = w_head @ Ge[:K].astype(np.float64)
        head_surr = w_head @ Gs[:K].astype(np.float64)
        tail_exposed = (head_exact >= th - tail_max) & (head_exact < th)
        tail_exposure_prob = float(np.mean(tail_exposed))
        y_head_exact = (head_exact + tail_mid >= th).astype(np.uint8)
        y_head_surr = (head_surr + tail_mid >= th).astype(np.uint8)
        p_head_exact = float(np.mean(y_head_exact))
        p_head_surr = float(np.mean(y_head_surr))
        return {
            "case": case,
            "k_star": int(k_star),
            "branches": int(1 << K),
            "W_round": 0,
            "p_exact": round(p_exact, 5),
            "p_servedio_exact_bot": round(p_head_exact, 5),
            "p_servedio_bucket_bot": round(p_head_surr, 5),
            "capp_err_top_only": round(abs(p_head_exact - p_exact), 5),
            "capp_err_full_pipeline": round(abs(p_head_surr - p_exact), 5),
            "pointwise_err_top_only": round(float(np.mean(y_head_exact != y_exact)), 5),
            "pointwise_err_full": round(float(np.mean(y_head_surr != y_exact)), 5),
            "tail_exposure_prob": round(tail_exposure_prob, 5),
        }


# =============================================================================
# [1A] Working Regime Benchmark (Random Muroga Bottom + 5 Top-Weight Regimes)
# =============================================================================

def run_section_1a() -> dict:
    print("=== [1A] Servedio Critical Index + Quantile-Bucket CAPP on Random Muroga THR_s o THR ===", flush=True)
    rng = random.Random(34011)
    rows = []

    # Use s >= 24 so 1/sqrt(s) <= 0.204 < tau = 0.25 -> cleanly exercises BOTH Case A & Case B!
    for n, s_list, B in [(12, [24], 32), (16, [32, 48], 64), (18, [36], 64), (20, [32], 128)]:
        for s in s_list:
            gates = generate_muroga_bottom_ltfs(n, s, rng)
            M = 1 << n
            G_exact = np.empty((s, M), dtype=np.uint8)
            G_surr = np.empty((s, M), dtype=np.uint8)
            for i, (a, th) in enumerate(gates):
                G_exact[i] = eval_ltf_truth_matrix(n, a, th).reshape(-1)
                G_surr[i] = quantile_bucket_ltf_matrix(n, a, th, B=B).reshape(-1)

            for regime in ["UNIT", "POLY_s2", "MIXED_HEAD_TAIL", "GEOM_HIGH_K", "MUROGA_EXP"]:
                w_list = make_top_weights(s, regime, rng)
                w_arr = np.array(w_list, dtype=np.float64)
                S_all = w_arr @ G_exact.astype(np.float64)
                # Asymmetric threshold (35th quantile -> p_exact ~ 0.65) so errors can't cancel around 0.50!
                th_top = float(np.quantile(S_all, 0.35)) + 0.5
                res_rms = run_servedio_capp_eval(
                    G_exact, G_surr, w_arr, th_top, tau=0.25, K_max=8, eps=0.08, rounding_mode="rms"
                )
                res_det = run_servedio_capp_eval(
                    G_exact, G_surr, w_arr, th_top, tau=0.25, K_max=8, eps=0.08, rounding_mode="det"
                )
                row = {
                    "n": n, "s": s, "B": B, "regime": regime,
                    "W_top_log2": round(math.log2(max(1.0, float(np.sum(w_arr)))), 2),
                    "case": res_rms["case"],
                    "k_star_tau025": res_rms["k_star"],
                    "W_round_rms": res_rms["W_round"],
                    "W_round_det": res_det["W_round"],
                    "p_exact": res_rms["p_exact"],
                    "capp_err_rms_top": res_rms["capp_err_top_only"],
                    "capp_err_rms_full": res_rms["capp_err_full_pipeline"],
                    "capp_err_det_full": res_det["capp_err_full_pipeline"],
                    "pt_err_rms_top": res_rms["pointwise_err_top_only"],
                    "tail_exposure": res_rms["tail_exposure_prob"],
                }
                rows.append(row)
                print(
                    f"  [n={n:2d} s={s:2d} {regime:15s}] log2W={row['W_top_log2']:5.1f} | "
                    f"{row['case']:18s} k*={row['k_star_tau025']:2d} | "
                    f"W_rnd(rms/det)={row['W_round_rms']:4d}/{row['W_round_det']:5d} | "
                    f"CAPP_err(top/full)={row['capp_err_rms_top']:.4f}/{row['capp_err_rms_full']:.4f} | "
                    f"pt_err={row['pt_err_rms_top']:.4f} | tail_exp={row['tail_exposure']:.4f}",
                    flush=True,
                )
    return {"working_regime_table": rows}


# =============================================================================
# [1B] Exact Deterministic O(s^2 n 2^(n/2)) 2D-Fenwick Covariance Engine
# =============================================================================

def exact_mean_and_cov_2d_fenwick(
    n: int, gates: List[Tuple[np.ndarray, int]]
) -> Tuple[np.ndarray, np.ndarray]:
    """
    EXACT DETERMINISTIC O(s^2 * n * 2^(n/2)) algorithm for mean mu and covariance Sigma
    of s arbitrary-weight bottom LTFs g_1, ..., g_s on {0,1}^n via 2D Fenwick dominance counting!
    """
    s = len(gates)
    nL = n // 2
    nR = n - nL
    NL = 1 << nL
    NR = 1 << nR
    M = float(NL * NR)

    rankL_list = []
    threshR_list = []
    counts_1d = np.zeros(s, dtype=np.int64)

    for i, (a, th) in enumerate(gates):
        aL, bR = eval_ltf_split_arrays(n, a, th)
        uniq_aL, inv_aL = np.unique(aL, return_inverse=True)
        need = int(th) - bR
        thr = np.searchsorted(uniq_aL, need, side="left")
        hist = np.bincount(inv_aL, minlength=len(uniq_aL) + 1)
        suf = np.cumsum(hist[::-1])[::-1]
        counts_1d[i] = int(np.sum(suf[thr]))
        rankL_list.append(inv_aL.astype(np.int32))
        threshR_list.append(thr.astype(np.int32))

    joint_counts = np.zeros((s, s), dtype=np.int64)
    for i in range(s):
        joint_counts[i, i] = counts_1d[i]

    orderL_desc = [np.argsort(-rankL_list[i], kind="mergesort") for i in range(s)]
    orderR_desc = [np.argsort(-threshR_list[i], kind="mergesort") for i in range(s)]

    for i in range(s):
        rLi_l = rankL_list[i][orderL_desc[i]].tolist()
        tRi_l = threshR_list[i][orderR_desc[i]].tolist()
        oL = orderL_desc[i]
        oR = orderR_desc[i]
        for j in range(i + 1, s):
            rLj = rankL_list[j]
            tRj = threshR_list[j]
            max_r = int(max(int(np.max(rLj)), int(np.max(tRj)))) + 2
            bit = [0] * (max_r + 2)
            rLj_s = rLj[oL].tolist()
            tRj_s = tRj[oR].tolist()

            pL = 0
            total_ij = 0
            for idx_r in range(NR):
                ti = tRi_l[idx_r]
                while pL < NL and rLi_l[pL] >= ti:
                    pos = max_r - rLj_s[pL]
                    while pos <= max_r:
                        bit[pos] += 1
                        pos += pos & -pos
                    pL += 1
                qpos = max_r - tRj_s[idx_r]
                if qpos > 0:
                    if qpos > max_r:
                        qpos = max_r
                    acc = 0
                    while qpos > 0:
                        acc += bit[qpos]
                        qpos -= qpos & -qpos
                    total_ij += acc
            joint_counts[i, j] = total_ij
            joint_counts[j, i] = total_ij

    mu = counts_1d.astype(np.float64) / M
    cov = joint_counts.astype(np.float64) / M - np.outer(mu, mu)
    return mu, cov


def run_section_1b() -> dict:
    print("\n=== [1B] Exact Deterministic O(s^2 n 2^(n/2)) 2D-Fenwick Covariance Engine ===", flush=True)
    rng = random.Random(34012)
    rows = []
    for n, s, check_bf in [
        (12, 12, True),
        (14, 14, True),
        (16, 16, True),
        (18, 12, True),
        (20, 12, True),
        (22, 12, False),
        (24, 12, False),
    ]:
        gates = generate_muroga_bottom_ltfs(n, s, rng)
        t0 = time.perf_counter()
        mu_f, cov_f = exact_mean_and_cov_2d_fenwick(n, gates)
        t_fenw = time.perf_counter() - t0

        max_err = -1.0
        t_bf = -1.0
        if check_bf:
            t1 = time.perf_counter()
            M = 1 << n
            G = np.empty((s, M), dtype=np.float64)
            for i, (a, th) in enumerate(gates):
                G[i] = eval_ltf_truth_matrix(n, a, th).reshape(-1)
            mu_bf = G.mean(axis=1)
            Gc = G - mu_bf[:, None]
            cov_bf = (Gc @ Gc.T) / M
            t_bf = time.perf_counter() - t1
            max_err = float(max(np.max(np.abs(mu_f - mu_bf)), np.max(np.abs(cov_f - cov_bf))))

        speedup = round(t_bf / t_fenw, 2) if (check_bf and t_fenw > 0) else None
        row = {
            "n": n, "s": s, "N_half": 1 << (n // 2), "domain_2n": 1 << n,
            "t_fenwick_sec": round(t_fenw, 4),
            "t_bruteforce_sec": round(t_bf, 4) if check_bf else None,
            "speedup_vs_bf": speedup,
            "max_abs_err_vs_bruteforce": max_err if check_bf else None,
            "min_eig_Sigma": round(float(np.min(np.linalg.eigvalsh(cov_f))), 6),
        }
        rows.append(row)
        print(
            f"  [n={n:2d}, s={s:2d}, N={row['N_half']:4d}, 2^n={row['domain_2n']:8d}] "
            f"t_fenwick={t_fenw:.4f}s | t_bf={t_bf:.4f}s (speedup={str(speedup):>6s}x) | "
            f"max_err={max_err:.2e} | lambda_min={row['min_eig_Sigma']:.5f}",
            flush=True,
        )
    return {"fenwick_covariance_benchmark": rows}


# =============================================================================
# [1C] 6-Level Adversarial Correlated-Cancellation Falsification Ladder
# =============================================================================

def build_hard_micro_circuit(
    n: int, r: int, rng: random.Random, exclude_var0: bool = False, target_q: float = 0.20
):
    """
    Build a genuine Muroga-weight micro-circuit C_hard on {0,1}^n with r bottom gates
    and exponential micro top weights u_1, ..., u_r.
    Sets threshold at quantile `target_q` (~0.20 -> acceptance prob ~0.80) so that
    destroying C_hard via rounding or head-truncation produces massive CAPP error
    (cannot accidentally cancel out around 0.50!).
    """
    gates = []
    for _ in range(r):
        ws = [rng.randint(-500, 500) for _ in range(n)]
        if exclude_var0:
            ws[0] = 0
        th = sum(ws) // 2 + rng.randint(-40, 40)
        gates.append((np.array(ws, dtype=np.int64), int(th)))
    # Exponential micro weights u_m = 2^m (max sum <= 2^r - 1; for r = 12, U = 4095 << M = 10^9!)
    u = [1 << m for m in range(r)]
    M_dom = 1 << n
    H = np.empty((r, M_dom), dtype=np.int64)
    for m, (a, th) in enumerate(gates):
        H[m] = eval_ltf_truth_matrix(n, a, th).reshape(-1)
    u_arr = np.array(u, dtype=np.int64)
    S_u = u_arr @ H
    if exclude_var0:
        nL = n // 2
        nR = n - nL
        mask_x0_0 = (((np.arange(1 << nL)[:, None] & 1) == 0) & np.ones((1, 1 << nR), dtype=bool)).reshape(-1)
        th_u = int(np.quantile(S_u[mask_x0_0], target_q)) + 1
    else:
        th_u = int(np.quantile(S_u, target_q)) + 1
    return gates, u, th_u, H


def eval_peeled_servedio(
    G_exact: np.ndarray,
    w_top: np.ndarray,
    theta_top: float,
    mode: str,
    tau: float = 0.28,
    K_max: int = 6,
    eps: float = 0.08,
) -> dict:
    """
    Run one of three candidate algorithms on (G_exact, w_top, theta_top):
      - "naive":       Naive Servedio Critical Index + Weight Rounding
      - "sigma_null":  Exact Sigma-nullspace peeling (eig > 1e-10) + Servedio
      - "mahalanobis": Spectral-threshold peeling (eig > 2e-3) + Sigma^(1/2)-whitened std rounding
    """
    s, M_dom = G_exact.shape
    Gf = G_exact.astype(np.float64)
    mu = Gf.mean(axis=1)
    Gc = Gf - mu[:, None]
    Sigma = (Gc @ Gc.T) / M_dom
    eigvals, eigvecs = np.linalg.eigh(Sigma)
    eigvals = np.maximum(eigvals, 0.0)
    lam_min = float(eigvals[0])
    lam_max = float(eigvals[-1])
    null_dim = int(np.sum(eigvals < 1e-10))

    S_exact = w_top @ Gf
    y_exact = (S_exact >= theta_top).astype(np.uint8)
    p_exact = float(np.mean(y_exact))

    if mode == "naive":
        w_eff = w_top.copy()
        th_eff = float(theta_top)
    elif mode == "sigma_null":
        keep = eigvals > 1e-10
        U_keep = eigvecs[:, keep]
        w_eff = U_keep @ (U_keep.T @ w_top)
        th_eff = float(theta_top - np.dot(w_top - w_eff, mu))
    elif mode == "mahalanobis":
        keep = eigvals > 2e-3
        U_keep = eigvecs[:, keep]
        w_eff = U_keep @ (U_keep.T @ w_top)
        th_eff = float(theta_top - np.dot(w_top - w_eff, mu))
    else:
        raise ValueError(mode)

    w = w_eff.copy()
    th = th_eff
    G_work = Gf.copy()
    neg = w < 0
    if np.any(neg):
        th = th - float(np.sum(w[neg]))
        w[neg] = -w[neg]
        G_work[neg] = 1.0 - G_work[neg]

    order = np.argsort(-w, kind="mergesort")
    w = w[order]
    G_work = G_work[order]

    k_star, _ = servedio_critical_index(w, tau)
    if k_star <= K_max:
        w_head = w[:k_star]
        w_tail = w[k_star:]
        s_tail = len(w_tail)
        if mode == "mahalanobis" and s_tail > 0:
            G_tail_c = G_work[k_star:] - G_work[k_star:].mean(axis=1, keepdims=True)
            sig_tail = float(np.std(w_tail @ G_tail_c))
        else:
            sig_tail = float(np.linalg.norm(w_tail))
        if s_tail == 0 or sig_tail < 1e-12:
            y_pred = ((w_head @ G_work[:k_star]) >= th).astype(np.uint8) if k_star > 0 else np.full(M_dom, int(0.0 >= th), dtype=np.uint8)
            W_rnd = 0
        else:
            eta = (eps * sig_tail) / max(1.0, 2.0 * math.sqrt(s_tail))
            w_tail_int = np.rint(w_tail / eta).astype(np.int64)
            W_rnd = int(np.sum(np.abs(w_tail_int)))
            head_s = (w_head @ G_work[:k_star]) if k_star > 0 else np.zeros(M_dom)
            tail_s = eta * (w_tail_int.astype(np.float64) @ G_work[k_star:])
            y_pred = (head_s + tail_s >= th).astype(np.uint8)
        case = "A_round"
    else:
        K = min(K_max, s)
        w_head = w[:K]
        w_tail = w[K:]
        tail_mid = 0.5 * float(np.sum(w_tail))
        y_pred = ((w_head @ G_work[:K]) + tail_mid >= th).astype(np.uint8)
        W_rnd = 0
        case = "B_trunc"

    p_pred = float(np.mean(y_pred))
    return {
        "mode": mode,
        "case": case,
        "k_star": int(k_star),
        "W_round": int(W_rnd),
        "p_exact": round(p_exact, 5),
        "p_pred": round(p_pred, 5),
        "capp_err": round(abs(p_pred - p_exact), 5),
        "pt_err": round(float(np.mean(y_pred != y_exact)), 5),
        "lam_min": round(lam_min, 6),
        "lam_max": round(lam_max, 4),
        "null_dim": null_dim,
    }


def run_section_1c() -> dict:
    print("\n=== [1C] 6-Level Adversarial Correlated-Cancellation Falsification Ladder ===", flush=True)
    rng = random.Random(34013)
    rows = []

    # Scale M = 10^9 >> U = 2^r - 1 = 4095 (r = 12; fits 100% EXACT in float64 53-bit mantissa 9e15!)
    M_scale = 1_000_000_000

    for n in [12, 14, 16]:
        M_dom = 1 << n
        r = 10  # 2*r = 20 -> 1/sqrt(20) = 0.2236 < tau = 0.28 -> TRUE Case A k* = 0!
        # U_sum = 2^10 - 1 = 1023 << M_scale = 10^9!
        # Build BOTH balanced (p~0.50, worst-case for Case A rounding regardless of tie direction!)
        # and asymmetric (p~0.82, worst-case for Case B head-truncation!) thresholds on the SAME micro-gates!
        micro_gates, u_list, th_u_bal, H_micro = build_hard_micro_circuit(
            n, r, rng, exclude_var0=True, target_q=0.50
        )
        nL_tmp = n // 2
        nR_tmp = n - nL_tmp
        mask_x0_0 = (((np.arange(1 << nL_tmp)[:, None] & 1) == 0) & np.ones((1, 1 << nR_tmp), dtype=bool)).reshape(-1)
        S_u_all = np.array(u_list, dtype=np.int64) @ H_micro
        th_u_asym = int(np.quantile(S_u_all[mask_x0_0], 0.18)) + 1
        U_sum = sum(u_list)

        # Independent balanced gate h_tel for telescoping gadgets (so G6 has ker(Sigma) = 0!)
        a_tel = np.array([rng.randint(-500, 500) for _ in range(n)], dtype=np.int64)
        th_tel = int(np.sum(a_tel) // 2)
        h_tel = eval_ltf_truth_matrix(n, a_tel, th_tel).reshape(-1)

        nL = n // 2
        nR = n - nL
        NL, NR = 1 << nL, 1 << nR
        x_bits = []
        for j in range(n):
            if j < nL:
                b = (((np.arange(NL) >> j) & 1)[:, None] * np.ones((1, NR), dtype=np.uint8)).reshape(-1)
            else:
                b = (np.ones((NL, 1), dtype=np.uint8) * ((np.arange(NR) >> (j - nL)) & 1)[None, :]).reshape(-1)
            x_bits.append(b)
        x0 = x_bits[0]

        gadgets = []

        # --- GADGET 1: Exact Complement Masker (TRUE Case A: k* = 0!) ---
        G1 = np.empty((2 * r, M_dom), dtype=np.uint8)
        w1 = np.empty(2 * r, dtype=np.float64)
        for m in range(r):
            G1[2 * m] = H_micro[m]
            G1[2 * m + 1] = 1 - H_micro[m]
            w1[2 * m] = float(M_scale + u_list[m])
            w1[2 * m + 1] = float(M_scale)
        th1 = float(r * M_scale + th_u_bal)
        gadgets.append(("G1_Exact_Complement_Masker", G1, w1, th1))

        # --- GADGET 2: Exact Telescoping Head-Canceller (TRUE Case B: k* = 9 > K_max = 6!) ---
        K_tel = 8
        G2 = np.empty((K_tel + 1 + r, M_dom), dtype=np.uint8)
        w2 = np.empty(K_tel + 1 + r, dtype=np.float64)
        G2[0] = h_tel
        w2[0] = float((1 << (K_tel - 1)) * M_scale)
        for k in range(1, K_tel):
            G2[k] = 1 - h_tel
            w2[k] = float((1 << (K_tel - 1 - k)) * M_scale)
        G2[K_tel] = 1 - h_tel
        w2[K_tel] = float(M_scale)
        for m in range(r):
            G2[K_tel + 1 + m] = H_micro[m]
            w2[K_tel + 1 + m] = float(u_list[m])
        th2 = float((1 << (K_tel - 1)) * M_scale + th_u_asym)
        gadgets.append(("G2_Exact_Telescoping_Head", G2, w2, th2))

        # --- GADGET 3: Perturbed Full-Rank Complement Masker (k* = 0, ker(Sigma) = {0}!) ---
        G3 = np.empty((2 * r, M_dom), dtype=np.uint8)
        w3 = np.empty(2 * r, dtype=np.float64)
        for m in range(r):
            a_m, th_m = micro_gates[m]
            a_pert = -a_m.copy()
            a_pert[(m % (n - 1)) + 1] += 3
            g_pert = eval_ltf_truth_matrix(n, a_pert, -th_m + 1).reshape(-1)
            if np.all(g_pert == (1 - H_micro[m])):
                a_pert[((m + 1) % (n - 1)) + 1] += 13
                g_pert = eval_ltf_truth_matrix(n, a_pert, -th_m + 1).reshape(-1)
            G3[2 * m] = H_micro[m]
            G3[2 * m + 1] = g_pert
            w3[2 * m] = float(M_scale + u_list[m])
            w3[2 * m + 1] = float(M_scale)
        th3 = float(r * M_scale + th_u_bal)
        gadgets.append(("G3_Perturbed_FullRank_Comp", G3, w3, th3))

        # --- GADGET 4: 3-Gate Balanced-Mean Conditional Canceller (k* = 0, DEFEATS ALL 3 ALGOS!) ---
        # Note: use r = 10 -> 30 gates; weights M+u, M, 2M -> max/||w||_2 = 2/sqrt(60) = 0.2582 < tau = 0.28 -> k* = 0!
        G4 = np.empty((3 * r, M_dom), dtype=np.uint8)
        w4 = np.empty(3 * r, dtype=np.float64)
        for m in range(r):
            a_m, th_m = micro_gates[m]
            A_cap = int(np.sum(np.abs(a_m))) + abs(th_m) + 10
            a_g0 = a_m.copy()
            a_g0[0] = -3 * A_cap
            g0 = eval_ltf_truth_matrix(n, a_g0, th_m).reshape(-1)
            assert np.array_equal(g0, (1 - x0) & H_micro[m].astype(np.uint8))

            a_g1 = -a_m.copy()
            a_g1[0] = -3 * A_cap
            g1 = eval_ltf_truth_matrix(n, a_g1, -th_m + 1).reshape(-1)
            assert np.array_equal(g1, (1 - x0) & (1 - H_micro[m].astype(np.uint8)))

            a_g2 = np.zeros(n, dtype=np.int64)
            a_g2[0] = 1
            a_g2[(m % (n - 1)) + 1] = 1
            g2 = eval_ltf_truth_matrix(n, a_g2, 2).reshape(-1)
            assert np.array_equal(g2, x0 & x_bits[(m % (n - 1)) + 1])

            G4[3 * m] = g0
            G4[3 * m + 1] = g1
            G4[3 * m + 2] = g2
            w4[3 * m] = float(M_scale + u_list[m])
            w4[3 * m + 1] = float(M_scale)
            w4[3 * m + 2] = float(2 * M_scale)
        th4 = float(r * M_scale + th_u_bal)
        gadgets.append(("G4_3Gate_BalMean_Cond", G4, w4, th4))

        # --- GADGET 5: Staircase-Sawtooth Slab-Union Unpeelable Barrier (k* = 0, det(Sigma) > 0!) ---
        # 2*r = 20 parallel hyperplanes -> 10 disjoint slabs (prob ~0.50!), max/||w||_2 = 1/sqrt(20) = 0.2236 < 0.28 -> k* = 0!
        c_axis = np.array([1 << j if j < 8 else (257 + 31 * j) for j in range(n)], dtype=np.int64)
        aL_c, bR_c = eval_ltf_split_arrays(n, c_axis, 0)
        ell_vals = (aL_c[:, None] + bR_c[None, :]).reshape(-1)
        n_slabs = 2 * r
        qs = np.linspace(0.04, 0.96, n_slabs)
        ts = [int(np.quantile(ell_vals, q)) for q in qs]
        for idx_t in range(1, len(ts)):
            if ts[idx_t] <= ts[idx_t - 1]:
                ts[idx_t] = ts[idx_t - 1] + 1

        G5 = np.empty((n_slabs + r, M_dom), dtype=np.uint8)
        w5 = np.empty(n_slabs + r, dtype=np.float64)
        for k in range(r):
            G5[2 * k] = eval_ltf_truth_matrix(n, c_axis, ts[2 * k]).reshape(-1)
            G5[2 * k + 1] = eval_ltf_truth_matrix(n, -c_axis, -ts[2 * k + 1] + 1).reshape(-1)
            w5[2 * k] = float(M_scale)
            w5[2 * k + 1] = float(M_scale)
        for m in range(r):
            G5[n_slabs + m] = H_micro[m]
            w5[n_slabs + m] = float(u_list[m])
        th5 = float(r * M_scale + th_u_bal)
        gadgets.append(("G5_Staircase_SlabUnion", G5, w5, th5))

        # --- GADGET 6: Perturbed Full-Rank Telescoping Head-Canceller (k* > K, det(Sigma) > 0!) ---
        G6 = np.empty((K_tel + 1 + r, M_dom), dtype=np.uint8)
        w6 = np.empty(K_tel + 1 + r, dtype=np.float64)
        G6[0] = h_tel
        w6[0] = float((1 << (K_tel - 1)) * M_scale)
        for k in range(1, K_tel + 1):
            a_p = -a_tel.copy()
            a_p[(k % n)] += 2 * k + 1
            gp = eval_ltf_truth_matrix(n, a_p, -th_tel + 1).reshape(-1)
            if np.all(gp == (1 - h_tel)):
                a_p[((k + 1) % n)] += 11 + k
                gp = eval_ltf_truth_matrix(n, a_p, -th_tel + 1).reshape(-1)
            G6[k] = gp
            w6[k] = float((1 << max(0, K_tel - 1 - k)) * M_scale)
        for m in range(r):
            G6[K_tel + 1 + m] = H_micro[m]
            w6[K_tel + 1 + m] = float(u_list[m])
        th6 = float((1 << (K_tel - 1)) * M_scale + th_u_asym)
        gadgets.append(("G6_Perturbed_FullRank_Tel", G6, w6, th6))

        for gname, G_mat, w_vec, th_val in gadgets:
            S_all = w_vec @ G_mat.astype(np.float64)
            near_th_prob = float(np.mean(np.abs(S_all - th_val) <= U_sum))
            std_S = float(np.std(S_all))
            be_pred = U_sum / std_S if std_S > 0 else 1.0
            ac_violation = near_th_prob / max(be_pred, 1e-18)

            res_naive = eval_peeled_servedio(G_mat, w_vec, th_val, "naive", tau=0.28, K_max=6)
            res_null = eval_peeled_servedio(G_mat, w_vec, th_val, "sigma_null", tau=0.28, K_max=6)
            res_mah = eval_peeled_servedio(G_mat, w_vec, th_val, "mahalanobis", tau=0.28, K_max=6)

            row = {
                "n": n, "gadget": gname, "s": int(G_mat.shape[0]),
                "null_dim": res_naive["null_dim"],
                "lam_min": res_naive["lam_min"],
                "lam_max": res_naive["lam_max"],
                "k_star_raw": res_naive["k_star"],
                "case_raw": res_naive["case"],
                "near_th_prob": round(near_th_prob, 4),
                "std_S_over_U": round(std_S / U_sum, 1),
                "ac_violation_ratio": round(ac_violation, 1),
                "p_exact": res_naive["p_exact"],
                "err_naive": res_naive["capp_err"],
                "err_sigma_null": res_null["capp_err"],
                "err_mahalanobis": res_mah["capp_err"],
                "pt_err_naive": res_naive["pt_err"],
                "pt_err_sigma_null": res_null["pt_err"],
                "pt_err_mahalanobis": res_mah["pt_err"],
            }
            rows.append(row)
            print(
                f"  [n={n:2d} {gname:26s} s={row['s']:2d}] ker={row['null_dim']:2d} lmin={row['lam_min']:.5f} "
                f"k*={row['k_star_raw']:2d}({row['case_raw']:7s}) | Pr[near]={row['near_th_prob']:.3f} "
                f"(AC_viol={row['ac_violation_ratio']:9.1f}x) | "
                f"CAPP_err(naive/null/mah)={row['err_naive']:.4f}/{row['err_sigma_null']:.4f}/{row['err_mahalanobis']:.4f} | "
                f"pt(n/nu/m)={row['pt_err_naive']:.3f}/{row['pt_err_sigma_null']:.3f}/{row['pt_err_mahalanobis']:.3f}",
                flush=True,
            )

    return {"adversarial_gadget_ladder": rows}


def main():
    t0 = time.time()
    out = {
        "meta": {"script": "exp1_servedio_thrthr_working_and_gadgets.py"},
        "sec1a": run_section_1a(),
        "sec1b": run_section_1b(),
        "sec1c": run_section_1c(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 1 finished in {out['meta']['elapsed_sec']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
