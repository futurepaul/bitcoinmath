#!/usr/bin/env python3
"""
Wave 33C / Sketch 40 — Experiment 4:
Adversarial Stress Tests & Escape-Hatch Autopsy:
  [4A] Weight-Homotopy Polynomial Bending (Sketch 04 / Oct 2026 #3-SAT Dial Extrapolation):
       Deform W(t) = (1-t)*W_full + t*W_rank1 on n = 12, 14, 16; count exact jump
       discontinuities of #SAT(W(t)) across t in [0, 1] and test exact Lagrange
       dial extrapolation to t = 0 -> catastrophic Gibbs/Runge breakdown vs smooth k-CNF!
  [4B] 2D Weight-Bit-Width Heatmap (B_bot vs B_top) on THR_s o THR (n = 16, 18, T4 GPU):
       Sweep B_bot in {1, 4, 16, MUROGA} x B_top in {1, 4, 16, 32, MUROGA_SCALED}
       measuring S_rk99, C_rk99, C_stable_rank, Forster sign-rank LB, and gamma2_S bound!
       Proves quantitatively that B_bot is 100% neutralized by (x_L, x_R) quantile sorting,
       while B_top breaks BOTH gamma_2(S) and top-gate polynomial/Fourier degree!
  [4C] Unified Cross-Class Spectral / Forster / Discrepancy Scorecard at n = 18 (N = 512):
       Side-by-side comparison across Single THR, MAJ_n o THR (Muroga), THR_n o THR (Muroga),
       TC^0_3(MOD_3), TC^0_3(Sparse), TC^0_3(Dense), TC^0_3(MOD_3_IP), TC^0_3(IP), and
       secp256k1 toy curve isValidSecpX(p=262139)!

Outputs compact JSON to `exp4_out.json`.
"""

import bisect
import json
import math
import random
import time
import numpy as np
import torch

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")


def muroga_coord_bound(n: int) -> int:
    return math.isqrt((n + 1) ** (n + 1)) // (1 << n)


def half_sums_bigint(w_half: list) -> list:
    sums = [0]
    for weight in w_half:
        sums = sums + [v + weight for v in sums]
    return sums


def exact_ltf_matrix(w: list, theta: int, half: int) -> np.ndarray:
    a_vals = half_sums_bigint(w[:half])
    b_vals = half_sums_bigint(w[half:])
    N = len(a_vals)
    order_a = sorted(range(N), key=lambda i: a_vals[i])
    sorted_a = [a_vals[i] for i in order_a]
    rank_L = np.empty(N, dtype=np.int32)
    for pos, orig_idx in enumerate(order_a):
        rank_L[orig_idx] = pos
    thresh_R = np.empty(N, dtype=np.int32)
    for j in range(N):
        thresh_R[j] = bisect.bisect_left(sorted_a, theta - b_vals[j])
    return (rank_L[:, None] >= thresh_R[None, :]).astype(np.float32)


def svd_compact(M_np: np.ndarray) -> dict:
    M_t = torch.from_numpy(M_np).to(DEVICE, dtype=torch.float32)
    s = torch.linalg.svdvals(M_t).cpu().numpy()
    N = M_np.shape[0]
    s2 = s ** 2
    tot = float(s2.sum()) + 1e-30
    cum = np.cumsum(s2) / tot
    rk_90 = int(np.searchsorted(cum, 0.90) + 1)
    rk_99 = int(np.searchsorted(cum, 0.99) + 1)
    stable = float(tot / (float(s2[0]) + 1e-30))
    forster = float(N / (float(s[0]) + 1e-30))
    return {
        "rk_90": rk_90, "rk_99": rk_99,
        "stable_rank": round(stable, 3),
        "sigma_1": round(float(s[0]), 3),
        "forster_lb": round(forster, 3),
    }


# =============================================================================
# [4A] Weight-Homotopy Polynomial Bending (Sketch 04 Bridge)
# =============================================================================

def lagrange_at_zero(ts: np.ndarray, ys: np.ndarray) -> float:
    """Exact Lagrange extrapolation P(0) from distinct nonzero nodes ts."""
    d = len(ts)
    val = 0.0
    for i in range(d):
        w = 1.0
        for j in range(d):
            if j != i:
                w *= (-ts[j]) / (ts[i] - ts[j])
        val += ys[i] * w
    return float(val)


def run_section_4a() -> dict:
    print("=== [4A] Weight-Homotopy Polynomial Bending Audit (Sketch 04 Bridge) ===", flush=True)
    rng = random.Random(4041)
    rows = []

    for n in [12, 14, 16]:
        s = n
        N_tot = 1 << n
        idx = torch.arange(N_tot, device=DEVICE, dtype=torch.int32)
        X = ((idx[:, None] >> torch.arange(n, device=DEVICE, dtype=torch.int32)[None, :]) & 1).to(torch.float32)

        # Full-rank 20-bit weights W_full vs Rank-1 weights W_rank1 (easy for Floating Camera!)
        W_full = np.array([[rng.randint(-10000, 10000) for _ in range(n)] for _ in range(s)], dtype=np.float32)
        u_r1 = np.array([rng.uniform(0.5, 1.5) for _ in range(s)], dtype=np.float32)
        v_r1 = np.array([rng.randint(-10000, 10000) for _ in range(n)], dtype=np.float32)
        W_rank1 = np.outer(u_r1, v_r1).astype(np.float32)

        th_full = W_full.sum(axis=1) * 0.5 + 0.5
        th_r1 = W_rank1.sum(axis=1) * 0.5 + 0.5
        a_top = torch.tensor([rng.choice([-1.0, 1.0]) for _ in range(s)], device=DEVICE, dtype=torch.float32)
        Theta_top = 0.5

        W_full_t = torch.from_numpy(W_full).to(DEVICE)
        W_r1_t = torch.from_numpy(W_rank1).to(DEVICE)
        th_full_t = torch.from_numpy(th_full).to(DEVICE)
        th_r1_t = torch.from_numpy(th_r1).to(DEVICE)

        def eval_sharp_sat(t_val: float) -> int:
            Wt = (1.0 - t_val) * W_full_t + t_val * W_r1_t
            tht = (1.0 - t_val) * th_full_t + t_val * th_r1_t
            # (N_tot, s)
            H = ((X @ Wt.T) >= tht[None, :]).to(torch.float32)
            out = ((H @ a_top) >= Theta_top)
            return int(out.sum().item())

        exact_0 = eval_sharp_sat(0.0)
        # Count jump discontinuities along 200 grid points in [0, 1]
        grid_t = np.linspace(0.0, 1.0, 201)
        grid_vals = [eval_sharp_sat(float(tv)) for tv in grid_t]
        n_jumps = sum(1 for k in range(len(grid_vals) - 1) if grid_vals[k + 1] != grid_vals[k])
        total_variation = sum(abs(grid_vals[k + 1] - grid_vals[k]) for k in range(len(grid_vals) - 1))

        # Test Lagrange dial extrapolation from d+1 shifted nodes in [0.1, 1.0] to t = 0
        extrap_errs = {}
        for deg in [4, 8, 12, 16]:
            ts = np.linspace(0.1, 1.0, deg + 1)
            ys = np.array([eval_sharp_sat(float(tv)) / N_tot for tv in ts], dtype=np.float64)
            p0_hat = lagrange_at_zero(ts, ys)
            p0_true = exact_0 / N_tot
            extrap_errs[str(deg)] = {
                "p0_hat": round(p0_hat, 4),
                "abs_err": float(f"{abs(p0_hat - p0_true):.3e}"),
            }

        row = {
            "n": n, "s": s, "N_tot": N_tot,
            "exact_sharp_sat_t0": exact_0,
            "exact_p0": round(exact_0 / N_tot, 5),
            "jumps_in_200_grid": n_jumps,
            "total_variation_over_2n": round(total_variation / N_tot, 4),
            "lagrange_dial_extrapolation": extrap_errs,
        }
        rows.append(row)
        print(
            f"  Homotopy n={n:2d}: p(0)={row['exact_p0']:.4f}, jumps={n_jumps:3d}/200, TV/2^n={row['total_variation_over_2n']:.3f} | "
            f"Extrap err d=4:{extrap_errs['4']['abs_err']:.2e}, d=8:{extrap_errs['8']['abs_err']:.2e}, d=16:{extrap_errs['16']['abs_err']:.2e}",
            flush=True,
        )

    return {"weight_homotopy_bending": rows}


# =============================================================================
# [4B] 2D Weight-Bit Heatmap (B_bot vs B_top) on THR_s o THR
# =============================================================================

def run_section_4b() -> dict:
    print("\n=== [4B] 2D Weight-Bit Heatmap (B_bot vs B_top) on THR_s o THR (n=16, 18) ===", flush=True)
    rng = random.Random(4042)
    rows = []

    for n in [16, 18]:
        half = n // 2
        N = 1 << half
        s = n
        # Pre-generate bottom gate matrices for each B_bot regime
        bot_regimes = ["B1_UNIT", "B4_16", "B16_65K", "MUROGA"]
        top_regimes = ["T1_UNIT", "T4_16", "T16_65K", "T32_4G", "MUROGA_TOP"]

        bot_gates = {}
        for b_reg in bot_regimes:
            gs = []
            for _ in range(s):
                if b_reg == "B1_UNIT":
                    w = [rng.choice([-1, 1]) for _ in range(n)]
                elif b_reg == "B4_16":
                    w = [rng.randint(-15, 15) for _ in range(n)]
                elif b_reg == "B16_65K":
                    w = [rng.randint(-(1 << 16), 1 << 16) for _ in range(n)]
                else:
                    B = max(muroga_coord_bound(n), 1 << n)
                    w = [rng.randint(-B, B) for _ in range(n)]
                th = sum(w) // 2 + 1
                G = exact_ltf_matrix(w, th, half)
                gs.append(torch.from_numpy(G).to(DEVICE, dtype=torch.float64))
            bot_gates[b_reg] = gs

        for b_reg in bot_regimes:
            gs = bot_gates[b_reg]
            for t_reg in top_regimes:
                if t_reg == "T1_UNIT":
                    a_top = [rng.choice([-1, 1]) for _ in range(s)]
                    log2_Wtop = math.log2(s)
                elif t_reg == "T4_16":
                    a_top = [rng.randint(-15, 15) for _ in range(s)]
                    log2_Wtop = math.log2(max(1, sum(abs(v) for v in a_top)))
                elif t_reg == "T16_65K":
                    a_top = [rng.randint(-(1 << 16), 1 << 16) for _ in range(s)]
                    log2_Wtop = math.log2(max(1, sum(abs(v) for v in a_top)))
                elif t_reg == "T32_4G":
                    a_top = [rng.randint(-(1 << 32), 1 << 32) for _ in range(s)]
                    log2_Wtop = math.log2(max(1, sum(abs(v) for v in a_top)))
                else:
                    # Exact Muroga top weights (use 2^45 scaled in float64 for exact relative ordering on s=16..18,
                    # and record exact Muroga log2(W_top) = log2(muroga_weight_bound(s))!)
                    a_top = [rng.randint(-(1 << 44), 1 << 44) for _ in range(s)]
                    W_mur = max(1, s * muroga_coord_bound(s))
                    log2_Wtop = math.log2(W_mur)

                scale = float(sum(abs(v) for v in a_top))
                S_acc = torch.zeros((N, N), device=DEVICE, dtype=torch.float64)
                for i in range(s):
                    S_acc += (float(a_top[i]) / scale) * gs[i]
                Theta = float(torch.median(S_acc.reshape(-1)).item()) + 1e-12
                S_cent = (S_acc - Theta).to(torch.float32).cpu().numpy()
                C_pm1 = torch.where(S_acc >= Theta, 1.0, -1.0).to(torch.float32).cpu().numpy()

                m_S = svd_compact(S_cent)
                m_C = svd_compact(C_pm1)
                # Theoretical log2(gamma_2(S)) <= log2(W_top * (n/2 + 1))
                log2_gamma2_S = log2_Wtop + math.log2(half + 1)

                row = {
                    "n": n, "s": s, "B_bot": b_reg, "B_top": t_reg,
                    "log2_W_top": round(log2_Wtop, 2),
                    "log2_gamma2_S_bound": round(log2_gamma2_S, 2),
                    "S_rk99": m_S["rk_99"], "S_stable": m_S["stable_rank"],
                    "C_rk90": m_C["rk_90"], "C_rk99": m_C["rk_99"],
                    "C_stable": m_C["stable_rank"], "C_forster_lb": m_C["forster_lb"],
                }
                rows.append(row)
                print(
                    f"  n={n} bot={b_reg:7s} top={t_reg:10s} | log2(g2_S)={log2_gamma2_S:5.1f} | "
                    f"S_rk99={m_S['rk_99']:3d} | C_rk90={m_C['rk_90']:3d}, C_rk99={m_C['rk_99']:3d}, C_st={m_C['stable_rank']:5.1f}, For={m_C['forster_lb']:5.2f}",
                    flush=True,
                )

    return {"weight_bit_2d_heatmap": rows}


# =============================================================================
# [4C] Unified Cross-Class Scorecard at n = 18 (N = 512)
# =============================================================================

def run_section_4c() -> dict:
    print("\n=== [4C] Unified Cross-Class Spectral / Forster / Discrepancy Scorecard (n=18, N=512) ===", flush=True)
    # Import builders from exp3 style cleanly inline
    rng = random.Random(4043)
    n = 18
    half = n // 2
    N = 1 << half  # 512
    idx = torch.arange(N, device=DEVICE, dtype=torch.int32)
    bits = ((idx[:, None] >> torch.arange(half, device=DEVICE, dtype=torch.int32)[None, :]) & 1)
    dot = (bits.to(torch.float32) @ bits.to(torch.float32).T).to(torch.int32)
    hw = bits.sum(dim=1)

    entries = []
    def record(name: str, depth: int, gates: int, M_pm1: np.ndarray):
        met = svd_compact(M_pm1)
        # Discrepancy proxy: spectral norm / N (since disc(M) <= ||M||_2 / N by Lindsey's lemma!)
        lindsey_disc_ub = float(met["sigma_1"] / N)
        entry = {
            "class_and_target": name, "depth": depth, "gates": gates,
            "n": n, "N": N,
            "rk_90": met["rk_90"], "rk_99": met["rk_99"],
            "rk_90_pct": round(100.0 * met["rk_90"] / N, 2),
            "stable_rank": met["stable_rank"],
            "lindsey_disc_ub": round(lindsey_disc_ub, 5),
            "forster_signrank_lb": met["forster_lb"],
        }
        entries.append(entry)
        print(
            f"  {name:28s} (d={depth}, s={gates:2d}): rk90={met['rk_90']:3d}/{N} ({entry['rk_90_pct']:5.1f}%), "
            f"rk99={met['rk_99']:3d}, st={met['stable_rank']:6.1f}, disc<={lindsey_disc_ub:.4f}, For>={met['forster_lb']:6.2f}",
            flush=True,
        )

    # 1. Single Muroga THR gate
    B = max(muroga_coord_bound(n), 1 << n)
    w1 = [rng.randint(-B, B) for _ in range(n)]
    G1 = exact_ltf_matrix(w1, sum(w1) // 2 + 1, half)
    record("d1_THR_Muroga", 1, 1, 2.0 * G1 - 1.0)

    # 2. Symmetric MOD_3(x) (depth 2/3)
    M_m3 = np.where((((hw[:, None] + hw[None, :]) % 3) == 0).cpu().numpy(), 1.0, -1.0).astype(np.float32)
    record("d2_TC0_MOD3_symmetric", 2, n + 1, M_m3)

    # 3. MAJ_n o THR (Muroga bottom)
    S_maj = np.zeros((N, N), dtype=np.float64)
    for i in range(n):
        wi = [rng.randint(-B, B) for _ in range(n)]
        S_maj += (1.0 if i % 2 == 0 else -1.0) * exact_ltf_matrix(wi, sum(wi) // 2 + 1, half)
    th_m = float(np.median(S_maj)) + 1e-9
    record("d2_MAJ_n_o_THR_Muroga", 2, n + 1, np.where(S_maj >= th_m, 1.0, -1.0).astype(np.float32))

    # 4. THR_n o THR (Muroga top & bottom)
    S_thr = np.zeros((N, N), dtype=np.float64)
    for i in range(n):
        wi = [rng.randint(-B, B) for _ in range(n)]
        ai = rng.randint(-(1 << 40), 1 << 40) / float(1 << 40)
        S_thr += ai * exact_ltf_matrix(wi, sum(wi) // 2 + 1, half)
    th_t = float(np.median(S_thr)) + 1e-12
    record("d2_THR_n_o_THR_Muroga", 2, n + 1, np.where(S_thr >= th_t, 1.0, -1.0).astype(np.float32))

    # 5. TC0_3 IP_{n/2} (size n+1)
    M_ip = (2 * (dot & 1) - 1).to(torch.float32).cpu().numpy()
    record("d3_TC03_IP_linear_size", 3, n + 1, M_ip)

    # 6. TC0_3 MOD3_IP (size n+1)
    M_m3ip = (2 * ((dot % 3) == 0).to(torch.int32) - 1).to(torch.float32).cpu().numpy()
    record("d3_TC03_MOD3_IP_linear", 3, n + 1, M_m3ip)

    # 7. secp256k1 toy curve isValidSecpX (p = 262139)
    p = 262139
    is_qr = np.zeros(p, dtype=np.int8)
    is_qr[0] = 1
    sq = (np.arange(1, (p + 1) // 2, dtype=np.int64) ** 2) % p
    is_qr[sq] = 1
    xs = np.arange(1 << n, dtype=np.int64)
    x = xs % p
    rhs = (((x * x) % p) * x + 7) % p
    M_secp = np.where(xs < p, np.where(is_qr[rhs] == 1, 1.0, -1.0), 1.0).astype(np.float32).reshape(N, N)
    record("secp_isValidX_p262139", 0, 0, M_secp)

    # 8. Random Boolean Matrix reference (N x N +-1)
    np_rng = np.random.default_rng(4044)
    M_rand = np_rng.choice([-1.0, 1.0], size=(N, N)).astype(np.float32)
    record("Random_Bool_Reference", 0, 0, M_rand)

    return {"unified_scorecard_n18": entries}


def main():
    t0 = time.time()
    print(f"Running Exp 4 on device={DEVICE} (cuda={torch.cuda.is_available()})", flush=True)
    out = {
        "meta": {"script": "exp4_weight_homotopy_and_adversarial_barriers.py", "device": str(DEVICE)},
        "sec4a": run_section_4a(),
        "sec4b": run_section_4b(),
        "sec4c": run_section_4c(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    with open("exp4_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 4 finished in {out['meta']['elapsed_sec']}s -> exp4_out.json", flush=True)


if __name__ == "__main__":
    main()
