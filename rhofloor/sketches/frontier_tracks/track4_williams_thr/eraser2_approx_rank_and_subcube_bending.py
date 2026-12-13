#!/usr/bin/env python3
"""
Eraser Test 2 (Track 4 — Williams's Non-Natural #SAT / CAPP Route for THR o THR):
  2A. Exact Rank vs. L2-Approx Rank (rk90, rk99) vs. Sign-Accuracy Rank (rk_acc75, rk_acc90 for Gap-UNSAT!)
      comparing naive random THR o THR (which leaks degree-1 correlation!) against genuinely nasty
      ZERO-LINEAR-CORRELATION exponential-weight THR o THR circuits:
        - SLAB_EXP_MAJ  (MAJ of m=n symmetric exponential slabs = depth-2 MAJ_{2n} o Exp-LTF)
        - SLAB_EXP_THR2 (exponential-top THR of m=n symmetric exponential slabs = depth-2 THR_{2n} o Exp-LTF)
        - CRYPTO_MAJ11_LWE (MAJ of 11 independent Regev mod-p comparisons = depth-2 MAJ o Exp-LTF)
        - G5_BALANCED   (50/50 balanced full-rank Sigma, k*=0 correlated slab-cancellation THR o THR)
      at n=16 (N=256) and n=18 (N=512).
  2B. Smooth-Step / Temperature-Bending Homotopy: tanh(beta * S / std) rank vs. CAPP/sign accuracy.
  2C. Subcube Variable-Fixing (k=0,2,4,6 random vs. greedy high-influence) at n=16.

Strictly single-threaded, deterministic, fast (< 15s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import time
import math
import numpy as np


def make_cube(m: int) -> np.ndarray:
    idx = np.arange(1 << m, dtype=np.int64)[:, None]
    return (idx >> np.arange(m, dtype=np.int64)) & 1


def eval_thr2(W_bot, th_bot, w_top, th_top, X_L, X_R):
    s, n = W_bot.shape
    h = n // 2
    N = X_L.shape[0]
    S = np.zeros((N, N), dtype=np.int64)
    for i in range(s):
        a = X_L @ W_bot[i, :h]
        b = X_R @ W_bot[i, h:]
        gi = (a[:, None] + b[None, :] >= th_bot[i]).astype(np.int64)
        S += w_top[i] * gi
    S -= th_top
    return (S >= 0).astype(np.int8), S


def build_slab_thr2(n: int, m_slabs: int, exp_top: bool, seed: int):
    """
    Build a depth-2 THR_{2*m_slabs} o Exp-LTF circuit of m_slabs independent symmetric slabs:
        slab_j(x) = 1[w_j.x >= q_lo] - 1[w_j.x >= q_hi]  in {0, 1}
    centered around the median of w_j.x (covering the middle 50% -> ZERO degree-1 linear correlation!).
    """
    rng = np.random.default_rng(seed)
    h = n // 2
    X_L = make_cube(h)
    X_R = make_cube(h)
    Wb_list, tb_list, wt_list = [], [], []
    if exp_top:
        # Spread exponential top weights across 38 bits (positive)
        a_slabs = rng.integers(1, 1 << 38, size=m_slabs, dtype=np.int64)
    else:
        a_slabs = np.ones(m_slabs, dtype=np.int64)

    S_acc = np.zeros((1 << h, 1 << h), dtype=np.int64)
    for j in range(m_slabs):
        wj = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
        vals = (X_L @ wj[:h])[:, None] + (X_R @ wj[h:])[None, :]
        q25, q75 = np.percentile(vals, [25.0, 75.0])
        t_lo = int(q25)
        t_hi = int(q75)
        g_lo = (vals >= t_lo).astype(np.int64)
        g_hi = (vals >= t_hi).astype(np.int64)
        # slab = g_lo - g_hi in {0, 1}, balanced ~50%
        Wb_list.append(wj); tb_list.append(t_lo); wt_list.append(int(a_slabs[j]))
        Wb_list.append(wj); tb_list.append(t_hi); wt_list.append(-int(a_slabs[j]))
        S_acc += int(a_slabs[j]) * (g_lo - g_hi)

    Wb = np.array(Wb_list, dtype=np.int64)
    tb = np.array(tb_list, dtype=np.int64)
    wt = np.array(wt_list, dtype=np.int64)
    # Exact median threshold -> 50/50 balanced output!
    tt = int(np.median(S_acc))
    G, S = eval_thr2(Wb, tb, wt, tt, X_L, X_R)
    return G, S, (Wb, tb, wt, tt)


def build_g5_balanced(n: int, r: int, seed: int):
    """
    Balanced (~50/50) adversarial G5:
      - Macro staircase takes -M on ~25%, 0 on ~50% (spread over r disjoint slabs!), +M on ~25%
      - Micro layer: r independent symmetric exponential slabs (ZERO linear correlation!) at scales 10^5..10^2
      - Total gates: 4r macro + 2r micro = 6r (still depth-2 THR o THR, exact 50/50!)
    """
    rng = np.random.default_rng(seed)
    h = n // 2
    X_L = make_cube(h)
    X_R = make_cube(h)
    c = rng.integers(1, 1 << 24, size=n, dtype=np.int64)
    vals = (X_L @ c[:h])[:, None] + (X_R @ c[h:])[None, :]
    flat = np.sort(vals.ravel())
    # Split [0, 1] into 4r intervals: pattern (+1, 0, -1, 0) repeated r times!
    # Every interval is a pair of LTFs along c.x: +M on +1 bands, -M on -1 bands, 0 on the 2r zero slabs!
    qs = np.linspace(0.0, 1.0, 4 * r + 1)
    ts = [int(flat[min(len(flat) - 1, int(q * (len(flat) - 1)))]) for q in qs]
    Wb_list, tb_list, wt_list = [], [], []
    M = 10**9
    for idx in range(4 * r):
        phase = idx % 4
        if phase == 0:  # +M band [ts[idx], ts[idx+1])
            Wb_list.append(c.copy()); tb_list.append(ts[idx]); wt_list.append(M)
            Wb_list.append(c.copy()); tb_list.append(ts[idx + 1]); wt_list.append(-M)
        elif phase == 2:  # -M band [ts[idx], ts[idx+1])
            Wb_list.append(c.copy()); tb_list.append(ts[idx]); wt_list.append(-M)
            Wb_list.append(c.copy()); tb_list.append(ts[idx + 1]); wt_list.append(M)

    # Micro symmetric slabs (multi-scale, zero linear correlation)
    scales = [10**6, 10**4, 10**2, 10]
    micro_sum = np.zeros_like(vals, dtype=np.int64)
    for m in range(r):
        wm = rng.integers(-(1 << 34), (1 << 34), size=n, dtype=np.int64)
        vm = (X_L @ wm[:h])[:, None] + (X_R @ wm[h:])[None, :]
        q25, q75 = np.percentile(vm, [25.0, 75.0])
        am = int(rng.integers(scales[m % len(scales)], 3 * scales[m % len(scales)]))
        Wb_list.append(wm); tb_list.append(int(q25)); wt_list.append(am)
        Wb_list.append(wm); tb_list.append(int(q75)); wt_list.append(-am)
        micro_sum += am * ((vm >= int(q25)).astype(np.int64) - (vm >= int(q75)).astype(np.int64))

    Wb = np.array(Wb_list, dtype=np.int64)
    tb = np.array(tb_list, dtype=np.int64)
    wt = np.array(wt_list, dtype=np.int64)
    tt = int(np.median(micro_sum))
    G, S = eval_thr2(Wb, tb, wt, tt, X_L, X_R)
    return G, S, (Wb, tb, wt, tt)


def build_circuits(n: int, seed_base: int = 1000):
    h = n // 2
    X_L = make_cube(h)
    X_R = make_cube(h)
    N = 1 << h
    circuits = {}

    # 1. Single exponential LTF (40-bit)
    rng = np.random.default_rng(seed_base + 1)
    w1 = rng.integers(-(1 << 40), (1 << 40), size=n, dtype=np.int64)
    th1 = int(np.sum(w1) // 2)
    S1 = (X_L @ w1[:h])[:, None] + (X_R @ w1[h:])[None, :] - th1
    G1 = (S1 >= 0).astype(np.int8)
    circuits["1. SINGLE_EXP_LTF (1 gate, 40b)"] = (G1, S1, None)

    # 2. Single Crypto LWE mod-p comparison (MAJ_{2R} o Exp-LTF)
    rng = np.random.default_rng(seed_base + 2)
    p = 1073741789
    wl = rng.integers(1, p, size=n, dtype=np.int64)
    rem = (((X_L @ wl[:h]) % p)[:, None] + ((X_R @ wl[h:]) % p)[None, :]) % p
    Gl = (rem >= (p // 2)).astype(np.int8)
    circuits["2. CRYPTO_LWE_1 (1 mod-p = MAJ o ExpLTF)"] = (Gl, rem - (p // 2), None)

    # 3. Naive random THR_s o Exp-LTF (shows degree-1 monotone leakage!)
    rng = np.random.default_rng(seed_base + 3)
    s_rand = int(1.5 * n)
    Wbr = rng.integers(-(1 << 38), (1 << 38), size=(s_rand, n), dtype=np.int64)
    tbr = np.sum(Wbr, axis=1) // 2
    wtr = rng.integers(-(1 << 38), (1 << 38), size=s_rand, dtype=np.int64)
    ttr = int(np.sum(wtr) // 2)
    Gr, Sr = eval_thr2(Wbr, tbr, wtr, ttr, X_L, X_R)
    circuits[f"3. RAND_EXP_THR2 (naive random, s={s_rand})"] = (Gr, Sr, (Wbr, tbr, wtr, ttr))

    # 4. ZERO-LINEAR-CORRELATION: SLAB_EXP_MAJ (MAJ_{2n} o Exp-LTF, m=n symmetric slabs!)
    Gs_m, Ss_m, ps_m = build_slab_thr2(n, m_slabs=n, exp_top=False, seed=seed_base + 4)
    circuits[f"4. SLAB_EXP_MAJ (0-lin, MAJ_{2*n} o ExpLTF)"] = (Gs_m, Ss_m, ps_m)

    # 5. ZERO-LINEAR-CORRELATION: SLAB_EXP_THR2 (exp-top THR_{2n} o Exp-LTF, m=n symmetric slabs!)
    Gs_t, Ss_t, ps_t = build_slab_thr2(n, m_slabs=n, exp_top=True, seed=seed_base + 5)
    circuits[f"5. SLAB_EXP_THR2 (0-lin, THR_{2*n} o ExpLTF)"] = (Gs_t, Ss_t, ps_t)

    # 6. HIGH-RANK CRYPTO: MAJ of 11 independent LWE mod-p comparisons (EXACT depth-2 MAJ o Exp-LTF!)
    rng = np.random.default_rng(seed_base + 6)
    m_lwe = 11
    acc_lwe = np.zeros((N, N), dtype=np.int64)
    tot_g = 0
    for j in range(m_lwe):
        wj = rng.integers(1, p, size=n, dtype=np.int64)
        remj = (((X_L @ wj[:h]) % p)[:, None] + ((X_R @ wj[h:]) % p)[None, :]) % p
        acc_lwe += (remj >= (p // 2)).astype(np.int64)
        tot_g += 2 * int(np.sum(wj) // p + 1)
    S_l11 = acc_lwe - (m_lwe // 2 + 1)
    G_l11 = (S_l11 >= 0).astype(np.int8)
    circuits[f"6. CRYPTO_MAJ11_LWE (MAJ_{tot_g} o ExpLTF)"] = (G_l11, S_l11, None)

    # 7. BALANCED G5 (50/50 full-rank Sigma, k*=0, macro ±M/0 + micro symmetric slabs)
    Gg5, Sg5, pg5 = build_g5_balanced(n, r=4, seed=seed_base + 7)
    circuits["7. G5_BALANCED (50/50, 0-lin micro slabs)"] = (Gg5, Sg5, pg5)

    # 8. Control: Depth-3 TC0_3 IP_{n/2} (size n+1, Sylvester Hadamard)
    ip = (X_L @ X_R.T) & 1
    circuits[f"8. [CTRL] TC0_3 IP_{h} (size {n+1}, depth 3)"] = (ip.astype(np.int8), ip.astype(np.int64), None)

    return circuits, X_L, X_R


def analyze_svd_and_sign_ranks(G_01: np.ndarray, n: int):
    M = np.where(G_01 == 1, 1.0, -1.0)
    U, sv, Vt = np.linalg.svd(M, full_matrices=False)
    total = float(np.sum(sv * sv))
    cum = np.cumsum(sv * sv) / total
    rk_ex = int(np.sum(sv > 1e-9 * sv[0]))
    rk90 = int(np.searchsorted(cum, 0.90) + 1)
    rk99 = int(np.searchsorted(cum, 0.99) + 1)
    N = M.shape[0]

    def acc_at_r(r: int) -> float:
        approx = (U[:, :r] * sv[:r]) @ Vt[:r, :]
        return float(np.mean((approx >= 0.0) == (M > 0.0)))

    A = np.zeros_like(M)
    rk_acc75 = N
    rk_acc90 = N
    found75 = False
    found90 = False
    step_sizes = [1] * min(32, N)
    pos = len(step_sizes)
    while pos < N:
        st = 2 if pos < 80 else (4 if pos < 160 else 8)
        st = min(st, N - pos)
        step_sizes.append(st)
        pos += st

    r_cur = 0
    for st in step_sizes:
        r_next = r_cur + st
        A += (U[:, r_cur:r_next] * sv[r_cur:r_next]) @ Vt[r_cur:r_next, :]
        acc = float(np.mean((A >= 0.0) == (M > 0.0)))
        if (not found75) and acc >= 0.75:
            rk_acc75 = r_next
            if st > 1:
                for rr in range(r_cur + 1, r_next):
                    if acc_at_r(rr) >= 0.75:
                        rk_acc75 = rr
                        break
            found75 = True
        if (not found90) and acc >= 0.90:
            rk_acc90 = r_next
            if st > 1:
                for rr in range(r_cur + 1, r_next):
                    if acc_at_r(rr) >= 0.90:
                        rk_acc90 = rr
                        break
            found90 = True
        r_cur = r_next
        if found75 and found90:
            break

    return {
        "p1": float(np.mean(G_01)),
        "rk_ex": rk_ex,
        "rk90": rk90,
        "rk99": rk99,
        "rk_acc75": rk_acc75,
        "rk_acc90": rk_acc90,
        "rho90": math.log2(max(rk90, 1)) / n,
        "rho_acc75": math.log2(max(rk_acc75, 1)) / n,
        "rho_acc90": math.log2(max(rk_acc90, 1)) / n,
    }


def eval_subcube(Wb, tb, wt, tt, fixed_idx, fixed_vals):
    s, n = Wb.shape
    mask = np.ones(n, dtype=bool)
    mask[fixed_idx] = False
    live_idx = np.where(mask)[0]
    n_live = len(live_idx)
    fixed_contrib = Wb[:, fixed_idx] @ fixed_vals
    Wb_new = Wb[:, live_idx]
    tb_new = tb - fixed_contrib
    h_new = n_live // 2
    X_L = make_cube(h_new)
    X_R = make_cube(h_new)
    G, S = eval_thr2(Wb_new, tb_new, wt, tt, X_L, X_R)
    return G, S, n_live


def main():
    t0 = time.time()
    print("=" * 106)
    print("ERASER TEST 2: EXACT vs. L2 vs. SIGN-ACCURACY RANK (NAIVE vs. 0-LINEAR-CORRELATION THR o THR)")
    print("=" * 106)

    for n in [16, 18]:
        N = 1 << (n // 2)
        print(f"\n--- [2A] Half-by-Half Split Rank Spectrum at n={n} (N={N}x{N} = {N*N:,} inputs) ---")
        print(f"    Nov-2026 FMM Ceiling (omega=9/4, alpha=1/2): rho < 0.2500 (r < {2**(0.25*n):.1f})")
        hdr = (f"  {'Circuit Family':44s} | {'p1':>5s} | {'rk_ex':>5s} | {'rk90':>4s} | "
               f"{'acc75':>5s} | {'acc90':>5s} | {'rho75':>6s} | {'rho90s':>6s} | {'<0.25?'}")
        print(hdr)
        print("  " + "-" * (len(hdr) - 2))
        circuits, _, _ = build_circuits(n, seed_base=1000 + 100 * n)
        for name, (G, _, _) in circuits.items():
            res = analyze_svd_and_sign_ranks(G, n)
            tag = "YES" if res["rho_acc75"] < 0.25 else "NO!"
            print(f"  {name:44s} | {res['p1']:5.3f} | {res['rk_ex']:5d} | {res['rk90']:4d} | "
                  f"{res['rk_acc75']:5d} | {res['rk_acc90']:5d} | {res['rho_acc75']:6.4f} | "
                  f"{res['rho_acc90']:6.4f} | {tag}")

    # ------------------------------------------------------------------
    # PART 2B: Smooth-Step Temperature Bending on the HARD 0-Linear-Corr Circuits (n=16)
    # ------------------------------------------------------------------
    print("\n--- [2B] Smooth-Step Temperature Bending: M_beta = tanh(beta * S / std(S)) at n=16 (N=256) ---")
    circuits16, _, _ = build_circuits(16, seed_base=2600)
    betas = [0.25, 0.5, 1.0, 2.0, 5.0, 20.0, 200.0]
    for key in [
        "4. SLAB_EXP_MAJ (0-lin, MAJ_32 o ExpLTF)",
        "5. SLAB_EXP_THR2 (0-lin, THR_32 o ExpLTF)",
        "7. G5_BALANCED (50/50, 0-lin micro slabs)",
    ]:
        G, S, _ = circuits16[key]
        M_true = np.where(G == 1, 1.0, -1.0)
        mean_true = float(np.mean(M_true))
        S_f = S.astype(np.float64)
        sc = float(np.std(S_f))
        print(f"\n  Target: {key} (p1={np.mean(G):.4f}, std(S)={sc:.2e})")
        print(f"    {'beta':>6s} | {'rk90':>4s} | {'rho90':>6s} | {'CAPP_err':>8s} | {'rk_t_acc75':>10s} | {'rho_t75':>7s}")
        for beta in betas:
            Mb = np.tanh(beta * (S_f + 0.5) / sc)
            U, s_v, Vt = np.linalg.svd(Mb, full_matrices=False)
            cum = np.cumsum(s_v * s_v) / np.sum(s_v * s_v)
            rk90 = int(np.searchsorted(cum, 0.90) + 1)
            rho90 = math.log2(max(rk90, 1)) / 16.0
            capp_err = abs(float(np.mean(Mb)) - mean_true) / 2.0
            A = np.zeros_like(Mb)
            rk_t75 = 256
            for r in range(1, 257):
                A += np.outer(U[:, r - 1] * s_v[r - 1], Vt[r - 1, :])
                if float(np.mean((A >= 0.0) == (M_true > 0.0))) >= 0.75:
                    rk_t75 = r
                    break
            rho_t75 = math.log2(max(rk_t75, 1)) / 16.0
            print(f"    {beta:6.2f} | {rk90:4d} | {rho90:6.4f} | {capp_err:8.4f} | {rk_t75:10d} | {rho_t75:7.4f}")

    # ------------------------------------------------------------------
    # PART 2C: Subcube Variable-Fixing on the HARD 0-Linear-Corr Circuits (n=16)
    # ------------------------------------------------------------------
    print("\n--- [2C] Subcube Variable-Fixing at n=16 (k=0,2,4,6 random vs. greedy) ---")
    rng_fix = np.random.default_rng(777)
    for key in [
        "4. SLAB_EXP_MAJ (0-lin, MAJ_32 o ExpLTF)",
        "5. SLAB_EXP_THR2 (0-lin, THR_32 o ExpLTF)",
        "7. G5_BALANCED (50/50, 0-lin micro slabs)",
    ]:
        _, _, params = circuits16[key]
        Wb, tb, wt, tt = params
        row_norm = np.sum(np.abs(Wb.astype(np.float64)), axis=1, keepdims=True)
        w_abs = np.abs(wt.astype(np.float64))[:, None]
        imp = np.sum((np.abs(Wb.astype(np.float64)) / np.maximum(row_norm, 1.0)) * w_abs, axis=0)
        greedy_order = np.argsort(-imp)
        print(f"\n  Target: {key}")
        print(f"    {'k_fix':>5s} | {'n_live':>6s} | {'rand_rho90':>10s} | {'rand_rho75':>10s} | {'grdy_rho90':>10s} | {'grdy_rho75':>10s} | {'<0.25?'}")
        for k in [0, 2, 4, 6]:
            r90_list, r75_list, g90_list, g75_list = [], [], [], []
            for trial in range(4 if k > 0 else 1):
                if k == 0:
                    fidx = np.array([], dtype=np.int64)
                    fval = np.array([], dtype=np.int64)
                    G_sub, _, nl = eval_subcube(Wb, tb, wt, tt, fidx, fval)
                    res = analyze_svd_and_sign_ranks(G_sub, nl)
                    r90_list.append(res["rho90"]); r75_list.append(res["rho_acc75"])
                    g90_list.append(res["rho90"]); g75_list.append(res["rho_acc75"])
                else:
                    fidx_r = rng_fix.choice(16, size=k, replace=False)
                    fval_r = rng_fix.integers(0, 2, size=k, dtype=np.int64)
                    G_r, _, nl = eval_subcube(Wb, tb, wt, tt, fidx_r, fval_r)
                    res_r = analyze_svd_and_sign_ranks(G_r, nl)
                    r90_list.append(res_r["rho90"]); r75_list.append(res_r["rho_acc75"])

                    fidx_g = greedy_order[:k]
                    fval_g = rng_fix.integers(0, 2, size=k, dtype=np.int64)
                    G_g, _, nl = eval_subcube(Wb, tb, wt, tt, fidx_g, fval_g)
                    res_g = analyze_svd_and_sign_ranks(G_g, nl)
                    g90_list.append(res_g["rho90"]); g75_list.append(res_g["rho_acc75"])
            m_g75 = float(np.mean(g75_list))
            ok = "YES" if m_g75 < 0.25 else "NO!"
            print(f"    {k:5d} | {16-k:6d} | {np.mean(r90_list):10.4f} | {np.mean(r75_list):10.4f} | "
                  f"{np.mean(g90_list):10.4f} | {m_g75:10.4f} | {ok}")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
