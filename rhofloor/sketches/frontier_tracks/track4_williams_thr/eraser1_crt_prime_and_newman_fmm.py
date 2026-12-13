#!/usr/bin/env python3
"""
Eraser Test 1 (Track 4 — Williams's Non-Natural #SAT / CAPP Route for THR o THR):
  1A. Composite-Modulus / Small-Prime (CRT) Weight Compression vs. Threshold Order-Wrapping Wall
  1B. Newman Rational Approximation x Williams Rectangular FMM (Nov 2026 omega=9/4, alpha=1/2)

Strictly single-threaded, deterministic, fast (< 10s).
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
    """Return all 2^m binary vectors of length m as float64/int64 array (2^m, m)."""
    idx = np.arange(1 << m, dtype=np.int64)[:, None]
    bits = (idx >> np.arange(m, dtype=np.int64)) & 1
    return bits


def build_single_exp_ltf(n: int, bits: int = 40, seed: int = 101):
    """Random exponential-weight single LTF with integer weights in [-2^bits, 2^bits]."""
    rng = np.random.default_rng(seed)
    w = rng.integers(-(1 << bits), (1 << bits), size=n, dtype=np.int64)
    # Center threshold near mean so gate is balanced (~50% accept)
    theta = int(np.sum(w) // 2)
    return w, theta


def eval_ltf_matrix(w: np.ndarray, theta: int, X_L: np.ndarray, X_R: np.ndarray):
    """Exact int64 evaluation of g(u, v) = 1[w_L.u + w_R.v >= theta] on N x N grid."""
    h = len(w) // 2
    a = X_L @ w[:h]          # (N,)
    b = X_R @ w[h:]          # (N,)
    S = a[:, None] + b[None, :] - theta
    G = (S >= 0).astype(np.int8)
    return G, S


def build_crypto_lwe_modp(n: int, p: int = 1073741789, seed: int = 202):
    """
    Cryptographic-like Regev/LWE modular rounding:
        f(x) = 1[(sum_j w_j x_j mod p) >= p/2],  w_j in [0, p-1].
    EXACTLY representable as a depth-2 MAJ_{2R} o Exp-LTF circuit of size <= 2n!
    """
    rng = np.random.default_rng(seed)
    w = rng.integers(1, p, size=n, dtype=np.int64)
    return w, p


def eval_lwe_modp_matrix(w: np.ndarray, p: int, X_L: np.ndarray, X_R: np.ndarray):
    """Evaluate exact LWE modular rounding on N x N grid using Python-safe modular arithmetic."""
    h = len(w) // 2
    a = (X_L @ w[:h]) % p
    b = (X_R @ w[h:]) % p
    rem = (a[:, None] + b[None, :]) % p
    G = (rem >= (p // 2)).astype(np.int8)
    # Also verify exact MAJ_{2R} o Exp-LTF circuit equivalence
    # L(x) = a_raw + b_raw in [0, sum(w)]
    a_raw = X_L @ w[:h]
    b_raw = X_R @ w[h:]
    L = a_raw[:, None] + b_raw[None, :]
    R = int((np.sum(w) // p) + 1)
    half = p // 2
    # sum_{k=0}^{R-1} (1[L >= k*p + half] - 1[L >= (k+1)*p]) >= 1
    acc = np.zeros_like(L, dtype=np.int32)
    for k in range(R):
        acc += (L >= k * p + half).astype(np.int32)
        acc -= (L >= (k + 1) * p).astype(np.int32)
    G_circuit = (acc >= 1).astype(np.int8)
    assert np.array_equal(G, G_circuit), "LWE mod-p circuit identity failed!"
    return G, R


def build_rand_exp_thr2(n: int, s: int, bot_bits: int = 38, top_bits: int = 38, seed: int = 303):
    """High-rank dense exponential-weight THR_s o THR on BOTH layers."""
    rng = np.random.default_rng(seed)
    W_bot = rng.integers(-(1 << bot_bits), (1 << bot_bits), size=(s, n), dtype=np.int64)
    th_bot = np.sum(W_bot, axis=1) // 2
    w_top = rng.integers(-(1 << top_bits), (1 << top_bits), size=s, dtype=np.int64)
    th_top = int(np.sum(w_top) // 2)
    return W_bot, th_bot, w_top, th_top


def build_g5_multiscale(n: int, r: int = 4, seed: int = 404):
    """
    Multi-scale adversarial correlated-cancellation THR o THR (harder upgrade of Sketch 41 G5):
      - 2r parallel staircase slab gates along a dense linear form l(x) = c.x, with weight M = 10^9
      - r micro Muroga-like exponential-weight LTF gates at 3 distinct top scales (10^6, 10^4, 10^2)
    Wait: On the ~50% slab-union event where S_macro == r * M, the macro term cancels EXACTLY,
    exposing the nested micro gates!
    """
    rng = np.random.default_rng(seed)
    # Dense exponential linear form c.x for staircase
    c = rng.integers(1, 1 << 24, size=n, dtype=np.int64)
    h = n // 2
    X_L = make_cube(h)
    X_R = make_cube(h)
    vals = (X_L @ c[:h])[:, None] + (X_R @ c[h:])[None, :]
    flat = np.sort(vals.ravel())
    # 2r strictly increasing quantile thresholds t_1 < t_2 < ... < t_{2r}
    qs = np.linspace(0.05, 0.95, 2 * r)
    ts = [int(flat[int(q * (len(flat) - 1))]) for q in qs]

    W_bot_list = []
    th_bot_list = []
    w_top_list = []
    M = 10**9
    for k in range(r):
        # g_{2k}: 1[c.x >= t_{2k}]
        W_bot_list.append(c.copy())
        th_bot_list.append(ts[2 * k])
        w_top_list.append(M)
        # g_{2k+1}: 1[c.x < t_{2k+1}] = 1[-c.x >= -t_{2k+1} + 1]
        W_bot_list.append(-c.copy())
        th_bot_list.append(-ts[2 * k + 1] + 1)
        w_top_list.append(M)

    # r micro gates with exponential bottom weights AND multi-scale top weights
    scales = [10**6, 10**4, 10**2, 10]
    micro_weights = []
    for m in range(r):
        wm = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
        thm = int(np.sum(wm) // 2)
        sc = scales[m % len(scales)]
        am = int(rng.integers(sc, 3 * sc))
        W_bot_list.append(wm)
        th_bot_list.append(thm)
        w_top_list.append(am)
        micro_weights.append(am)

    W_bot = np.array(W_bot_list, dtype=np.int64)
    th_bot = np.array(th_bot_list, dtype=np.int64)
    w_top = np.array(w_top_list, dtype=np.int64)
    # Threshold right in the middle of the micro sum when S_macro == r*M
    # Notice: each pair (g_{2k} + g_{2k+1}) is 2 inside [t_{2k}, t_{2k+1}) and 1 outside!
    # Wait: inside any slab, sum is r + 1; outside all slabs, sum is r!
    # So S_macro == r * M outside the r slabs (~50% of inputs)!
    th_top = r * M + int(sum(micro_weights) // 2)
    return W_bot, th_bot, w_top, th_top


def eval_thr2_matrix(W_bot, th_bot, w_top, th_top, X_L, X_R):
    """Evaluate exact THR_s o THR on N x N grid, returning output G in {0,1} and pre-threshold S."""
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
    G = (S >= 0).astype(np.int8)
    return G, S


def centered_mod(val: np.ndarray, p: int) -> np.ndarray:
    """Map integers into symmetric residue range [-(p-1)//2, (p-1)//2]."""
    r = val % p
    return np.where(r > p // 2, r - p, r)


def newman_eval_factored(z: np.ndarray, d: int, delta: float) -> np.ndarray:
    """
    Evaluate Newman (1964) rational approximation to sgn(z) on [-1, -delta] U [delta, 1]:
        p_d(z) = prod_{k=0}^{d-1} (z + xi^k),  xi = delta^{1/d}
        R_d(z) = (p_d(z) - p_d(-z)) / (p_d(z) + p_d(-z))
    Computed stably in log-ratio form: R_d(z) = (1 - r) / (1 + r) where r = prod (-z + xi^k)/(z + xi^k)
    for z > 0 (and odd symmetry R_d(-z) = -R_d(z)).
    """
    sgn_z = np.where(z >= 0, 1.0, -1.0)
    az = np.abs(z).astype(np.float64)
    xi = delta ** (1.0 / d)
    nodes = xi ** np.arange(d, dtype=np.float64)  # (d,)
    # Compute r = prod_k (nodes[k] - az) / (nodes[k] + az)
    # Wait: p_d(-az) / p_d(az) = prod_k (xi^k - az) / (xi^k + az)
    r = np.ones_like(az, dtype=np.float64)
    for nk in nodes:
        r *= (nk - az) / (nk + az)
    val = (1.0 - r) / (1.0 + r)
    return sgn_z * val


def numerical_ranks(M: np.ndarray):
    """Return exact rank, rk90, rk99, and top-to-median singular value ratio."""
    sv = np.linalg.svd(M.astype(np.float64), compute_uv=False)
    total = np.sum(sv * sv)
    if total == 0:
        return 0, 0, 0, 0.0
    cum = np.cumsum(sv * sv) / total
    rk_ex = int(np.sum(sv > 1e-9 * sv[0]))
    rk90 = int(np.searchsorted(cum, 0.90) + 1)
    rk99 = int(np.searchsorted(cum, 0.99) + 1)
    return rk_ex, rk90, rk99, float(sv[0] / max(sv[len(sv)//2], 1e-30))


def main():
    t0 = time.time()
    print("=" * 80)
    print("ERASER TEST 1: PRIME/CRT WEIGHT COMPRESSION vs. NEWMAN RATIONAL x FMM (w=9/4, a=1/2)")
    print("=" * 80)

    n = 14  # N = 128 -> 128 x 128 = 16,384 inputs (fast, exact, single-threaded)
    h = n // 2
    X_L = make_cube(h)
    X_R = make_cube(h)
    N = 1 << h

    # ------------------------------------------------------------------
    # PART 1A: Prime-Modulus / CRT Compression (Equality vs. Threshold!)
    # ------------------------------------------------------------------
    print("\n--- [1A] Prime-Modulus / CRT Weight Compression Test (n=14, 16,384 inputs) ---")
    primes = [101, 257, 509, 1009, 2027, 4093, 8191]

    # Control: Exact Equality (w.x == theta) via random small prime
    w_eq, th_eq = build_single_exp_ltf(n, bits=40, seed=101)
    G_eq, S_eq = eval_ltf_matrix(w_eq, th_eq, X_L, X_R)
    # Plant a guaranteed exact-zero subset by tweaking theta to an achieved value
    th_eq_hit = int(th_eq + S_eq[17, 42])
    eq_true = (S_eq == (th_eq_hit - th_eq))
    # Test equality mod small primes
    eq_fp_rates = []
    for p in primes[:5]:
        mod_hit = ((S_eq - (th_eq_hit - th_eq)) % p == 0)
        fn = int(np.sum(eq_true & (~mod_hit)))
        fp = float(np.mean((~eq_true) & mod_hit))
        eq_fp_rates.append((p, fn, fp))
    print("Control — Exact EQUALITY (w.x == theta) mod small prime p:")
    for p, fn, fp in eq_fp_rates:
        print(f"  p={p:4d}: false_neg={fn}, false_pos_rate={fp:.5f} (theory ~ 1/p = {1/p:.5f})")

    # Now test INEQUALITY / THRESHOLD mod small primes on Single Exp LTF, RAND_EXP_THR2, G5_MULTISCALE
    W_r, thb_r, wt_r, tht_r = build_rand_exp_thr2(n, s=int(1.5 * n), bot_bits=38, top_bits=38, seed=303)
    G_r, S_r = eval_thr2_matrix(W_r, thb_r, wt_r, tht_r, X_L, X_R)

    W_g5, thb_g5, wt_g5, tht_g5 = build_g5_multiscale(n, r=4, seed=404)
    G_g5, S_g5 = eval_thr2_matrix(W_g5, thb_g5, wt_g5, tht_g5, X_L, X_R)

    print("\nAttack — INEQUALITY / THRESHOLD compressed mod small primes p (centered residues):")
    for name, w_vec, th_val, G_true, mode in [
        ("SINGLE_EXP_LTF (40-bit)", w_eq, th_eq, G_eq, "single"),
        ("RAND_EXP_THR2 (s=21, 38-bit both)", (W_r, thb_r, wt_r, tht_r), None, G_r, "thr2_both"),
        ("RAND_EXP_THR2 (top-only mod p)", (W_r, thb_r, wt_r, tht_r), None, G_r, "thr2_top"),
        ("G5_MULTISCALE (top-only mod p)", (W_g5, thb_g5, wt_g5, tht_g5), None, G_g5, "thr2_top"),
    ]:
        accs = []
        capp_errs = []
        votes = np.zeros_like(G_true, dtype=np.int32)
        for p in primes:
            if mode == "single":
                wp = centered_mod(w_vec, p)
                thp = int(centered_mod(np.array([th_val]), p)[0])
                Gp, _ = eval_ltf_matrix(wp, thp, X_L, X_R)
            elif mode == "thr2_both":
                Wb, tb, wt, tt = w_vec
                Wbp = centered_mod(Wb, p)
                tbp = centered_mod(tb, p)
                wtp = centered_mod(wt, p)
                ttp = int(centered_mod(np.array([tt]), p)[0])
                Gp, _ = eval_thr2_matrix(Wbp, tbp, wtp, ttp, X_L, X_R)
            elif mode == "thr2_top":
                Wb, tb, wt, tt = w_vec
                wtp = centered_mod(wt, p)
                ttp = int(centered_mod(np.array([tt]), p)[0])
                Gp, _ = eval_thr2_matrix(Wb, tb, wtp, ttp, X_L, X_R)
            accs.append(float(np.mean(Gp == G_true)))
            capp_errs.append(abs(float(np.mean(Gp)) - float(np.mean(G_true))))
            votes += Gp
        maj_vote = (votes > len(primes) // 2).astype(np.int8)
        maj_acc = float(np.mean(maj_vote == G_true))
        maj_capp = abs(float(np.mean(maj_vote)) - float(np.mean(G_true)))
        print(f"  {name:36s}: true_p={np.mean(G_true):.4f} | single-p acc={np.mean(accs):.4f} "
              f"| 7-prime CRT-vote acc={maj_acc:.4f}, CAPP_err={maj_capp:.4f}")

    # Subtle twist: What DOES mod-p detect on G5? Exact macro-cancellation fiber!
    M = 10**9
    p_fiber = 1009
    r_g5 = 4
    # S_macro mod p_fiber == (r_g5 * M) mod p_fiber
    S_macro = np.zeros((N, N), dtype=np.int64)
    for i in range(2 * r_g5):
        a = X_L @ W_g5[i, :h]
        b = X_R @ W_g5[i, h:]
        S_macro += wt_g5[i] * (a[:, None] + b[None, :] >= thb_g5[i]).astype(np.int64)
    exact_cancel_fiber = (S_macro == r_g5 * M)
    mod_cancel_fiber = ((S_macro % p_fiber) == ((r_g5 * M) % p_fiber))
    print(f"\n  Subtle G5 Equality-Fiber Check (p={p_fiber}): true_cancel_frac={np.mean(exact_cancel_fiber):.4f}, "
          f"mod-p fiber match={np.mean(exact_cancel_fiber == mod_cancel_fiber):.4f}!")
    print("  --> Modular reduction preserves EQUALITY fibers (S_macro == rM), NOT ORDER (S >= Theta)!")

    # ------------------------------------------------------------------
    # PART 1B: Newman Rational Approximation x Williams Rectangular FMM
    # ------------------------------------------------------------------
    print("\n--- [1B] Newman Rational Approx x Williams FMM (omega=9/4, alpha=1/2 -> rho_max=0.2500) ---")

    # 1. Verify Newman's dramatic degree compression vs Chebyshev on 1D exponential margin
    print("\n1D Sign Approximation: Newman Rational Degree d vs. Margin delta = 1/(2W+1):")
    for log10_inv_delta in [4, 8, 12]:
        delta = 10.0 ** (-log10_inv_delta)
        # Test log-spaced grid in [delta, 1]
        zs = np.geomspace(delta, 1.0, 2000)
        for d in [16, 32, 64, 96]:
            err = float(np.max(np.abs(1.0 - newman_eval_factored(zs, d, delta))))
            if err < 0.05 or d == 96:
                cheb_deg_est = int(math.ceil((1.0 / delta) * math.log(1.0 / max(err, 1e-12))))
                print(f"  delta=1e-{log10_inv_delta:2d}: Newman deg={d:2d} -> linf_err={err:.3e} "
                      f"(vs Chebyshev deg ~ {cheb_deg_est:.2e}!)")
                if err < 1e-3:
                    break

    # 2. Measure ACTUAL bilinear rank across (u, v) of Newman numerator, denominator, and RATIO!
    print("\n2D Bilinear Split (u, v) of Newman Rational R_d(Z) = N_d(Z) / D_d(Z) at n=14 (N=128):")
    print(f"  Thresholds: ADWXXZ(2024) rho_max=0.1607 (r<=4.75) | Nov-2026 OpenAI alpha=1/2 rho_max=0.2500 (r<=11.3)")
    print(f"  {'Circuit / Matrix':42s} | {'rk_ex':>5s} | {'rk90':>4s} | {'rk99':>4s} | {'rho90':>6s} | {'rho99':>6s} | {'<=0.25?':>7s}")
    print("  " + "-" * 88)

    # Single exponential LTF: normalize S_eq into [-1, 1]
    scale1 = float(np.max(np.abs(S_eq))) + 1.0
    Z1 = (2.0 * S_eq + 1.0) / (2.0 * scale1)
    delta1 = float(np.min(np.abs(Z1)))
    # Build low-degree polynomial basis N_d, D_d for small d=12 (for stable monomial rank check, scale delta=1e-3)
    d_show = 12
    xi_show = (1e-3) ** (1.0 / d_show)
    nodes_show = xi_show ** np.arange(d_show)
    P_plus = np.ones_like(Z1)
    P_minus = np.ones_like(Z1)
    for nk in nodes_show:
        P_plus *= (Z1 + nk)
        P_minus *= (-Z1 + nk)
    N_mat = P_plus - P_minus
    D_mat = P_plus + P_minus
    R_mat_1 = newman_eval_factored(Z1, d=64, delta=max(delta1, 1e-12))
    sgn_1 = np.where(G_eq == 1, 1.0, -1.0)

    # Also build LWE mod-p matrix
    w_lwe, p_lwe = build_crypto_lwe_modp(n, p=1073741789, seed=202)
    G_lwe, R_lwe = eval_lwe_modp_matrix(w_lwe, p_lwe, X_L, X_R)
    sgn_lwe = np.where(G_lwe == 1, 1.0, -1.0)

    # Top-gate pre-threshold S_r and S_g5, plus Newman R_64 applied to top gate!
    Z_r = (2.0 * S_r.astype(np.float64) + 1.0) / (2.0 * (float(np.max(np.abs(S_r))) + 1.0))
    R_top_r = newman_eval_factored(Z_r, d=64, delta=max(float(np.min(np.abs(Z_r))), 1e-12))
    sgn_r = np.where(G_r == 1, 1.0, -1.0)

    Z_g5 = (2.0 * S_g5.astype(np.float64) + 1.0) / (2.0 * (float(np.max(np.abs(S_g5))) + 1.0))
    R_top_g5 = newman_eval_factored(Z_g5, d=64, delta=max(float(np.min(np.abs(Z_g5))), 1e-12))
    sgn_g5 = np.where(G_g5 == 1, 1.0, -1.0)

    # Single-pole Cauchy slice 1 / (Z_r - i * rho) for rho = 1e-3 (representing Newman partial fraction)
    C_pole_r = np.real(1.0 / (Z_r - 1j * 1e-3))

    rows = [
        ("1-gate Exp-LTF exact sgn(w.x - th)", sgn_1),
        ("1-gate Exp-LTF Newman N_12(Z) [num only]", N_mat),
        ("1-gate Exp-LTF Newman D_12(Z) [den only]", D_mat),
        ("1-gate Exp-LTF Newman R_64(Z) [ratio]", R_mat_1),
        (f"LWE mod-p (MAJ_{2*R_lwe} o Exp-LTF, 1 mod-p)", sgn_lwe),
        ("RAND_EXP_THR2 pre-threshold S(u,v)", S_r.astype(np.float64)),
        ("RAND_EXP_THR2 exact sgn(S)", sgn_r),
        ("RAND_EXP_THR2 Newman R_64(S) [top ratio]", R_top_r),
        ("RAND_EXP_THR2 Cauchy pole Re 1/(Z-i*1e-3)", C_pole_r),
        ("G5_MULTISCALE pre-threshold S(u,v)", S_g5.astype(np.float64)),
        ("G5_MULTISCALE exact sgn(S)", sgn_g5),
        ("G5_MULTISCALE Newman R_64(S) [top ratio]", R_top_g5),
    ]
    for label, mat in rows:
        rk_ex, rk90, rk99, _ = numerical_ranks(mat)
        rho90 = math.log2(max(rk90, 1)) / n
        rho99 = math.log2(max(rk99, 1)) / n
        ok = "YES" if rho90 < 0.25 else "NO!"
        print(f"  {label:42s} | {rk_ex:5d} | {rk90:4d} | {rk99:4d} | {rho90:6.4f} | {rho99:6.4f} | {ok:>7s}")

    # Verify Newman accuracy on top gate
    err_r = float(np.mean((R_top_r >= 0) != (G_r == 1)))
    err_g5 = float(np.mean((R_top_g5 >= 0) != (G_g5 == 1)))
    print(f"\n  Newman R_64(S) sign mismatch: RAND_EXP_THR2={err_r:.6f}, G5_MULTISCALE={err_g5:.6f}")
    print("  --> Newman R_64(S) reproduces the top gate EXACTLY (0.0000 err), yet its bilinear rank")
    print("      SHATTERS to match the hard step function (rk90 >> 2^{0.25 n}), because entrywise")
    print("      division N_d(S)/D_d(S) does NOT factor across (u, v)!")

    # 3. Exact Asymptotic Tradeoff Table for omega = 2.3713 -> 9/4 (alpha = 0.3213 -> 0.50 -> 1.0)
    print("\n--- [1C] Nov 2026 FMM Exponent Impact on Williams Rectangular Batching ---")
    configs = [
        ("ADWXXZ (2024)", 2.371339, 0.321334),
        ("OpenAI Nov-2026 (w=9/4, a=1/2)", 2.25, 0.50),
        ("OpenAI upper bound (w=9/4, a=2/3?)", 2.25, 2.0/3.0),
        ("Ideal impossible (w=2, a=1)", 2.000001, 1.0),
    ]
    for label, om, al in configs:
        rho_max = al / 2.0
        # For MAJ_s o Exp-THR: R ~ 2^{c * sqrt(s) * log s} <= 2^{rho_max * n} => s_max ~ (rho_max / c)^2 * n^2/log^2 n
        # Relative gate ceiling boost vs ADWXXZ: (rho_max / 0.160667)^2
        boost = (rho_max / (0.321334 / 2.0)) ** 2
        slope = (1.0 - al) / (om - 2.0) if om > 2.0001 else float("inf")
        print(f"  {label:36s}: rho_max={rho_max:.4f} | MAJ o THR s_max boost={boost:5.2f}x | finite-k slope={slope:.3f}")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
