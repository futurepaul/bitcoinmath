#!/usr/bin/env python3
r"""
Track 1 (Bounty #2C) — Round 2 Eraser Test: Paul's "Coarse-to-Fine Tuner"
("You tune coarsely then finer then finer.")

Tests three concrete translations of coarse-to-fine bandpass tuning around Satoshi's
parity frequency alpha_* = (n-1)/2 on matched Good (n != p) vs. Anomalous SmartZ (n = p):

  Test 5A (1D Circulant Dyadic Tuner h_L, L = 1, 2, 4, 8, 16, ...):
    - Measures exact passband gain |h_hat_L(alpha_*)|, filtered 2nd & 4th moments,
      and splits the 2nd moment into:
        (i)  d = 0 Bezout diagonal (4 / L),
        (ii) d != 0 triangle-inequality sum over 1D Weil curves X_d,
        (iii) d != 0 SIGNED cross-curve sum (tests 1/sqrt(L) cancellation across X_d!).

  Test 5B (2D Coarse-to-Fine Elementary Bezout Compression on S_c subset E x E):
    - Exhaustively checks max_{(d1,d2) != (0,0)} |Z_{d1,d2}| (number of (P, Q) in S_c
      whose shifted pair (P + d1*G, Q + d2*G) ALSO lies in S_c!) on Good_j0 vs Anom_SmartZ!
    - Tests pure-Bezout 2nd-moment shell suppression as L = 1, 2, 4, 8, 16, 32 grows!

  Test 5C (Coarse-to-Fine Interaction with our Round-1 1D Curve Fiber F_{U,V}):
    - Tests filtered 6th moment sum |B_{a,b}|^6 |H_hat_L(a,b)|^6 and compares:
        (i) true filtered 6th-root bound on |B_{a*,a*}|,
        (ii) diagonal S_c spike shrinkage,
        (iii) off-S_c filtered fiber |r_3 * K_L| shrinkage vs. triangle-inequality wall!
"""

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import math
import time
import numpy as np
from exp1_good_vs_anom_eraser import (
    find_matched_curves,
    hensel_lift_point,
    smart_kernel_mul,
)
from exp3_bilinear_6th_moment_eraser import build_curve

def make_bandpass_kernel(n: int, L: int, mode: str = "exact_astar") -> np.ndarray:
    """
    Build length-L filter h_L on Z/nZ centered at alpha_* = (n-1)/2:
      - mode='exact_astar': h_L[t] = (1/L) * exp(+2*pi*i*alpha_* * t / n) for 0 <= t < L
        (Notice: FFT(h_L)[alpha] = sum h_L[t] exp(-2*pi*i*alpha*t/n), so at alpha=alpha_* it is EXACTLY 1.0!)
      - mode='real_alt': h_L[t] = (1/L) * (-1)^t for 0 <= t < L (pure +/-1 real filter, NO complex phases!)
      - mode='even_2G': h_L[2*j] = (1/L) for 0 <= j < L (averaging Q, Q+2G, ..., Q+2(L-1)G! Passes BOTH 0 and alpha_*!)
    """
    h = np.zeros(n, dtype=np.complex128)
    alpha_star = (n - 1) // 2
    if mode == "exact_astar":
        t = np.arange(L)
        h[:L] = np.exp(2j * math.pi * alpha_star * t / n) / L
    elif mode == "real_alt":
        t = np.arange(L)
        h[:L] = ((-1.0) ** t) / L
    elif mode == "even_2G":
        for j in range(L):
            h[(2 * j) % n] += 1.0 / L
    else:
        raise ValueError(mode)
    return h

def build_shift_measure_and_Sc(p: int, n: int, pt_of_k, c: int, smart_z=None):
    """Build 1D shift measure m(d) and 2D matrix A[k1, k2] for S_c with odd QR (or unsigned for SmartZ)."""
    x_to_ks = [[] for _ in range(p)]
    if smart_z is None:
        for k in range(1, n):
            x, y = pt_of_k[k]
            s_qr = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
            x_to_ks[x].append((k, s_qr))
    else:
        for k in range(1, n):
            x_to_ks[smart_z[k]].append((k, 1.0))

    m = np.zeros(n, dtype=np.float64)
    A = np.zeros((n, n), dtype=np.float64)
    A_ind = np.zeros((n, n), dtype=np.float64)
    S_c_set = set()
    for x in range(p):
        pts1 = x_to_ks[x]
        if not pts1:
            continue
        pts2 = x_to_ks[(x + c) % p]
        if not pts2:
            continue
        for k1, s1 in pts1:
            for k2, s2 in pts2:
                w = s1 * s2
                m[(k2 - k1) % n] += w / n
                A[k1, k2] += w
                A_ind[k1, k2] = 1.0
                S_c_set.add((k1, k2))
    return m, A, A_ind, S_c_set

def test_5A_1d_dyadic_tuner(p: int, n: int, m_good: np.ndarray, m_smart: np.ndarray):
    alpha_star = (n - 1) // 2
    lam_g = np.fft.fft(m_good)
    lam_s = np.fft.fft(m_smart)

    # Exact autocorrelation R_m(d) = n^2 * sum_Delta m(Delta) * m(Delta + d)
    # By FFT: ifft(|lam|^2) = (1/n) * sum_alpha |lam|^2 e^{2pi i alpha d / n} = sum_Delta m(Delta) m(Delta+d)
    Rm_g = (n ** 2) * np.fft.ifft(np.abs(lam_g) ** 2).real
    Rm_s = (n ** 2) * np.fft.ifft(np.abs(lam_s) ** 2).real

    print(f"\n[Test 5A — 1D Coarse-to-Fine Dyadic Tuner on p={p}, n_good={n} (true |lam_a*| = {abs(lam_g[alpha_star]):.5f} = {abs(lam_g[alpha_star])*math.sqrt(n):.2f}/√n)]")
    print(f"  Compare 'exact_astar' (gain=1.000) AND pure-real 'real_alt' (-1)^t AND 'even_2G' (Q+2jG):")
    hdr = (f"  {'L':>4} {'gain_alt':>8} | "
           f"{'Good_M2^.5':>10} {'Tri_M2^.5':>10} {'diag4/L':>8} {'|sgnOff|':>9} {'triOff':>9} | "
           f"{'Good_M4^.25':>11} {'Smart_M4^.25':>12} {'M4_exp_eff':>10}")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    L_vals = [1, 2, 4, 8, 16, 32, 64, 128, 256]
    L_vals = [L for L in L_vals if L <= n // 2] + [n]
    for L in L_vals:
        h = make_bandpass_kernel(n, L, "exact_astar")
        h_alt = make_bandpass_kernel(n, L, "real_alt")
        h_hat = np.fft.fft(h)
        h_alt_hat = np.fft.fft(h_alt)
        gain_alt = abs(h_alt_hat[alpha_star])

        # Filtered 2nd moment (exact): sum |lam|^2 |h_hat|^2
        M2_g = float(np.sum((np.abs(lam_g) ** 2) * (np.abs(h_hat) ** 2)))
        # Exact decomposition of M2_g into d=0 and d!=0:
        # M2_g = (1/n) * [ (1/L) * Rm(0) + sum_{d=1}^{L-1} 2 Re( ((L-d)/L^2) e^{2pi i a* d / n} Rm(d) ) ]
        diag_term = Rm_g[0] / (n * L)
        signed_off = 0.0
        tri_off = 0.0
        for d in range(1, L):
            wt = (L - d) / (L * L)
            phase = np.exp(2j * math.pi * alpha_star * d / n)
            signed_off += 2.0 * wt * (phase * Rm_g[d]).real / n
            tri_off += 2.0 * wt * abs(Rm_g[d]) / n
        assert abs((diag_term + signed_off) - M2_g) < 1e-8 or L == n
        tri_M2 = diag_term + tri_off

        # Filtered 4th moment (exact): (sum |lam|^4 |h_hat|^4)^(1/4)
        M4_g = float(np.sum((np.abs(lam_g) ** 4) * (np.abs(h_hat) ** 4))) ** 0.25
        # For SmartZ (size p), compute on its own grid of length len(m_smart)
        ns = len(m_smart)
        hs = make_bandpass_kernel(ns, min(L, ns), "exact_astar")
        hs_hat = np.fft.fft(hs)
        M4_s = float(np.sum((np.abs(lam_s) ** 4) * (np.abs(hs_hat) ** 4))) ** 0.25

        # Effective exponent gamma such that M4_g = n^{-gamma}
        eff_exp = -math.log(M4_g) / math.log(n) if M4_g > 0 else 0.0

        print(f"  {L:4d} {gain_alt:8.4f} | "
              f"{math.sqrt(max(M2_g,0)):10.5f} {math.sqrt(max(tri_M2,0)):10.5f} "
              f"{diag_term:8.5f} {abs(signed_off):9.5f} {tri_off:9.5f} | "
              f"{M4_g:11.5f} {M4_s:12.5f} {eff_exp:10.3f}")

def test_5B_and_5C_2d_bezout_and_FUV(p: int, n_good: int, A_good, Aind_good, Sc_good, A_smart, Aind_smart):
    # --- Test 5B: Exhaustive Bezout check of |Z_{d1, d2}| across ALL (d1, d2) != (0, 0) ---
    # Notice: |Z_{d1, d2}| = sum_{P, Q} Aind[P, Q] * Aind[P + d1, Q + d2] = exact 2D autocorrelation of Aind!
    f_ind_g = np.fft.fft2(Aind_good)
    Z_good = np.rint(np.fft.ifft2(np.abs(f_ind_g) ** 2).real).astype(np.int64)
    Z_good_diag = int(Z_good[0, 0])
    Z_good_off = Z_good.copy()
    Z_good_off[0, 0] = 0
    max_Z_off_good = int(np.max(Z_good_off))
    # Where does max_Z_off_good occur?
    d1_m, d2_m = np.unravel_index(int(np.argmax(Z_good_off)), Z_good_off.shape)
    mean_Z_off_good = float(np.mean(Z_good_off))
    # Count how many (d1, d2) != (0,0) have |Z| > 16
    cnt_gt16 = int(np.sum(Z_good_off > 16))

    f_ind_s = np.fft.fft2(Aind_smart)
    Z_smart = np.rint(np.fft.ifft2(np.abs(f_ind_s) ** 2).real).astype(np.int64)
    Z_smart_off = Z_smart.copy()
    Z_smart_off[0, 0] = 0
    max_Z_off_smart = int(np.max(Z_smart_off))

    print(f"\n[Test 5B — 2D Exhaustive Bezout Check |Z_(d1,d2)| across ALL {n_good*n_good - 1} shifts (d1,d2)!=(0,0) on p={p}, n={n_good}]")
    print(f"  Good_j0_RawX : |S_c|={Z_good_diag}, max_(d1,d2)!=(0,0) |Z| = {max_Z_off_good} (at d=({d1_m},{d2_m})), "
          f"mean={mean_Z_off_good:.3f}, #(>16)={cnt_gt16}!")
    print(f"  Anom_SmartZ  : |S_c|={int(Z_smart[0,0])}, max_(d1,d2)!=(0,0) |Z| = {max_Z_off_smart} (COLLAPSES TO p-2 ON EVERY (d,d)!!)")

    # --- Test 5C: Filtered 2nd Moment (pure Bezout!) AND Filtered 6th Moment (F_{U,V}!) ---
    B_g = np.fft.fft2(A_good)
    B_s = np.fft.fft2(A_smart)
    B_s[0, 0] = 0.0  # center SmartZ unsigned mode
    astar_g = (n_good - 1) // 2
    astar_s = (p - 1) // 2

    # Unfiltered 3-fold convolution r3_g = IFFT2(B_g^3)
    r3_unfilt = np.fft.ifft2(B_g ** 3)
    mask_Sc = np.zeros((n_good, n_good), dtype=bool)
    for (k1, k2) in Sc_good:
        mask_Sc[k1, k2] = True

    print(f"\n[Test 5C — 2D Coarse-to-Fine Filtering on S_c (2nd Moment Pure-Bezout + 6th Moment F_(U,V)) at p={p}, n={n_good}]")
    print(f"  True |B_(a*,a*)| = {abs(B_g[astar_g, astar_g]):.2f} (= {abs(B_g[astar_g, astar_g])/math.sqrt(n_good):.2f} √n)")
    hdr = (f"  {'L':>4} | {'Good_M2/n^2':>11} {'Smart_M2/p^2':>12} {'Bez_ratio':>9} | "
           f"{'Good_M6^(1/6)/n':>15} {'eff_exp':>7} {'Smart_M6^(1/6)/p':>16} | "
           f"{'onSc_filt/n':>11} {'offSc_filt/√p':>13}")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    L_list = [1, 2, 4, 8, 16, 32]
    L_list = [L for L in L_list if L <= n_good // 4]
    for L in L_list:
        h1_g = make_bandpass_kernel(n_good, L, "exact_astar")
        H_hat_g = np.outer(np.fft.fft(h1_g), np.fft.fft(h1_g))

        h1_s = make_bandpass_kernel(p, L, "exact_astar")
        H_hat_s = np.outer(np.fft.fft(h1_s), np.fft.fft(h1_s))

        # 2nd moment normalized by n^2 (pure Bezout says Good ~ n/L^2 + O(1), Smart ~ p/L!)
        M2_g_norm = float(np.sum((np.abs(B_g) ** 2) * (np.abs(H_hat_g) ** 2))) / (n_good ** 2)
        M2_s_norm = float(np.sum((np.abs(B_s) ** 2) * (np.abs(H_hat_s) ** 2))) / (p ** 2)
        bez_ratio = M2_s_norm / M2_g_norm if M2_g_norm > 0 else 0.0

        # 6th moment: (sum |B|^6 |H_hat|^6)^(1/6)
        M6_g = float(np.sum((np.abs(B_g) ** 6) * (np.abs(H_hat_g) ** 6))) ** (1.0 / 6.0)
        M6_s = float(np.sum((np.abs(B_s) ** 6) * (np.abs(H_hat_s) ** 6))) ** (1.0 / 6.0)
        # Effective exponent beta such that M6_g = n^{beta} (want beta < 5/6 = 0.833 down toward 0.500!)
        eff_beta = math.log(M6_g) / math.log(n_good)

        # Filtered r3 = IFFT2((B_g * H_hat_g)^3) = r3_unfilt * (H * H * H)!
        r3_filt = np.fft.ifft2((B_g * H_hat_g) ** 3)
        abs_r3_f = np.abs(r3_filt)
        onSc_f = float(np.max(abs_r3_f[mask_Sc]) / n_good)
        offSc_f = float(np.max(abs_r3_f[~mask_Sc]) / math.sqrt(p))

        print(f"  {L:4d} | {M2_g_norm:11.3f} {M2_s_norm:12.3f} {bez_ratio:8.2f}x | "
              f"{M6_g/n_good:15.4f} {eff_beta:7.3f} {M6_s/p:16.4f} | "
              f"{onSc_f:11.4f} {offSc_f:13.3f}")

def main():
    t0 = time.time()
    print("=" * 116)
    print("TRACK 1 (BOUNTY #2C) — ROUND 2 ERASER TEST: PAUL'S COARSE-TO-FINE RADIO TUNER")
    print("=" * 116)

    # Test 5A at p = 283, 571, 1039 (fast 1D FFTs!)
    for targ in [283, 571, 1039]:
        p, (a0, b0, n_good), (a1, b1, _) = find_matched_curves(targ)
        _, pt_good = build_curve(p, a0, b0, n_good)
        G_anom, pt_anom = build_curve(p, a1, b1, p)
        phi_G = 0
        for delta in range(p):
            cand_b = (b1 + delta * p) % (p * p)
            phi_G = smart_kernel_mul(p, hensel_lift_point(G_anom[0], G_anom[1], a1, cand_b, p), a1, cand_b, p)
            if phi_G != 0:
                break
        smart_z = [0] + [(k * phi_G) % p for k in range(1, p)]

        c = 7 % p
        m_g, A_g, Aind_g, Sc_g = build_shift_measure_and_Sc(p, n_good, pt_good, c, smart_z=None)
        m_s, A_s, Aind_s, _ = build_shift_measure_and_Sc(p, p, pt_anom, c, smart_z=smart_z)

        if targ in [571, 1039]:
            test_5A_1d_dyadic_tuner(p, n_good, m_g, m_s)
        if targ in [283, 571]:
            test_5B_and_5C_2d_bezout_and_FUV(p, n_good, A_g, Aind_g, Sc_g, A_s, Aind_s)

    print(f"\nDone in {time.time() - t0:.2f}s (single-threaded).")

if __name__ == "__main__":
    main()
