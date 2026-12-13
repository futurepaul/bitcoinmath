#!/usr/bin/env python3
"""
Track 1 (Bounty #2C) — Eraser Test 2:
Multiplicative & Group-Action Shifts (x -> alpha*x, GLV beta*x, Q -> 2Q, 3Q, Q+2G, pQ)
+ Direct Diagnosis of the Stage-C p^{1/16} vs p^{1/4} Circulant Exponent Fence.

Imports exact curve builders from exp1_good_vs_anom_eraser.py. Single-threaded, fast (< 15s).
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
    ec_points_fp,
    ec_add_mod,
    ec_mul_mod,
    hensel_lift_point,
    smart_kernel_mul,
)

def find_cube_root_mod(m: int) -> int:
    """Find nontrivial cube root of unity beta != 1 mod prime m (with m = 1 mod 3)."""
    assert (m - 1) % 3 == 0
    exp = (m - 1) // 3
    for g in range(2, m):
        r = pow(g, exp, m)
        if r != 1 and pow(r, 3, m) == 1:
            return r
    raise RuntimeError("No cube root found")

def build_full_curve(p: int, a: int, b: int, n: int):
    pts = ec_points_fp(p, a, b)
    assert len(pts) + 1 == n
    G = next(P for P in pts if P[1] != 0)
    k_of_pt = {}
    pt_of_k = [None] * n
    cur = G
    for k in range(1, n):
        k_of_pt[cur] = k
        pt_of_k[k] = cur
        cur = ec_add_mod(cur, G, a, p)
    assert cur is None
    return G, k_of_pt, pt_of_k

def multiplicative_shift_stats(g: np.ndarray, p: int):
    """Compute C_mul(alpha) = sum_{x=1}^{p-1} g[x] * g[(alpha*x) mod p] for all alpha in 2..p-1,
    plus multiplicative energy E_x(A_0) normalized by random expectation."""
    # Use discrete log mod p (p <= 2200 so primitive root table is instant!)
    # Find primitive root of F_p^*
    pm1 = p - 1
    factors = []
    tmp = pm1
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    prim = None
    for r in range(2, p):
        if all(pow(r, pm1 // f, p) != 1 for f in factors):
            prim = r
            break
    # Build array g_mul[t] = g[prim^t mod p]
    pows = [1] * pm1
    for t in range(1, pm1):
        pows[t] = (pows[t - 1] * prim) % p
    g_mul = np.array([g[x] for x in pows], dtype=np.float64)
    fg = np.fft.fft(g_mul)
    cmul = np.fft.ifft(np.abs(fg) ** 2).real
    # cmul[t] = C_mul(prim^t)
    cmul_off = cmul[1:]
    max_cmul_sqrtp = float(np.max(np.abs(cmul_off)) / math.sqrt(p))
    rms_cmul_sqrtp = float(np.sqrt(np.mean(cmul_off ** 2)) / math.sqrt(p))

    # Map alpha -> C_mul(alpha)
    cmul_by_alpha = {pows[t]: float(cmul[t]) for t in range(pm1)}

    # Multiplicative energy of A_0 \ {0}
    ind0 = (g_mul > 0.5).astype(np.float64)
    M0 = float(ind0.sum())
    E0_mul = float(np.sum(np.abs(np.fft.fft(ind0)) ** 4) / pm1)
    rand0 = (M0 ** 4) / pm1 + 2.0 * (M0 ** 2) * (1.0 - M0 / pm1) ** 2
    E0_mul_rat = E0_mul / rand0 if rand0 > 0 else 0.0

    # Signed multiplicative energy off-diagonal / |V|^2
    V_nz = float(np.sum(np.abs(g_mul) > 0.5))
    sgn_Emul_off = float(np.sum(cmul_off ** 2) / (V_nz ** 2))

    return {
        "max_Cmul_sqrtp": max_cmul_sqrtp,
        "rms_Cmul_sqrtp": rms_cmul_sqrtp,
        "E0_mul_rat": E0_mul_rat,
        "sgn_Emul_off": sgn_Emul_off,
        "cmul_by_alpha": cmul_by_alpha,
    }

def circulant_fence_diagnostic(p: int, n: int, pt_of_k, y_even_only=False):
    """
    Exact Stage-C circulant measure m_{c,0}(d) on Z/nZ for ALL nonzero shifts c in 1..p-1
    (using x-only unsigned s(P)=1 AND odd y_even s(P)=(-1)^y).
    Compare:
      - true pointwise max_{alpha != 0} |lambda_alpha(c, 0)|  (scales ~ n^{-1/2}!)
      - Schatten-4 proxy (sum_{alpha!=0} |lambda|^4)^{1/4}    (scales ~ n^{-1/4}, Stage C!)
      - Schatten-6 proxy (sum_{alpha!=0} |lambda|^6)^{1/6}    (scales ~ n^{-1/3}, Deligne surface!)
      - Schatten-8 proxy (sum_{alpha!=0} |lambda|^8)^{1/8}    (scales ~ n^{-3/8}!)
      - Satoshi's fixed alpha_* = (n-1)/2: max_c |lambda_{alpha_*}(c)| and RMS_c |lambda_{alpha_*}(c)|!
    """
    # Map x -> list of (k, s_ev)
    x_to_ks = [[] for _ in range(p)]
    for k in range(1, n):
        x, y = pt_of_k[k]
        s = 1.0 if (y % 2 == 0) else -1.0
        x_to_ks[x].append((k, s))

    # Sample up to 60 distinct nonzero shifts c (deterministic stride) for speed, OR all c if p <= 600
    step = 1 if p <= 600 else max(1, (p - 1) // 80)
    shifts = list(range(1, p, step))
    alpha_star = (n - 1) // 2

    max_pt_list = []
    s4_list = []
    s6_list = []
    s8_list = []
    astar_list = []

    for c in shifts:
        m = np.zeros(n, dtype=np.float64)
        for x in range(p):
            pts1 = x_to_ks[x]
            if not pts1:
                continue
            pts2 = x_to_ks[(x + c) % p]
            if not pts2:
                continue
            for k1, s1 in pts1:
                for k2, s2 in pts2:
                    m[(k2 - k1) % n] += (s1 * s2) / n
        # Eigenvalues lambda_alpha = FFT(m)[alpha]
        lam = np.fft.fft(m)
        lam_nz = np.abs(lam[1:])
        max_pt_list.append(float(np.max(lam_nz)))
        s4_list.append(float(np.sum(lam_nz ** 4) ** 0.25))
        s6_list.append(float(np.sum(lam_nz ** 6) ** (1.0 / 6.0)))
        s8_list.append(float(np.sum(lam_nz ** 8) ** 0.125))
        astar_list.append(float(abs(lam[alpha_star])))

    return {
        "n_shifts": len(shifts),
        "mean_max_pt": float(np.mean(max_pt_list)),
        "mean_s4": float(np.mean(s4_list)),
        "mean_s6": float(np.mean(s6_list)),
        "mean_s8": float(np.mean(s8_list)),
        "max_astar": float(np.max(astar_list)),
        "rms_astar": float(np.sqrt(np.mean(np.array(astar_list) ** 2))),
    }

def main():
    t0 = time.time()
    targets = [(8, 257), (9, 521), (10, 1031), (11, 2063)]

    print("=" * 114)
    print("TRACK 1 (BOUNTY #2C) — ERASER TEST 2A: MULTIPLICATIVE SHIFTS (x -> alpha*x), GLV (beta*x), & GROUP ACTIONS")
    print("=" * 114)

    for b_bits, targ in targets:
        p, (a0, b0, n_good), (a1, b1, n_anom) = find_matched_curves(targ)
        G_good, k_of_pt_good, pt_of_k_good = build_full_curve(p, a0, b0, n_good)
        G_anom, k_of_pt_anom, pt_of_k_anom = build_full_curve(p, a1, b1, p)

        # Smart lift on Anom
        b1_lift = b1
        for delta in range(p):
            cand_b = (b1 + delta * p) % (p * p)
            G_lift = hensel_lift_point(G_anom[0], G_anom[1], a1, cand_b, p)
            phi_G = smart_kernel_mul(p, G_lift, a1, cand_b, p)
            if phi_G != 0:
                b1_lift = cand_b
                break
        z_of_k_anom = [0] * p
        for k in range(1, p):
            z_of_k_anom[k] = (k * phi_G) % p

        # Build sign vectors g in {-1, 0, +1}^p
        g_good = np.zeros(p, dtype=np.float64)
        for (x, y), k in k_of_pt_good.items():
            if y % 2 == 0:
                g_good[x] = -1.0 if (k % 2 == 1) else 1.0
        g_anom_raw = np.zeros(p, dtype=np.float64)
        for (x, y), k in k_of_pt_anom.items():
            if y % 2 == 0:
                g_anom_raw[x] = -1.0 if (k % 2 == 1) else 1.0
        g_anom_smart = np.zeros(p, dtype=np.float64)
        for k in range(1, p):
            g_anom_smart[z_of_k_anom[k]] = -1.0 if (k % 2 == 1) else 1.0

        # Multiplicative shift stats
        ms_good = multiplicative_shift_stats(g_good, p)
        ms_anom_raw = multiplicative_shift_stats(g_anom_raw, p)
        ms_anom_smart = multiplicative_shift_stats(g_anom_smart, p)

        # GLV cube root beta mod p and corresponding lambda mod n_good
        beta = find_cube_root_mod(p)
        # Find lambda such that (beta * x(G), y(G)) = lambda * G
        gx, gy = G_good
        lam_glv = k_of_pt_good[((beta * gx) % p, gy)]
        assert (lam_glv * lam_glv + lam_glv + 1) % n_good == 0

        # Check GLV correlation C_mul(beta) and GLV 3-orbit parity XOR!
        c_glv = ms_good["cmul_by_alpha"][beta] / math.sqrt(p)
        c_neg1_smart = ms_anom_smart["cmul_by_alpha"][p - 1] / math.sqrt(p)
        c_2_smart = ms_anom_smart["cmul_by_alpha"][2] / math.sqrt(p)

        # GLV triple parity XOR: for each x with y_even (and x != 0), look at {k, lam*k mod n, lam^2*k mod n}
        xor_1_cnt = 0
        orbit_cnt = 0
        for (x, y), k in k_of_pt_good.items():
            if y % 2 == 0 and x != 0:
                k2 = (lam_glv * k) % n_good
                k3 = (lam_glv * k2) % n_good
                # Sum k + k2 + k3 is either n_good (odd => XOR=1) or 2*n_good (even => XOR=0)
                xor_val = (k % 2) ^ (k2 % 2) ^ (k3 % 2)
                xor_1_cnt += xor_val
                orbit_cnt += 1
        glv_xor1_frac = xor_1_cnt / orbit_cnt if orbit_cnt > 0 else 0.0

        # Group-action displacement spread under parity-preserving Q -> Q + 2G!
        # Count distinct coordinate displacements Delta_coord = coord(Q + 2G) - coord(Q) mod p, and max multiplicity!
        disp_good = {}
        for k in range(1, n_good - 2):
            dx = (pt_of_k_good[k + 2][0] - pt_of_k_good[k][0]) % p
            disp_good[dx] = disp_good.get(dx, 0) + 1
        disp_anom_raw = {}
        for k in range(1, p - 2):
            dx = (pt_of_k_anom[k + 2][0] - pt_of_k_anom[k][0]) % p
            disp_anom_raw[dx] = disp_anom_raw.get(dx, 0) + 1
        disp_anom_smart = {}
        for k in range(1, p - 2):
            dz = (z_of_k_anom[k + 2] - z_of_k_anom[k]) % p
            disp_anom_smart[dz] = disp_anom_smart.get(dz, 0) + 1

        # Group-action pairings: Q -> 2Q, Q -> 3Q, Q -> pQ on Good vs Anom!
        # Correlation of lsb(k) with lsb(m*k mod n) across all 1 <= k < n
        def corr_mul_k(m_mult, n_ord):
            s = 0
            cnt = 0
            for k in range(1, n_ord):
                mk = (m_mult * k) % n_ord
                if mk == 0:
                    continue
                s += (1 if k % 2 == 0 else -1) * (1 if mk % 2 == 0 else -1)
                cnt += 1
            return s / cnt if cnt > 0 else 0.0

        c_2Q_good = corr_mul_k(2, n_good)
        c_3Q_good = corr_mul_k(3, n_good)
        # Q -> pQ: on Anom (n=p), p*Q = O for 100% of points! On Good (n != p), p*Q = (p mod n)*Q!
        p_mod_ngood = p % n_good
        p_kill_good = 0.0
        p_kill_anom = 1.0  # 100% of points annihilated by p*Q = O!

        print(f"\n[b={b_bits}, p={p}, n_good={n_good}, GLV beta={beta}, lam={lam_glv}]")
        print(f"  Multiplicative shifts (x -> alpha*x):")
        print(f"    Good_j0_RawX : max|Cmul|/√p={ms_good['max_Cmul_sqrtp']:6.3f}, rms/√p={ms_good['rms_Cmul_sqrtp']:5.3f}, "
              f"E0_mul/rnd={ms_good['E0_mul_rat']:.3f}, sgnEmul_off={ms_good['sgn_Emul_off']:6.2f} | "
              f"GLV Cmul(beta)/√p={c_glv:+.3f}, GLV-triple XOR=1 frac={glv_xor1_frac:.4f}")
        print(f"    Anom_RawX    : max|Cmul|/√p={ms_anom_raw['max_Cmul_sqrtp']:6.3f}, rms/√p={ms_anom_raw['rms_Cmul_sqrtp']:5.3f}, "
              f"E0_mul/rnd={ms_anom_raw['E0_mul_rat']:.3f}, sgnEmul_off={ms_anom_raw['sgn_Emul_off']:6.2f}")
        print(f"    Anom_SmartZ  : max|Cmul|/√p={ms_anom_smart['max_Cmul_sqrtp']:6.3f}, rms/√p={ms_anom_smart['rms_Cmul_sqrtp']:5.3f}, "
              f"E0_mul/rnd={ms_anom_smart['E0_mul_rat']:.3f}, sgnEmul_off={ms_anom_smart['sgn_Emul_off']:6.2f} | "
              f"Cmul(-1)/√p={c_neg1_smart:+.2f}, Cmul(2)/√p={c_2_smart:+.3f}")
        print(f"  Parity-preserving +2G coordinate displacement spread (Delta_coord = coord(Q+2G) - coord(Q)):")
        print(f"    Good_j0_RawX : {len(disp_good):4d}/{p} distinct shifts, max_mult={max(disp_good.values()):4d} (Bezout <= 8 incl ±y)")
        print(f"    Anom_RawX    : {len(disp_anom_raw):4d}/{p} distinct shifts, max_mult={max(disp_anom_raw.values()):4d}")
        print(f"    Anom_SmartZ  : {len(disp_anom_smart):4d}/{p} distinct shifts, max_mult={max(disp_anom_smart.values()):4d} (RIGID TRANSLATION!)")
        print(f"  Group-action pairings: corr(lsb(k), lsb(2k))={c_2Q_good:+.4f}, corr(lsb(k), lsb(3k))={c_3Q_good:+.4f} "
              f"| Q -> p*Q: Good hits O on {p_kill_good*100:.0f}% (p mod n={p_mod_ngood}), Anom hits O on {p_kill_anom*100:.0f}%!")

    print("\n" + "=" * 114)
    print("TRACK 1 (BOUNTY #2C) — ERASER TEST 2B: STAGE-C CIRCULANT EXPONENT FENCE (n^{-1/4} vs n^{-1/3} vs n^{-3/8} vs n^{-1/2})")
    print("=" * 114)
    hdr = (f"{'p':>5} {'n':>5} {'#c':>4} | "
           f"{'max|lam|*n^.5':>13} {'rms_a* *n^.5':>12} {'max_a* *n^.5':>12} | "
           f"{'S4*n^(1/4)':>10} {'S6*n^(1/3)':>10} {'S8*n^(3/8)':>10}")
    print(hdr)
    print("-" * len(hdr))
    for b_bits, targ in targets:
        p, (a0, b0, n_good), _ = find_matched_curves(targ)
        _, _, pt_of_k_good = build_full_curve(p, a0, b0, n_good)
        diag = circulant_fence_diagnostic(p, n_good, pt_of_k_good)
        print(f"{p:5d} {n_good:5d} {diag['n_shifts']:4d} | "
              f"{diag['mean_max_pt'] * (n_good ** 0.5):13.3f} "
              f"{diag['rms_astar'] * (n_good ** 0.5):12.3f} "
              f"{diag['max_astar'] * (n_good ** 0.5):12.3f} | "
              f"{diag['mean_s4'] * (n_good ** 0.25):10.3f} "
              f"{diag['mean_s6'] * (n_good ** (1/3)):10.3f} "
              f"{diag['mean_s8'] * (n_good ** 0.375):10.3f}")

    print(f"\nDone in {time.time() - t0:.2f}s (single-threaded).")

if __name__ == "__main__":
    main()
