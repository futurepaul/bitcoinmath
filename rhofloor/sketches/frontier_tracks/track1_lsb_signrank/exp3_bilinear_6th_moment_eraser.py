#!/usr/bin/env python3
r"""
Track 1 (Bounty #2C) — Eraser Test 3:
Testing the Brand-New 2D Bilinear 6th-Moment / 1D-Curve Fiber F_{U,V} Hypothesis for
UNWEIGHTED Shifted Pair Correlation C_2(c) = sum_{x} (-1)^{k(x) + k(x+c)}!

Hypothesis to TRY TO KILL:
  Let S_c = { (P, Q) in (E \ {O})^2 : x(Q) = x(P) + c } subset E x E (size ~ n).
  For odd sign s(P) = (-1)^{y(P)} (or QR(y/p), or centered unsigned s(P)=1):
    B_{alpha, beta}(c) = sum_{(P, Q) in S_c} s(P) s(Q) e_n(alpha*k(P) + beta*k(Q)).
  By 2D Parseval on E x E:
    sum_{alpha, beta} |B_{alpha, beta}(c)|^6 = n^2 * sum_{(U, V) in E x E} |r_3(U, V)|^2,
  where r_3(U, V) = sum_{z1+z2+z3 = (U, V) in S_c^3} s(z1) s(z2) s(z3) is a sum over
  the 1-DIMENSIONAL algebraic fiber F_{U,V} = {(z1, z2, z3) in S_c^3 : P1+P2+P3=U, Q1+Q2+Q3=V}!

  Kill test:
  1. For generic (U, V) not in S_c (and not a special degenerate locus), does |r_3(U, V) - mean|
     stay O(sqrt(p)), or does F_{U,V} split / have extra O(n) fibers?
  2. Does (1 / n^5) * sum_{(alpha, beta) != (0,0)} |B_{alpha, beta}(c)|^6 stay O(1) as p grows
     (implying max_{(alpha,beta)!=(0,0)} |B_{alpha,beta}| <= O(n^{5/6}) and hence UNWEIGHTED
     |C_2(c)| <= O(n^{5/6} log^2 n)!!)?
  3. Does Anom_SmartZ (n = p) blow up by Theta(n^2) (ratio ~ n^2 instead of O(1))?
  4. Also check C_mul(3), C_mul(5), C_mul(7) on Anom_SmartZ vs Good_j0_RawX!
"""

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import math
import time
import numpy as np
from exp1_good_vs_anom_eraser import (
    is_prime,
    ec_order_fp,
    ec_points_fp,
    ec_add_mod,
    find_matched_curves,
    hensel_lift_point,
    smart_kernel_mul,
)

def build_curve(p, a, b, n):
    pts = ec_points_fp(p, a, b)
    assert len(pts) + 1 == n
    G = next(P for P in pts if P[1] != 0)
    pt_of_k = [None] * n
    cur = G
    for k in range(1, n):
        pt_of_k[k] = cur
        cur = ec_add_mod(cur, G, a, p)
    return G, pt_of_k

def test_bilinear_6th_moment(p: int, n: int, pt_of_k, label: str, n_shifts: int = 8, smart_z=None):
    """
    Build the n x n matrix A[k1, k2] = weight of (k1*G, k2*G) in S_c.
    2D FFT gives B[alpha, beta] = sum A[k1, k2] e_n(-(alpha*k1 + beta*k2)).
    Then:
      sum |B|^6 / n^5  (excluding (0,0) for unsigned mode!)
      and r_3(U, V) = IFFT2(B^3) = exact 3-fold convolution on E x E!
    """
    if smart_z is None:
        x_to_ks = [[] for _ in range(p)]
        for k in range(1, n):
            x, y = pt_of_k[k]
            s_ev = 1.0 if (y % 2 == 0) else -1.0
            s_qr = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
            x_to_ks[x].append((k, s_ev, s_qr))
    else:
        x_to_ks = [[] for _ in range(p)]
        for k in range(1, n):
            z = smart_z[k]
            x_to_ks[z].append((k, 1.0, 1.0))

    shifts = [1 + (i * (p - 2)) // max(1, n_shifts) for i in range(n_shifts)]
    shifts = sorted(set(c for c in shifts if 1 <= c < p))

    results = {}
    for mode in ["unsigned_s1", "odd_yeven", "odd_QR"]:
        if smart_z is not None and mode != "unsigned_s1":
            continue
        m6_over_n5_list = []
        maxB_over_n56_list = []
        maxB_over_n12_list = []
        max_r3_generic_sqrtp_list = []
        r3_big_count_list = []
        r3_diag_max_over_n_list = []

        for c in shifts:
            A = np.zeros((n, n), dtype=np.float64)
            S_c_set = set()
            for x in range(p):
                pts1 = x_to_ks[x]
                if not pts1:
                    continue
                pts2 = x_to_ks[(x + c) % p]
                if not pts2:
                    continue
                for k1, sev1, sqr1 in pts1:
                    for k2, sev2, sqr2 in pts2:
                        S_c_set.add((k1, k2))
                        if mode == "unsigned_s1":
                            w = 1.0
                        elif mode == "odd_yeven":
                            w = sev1 * sev2
                        else:
                            w = sqr1 * sqr2
                        A[k1, k2] += w

            B = np.fft.fft2(A)
            # Zero out (0,0) DC mode so unsigned_s1 measures centered r_3(U,V) - mean!
            B_cent = B.copy()
            B_cent[0, 0] = 0.0
            absB = np.abs(B_cent)
            m6_over_n5 = float(np.sum(absB ** 6) / (n ** 5))
            maxB = float(np.max(absB))
            m6_over_n5_list.append(m6_over_n5)
            maxB_over_n56_list.append(maxB / (n ** (5.0 / 6.0)))
            maxB_over_n12_list.append(maxB / (n ** 0.5))

            # Exact 3-fold convolution r3_cent(U, V) = IFFT2(B_cent^3)
            # Notice: B^3[0,0] = (sum A)^3, so IFFT2(B^3) - mean = IFFT2(B_cent^3)!
            r3_cent = np.fft.ifft2(B_cent ** 3).real

            # Separate S_c (and {0}x{0}?) from generic (U, V)
            mask_Sc = np.zeros((n, n), dtype=bool)
            for (k1, k2) in S_c_set:
                mask_Sc[k1, k2] = True
            # Also check if there is ANY other locus where |r3_cent| > 10*sqrt(p)
            r3_on_Sc = np.abs(r3_cent[mask_Sc])
            r3_off_Sc = np.abs(r3_cent[~mask_Sc])
            max_gen = float(np.max(r3_off_Sc)) / math.sqrt(p) if r3_off_Sc.size > 0 else 0.0
            big_off = int(np.sum(r3_off_Sc > 0.25 * n))
            max_diag = float(np.max(r3_on_Sc)) / n if r3_on_Sc.size > 0 else 0.0

            max_r3_generic_sqrtp_list.append(max_gen)
            r3_big_count_list.append(big_off)
            r3_diag_max_over_n_list.append(max_diag)

        results[mode] = {
            "max_m6_n5": max(m6_over_n5_list),
            "mean_m6_n5": float(np.mean(m6_over_n5_list)),
            "maxB_n56": max(maxB_over_n56_list),
            "maxB_n12": max(maxB_over_n12_list),
            "max_r3_off_sqrtp": max(max_r3_generic_sqrtp_list),
            "max_big_off": max(r3_big_count_list),
            "max_r3_Sc_over_n": max(r3_diag_max_over_n_list),
        }
    return results

def main():
    t0 = time.time()
    # Small primes p = 7 mod 12 where n x n 2D FFT is instant (n <= 300)
    targets = [43, 67, 103, 139, 199, 283]

    print("=" * 118)
    print("TRACK 1 (BOUNTY #2C) — ERASER TEST 3: 2D BILINEAR 6TH-MOMENT & 1D-CURVE FIBER F_{U,V} FOR UNWEIGHTED C_2(c)!")
    print("Goal: Kill or verify sum_{(a,b)!=(0,0)} |B_{a,b}(c)|^6 / n^5 = O(1)  ==>  UNWEIGHTED |C_2(c)| <= O(n^{5/6} log^2 n)!")
    print("=" * 118)

    hdr = (f"{'p':>4} {'n':>4} {'Model':<14} {'Mode':<12} | "
           f"{'mean(M6/n^5)':>12} {'max(M6/n^5)':>11} | "
           f"{'maxB/n^(5/6)':>12} {'maxB/n^.5':>9} | "
           f"{'max|r3off|/√p':>13} {'#off>n/4':>8} {'max|r3Sc|/n':>11}")
    print(hdr)
    print("-" * len(hdr))

    for targ in targets:
        p, (a0, b0, n_good), (a1, b1, n_anom) = find_matched_curves(targ)
        _, pt_good = build_curve(p, a0, b0, n_good)
        G_anom, pt_anom = build_curve(p, a1, b1, p)

        # Smart lift on Anom
        phi_G = 0
        for delta in range(p):
            cand_b = (b1 + delta * p) % (p * p)
            G_lift = hensel_lift_point(G_anom[0], G_anom[1], a1, cand_b, p)
            phi_G = smart_kernel_mul(p, G_lift, a1, cand_b, p)
            if phi_G != 0:
                break
        smart_z = [0] + [(k * phi_G) % p for k in range(1, p)]

        n_sh = 10 if p <= 150 else 5
        res_good = test_bilinear_6th_moment(p, n_good, pt_good, "Good_j0", n_shifts=n_sh)
        res_anom_raw = test_bilinear_6th_moment(p, p, pt_anom, "Anom_RawX", n_shifts=n_sh)
        res_smart = test_bilinear_6th_moment(p, p, pt_anom, "Anom_SmartZ", n_shifts=3, smart_z=smart_z)

        for mode in ["unsigned_s1", "odd_yeven", "odd_QR"]:
            r = res_good[mode]
            print(f"{p:4d} {n_good:4d} {'Good_j0_RawX':<14} {mode:<12} | "
                  f"{r['mean_m6_n5']:12.3f} {r['max_m6_n5']:11.3f} | "
                  f"{r['maxB_n56']:12.3f} {r['maxB_n12']:9.3f} | "
                  f"{r['max_r3_off_sqrtp']:13.3f} {r['max_big_off']:8d} {r['max_r3_Sc_over_n']:11.3f}")
        r = res_anom_raw["odd_QR"]
        print(f"{p:4d} {p:4d} {'Anom_RawX':<14} {'odd_QR':<12} | "
              f"{r['mean_m6_n5']:12.3f} {r['max_m6_n5']:11.3f} | "
              f"{r['maxB_n56']:12.3f} {r['maxB_n12']:9.3f} | "
              f"{r['max_r3_off_sqrtp']:13.3f} {r['max_big_off']:8d} {r['max_r3_Sc_over_n']:11.3f}")
        r = res_smart["unsigned_s1"]
        print(f"{p:4d} {p:4d} {'Anom_SmartZ':<14} {'unsigned_s1':<12} | "
              f"{r['mean_m6_n5']:12.1f} {r['max_m6_n5']:11.1f} | "
              f"{r['maxB_n56']:12.3f} {r['maxB_n12']:9.3f} | "
              f"{r['max_r3_off_sqrtp']:13.1f} {r['max_big_off']:8d} {r['max_r3_Sc_over_n']:11.3f}")
        print("-" * len(hdr))

    # Bonus quick check: C_mul(m) for odd m = 3, 5, 7 on Anom_SmartZ vs Good_j0_RawX at p = 2143
    p, (a0, b0, n_good), (a1, b1, _) = find_matched_curves(2063)
    _, pt_good = build_curve(p, a0, b0, n_good)
    G_anom, pt_anom = build_curve(p, a1, b1, p)
    for delta in range(p):
        cand_b = (b1 + delta * p) % (p * p)
        phi_G = smart_kernel_mul(p, hensel_lift_point(G_anom[0], G_anom[1], a1, cand_b, p), a1, cand_b, p)
        if phi_G != 0:
            break
    g_good = np.zeros(p)
    for k in range(1, n_good):
        x, y = pt_good[k]
        if y % 2 == 0:
            g_good[x] = -1.0 if k % 2 == 1 else 1.0
    g_smart = np.zeros(p)
    for k in range(1, p):
        g_smart[(k * phi_G) % p] = -1.0 if k % 2 == 1 else 1.0
    print(f"\n[Bonus check at p={p}] Multiplicative shifts x -> m*x for small odd m = 3, 5, 7:")
    for m in [3, 5, 7]:
        c_g = sum(g_good[x] * g_good[(m * x) % p] for x in range(1, p))
        c_s = sum(g_smart[x] * g_smart[(m * x) % p] for x in range(1, p))
        print(f"  m={m}: Good_j0 C_mul(m)/p = {c_g/p:+.4f} ({c_g/math.sqrt(p):+.2f} √p)  |  "
              f"Anom_SmartZ C_mul(m)/p = {c_s/p:+.4f} (exact theory +1/{m} = +{1/m:.4f}!)")

    print(f"\nDone in {time.time() - t0:.2f}s (single-threaded).")

if __name__ == "__main__":
    main()
