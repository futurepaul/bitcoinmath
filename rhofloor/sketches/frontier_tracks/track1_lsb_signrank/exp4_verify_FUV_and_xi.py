#!/usr/bin/env python3
"""
Track 1 (Bounty #2C) — Eraser Test 4:
Stress-testing the Brand-New 1D-Curve 6th-Moment Fiber F_{U,V} for UNWEIGHTED C_2(c, xi)!

Checks:
  1. Scaling up to p = 439, 571 (plus earlier primes) for BOTH xi = 0 AND xi != 0!
  2. Exact anatomy of outliers of |r_3(U, V)| off S_c: is there ANY hidden 1D locus besides S_c
     (and possibly U=O or V=O or 2-torsion)? Let's check top-10 values of |r_3(U, V)| outside S_c!
  3. Direct check of the full 4-piece expansion of 1_{y_even}(P) 1_{y_even}(Q) = (1 + s(P))(1 + s(Q))/4
     (including the mixed (1, s) and (s, 1) terms and the axes alpha = 0, beta = 0!).
"""

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import math
import time
import numpy as np
from exp1_good_vs_anom_eraser import find_matched_curves
from exp3_bilinear_6th_moment_eraser import build_curve

def inspect_FUV(p: int, n: int, pt_of_k, c: int, xi: int, mode: str):
    x_to_ks = [[] for _ in range(p)]
    for k in range(1, n):
        x, y = pt_of_k[k]
        s_ev = 1.0 if (y % 2 == 0) else -1.0
        s_qr = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
        x_to_ks[x].append((k, s_ev, s_qr))

    A = np.zeros((n, n), dtype=np.complex128)
    S_c_set = set()
    for x in range(p):
        pts1 = x_to_ks[x]
        if not pts1:
            continue
        pts2 = x_to_ks[(x + c) % p]
        if not pts2:
            continue
        phase = np.exp(2j * math.pi * ((xi * x) % p) / p) if xi != 0 else 1.0
        for k1, sev1, sqr1 in pts1:
            for k2, sev2, sqr2 in pts2:
                S_c_set.add((k1, k2))
                if mode == "1_1":
                    w = 1.0
                elif mode == "s_s_QR":
                    w = sqr1 * sqr2
                elif mode == "1_s_QR":
                    w = sqr2
                elif mode == "s_s_ev":
                    w = sev1 * sev2
                elif mode == "1_s_ev":
                    w = sev2
                else:
                    raise ValueError(mode)
                A[k1, k2] += phase * w

    B = np.fft.fft2(A)
    # Zero DC only for xi==0, mode=="1_1"
    B_cent = B.copy()
    if xi == 0 and mode == "1_1":
        B_cent[0, 0] = 0.0
    absB = np.abs(B_cent)
    m6_n5 = float(np.sum(absB ** 6) / (n ** 5))
    maxB_n56 = float(np.max(absB) / (n ** (5.0 / 6.0)))
    maxB_n12 = float(np.max(absB) / (n ** 0.5))

    # Check axes alpha=0 or beta=0 separately!
    max_axis_n12 = float(max(np.max(absB[0, :]), np.max(absB[:, 0])) / (n ** 0.5))

    # Exact 3-fold convolution r3_cent(U, V) = IFFT2(B_cent^3)
    r3 = np.fft.ifft2(B_cent ** 3)
    abs_r3 = np.abs(r3)

    mask_Sc = np.zeros((n, n), dtype=bool)
    for (k1, k2) in S_c_set:
        mask_Sc[k1, k2] = True
    # Also check symmetric flips (k1, -k2) etc.
    mask_Sc_ext = mask_Sc.copy()
    for (k1, k2) in S_c_set:
        mask_Sc_ext[(-k1) % n, k2] = True
        mask_Sc_ext[k1, (-k2) % n] = True
        mask_Sc_ext[(-k1) % n, (-k2) % n] = True

    off_vals = abs_r3[~mask_Sc]
    off_ext_vals = abs_r3[~mask_Sc_ext]
    on_Sc_vals = abs_r3[mask_Sc]

    # Top 3 off-Sc locations
    flat_idx = np.argsort(abs_r3.ravel())[::-1]
    top_off = []
    for idx in flat_idx:
        u, v = divmod(int(idx), n)
        if not mask_Sc[u, v]:
            top_off.append((u, v, float(abs_r3[u, v]) / math.sqrt(p)))
            if len(top_off) >= 3:
                break

    return {
        "m6_n5": m6_n5,
        "maxB_n56": maxB_n56,
        "maxB_n12": maxB_n12,
        "max_axis_n12": max_axis_n12,
        "max_r3_onSc_n": float(np.max(on_Sc_vals) / n),
        "max_r3_off_sqrtp": float(np.max(off_vals) / math.sqrt(p)),
        "p99_r3_off_sqrtp": float(np.percentile(off_vals, 99) / math.sqrt(p)),
        "max_r3_offExt_sqrtp": float(np.max(off_ext_vals) / math.sqrt(p)),
        "top_off": top_off,
    }

def main():
    t0 = time.time()
    targets = [67, 139, 283, 439, 571]

    print("=" * 118)
    print("TRACK 1 (BOUNTY #2C) — ERASER TEST 4: DEEP STRESS-TEST OF 1D CURVE F_{U,V} (xi = 0 AND xi != 0, ALL 4 PIECES!)")
    print("=" * 118)
    hdr = (f"{'p':>4} {'n':>4} {'xi':>3} {'mode':<8} | {'M6/n^5':>8} {'maxB/n^5/6':>10} {'maxB/n^.5':>9} "
           f"{'axis/n^.5':>9} | {'onSc/n':>7} {'off/√p':>7} {'p99/√p':>7} {'top_off (u,v,val/√p)'}")
    print(hdr)
    print("-" * len(hdr))

    for targ in targets:
        p, (a0, b0, n_good), _ = find_matched_curves(targ)
        _, pt_good = build_curve(p, a0, b0, n_good)
        c = 7 % p
        for xi in [0, 13 % p]:
            for mode in ["1_1", "s_s_QR", "1_s_QR", "s_s_ev"]:
                r = inspect_FUV(p, n_good, pt_good, c, xi, mode)
                top_str = ", ".join(f"({u},{v}:{val:.1f})" for u, v, val in r["top_off"][:2])
                print(f"{p:4d} {n_good:4d} {xi:3d} {mode:<8} | {r['m6_n5']:8.3f} {r['maxB_n56']:10.3f} "
                      f"{r['maxB_n12']:9.3f} {r['max_axis_n12']:9.3f} | "
                      f"{r['max_r3_onSc_n']:7.3f} {r['max_r3_off_sqrtp']:7.2f} {r['p99_r3_off_sqrtp']:7.2f} {top_str}")
        print("-" * len(hdr))

    print(f"Done in {time.time() - t0:.2f}s (single-threaded).")

if __name__ == "__main__":
    main()
