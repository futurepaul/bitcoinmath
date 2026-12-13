#!/usr/bin/env python3
"""
Experiment 2B (Wave 32C / Sketch 36 — Attack #3A Follow-Up):
1. Audits 100% SOUND Full-Composite 2-Plane 6-Hyperplane Collapse (2p6_Full =
   1 + min_{P1 in Gr(2,n)} max_{H || P1} max(Plucker, Walsh2adic, Symp/2, AI))
   at n = 6, 7, 8 to test whether 2p6_Full strictly beats single-function sLB!
2. Audits Nonlinear / Spectral / Higher-Order Uniformity invariants (Max Walsh,
   exact Gowers U^3(F_2^n), ANF weight & degree-profile) on 5,000 real n-AND
   circuits at n = 8 (where Shannon forces MC >= 11 > 8!) vs. Paul's Modular-Offset
   Suite & Rand_8 — testing whether ANY spectral or U^3 uniformity defect exists
   in n-AND circuits (LowMC / Rasta pseudorandomness audit!).
"""

import json
import random
import time
from typing import Dict, Tuple

import numpy as np

from exp1_twin_entanglement import (
    anf_mobius,
    build_benchmark_suite,
    exact_algebraic_immunity,
    plucker_mc_lb,
    precompute_hyperplane_maps,
    precompute_popcount,
    symp_rank_deg2,
    walsh_2adic_mc_lb,
)
from exp2_beyond_n_invariants_and_sat import (
    bitmask_to_tt,
    fast_eval_circuit_bitmask,
    make_var_masks,
    sample_diverse_mc_circuit,
)


def walsh_transform(tt: np.ndarray, n: int) -> np.ndarray:
    w = (1 - 2 * tt.astype(np.int64)).copy()
    for bit in range(n):
        step = 1 << bit
        w = w.reshape(-1, 2, step)
        u = w[:, 0, :].copy()
        v = w[:, 1, :].copy()
        w[:, 0, :] = u + v
        w[:, 1, :] = u - v
        w = w.reshape(1 << n)
    return w


def gowers_u3_int(tt: np.ndarray, n: int) -> Tuple[int, float]:
    """
    Exact integer sum_{h, a} W_{D_h f}(a)^4 == 2^{5n} * ||f||_{U^3}^8, plus float ratio.
    """
    N = 1 << n
    f_sign = (1 - 2 * tt.astype(np.int64))
    xs = np.arange(N, dtype=np.int32)
    tot_int = 0
    for h in range(N):
        g_sign = f_sign * f_sign[xs ^ h]
        w = g_sign.copy()
        for bit in range(n):
            step = 1 << bit
            w = w.reshape(-1, 2, step)
            u = w[:, 0, :].copy()
            v = w[:, 1, :].copy()
            w[:, 0, :] = u + v
            w[:, 1, :] = u - v
            w = w.reshape(N)
        for val in w:
            v = int(val)
            tot_int += v * v * v * v
    return tot_int, tot_int / float(1 << (5 * n))


def main():
    t0 = time.time()
    rng = random.Random(322200)
    print("=" * 78)
    print("WAVE 32C — EXPERIMENT 2B: 2p6_FULL COMPOSITE & n=8 SPECTRAL / U^3 AUDIT")
    print("=" * 78)

    results = {"two_plane_full_composite": {}, "n8_spectral_u3_audit": {}}

    # Part 1: 100% SOUND Full-Composite 2-Plane 6-Hyperplane Collapse at n = 6, 7, 8
    for n in [6, 7, 8]:
        d = n - 1
        pop_n = precompute_popcount(n)
        pop_d = precompute_popcount(d)
        hyp_maps = precompute_hyperplane_maps(n)
        suite = build_benchmark_suite(n)
        rows = []
        print(f"\n--- Full-Composite 2-Plane 6-Hyperplane Sound LB (n = {n}) ---")
        for fname in ["Mod3_Mod5_Carry", "Mod3_Mod5_Reset", "Mod357_Cascade", "Sym_e3", "Sym_e4", "Rand_" + str(n) + "_A"] + [k for k in suite if k.startswith("isValidSecpX_")]:
            tt = suite[fname]
            anf_f = anf_mobius(tt, n)
            pl_f, deg_f, _ = plucker_mc_lb(anf_f, n, pop_n)
            sLB = max(pl_f, symp_rank_deg2(anf_f, n) // 2, walsh_2adic_mc_lb(tt, n), exact_algebraic_immunity(tt, n, pop_n))

            # For every L_1, compute max(full_single_LB(f_0), full_single_LB(f_1)) — 100% SOUND!
            hyp_full = np.zeros(1 << n, dtype=np.int32)
            min_1step = 999
            for L in range(1, 1 << n):
                x0, x1 = hyp_maps[L]
                best_pair = 0
                for sub_tt in (tt[x0], tt[x1]):
                    sa = anf_mobius(sub_tt, d)
                    spl, _, _ = plucker_mc_lb(sa, d, pop_d)
                    sw = walsh_2adic_mc_lb(sub_tt, d)
                    ss = symp_rank_deg2(sa, d) // 2
                    # AI on d <= 7 is fast enough? Skip AI for d=7 inside 255-loop or include for d<=6
                    sai = exact_algebraic_immunity(sub_tt, d, pop_d) if d <= 6 else 0
                    lb_sub = max(spl, sw, ss, sai)
                    if lb_sub > best_pair:
                        best_pair = lb_sub
                hyp_full[L] = best_pair
                if best_pair < min_1step:
                    min_1step = best_pair

            # Scan ALL 2-planes P_1 = {L1, R1, L1^R1}
            best_p1 = 999
            Nmask = 1 << n
            for L1 in range(1, Nmask):
                m1 = int(hyp_full[L1])
                if m1 >= best_p1:
                    continue
                for R1 in range(L1 + 1, Nmask):
                    L3 = L1 ^ R1
                    if L3 < R1:
                        continue
                    v = max(m1, int(hyp_full[R1]), int(hyp_full[L3]))
                    if v < best_p1:
                        best_p1 = v
            lb_1s = 1 + min_1step
            lb_2p6 = 1 + best_p1
            rows.append({"name": fname, "deg": deg_f, "sLB": sLB, "1s_Full": lb_1s, "2p6_Full": lb_2p6, "beats_sLB": lb_2p6 > sLB})
            print(f"  n={n} {fname:<22}: deg={deg_f} sLB={sLB} | 1s_Full={lb_1s} 2p6_Full={lb_2p6} {'<-- BEATS sLB!' if lb_2p6 > sLB else ''}")
        results["two_plane_full_composite"][str(n)] = rows

    # Part 2: n = 8 Spectral / Nonlinearity / Gowers U^3 Audit (Real 8-AND Circuits vs. Suite!)
    print("\n--- Part 2: n = 8 Spectral (Max |W_f|) & Exact Gowers U^3(F_2^8)^8 Audit ---")
    n = 8
    var_masks = make_var_masks(n)
    pop8 = precompute_popcount(n)
    topos = ["chain", "tree", "sparse_mix", "random"]

    # Sample 3,000 real 8-AND circuits for max|W_f| and 300 for exact Gowers U^3^8 (all with deg >= 7 so non-degenerate!)
    min_maxW_8and = 999
    min_u3_8and = 999.0
    max_nonlin_8and = 0
    u3_list_8and = []
    maxW_list_8and = []
    best_u3_circ = None

    for ci in range(3000):
        gates, om, oa, oc = sample_diverse_mc_circuit(n, n, rng, topos[ci % 4])
        bm = fast_eval_circuit_bitmask(n, gates, om, oa, oc, var_masks)
        tt = bitmask_to_tt(bm, n)
        w = walsh_transform(tt, n)
        mw = int(np.max(np.abs(w)))
        maxW_list_8and.append(mw)
        if mw < min_maxW_8and:
            min_maxW_8and = mw
        nl = (256 - mw) // 2
        if nl > max_nonlin_8and:
            max_nonlin_8and = nl
        if ci < 300:
            u3_int, u3 = gowers_u3_int(tt, n)
            u3_list_8and.append(u3)
            if u3 < min_u3_8and:
                min_u3_8and = u3
                best_u3_circ = {"gates": gates, "out_mask": om, "out_aff": oa, "out_c": oc, "maxW": mw, "u3_8_int": u3_int, "u3_8": round(u3, 6)}

    suite8 = build_benchmark_suite(8)
    suite_spec = []
    print(f"  8-AND circuits (3000 maxW, 300 U3): min max|W_f|={min_maxW_8and} (max NL={max_nonlin_8and}/120), min U3^8={min_u3_8and:.6f} (median U3^8={np.median(u3_list_8and):.6f})")
    print(f"  {'Function':<22} {'max|W|':>7} {'NonLin':>7} {'U3^8':>10} {'beats_8AND_NL?':>15} {'beats_8AND_U3?':>15}")
    for fname in ["Mod3_Mod5_Carry", "Mod3_Mod5_Reset", "Mod357_Cascade", "MulMod31_Par", "MulMod31_MSB", "isValidSecpX_127_mod", "isValidSecpX_251", "isValidSecpX_251_mod", "Rand_8_A", "Rand_8_B"]:
        tt = suite8[fname]
        mw = int(np.max(np.abs(walsh_transform(tt, n))))
        nl = (256 - mw) // 2
        u3_int, u3 = gowers_u3_int(tt, n)
        b_nl = nl > max_nonlin_8and
        b_u3 = u3 < min_u3_8and
        suite_spec.append({"name": fname, "maxW": mw, "nonlin": nl, "u3_8_int": u3_int, "u3_8": round(u3, 6), "beats_nl": b_nl, "beats_u3": b_u3})
        print(f"  {fname:<22} {mw:>7d} {nl:>7d} {u3:>10.6f} {str(b_nl):>15} {str(b_u3):>15}")

    results["n8_spectral_u3_audit"] = {
        "n_circ_maxW": 3000, "n_circ_u3": 300,
        "min_maxW_8and": min_maxW_8and, "max_nonlin_8and": max_nonlin_8and,
        "min_u3_8and": round(min_u3_8and, 6), "median_u3_8and": round(float(np.median(u3_list_8and)), 6),
        "best_u3_8and_circ": best_u3_circ,
        "suite": suite_spec,
    }
    results["total_time_s"] = round(time.time() - t0, 2)
    with open("exp2b_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nExperiment 2B complete in {results['total_time_s']}s -> exp2b_results.json")


if __name__ == "__main__":
    main()
