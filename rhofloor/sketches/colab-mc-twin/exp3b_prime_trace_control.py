#!/usr/bin/env python3
"""
Experiment 3B (Wave 32C / Sketch 36 — 10-Second Precision Control Check for Target B):
1. Audits the exact 4-regime White-Box vs. Black-Box Degree-2 F_p Syzygy Dichotomy
   over F_257 and F_65537 at BOTH N = m + 1 (minimal stretch!) and N = 2m (sub-quadratic!):
     (a) Random NC^0_4 QuadPrinter ({0,1}^m -> {0,1}^N lifted to F_p)
     (b) PrimeTrace_Exposed (step-by-step prime trace w_{m+t} = a w_u w_v + b w_u + c mod p)
     (c) PrimeTrace_Scrambled (invertible F_p linear scramble A * y mod p — hides wire roles!)
     (d) PrimeTrace_Hidden2Layer_Unmixed (1-monomial a*h[u]*h[v]+b -> 4-cycle binomial syzygies!)
     (e) PrimeTrace_Hidden2Layer_Mixed (4-local Goldreich-style a*h[u]*h[v] + b*h[w] + c*h[t] + d
         with intermediate wires DROPPED -> tests if degree-2 syzygies collapse to 0 in a black box!)
2. Verifies the Exact Tree-Centroid MinSplit_Fp Theorem at N = 64 (ell = 6):
   every size s = ell - 1 = 5 B_2 circuit (200 random + adversarial) has MinSplit_Fp <= 3
   (vs. y_qr MinSplit_Fp = 7 and Uniform_Rand / NC^0_4 = 7..8!), AND tests an explicit
   expander-wired s = 18 circuit to see if MinSplit_Fp saturates to 7-8 at linear size s = 3*ell!
"""

import json
import random
import time

import numpy as np

from exp3_prime_trace_structured_avoid import (
    B2_OPS,
    eval_nc04_printer,
    eval_tt_circuit,
    fp_split_rank,
    fp_rank,
    make_random_nc04_printer,
    random_tt_circuit,
)


def eval_deg2_syzygy_dim_fp(samples_y: np.ndarray, p: int, sqfree: bool = False) -> int:
    S, N = samples_y.shape
    if sqfree:
        n_mon = 1 + N + (N * (N - 1)) // 2
    else:
        n_mon = 1 + N + (N * (N + 1)) // 2
    M = np.zeros((S, n_mon), dtype=np.int64)
    M[:, 0] = 1
    M[:, 1 : 1 + N] = samples_y % p
    col = 1 + N
    for i in range(N):
        start_j = i + 1 if sqfree else i
        width = N - start_j
        if width > 0:
            M[:, col : col + width] = (samples_y[:, i : i + 1] * samples_y[:, start_j:]) % p
            col += width
    rk = fp_rank(M, p)
    return n_mon - rk


def main():
    t0 = time.time()
    rng = random.Random(323699)
    print("=" * 78)
    print("WAVE 32C — EXPERIMENT 3B: 4-REGIME PRIME-TRACE CONTROL & MINSPLIT TREE THEOREM")
    print("=" * 78)

    results = {"five_regime_syzygy_table": [], "minsplit_tree_audit_N64": {}}

    configs = [
        (257, 12, 13),    # Minimal stretch N = m + 1!
        (257, 16, 17),    # Minimal stretch N = m + 1!
        (257, 16, 32),    # Sub-quadratic N = 2m << m^2 = 256!
        (65537, 16, 17),  # Large prime, minimal stretch N = m + 1!
        (65537, 16, 32),  # Large prime, sub-quadratic N = 2m!
    ]

    for p, m, N in configs:
        n_mon_full = 1 + N + (N * (N + 1)) // 2
        S = n_mon_full + 25

        # (a) Random NC^0_4 QuadPrinter on {0,1}^m -> {0,1}^N
        spec_nc = make_random_nc04_printer(m, N, rng)
        Y_nc = np.zeros((S, N), dtype=np.int64)
        for s_i in range(S):
            z = np.array([rng.randrange(2) for _ in range(m)], dtype=np.uint8)
            Y_nc[s_i] = eval_nc04_printer(spec_nc, z)
        syz_nc = eval_deg2_syzygy_dim_fp(Y_nc, p, sqfree=True)

        # (b) PrimeTrace_Exposed
        steps = [(rng.randrange(m + t), rng.randrange(m + t), rng.randrange(1, p), rng.randrange(p), rng.randrange(p)) for t in range(N - m)]
        Y_exp = np.zeros((S, N), dtype=np.int64)
        for s_i in range(S):
            w = [rng.randrange(p) for _ in range(m)]
            for u, v, a, b, c in steps:
                w.append((a * w[u] * w[v] + b * w[u] + c) % p)
            Y_exp[s_i] = w
        syz_exp = eval_deg2_syzygy_dim_fp(Y_exp, p, sqfree=False)

        # (c) PrimeTrace_Scrambled (A * y mod p, det(A) = 1)
        L_m = np.eye(N, dtype=np.int64)
        U_m = np.eye(N, dtype=np.int64)
        for i in range(N):
            for j in range(i):
                L_m[i, j] = rng.randrange(p)
            for j in range(i + 1, N):
                U_m[i, j] = rng.randrange(p)
        A = (L_m @ U_m) % p
        Y_scr = (Y_exp @ A.T) % p
        syz_scr = eval_deg2_syzygy_dim_fp(Y_scr, p, sqfree=False)

        # (d) Hidden 2-Layer UNMIXED (pure monomial a*h[u]*h[v] + b -> 4-cycle binomial syzygies!)
        lay1_u = [(rng.randrange(m), rng.randrange(m), rng.randrange(1, p), rng.randrange(p)) for _ in range(m)]
        lay2_u = [(rng.randrange(m), rng.randrange(m), rng.randrange(1, p), rng.randrange(p)) for _ in range(N)]
        Y_unm = np.zeros((S, N), dtype=np.int64)
        for s_i in range(S):
            z = [rng.randrange(p) for _ in range(m)]
            h1 = [(a * z[u] * z[v] + b) % p for u, v, a, b in lay1_u]
            Y_unm[s_i] = [(a * h1[u] * h1[v] + b) % p for u, v, a, b in lay2_u]
        syz_unm = eval_deg2_syzygy_dim_fp(Y_unm, p, sqfree=False)

        # (e) Hidden 2-Layer MIXED (4-local Goldreich-like over F_p: a*h[u]*h[v] + b*h[w] + c*h[t] + d, intermediate h1 DROPPED!)
        lay1_m = [(rng.sample(range(m), 4), rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p), rng.randrange(p)) for _ in range(m)]
        lay2_m = [(rng.sample(range(m), 4), rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p), rng.randrange(p)) for _ in range(N)]
        Y_mix = np.zeros((S, N), dtype=np.int64)
        for s_i in range(S):
            z = [rng.randrange(p) for _ in range(m)]
            h1 = [(a * z[idx[0]] * z[idx[1]] + b * z[idx[2]] + c * z[idx[3]] + d) % p for idx, a, b, c, d in lay1_m]
            Y_mix[s_i] = [(a * h1[idx[0]] * h1[idx[1]] + b * h1[idx[2]] + c * h1[idx[3]] + d) % p for idx, a, b, c, d in lay2_m]
        syz_mix = eval_deg2_syzygy_dim_fp(Y_mix, p, sqfree=False)

        # (f) Also test PrimeTrace_Exposed on BOOLEAN inputs z in {0, 1}^m -> y in F_p^N!
        # Wait: if z in {0, 1}^m, then z_i^2 = z_i adds m trivial Boolean-cube syzygies on top of N-m trace syzygies!
        Y_exp_bool = np.zeros((S, N), dtype=np.int64)
        for s_i in range(S):
            w = [rng.randrange(2) for _ in range(m)]
            for u, v, a, b, c in steps:
                w.append((a * w[u] * w[v] + b * w[u] + c) % p)
            Y_exp_bool[s_i] = w
        syz_exp_bool = eval_deg2_syzygy_dim_fp(Y_exp_bool, p, sqfree=False)

        row = {
            "p": p, "m": m, "N": N,
            "nc04_fp": syz_nc,
            "prime_trace_exposed": syz_exp,
            "prime_trace_scrambled": syz_scr,
            "prime_trace_bool_seed": syz_exp_bool,
            "hidden_2layer_unmixed": syz_unm,
            "hidden_2layer_mixed": syz_mix,
        }
        results["five_regime_syzygy_table"].append(row)
        print(
            f"  [p={p:>5d}, m={m:>2d}->N={N:>2d}] "
            f"NC0_4={syz_nc:>3d} | Exposed={syz_exp:>3d}, Scram={syz_scr:>3d}, BoolSeed={syz_exp_bool:>3d} (exp>={N-m}) | "
            f"HidUnmix={syz_unm:>3d}, HidMix={syz_mix:>3d}"
        )

    # Part 2: Exact Tree-Centroid MinSplit_Fp check at N = 64 (ell = 6) on s = 5 (= ell - 1) circuits
    # vs. an explicit 18-gate multi-pair expander circuit!
    print("\n--- Part 2: Exact MinSplit_Fp at N = 64 (ell = 6): s = 5 Trees vs. Explicit Expander Circuits ---")
    ell = 6
    max_ms_s5 = 0
    for _ in range(300):
        y, _ = random_tt_circuit(ell, 5, rng)
        _, ms = fp_split_rank(y, ell, 257, check_all_splits=True)
        if ms > max_ms_s5:
            max_ms_s5 = ms
    # Also test ALL 15 pairwise products XORed: e_2^{(6)}? No, e_2 has low rank!
    # Build explicit cyclic-expander nonlinear circuit on 6 inputs:
    # sum of 6 cyclic ANDs + 6 cross ANDs + 3 products of XORs -> s = 18..24 gates!
    # Specifically: f(x) = ((x0&x1)^(x2&x3)^(x4&x5)) ^ ((x1&x2)&(x3^x4)) ^ ((x0^x5)&(x2^x3)) ^ ((x0&x3)^(x1&x4)&(x2^x5))
    # Construct explicitly as B_2 gate list:
    # wires: 0=1, 1..6 = x0..x5
    # Cycle-1: g1=x0&x1 (7), g2=x1&x2 (8), g3=x2&x3 (9), g4=x3&x4 (10), g5=x4&x5 (11), g6=x5&x0 (12)
    # Mix-2: g7=x0^x3 (13), g8=x1^x4 (14), g9=x2^x5 (15)
    # Nonlin-3: g10=g1^g3 (16), g11=g2&g7 (17), g12=g4&g8 (18), g13=g5&g9 (19), g14=g6&g10 (20)
    # Combine: g15=g11^g12 (21), g16=g13^g14 (22), g17=g15&g16 (23), g18=g17^g10 (24) -> EXACT s = 18 gates!
    exp18_gates = [
        (1, 2, 0), (2, 3, 0), (3, 4, 0), (4, 5, 0), (5, 6, 0), (6, 1, 0),  # 7..12
        (1, 4, 2), (2, 5, 2), (3, 6, 2),                                    # 13..15
        (7, 9, 2), (8, 13, 0), (10, 14, 0), (11, 15, 0), (12, 16, 0),       # 16..20
        (17, 18, 2), (19, 20, 2), (21, 22, 0), (23, 16, 2),                 # 21..24
    ]
    y_exp18 = eval_tt_circuit(6, exp18_gates)
    sp18, ms18 = fp_split_rank(y_exp18, 6, 257, check_all_splits=True)
    # Also try a dense-XOR + 3-layer Feistel-like s=15 and s=20 circuit!
    # 20-gate 6-input Feistel / S-box-like circuit:
    best_exp_ms = ms18
    best_exp_gates = exp18_gates
    best_exp_s = 18
    # Quick structured search over 200 random s=18 circuits with mandatory multi-input coverage
    for s_try in [12, 15, 18, 22]:
        ms_max_s = 0
        w_best = None
        for _ in range(150):
            # Force first 6 gates to pair distinct inputs cleanly, rest mix freely
            g = [(1, 2, rng.choice([0, 3, 6])), (3, 4, rng.choice([0, 3, 6])), (5, 6, rng.choice([0, 3, 6])),
                 (2, 3, rng.choice([0, 2, 5])), (4, 5, rng.choice([0, 2, 5])), (6, 1, rng.choice([0, 2, 5]))]
            for t in range(6, s_try):
                nw = 1 + 6 + t
                u = rng.randrange(7, nw)
                v = rng.randrange(1, nw)
                while v == u:
                    v = rng.randrange(1, nw)
                g.append((u, v, rng.choice([0, 2, 3, 5, 6, 7])))
            yt = eval_tt_circuit(6, g)
            _, ms_t = fp_split_rank(yt, 6, 257, check_all_splits=True)
            if ms_t > ms_max_s:
                ms_max_s = ms_t
                w_best = g
        print(f"  N=64 structured expander TT_s at s={s_try:>2d}: max MinSplit_Fp = {ms_max_s}/8")
        if ms_max_s > best_exp_ms:
            best_exp_ms = ms_max_s
            best_exp_gates = w_best
            best_exp_s = s_try

    results["minsplit_tree_audit_N64"] = {
        "max_minsplit_s5_300rand": max_ms_s5,
        "explicit_exp18_split": sp18, "explicit_exp18_minsplit": ms18,
        "best_expander_s": best_exp_s, "best_expander_minsplit": best_exp_ms,
        "best_expander_gates": best_exp_gates,
    }
    print(f"  N=64 s=5 (300 rand): max MinSplit_Fp = {max_ms_s5}/8 | explicit exp18: Split={sp18}, MinSplit={ms18}/8 | best expander (s={best_exp_s}): MinSplit={best_exp_ms}/8")
    results["total_time_s"] = round(time.time() - t0, 2)
    with open("exp3b_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nExperiment 3B complete in {results['total_time_s']}s -> exp3b_results.json")


if __name__ == "__main__":
    main()
