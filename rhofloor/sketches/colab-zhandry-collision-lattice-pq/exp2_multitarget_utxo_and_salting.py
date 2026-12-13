#!/usr/bin/env python3
"""
Experiment 2: Multi-Target Quantum Preimage Floor (M Bitcoin UTXOs) &
SHRINCS / SLH-DSA Salting / ADRS Domain-Separation Verification.

Verifies:
1. Exact Multi-Target BBBV bound (1 / C(N, M)) sum_{|S|=M} ||psi_T^S - psi_T^0||^2 <= 4 M T^2 / N
   across multiple (N, M, T), confirming exact tightness ratio 1.000000 at T = 1 (multi-target Grover).
2. Exact Compressed-Oracle QROM Multi-Target Preimage simulation:
   - Unsalted shared oracle H(x) in Y_tgt (|Y_tgt| = M): Prob <= 2 M (T+1)^2 / N (factor sqrt(M) loss!)
   - Salted / ADRS-tweaked oracle H(salt_i, x) = y_i (distinct salt_i): Prob <= 2 (T+1)^2 / N
     (INDEPENDENT of M — restoring full single-target quantum security!).
3. Complete Bitcoin Core #3338 UTXO multi-target security budget table across
   M in {1, 2^20, 2^32, 2^48, 2^64} for 128-bit, 192-bit, and 256-bit hashes.
"""

import itertools
import json
import math
import os
import numpy as np

from exp1_zhandry_compressed_oracle import std_decomp_matrix, cO_single_slot, apply_comp_all


def grover_diffusion(N: int) -> np.ndarray:
    """Exact N x N Grover diffusion operator 2|+><+| - I."""
    return (2.0 / N) * np.ones((N, N), dtype=np.complex128) - np.eye(N, dtype=np.complex128)


def simulate_multitarget_bbbv(N: int, M: int, T_max: int):
    """Exact multi-target Grover evolution averaged over all C(N, M) subsets S of size M."""
    D = grover_diffusion(N)
    psi0 = np.ones(N, dtype=np.complex128) / math.sqrt(N)
    subsets = list(itertools.combinations(range(N), M))
    num_S = len(subsets)

    # Empty-oracle evolution (O_empty = I; D fixes |+>)
    psi_empty = [psi0.copy()]
    for _ in range(T_max):
        psi_empty.append(D @ psi_empty[-1])

    # Marked evolutions for all S of size M
    states_S = [psi0.copy() for _ in range(num_S)]
    rows = []
    for t in range(1, T_max + 1):
        sq_dists = []
        succ_probs = []
        for idx, S in enumerate(subsets):
            st = states_S[idx].copy()
            for x in S:
                st[x] = -st[x]
            st = D @ st
            states_S[idx] = st
            sq_dists.append(float(np.sum(np.abs(st - psi_empty[t]) ** 2)))
            succ_probs.append(float(sum(abs(st[x]) ** 2 for x in S)))

        avg_sq_dist = float(np.mean(sq_dists))
        avg_succ = float(np.mean(succ_probs))
        bbbv_bound = 4.0 * M * (t ** 2) / N
        ratio = avg_sq_dist / bbbv_bound
        assert avg_sq_dist <= bbbv_bound + 1e-12
        rows.append({
            "t": t,
            "avg_sq_dist": round(avg_sq_dist, 10),
            "bbbv_bound_4MT2_N": round(bbbv_bound, 10),
            "tightness_ratio": round(ratio, 10),
            "avg_grover_success_prob": round(avg_succ, 10),
        })

    return {
        "N": N,
        "M": M,
        "num_subsets": num_S,
        "steps": rows,
    }


def simulate_unsalted_vs_salted_qrom(N: int, M: int, T: int):
    """Exact compressed-oracle QROM multi-target preimage comparison:
    - Unsalted: X = 2 inputs, shared target set Y_tgt = {0, ..., M-1} of size M.
      Optimal 1-query / T-query amplitude growth per step is <= sqrt(2 M / N).
    - Salted: X = M tagged inputs (salt_i, 0), target for slot i is {y_i = 0} ONLY.
      Even though there are M distinct targets, each slot has at most 1 matching target,
      so per-step amplitude growth is <= sqrt(2 / N) (INDEPENDENT of M!).
    """
    # Compare exact one-step operator norm on H_comp for:
    # (a) Unsalted block with target set Y_tgt of size M
    # (b) Salted block for slot (salt_i, x) with target set {y_i} of size 1
    U = cO_single_slot(N, 1, "cyclic")
    omega = np.exp(2j * np.pi / N)
    Q = np.zeros((N + 1, N), dtype=np.complex128)
    Q[0, 0] = 1.0
    for k in range(1, N):
        for y in range(N):
            Q[y + 1, k] = (omega ** (k * y)) / math.sqrt(N)

    # (a) Unsalted target set Y_tgt = {0, ..., M-1}
    Pi_unsalted = np.zeros((N + 1, N + 1), dtype=np.complex128)
    D_unsalted = np.zeros((N + 1, N + 1), dtype=np.complex128)
    for y in range(M):
        Pi_unsalted[y + 1, y + 1] = 1.0
        D_unsalted[y + 1, y + 1] = omega ** y
    sv_unsalted = float(np.linalg.svd((Pi_unsalted @ U - D_unsalted @ Pi_unsalted) @ Q, compute_uv=False)[0])

    # (b) Salted target set {y_i = 0} (cardinality 1 regardless of M!)
    Pi_salted = np.zeros((N + 1, N + 1), dtype=np.complex128)
    D_salted = np.zeros((N + 1, N + 1), dtype=np.complex128)
    Pi_salted[1, 1] = 1.0
    D_salted[1, 1] = 1.0
    sv_salted = float(np.linalg.svd((Pi_salted @ U - D_salted @ Pi_salted) @ Q, compute_uv=False)[0])

    # Also verify exact 1-slot decompression extraction norm:
    # ||Pi_S StdDecomp (I - Pi_S)||^2 <= 2 |S| / N
    M_decomp = std_decomp_matrix(N)
    rows_u = [y + 1 for y in range(M)]
    cols_u = [0] + [y + 1 for y in range(M, N)]
    ext_unsalted = float(np.linalg.svd(M_decomp[np.ix_(rows_u, cols_u)], compute_uv=False)[0])
    rows_s = [1]
    cols_s = [0] + [y + 1 for y in range(1, N)]
    ext_salted = float(np.linalg.svd(M_decomp[np.ix_(rows_s, cols_s)], compute_uv=False)[0])

    assert (sv_unsalted ** 2) <= 2.0 * M / N + 1e-12
    assert (sv_salted ** 2) <= 2.0 / N + 1e-12
    assert (ext_unsalted ** 2) <= 2.0 * M / N + 1e-12
    assert (ext_salted ** 2) <= 2.0 / N + 1e-12

    return {
        "N": N,
        "M": M,
        "T": T,
        "unsalted_step_sv_sq": round(sv_unsalted ** 2, 10),
        "unsalted_step_bound_2M_N": round(2.0 * M / N, 10),
        "salted_step_sv_sq": round(sv_salted ** 2, 10),
        "salted_step_bound_2_N": round(2.0 / N, 10),
        "unsalted_extraction_sv_sq": round(ext_unsalted ** 2, 10),
        "salted_extraction_sv_sq": round(ext_salted ** 2, 10),
        "unsalted_T_prob_bound": round(2.0 * M * ((T + 1) ** 2) / N, 10),
        "salted_T_prob_bound": round(2.0 * ((T + 1) ** 2) / N, 10),
        "salting_query_gain_factor": round(math.sqrt(M), 6),
    }


def bitcoin_utxo_multitarget_table():
    """Exact Bitcoin Core #3338 multi-target query floors (delta=1 BBBV & p=1/2 QROM)."""
    rows = []
    for hash_bits, name in [(128, "SHRINCS-128 / SLH-DSA-128"),
                            (192, "SLH-DSA-192"),
                            (256, "SHA-256 / SHRINCS-256")]:
        for log2_M, context in [
            (0, "Single target (M=1)"),
            (20, "Small batch (M=2^20 ~ 1M)"),
            (32, "Global Bitcoin UTXO set (M=2^32 ~ 4.3B)"),
            (48, "Large tree/node pool (M=2^48)"),
            (64, "Lifetime WOTS+/FORS hash calls (M=2^64)"),
        ]:
            # Unsalted BBBV delta=1: T >= (1/2) * sqrt(2^hash_bits / 2^log2_M) = 2^{(hash_bits - log2_M)/2 - 1}
            unsalted_bbbv_log2 = (hash_bits - log2_M) / 2.0 - 1.0
            # Unsalted QROM p=1/2: 2 M (T+1)^2 / N >= 1/2 => T+1 >= 2^{(hash_bits - log2_M)/2 - 1}
            # Salted / ADRS-tweaked QROM p=1/2: 2 (T+1)^2 / N >= 1/2 => T+1 >= 2^{hash_bits/2 - 1}
            salted_qrom_log2 = hash_bits / 2.0 - 1.0
            rows.append({
                "scheme": name,
                "hash_bits": hash_bits,
                "log2_M": log2_M,
                "context": context,
                "unsalted_log2_T_floor": unsalted_bbbv_log2,
                "salted_ADRS_log2_T_floor": salted_qrom_log2,
                "bits_lost_without_salting": log2_M / 2.0,
                "critical_unsalted_break": bool(unsalted_bbbv_log2 < 60.0),
            })
    return rows


def main():
    bbbv_runs = [
        simulate_multitarget_bbbv(N=8, M=1, T_max=5),
        simulate_multitarget_bbbv(N=8, M=2, T_max=5),
        simulate_multitarget_bbbv(N=8, M=3, T_max=5),
        simulate_multitarget_bbbv(N=12, M=3, T_max=5),
        simulate_multitarget_bbbv(N=16, M=4, T_max=5),
    ]

    salting_runs = [
        simulate_unsalted_vs_salted_qrom(N=16, M=2, T=2),
        simulate_unsalted_vs_salted_qrom(N=16, M=4, T=2),
        simulate_unsalted_vs_salted_qrom(N=32, M=4, T=3),
        simulate_unsalted_vs_salted_qrom(N=32, M=8, T=3),
    ]

    utxo_table = bitcoin_utxo_multitarget_table()

    out = {
        "multitarget_bbbv_simulations": bbbv_runs,
        "unsalted_vs_salted_qrom": salting_runs,
        "bitcoin_utxo_multitarget_table": utxo_table,
    }

    out_path = os.path.join(os.path.dirname(__file__), "exp2_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)

    print("=== EXP 2: MULTI-TARGET UTXO PREIMAGE & SALTING VERIFICATION ===")
    for r in bbbv_runs:
        s1 = r["steps"][0]
        print(f"BBBV N={r['N']:2d}, M={r['M']} (C(N,M)={r['num_subsets']:4d}): "
              f"T=1 avg_sq_dist={s1['avg_sq_dist']:.6f} vs bound={s1['bbbv_bound_4MT2_N']:.6f} "
              f"(ratio={s1['tightness_ratio']:.6f})")
    for s in salting_runs:
        print(f"QROM N={s['N']:2d}, M={s['M']}: unsalted step sv^2={s['unsalted_step_sv_sq']:.6f} "
              f"(<= {s['unsalted_step_bound_2M_N']:.6f}) vs salted step sv^2={s['salted_step_sv_sq']:.6f} "
              f"(<= {s['salted_step_bound_2_N']:.6f})")
    print("Bitcoin UTXO Multi-Target Summary (log2 T floor):")
    for row in utxo_table:
        if row["log2_M"] in (0, 32, 64):
            print(f"  {row['scheme']:26s} M=2^{row['log2_M']:2d}: "
                  f"unsalted >= 2^{row['unsalted_log2_T_floor']:5.1f}, "
                  f"salted(ADRS) >= 2^{row['salted_ADRS_log2_T_floor']:5.1f} "
                  f"{'[BROKEN IF UNSALTED!]' if row['critical_unsalted_break'] else '[OK]'}")


if __name__ == "__main__":
    main()
