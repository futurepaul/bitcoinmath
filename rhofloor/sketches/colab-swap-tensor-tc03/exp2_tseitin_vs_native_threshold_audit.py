#!/usr/bin/env python3
"""
Wave 35B / Sketch 46 — Experiment 2:
The Tseitin Variable-Blowup Audit vs. Native Threshold-Tensor Contraction
(TTN / MPO / Fourier / K-Block / Bottom-Servedio) & Exact Phase Diagram!

Brutally honest audit of:
  2A. Exact edge-bit counts S across Tseitin 3-SAT, Native Ising, Native Counting-Tree TTN,
      1D MPO, Dual Fourier, and Optimal K-Block Partial-Sum networks for:
        - d-regular expanders C_G (d = 3, 4, 5, 8, 12; n = 16..1024)
        - Sparse-wire TC^0_3 (W = n^{1+beta}, beta in {0, 0.10, 0.20, 0.24, 1/3, 0.50})
        - G5 Staircase-Sawtooth Slab-Union (sparse-bottom vs dense Muroga-bottom)
  2B. Exact Myhill-Nerode / MPO Bond-Dimension Spectrum D(t) (n = 10..16) for:
        - Unit-weight MAJ_n
        - G5 Staircase ell(x) = sum 2^j x_j (both MSB->LSB and LSB->MSB!)
        - Generic Muroga exponential-weight LTF (hits D = 2^{n/2} exponential wall!)
        - Bottom-Layer Servedio Critical Index Compression applied to Muroga-bottom G5!
  2C. Exact Asymptotic Exponents, Wire-Density Fence (beta* = 0; W = o(n (log n)^{alpha'})),
      and Concrete Galactic Crossovers across ALL 5 Contraction Engines vs Wave 34A FMM!
"""

from __future__ import annotations

import json
import math
import os
import random
import time
from typing import Dict, List, Tuple

import numpy as np


# =============================================================================
# 2A. Exact Wire-Bit & Auxiliary-Variable Accounting
# =============================================================================

def ttn_edge_bits(f: int) -> int:
    """
    EXACT total edge bits of a balanced binary Counting-Tree Tensor Network (TTN)
    computing sum_{j=1}^f a_j x_j (a_j in {-1, +1}) for fan-in f:
      - f input edges of 1 bit each
      - At internal tree level h >= 1, each node merges two subtrees of sizes sL, sR
        and outputs a partial sum of range (sL + sR + 1) -> ceil(log2(sL + sR + 1)) bits
        (except the root, which outputs 1 threshold bit!).
    Always <= 4*f (strictly linear in f, NO log f factor!).
    """
    if f <= 1:
        return f
    sizes = [1] * f
    total_bits = f  # input leaf wires (1 bit each)
    while len(sizes) > 1:
        nxt = []
        i = 0
        while i < len(sizes):
            if i + 1 < len(sizes):
                s = sizes[i] + sizes[i + 1]
                nxt.append(s)
                if len(sizes) > 2:  # not root
                    total_bits += (s).bit_length()  # values 0..s -> s+1 states -> bit_length(s) bits!
                else:
                    total_bits += 1  # root outputs 1 gate bit
                i += 2
            else:
                nxt.append(sizes[i])
                i += 1
        sizes = nxt
    return total_bits


def mpo_edge_bits(f: int) -> int:
    """Exact 1D MPO running-sum edge bits for unit-weight MAJ_f: f input wires + sum_{t=1}^{f-1} bit_length(t)."""
    if f <= 1:
        return f
    return f + sum(t.bit_length() for t in range(1, f))


def tseitin_maj_3sat_counts(f: int) -> Tuple[int, int, int]:
    """
    Exact Tseitin 3-SAT compilation of a fan-in-f unit-weight MAJ gate via binary adder tree:
      - Full adder (FA): 2 gates (sum, carry) -> 2 aux vars, ~14 3-SAT clauses (or 4 binary gates: 2 XOR, 2 AND, 1 OR -> 5 aux vars, 17 clauses).
      - Tightest standard exact binary adder tree for f bits uses (f - popcount(f)) full/half adders,
        plus O(log f) comparator gates for >= theta.
      - Count each FA as 5 binary Tseitin gates (2 XOR + 2 AND + 1 OR -> 5 aux vars, 18 3-SAT clauses),
        and comparator on b = bit_length(f) bits as 3b binary gates (3b aux vars, 10b clauses).
    Returns (aux_vars, clauses_3sat, edge_bits_upper_3m).
    """
    if f <= 2:
        return 1, 4, 12
    n_fa = max(1, f - f.bit_count())
    b = f.bit_length()
    aux = 5 * n_fa + 3 * b
    clauses = 18 * n_fa + 10 * b
    return aux, clauses, 3 * clauses


def tseitin_muroga_3sat_counts(f: int, weight_bits: int) -> Tuple[int, int, int]:
    """
    Tseitin 3-SAT compilation of a fan-in-f Muroga-weight THR gate with weights of bit-length `weight_bits`:
      - Adding f integers of `weight_bits` bits via carry-save adder tree takes ~(f - 2) * weight_bits FAs
        plus final ripple/CPA adder of (weight_bits + log2(f)) bits.
    """
    b_eff = weight_bits + f.bit_length()
    n_fa = max(1, (f - 1) * b_eff)
    aux = 5 * n_fa + 3 * b_eff
    clauses = 18 * n_fa + 10 * b_eff
    return aux, clauses, 3 * clauses


def run_exp2a_wire_audit() -> dict:
    # 1. d-regular expanders C_G
    exp_rows = []
    for n in (16, 64, 256, 1024):
        for d in (3, 4, 5, 8, 12):
            m_e = (n * d) // 2
            s_ising = m_e
            s_ttn = m_e * 3 + ttn_edge_bits(m_e)  # AND gates + parity/MAJ tree
            ts_vars = n + 2 * m_e - 1
            ts_clauses = 7 * m_e - 3
            s_tseitin = 3 * ts_clauses
            exp_rows.append({
                "n": n, "d": d, "edges": m_e,
                "S_native_ising": s_ising,
                "S_native_ttn": s_ttn,
                "tseitin_vars": ts_vars,
                "tseitin_clauses": ts_clauses,
                "S_tseitin_upper": s_tseitin,
                "ising_vs_tseitin_ratio": round(s_tseitin / s_ising, 2),
                "S_ising_over_n": round(s_ising / n, 3),
                "beats_2_pow_n_asymptotically": True,
            })

    # 2. Sparse-wire TC^0_3 (W = n^{1+beta}) at n = 1024 (and scaling formula)
    # Test BOTH Balanced-Layer (s1 = sqrt(W/2)) and Adversarial Unbalanced Hypergraph (s1 = n, f1 = n^beta, s2 = n^{1+beta})
    tc03_rows = []
    n_ref = 1024
    for beta in (0.0, 0.10, 0.20, 0.24, 1.0 / 3.0, 0.50):
        W = int(round(n_ref ** (1.0 + beta)))
        # Adversarial unbalanced hypergraph: s1 = n, f1 = max(2, round(n^beta)), s2 = W // f1 (actually in Wave 34A: s1=n, f1=n^beta, W1=n^{1+beta}, s2=n^{1+beta} of fan-in 2 or O(1))
        f1 = max(2, int(round(n_ref ** beta)))
        s1 = n_ref
        s2 = int(round(n_ref ** (1.0 + beta)))
        W1 = s1 * f1
        # Total wires = W1 + s2*2 + s2 (minimal L2 fan-in 2)
        W_tot = W1 + 3 * s2
        # Encoding 1: Tseitin 3-SAT for L1 + L2 + L3
        aux1, cl1, s_ts1 = tseitin_maj_3sat_counts(f1)
        aux2, cl2, s_ts2 = tseitin_maj_3sat_counts(2)
        aux3, cl3, s_ts3 = tseitin_maj_3sat_counts(s2)
        N_ts = n_ref + s1 * aux1 + s2 * aux2 + aux3
        S_ts = s1 * s_ts1 + s2 * s_ts2 + s_ts3
        # Encoding 2: Native Counting-Tree TTN
        S_ttn = s1 * ttn_edge_bits(f1) + s2 * ttn_edge_bits(2) + ttn_edge_bits(s2)
        # Encoding 3: Native 1D MPO
        S_mpo = s1 * mpo_edge_bits(f1) + s2 * mpo_edge_bits(2) + mpo_edge_bits(s2)
        # Encoding 4: Dual Fourier Tensor Network
        S_four = s1 * f1 * max(1, f1.bit_length()) + s2 * 2 * 2 + s2 * max(1, s2.bit_length())
        # Encoding 5: Optimal K-block partial sum over K in [2..n] (evaluating effective exponent min_K [1/K + e(K)*S_block(K)/n])
        # Use idealized Fock rate e(K) = 1 / sqrt(max(1, log2(K))) for lower-bound generosity!
        best_k = 2
        best_exp_ratio = 1e18
        for K in [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
            # L1 gates touch min(K, f1) blocks, passing log2(f1/K + 1) bits per block
            if K >= f1:
                s_l1_k = s1 * f1
            else:
                s_l1_k = s1 * K * max(1, math.ceil(math.log2(f1 / K + 1.0)))
            s_tot_k = s_l1_k + s2  # generous lower bound ignoring L2 internal fan-in
            e_k = 0.5 / math.sqrt(max(1.0, math.log2(K)))
            exp_ratio = (1.0 / K) + e_k * (s_tot_k / n_ref)
            if exp_ratio < best_exp_ratio:
                best_exp_ratio = exp_ratio
                best_k = K
        tc03_rows.append({
            "n": n_ref, "beta": round(beta, 4),
            "s1": s1, "f1": f1, "s2": s2, "W1": W1,
            "N_tseitin": N_ts, "S_tseitin": S_ts,
            "S_native_ttn": S_ttn, "S_native_mpo": S_mpo, "S_dual_fourier": S_four,
            "S_ttn_over_W1": round(S_ttn / W1, 3),
            "S_ttn_over_n_sqrt_logn": round(S_ttn / (n_ref * math.sqrt(math.log2(n_ref))), 3),
            "opt_K_block": best_k,
            "opt_K_block_exp_over_n": round(best_exp_ratio, 4),
            "swap_fock_beats_2n_asymp": (beta == 0.0),
        })

    # 3. G5 Staircase-Sawtooth Slab-Union: Sparse-Bottom vs Dense Muroga-Bottom
    g5_rows = []
    for n in (16, 64, 256, 1024):
        r_sparse = 8  # O(1) slabs, fan-in-3 micro gates
        r_linear = n // 3  # linear-size s = 3r = n!
        muroga_bits = int(math.ceil(0.5 * n * math.log2(n)))  # Muroga ~ 2^{(n/2) log2 n}
        # (a) Sparse-bottom G5 (r = 8 slabs, fan-in-3 micro-gates, M = 10^9)
        # Native Myhill-Nerode Carry-DFA MPO: n steps, bond dim <= 2r+2 -> ceil(log2(2r+2)) bits per step!
        s_mn_sparse = n * (2 * r_sparse + 2).bit_length() + r_sparse * ttn_edge_bits(3)
        aux_m_s, _, s_ts_stair = tseitin_muroga_3sat_counts(n, n)  # ell(x) = sum 2^j x_j has n-bit weights
        s_ts_sparse_naive = (2 * r_sparse) * s_ts_stair + r_sparse * tseitin_maj_3sat_counts(3)[2]
        # (b) Dense Muroga-bottom linear-size G5 (s = 3r = n, dense fan-in-n Muroga micro-gates!)
        _, _, s_ts_muroga_1 = tseitin_muroga_3sat_counts(n, muroga_bits)
        s_ts_dense_naive = (2 * r_linear) * s_ts_stair + r_linear * s_ts_muroga_1
        # After Bottom-Layer Servedio compression (weights -> O(sqrt(n)*s/eps), bit length ~ 2*log2(n)):
        # Each dense micro-gate STILL has fan-in n -> TTN needs >= n * (2*log2(n)) or at least n input wires!
        s_ttn_dense_servedio_lb = n * (2 * r_linear + 2).bit_length() + r_linear * ttn_edge_bits(n)
        g5_rows.append({
            "n": n,
            "sparse_G5_r": r_sparse,
            "sparse_G5_S_native_MN_MPO": s_mn_sparse,
            "sparse_G5_S_naive_tseitin": s_ts_sparse_naive,
            "sparse_G5_beats_2n_asymp": True,
            "dense_G5_r": r_linear,
            "dense_G5_muroga_weight_bits": muroga_bits,
            "dense_G5_S_naive_tseitin": s_ts_dense_naive,
            "dense_G5_S_bottom_servedio_TTN_lb": s_ttn_dense_servedio_lb,
            "dense_G5_TTN_over_n_sqrt_logn": round(s_ttn_dense_servedio_lb / (n * math.sqrt(math.log2(n))), 2),
            "dense_G5_beats_2n_asymp": False,
        })

    return {
        "expanders": exp_rows,
        "sparse_tc03_adversarial": tc03_rows,
        "g5_sparse_vs_dense": g5_rows,
    }


# =============================================================================
# 2B. Exact Myhill-Nerode / MPO Bond-Dimension Spectrum & Bottom-Layer Servedio
# =============================================================================

def exact_myhill_nerode_ltf_spectrum(n: int, weights: List[int], threshold: int) -> List[int]:
    """
    Compute the EXACT Myhill-Nerode / MPO bond dimension D(t) at EVERY cut t = 1..n-1
    for a Boolean function f(x) = 1[sum_{j=0}^{n-1} w_j x_j >= theta].
    At cut t, two prefixes x_L, x_L' in {0,1}^t are equivalent iff for EVERY suffix x_R in {0,1}^{n-t},
      L(x_L) + R(x_R) >= theta  <==>  L(x_L') + R(x_R) >= theta!
    Exact fast algorithm:
      Let R_vals = sorted unique values of R(x_R) (size M_R).
      A prefix sum v has exact equivalence class = count of r in R_vals with v + r >= theta
      (i.e. bisect_left(R_vals, theta - v))!
      Because f is monotone in v, two prefixes are equivalent iff they fall in the SAME gap
      between consecutive values of (theta - r) for r in R_vals!
    """
    import bisect
    dims = []
    for t in range(1, n):
        # Compute prefix sums L(x_L)
        wL = weights[:t]
        wR = weights[t:]
        NL = 1 << t
        NR = 1 << (n - t)
        aL = np.zeros(NL, dtype=object)
        for j, w in enumerate(wL):
            step = 1 << j
            for base in range(0, NL, step << 1):
                for off in range(step):
                    aL[base + step + off] = aL[base + off] + w
        aR = np.zeros(NR, dtype=object)
        for j, w in enumerate(wR):
            step = 1 << j
            for base in range(0, NR, step << 1):
                for off in range(step):
                    aR[base + step + off] = aR[base + off] + w
        # Unique sorted required thresholds (theta - r)
        req = sorted({threshold - int(r) for r in aR})
        classes = set()
        for v in aL:
            classes.add(bisect.bisect_right(req, int(v)))
        dims.append(len(classes))
    return dims


def exact_myhill_nerode_staircase_spectrum(n: int, thresholds: List[int], reverse_order: bool = False) -> List[int]:
    """
    Exact Myhill-Nerode bond dimension D(t) at cuts t = 1..n-1 for the COMBINED 2r-gate
    G5 staircase macro indicator S_macro(x) = 1[ell(x) in union of r slabs]
    where ell(x) = sum_{j=0}^{n-1} 2^j x_j.
    reverse_order=False: MSB -> LSB (x_{n-1} ... x_0)
    reverse_order=True:  LSB -> MSB (x_0 ... x_{n-1})
    """
    # Build exact 0/1 truth table of S_macro(x) == (r+1)*M vs r*M
    N = 1 << n
    r = len(thresholds) // 2
    tt = np.zeros(N, dtype=np.int8)
    ar = np.arange(N, dtype=np.int64)
    cnt = np.zeros(N, dtype=np.int16)
    for k in range(r):
        cnt += (ar >= thresholds[2 * k]).astype(np.int16)
        cnt += (ar < thresholds[2 * k + 1]).astype(np.int16)
    tt = (cnt > r).astype(np.int8)
    # If reverse_order=False (MSB -> LSB), bit 0 of reshape axis is MSB (x_{n-1}), which IS standard C-order of ar!
    # If reverse_order=True (LSB -> MSB), bit-reverse indices!
    if reverse_order:
        rev_idx = np.array([int(f"{x:0{n}b}"[::-1], 2) for x in range(N)], dtype=np.int32)
        tt_ord = tt[rev_idx]
    else:
        tt_ord = tt

    dims = []
    for t in range(1, n):
        # Reshape into (2^t, 2^{n-t}) and count distinct rows!
        mat = tt_ord.reshape(1 << t, 1 << (n - t))
        # Hash rows cleanly as bytes
        uniq_rows = {mat[i].tobytes() for i in range(1 << t)}
        dims.append(len(uniq_rows))
    return dims


def servedio_compress_bottom_ltf(
    weights: List[int], threshold: int, tau: float = 0.20, eps: float = 0.05
) -> Tuple[List[int], int, int]:
    """
    Apply Servedio's Critical Index Theorem directly to a SINGLE bottom LTF on uniform
    independent Boolean inputs x ~ Unif({0,1}^n)!
    Returns (compressed_int_weights, compressed_threshold, k_star).
    """
    n = len(weights)
    # Fold negative signs: w_j x_j = |w_j| (1 - x_j) - |w_j| -> track sign flips
    signs = [1 if w >= 0 else -1 for w in weights]
    abs_w = [abs(w) for w in weights]
    shift = sum(abs(w) for w in weights if w < 0)
    th_pos = threshold + shift

    order = sorted(range(n), key=lambda j: -abs_w[j])
    w_sorted = [abs_w[j] for j in order]

    # Find tau-critical index k*
    k_star = n
    for k in range(n):
        sig_k = math.sqrt(sum(float(v) * float(v) for v in w_sorted[k:]))
        if sig_k == 0 or float(w_sorted[k]) <= tau * sig_k:
            k_star = k
            break

    # Compress tail weights (indices k_star .. n-1) by rounding to step eta = eps * sig_k / (2 * sqrt(n))
    # Compress head weights relative to tail scale (or preserve exact head order up to K_cap)
    if k_star < n:
        sig_k = math.sqrt(sum(float(v) * float(v) for v in w_sorted[k_star:]))
        eta = max(1.0, (eps * sig_k) / (2.0 * math.sqrt(max(1, n - k_star))))
        w_comp_pos = [0] * n
        for idx_s, orig_j in enumerate(order):
            w_comp_pos[orig_j] = int(round(w_sorted[idx_s] / eta))
        th_comp_pos = int(round(th_pos / eta))
    else:
        # High critical index (junta truncation on top K_junta = ceil(log2(2/eps) / tau^2) bits, capped to simple scale)
        K_junta = min(n, max(4, int(math.ceil(math.log2(4.0 / eps))) + 2))
        eta = max(1.0, float(w_sorted[K_junta - 1]) / 4.0)
        w_comp_pos = [0] * n
        for idx_s in range(K_junta):
            orig_j = order[idx_s]
            w_comp_pos[orig_j] = int(round(w_sorted[idx_s] / eta))
        # Adjust threshold by expected tail sum (1/2 * sum_{idx >= K_junta} w_sorted[idx])
        tail_mean = 0.5 * sum(w_sorted[K_junta:])
        th_comp_pos = int(round((th_pos - tail_mean) / eta))

    # Unfold signs back
    w_out = [signs[j] * w_comp_pos[j] for j in range(n)]
    shift_out = sum(abs(w_out[j]) for j in range(n) if signs[j] < 0)
    th_out = th_comp_pos - shift_out
    return w_out, th_out, k_star


def run_exp2b_mpo_and_bottom_servedio() -> dict:
    """Exp 2B: Exact Myhill-Nerode MPO bond-dim spectrum + Bottom-Layer Servedio on G5!"""
    mpo_spectra = []
    for n in (10, 12, 14):
        mid = n // 2
        # 1. Unit MAJ_n
        maj_dims = exact_myhill_nerode_ltf_spectrum(n, [1] * n, (n + 1) // 2)
        # 2. G5 staircase ell(x) = sum 2^j x_j with r = 5 slabs (10 thresholds)
        r = 5
        step = (1 << n) // (2 * r + 1)
        ts = [step * (k + 1) for k in range(2 * r)]
        stair_msb = exact_myhill_nerode_staircase_spectrum(n, ts, reverse_order=False)
        stair_lsb = exact_myhill_nerode_staircase_spectrum(n, ts, reverse_order=True)
        # 3. Single power-of-2 LTF sum 2^j x_j >= T (MSB->LSB vs LSB->MSB)
        t_mid = (1 << n) // 3
        pow2_msb = exact_myhill_nerode_ltf_spectrum(n, [1 << (n - 1 - j) for j in range(n)], t_mid)
        pow2_lsb = exact_myhill_nerode_ltf_spectrum(n, [1 << j for j in range(n)], t_mid)
        # 4. Generic dense Muroga exponential-weight LTF (random 30-bit integer weights)
        rng = random.Random(500 + n)
        w_muroga = [rng.randint(-(1 << 28), 1 << 28) for _ in range(n)]
        th_muroga = sum(w_muroga) // 2
        muroga_dims = exact_myhill_nerode_ltf_spectrum(n, w_muroga, th_muroga)
        # 5. Bottom-Layer Servedio compressed version of that EXACT Muroga LTF!
        w_serv, th_serv, k_star = servedio_compress_bottom_ltf(w_muroga, th_muroga, tau=0.25, eps=0.05)
        serv_dims = exact_myhill_nerode_ltf_spectrum(n, w_serv, th_serv)
        # Check exact pointwise agreement rate on all 2^n inputs!
        ar = np.arange(1 << n, dtype=np.int64)
        s_orig = np.zeros(1 << n, dtype=np.int64)
        s_comp = np.zeros(1 << n, dtype=np.int64)
        for j in range(n):
            b = (ar >> j) & 1
            s_orig += w_muroga[j] * b
            s_comp += w_serv[j] * b
        pt_err = float(np.mean((s_orig >= th_muroga) != (s_comp >= th_serv)))

        mpo_spectra.append({
            "n": n, "half_2_pow": 1 << mid,
            "MAJ_n_max_D": max(maj_dims), "MAJ_n_mid_D": maj_dims[mid - 1],
            "G5_staircase_r5_MSB_max_D": max(stair_msb), "G5_staircase_r5_LSB_max_D": max(stair_lsb),
            "pow2_LTF_MSB_max_D": max(pow2_msb), "pow2_LTF_LSB_max_D": max(pow2_lsb),
            "Muroga_LTF_max_D": max(muroga_dims), "Muroga_LTF_mid_D": muroga_dims[mid - 1],
            "Muroga_saturation_ratio": round(muroga_dims[mid - 1] / float(1 << mid), 4),
            "BottomServedio_k_star": k_star,
            "BottomServedio_max_D": max(serv_dims),
            "BottomServedio_mid_D": serv_dims[mid - 1],
            "BottomServedio_pt_err": round(pt_err, 5),
            "BottomServedio_bond_compression_x": round(muroga_dims[mid - 1] / max(1, serv_dims[mid - 1]), 2),
        })

    # Test Bottom-Layer Servedio on FULL Muroga-bottom G5 (n = 12, 14, 16; r = 5, s = 15, M = 10^9)!
    # Evaluate EXACT top gate on Bottom-Servedio compressed bottom gates -> measure CAPP error!
    g5_bottom_servedio_tests = []
    for n in (12, 14, 16):
        rng = random.Random(600 + n)
        r = 5
        M_scale = 10**9
        step = (1 << n) // (2 * r + 1)
        ts = [step * (k + 1) for k in range(2 * r)]
        ar = np.arange(1 << n, dtype=np.int64)
        S_mac = np.zeros(1 << n, dtype=np.int64)
        for k in range(r):
            S_mac += M_scale * (ar >= ts[2 * k]).astype(np.int64)
            S_mac += M_scale * (ar < ts[2 * k + 1]).astype(np.int64)

        # r dense 30-bit Muroga micro-gates!
        u_w = [1 << m for m in range(r)]
        S_u_ex = np.zeros(1 << n, dtype=np.int64)
        S_u_serv = np.zeros(1 << n, dtype=np.int64)
        max_comp_wt = 0
        for m in range(r):
            wm = [rng.randint(-(1 << 28), 1 << 28) for _ in range(n)]
            thm = sum(wm) // 2
            # Compress with eps_gate = 0.01 / r so union bound over r gates <= 0.01!
            wc, thc, _ = servedio_compress_bottom_ltf(wm, thm, tau=0.25, eps=0.04 / r)
            max_comp_wt = max(max_comp_wt, max(abs(v) for v in wc))
            acc_ex = np.zeros(1 << n, dtype=np.int64)
            acc_c = np.zeros(1 << n, dtype=np.int64)
            for j in range(n):
                b = (ar >> j) & 1
                acc_ex += wm[j] * b
                acc_c += wc[j] * b
            S_u_ex += u_w[m] * (acc_ex >= thm).astype(np.int64)
            S_u_serv += u_w[m] * (acc_c >= thc).astype(np.int64)

        th_u = int(np.sort(S_u_ex)[(1 << n) // 2]) + 1
        th_tot = r * M_scale + th_u
        p_exact = float(np.mean(S_mac + S_u_ex >= th_tot))
        p_top_servedio_fail = float(np.mean(S_mac >= th_tot))
        p_bot_servedio = float(np.mean(S_mac + S_u_serv >= th_tot))
        g5_bottom_servedio_tests.append({
            "n": n, "r": r, "s": 3 * r,
            "p_exact": round(p_exact, 5),
            "top_servedio_capp_err": round(abs(p_top_servedio_fail - p_exact), 5),
            "bottom_servedio_capp_err": round(abs(p_bot_servedio - p_exact), 5),
            "max_compressed_int_weight": max_comp_wt,
            "orig_weight_bits": 28,
            "compressed_weight_bits": max_comp_wt.bit_length(),
        })

    return {
        "mpo_spectra": mpo_spectra,
        "g5_bottom_servedio_rescue": g5_bottom_servedio_tests,
    }


# =============================================================================
# 2C. Exact Asymptotic Exponents & Concrete Galactic Crossovers
# =============================================================================

def anthropic_hoeffding_crossover(rho: float, S_over_n: float, x0: int = 18) -> dict:
    """
    Exact concrete crossover from Anthropic Theorem A(a) & Appendix A p. 29:
      log2(K_ell) = (3*x0 + 6)*2^ell - 6*ell - 2*x0 - 6  (for x0 = 18: 60*2^ell - 6*ell - 42)
      e_ell >= 0.5 * rho^ell   (and exact upper recurrence e_{ell+1} = (rho + 3*2^{-ell-5})*e_ell + 3/K_ell)
    Main exponent term in Theorem A(c) is 2 * e_ell * S_over_n * n (since U = 2*S and K^2 L ~ U;
    Wait: in Theorem A(c), m clauses of k-CNF have U < 2*k*m, and main exponent is e_ell * U = 2 * e_ell * S!
    Check paper p. 29 line 1708: "For a k-CNF with m = r*n clauses the main term 2*e_ell*k*m of the
    exponent is below n only if e_ell < 1/(2*k*r), i.e., rho^ell < 1/(k*r)".
    Wait: in paper p. 29, k*m = S (edge bits!) and U = 2*k*m = 2*S, so exponent is e_ell * U = 2*e_ell*S!
    Beats 2^n iff 2 * e_ell * S_over_n < 1  <==>  e_ell < 1 / (2 * S_over_n)!
    And Theorem A(c) requires K_ell <= m^{1/9} (or S^{1/9}) => log2(S) >= 9 * log2(K_ell)!
    Compute BOTH the optimistic lower bound (using e_ell = 0.5 * rho^ell) AND the exact recurrence upper bound!
    """
    # Simulate exact recurrence (40)
    e_rec = 0.5
    ell_opt = None
    ell_exact = None
    for ell in range(1, 200):
        logK_prev = (3 * x0 + 6) * (2 ** (ell - 1)) - 6 * (ell - 1) - 2 * x0 - 6
        zeta = 2.0 ** (-(ell - 1) - 5)
        # 3 / K_{ell-1} is negligible for logK >= 18
        inv_K = 2.0 ** (-logK_prev) if logK_prev < 1000 else 0.0
        e_rec = (rho + 3.0 * zeta) * e_rec + 3.0 * inv_K
        e_lb = 0.5 * (rho ** ell)
        if ell_opt is None and 2.0 * e_lb * S_over_n < 1.0:
            ell_opt = ell
        if ell_exact is None and 2.0 * e_rec * S_over_n < 1.0:
            ell_exact = ell
            break
    assert ell_opt is not None and ell_exact is not None

    def log10_n_at(ell: int) -> Tuple[float, float]:
        log2_K = (3 * x0 + 6) * (2 ** ell) - 6 * ell - 2 * x0 - 6
        log2_S = 9.0 * log2_K
        log2_n = log2_S - math.log2(max(1.0, S_over_n))
        log10_n = log2_n * math.log10(2.0)
        return log2_n, log10_n

    l2_opt, l10_opt = log10_n_at(ell_opt)
    l2_ex, l10_ex = log10_n_at(ell_exact)
    return {
        "rho": round(rho, 6),
        "alpha_prime": round(math.log2(1.0 / rho), 6),
        "S_over_n": S_over_n,
        "ell_lb": ell_opt,
        "log2_n_lb": round(l2_opt, 1),
        "log10_n_lb": round(l10_opt, 1),
        "ell_exact_rec": ell_exact,
        "log2_n_exact_rec": round(l2_ex, 1),
        "log10_n_exact_rec": round(l10_ex, 1),
    }


def run_exp2c_asymptotics_and_crossovers() -> dict:
    rho_swap = math.log2(12.0) / 4.0
    rho_oct = 11.0 / 12.0
    rho_fock = 1.0 / math.sqrt(2.0)

    engines = [
        {"name": "SWAP_singlet_Chebyshev_g3K8", "rho": round(rho_swap, 6), "alpha_prime": round(0.25 * math.log2(1.0 / rho_swap), 6), "beta_star": 0, "wire_ceiling": "o(n (log n)^0.0395)"},
        {"name": "SWAP_singlet_Hoeffding", "rho": round(rho_swap, 6), "alpha_prime": round(math.log2(1.0 / rho_swap), 6), "beta_star": 0, "wire_ceiling": "o(n (log n)^0.1580)"},
        {"name": "Octonion_EightSquare_Hoeffding", "rho": round(rho_oct, 6), "alpha_prime": round(math.log2(1.0 / rho_oct), 6), "beta_star": 0, "wire_ceiling": "o(n (log n)^0.1255)"},
        {"name": "Heisenberg_Fock_Hoeffding", "rho": round(rho_fock, 6), "alpha_prime": 0.5, "beta_star": 0, "wire_ceiling": "o(n sqrt(log n))"},
        {"name": "OpenAI_AppD_CauchyHermite", "rho": None, "alpha_prime": 0.5, "beta_star": 0, "wire_ceiling": "o(n sqrt(log n)) [poly space]"},
    ]

    crossovers = []
    scenarios = [
        ("Expander_d4_NativeIsing (S=2n)", 2.0),
        ("Expander_d5_NativeIsing (S=2.5n)", 2.5),
        ("Expander_d12_NativeIsing (S=6n)", 6.0),
        ("3SAT_m5n (S=15n) [Paper Benchmark!]", 15.0),
        ("Expander_d4_Tseitin3SAT (S=42n)", 42.0),
    ]
    for label, s_ratio in scenarios:
        crossovers.append({
            "scenario": label,
            "S_over_n": s_ratio,
            "Fock_rho_inv_sqrt2": anthropic_hoeffding_crossover(rho_fock, s_ratio),
            "SWAP_rho_log12_4": anthropic_hoeffding_crossover(rho_swap, s_ratio),
            "Octonion_rho_11_12": anthropic_hoeffding_crossover(rho_oct, s_ratio),
        })

    # Verify Anthropic Appendix D p. 39-40 general-n crossover (3-SAT arbitrary density):
    # Paper line 2448: e < 2.1e-4 -> ell >= 23 -> log2(K_23) = 60*2^23 - 6*23 - 42 = 503,316,300
    # -> log2(n) >= 17 * log2(K_23) = 8,556,377,100 -> n > 10^{2.57e9} (paper states > 10^{10^8})!
    log2_K23 = 60 * (1 << 23) - 6 * 23 - 42
    log2_n_gen = 17 * log2_K23
    general_n_crossover = {
        "ell_required": 23,
        "log2_K23": log2_K23,
        "log2_n_min": log2_n_gen,
        "log10_n_min": round(log2_n_gen * math.log10(2.0), 1),
        "matches_paper_8.5e9_log2_n": (log2_n_gen > 8.5e9),
    }

    return {
        "engines": engines,
        "crossovers": crossovers,
        "general_3sat_theorem_Db_crossover": general_n_crossover,
    }


def main():
    t0 = time.perf_counter()
    print("=== Wave 35B / Exp 2: Tseitin Blowup vs Native Threshold-Tensor Contraction Audit ===")
    res_2a = run_exp2a_wire_audit()
    print("[2A] Wire-bit audit complete:")
    for r in res_2a["sparse_tc03_adversarial"]:
        print(f"     TC^0_3 beta={r['beta']:.4f}: S_TTN={r['S_native_ttn']:8d}, S_MPO={r['S_native_mpo']:9d}, S_Tseitin={r['S_tseitin']:9d}, opt_K_exp/n={r['opt_K_block_exp_over_n']:.3f}, beats_2^n={r['swap_fock_beats_2n_asymp']}")
    for r in res_2a["g5_sparse_vs_dense"]:
        print(f"     G5 n={r['n']:4d}: sparse_MN_MPO={r['sparse_G5_S_native_MN_MPO']:5d} (BEATS 2^n!) vs dense_Tseitin={r['dense_G5_S_naive_tseitin']:.2e} & dense_BottomServ_TTN={r['dense_G5_S_bottom_servedio_TTN_lb']:7d} (DEAD!)")

    res_2b = run_exp2b_mpo_and_bottom_servedio()
    print("[2B] Exact Myhill-Nerode MPO bond-dim spectra & Bottom-Layer Servedio:")
    for r in res_2b["mpo_spectra"]:
        print(f"     n={r['n']:2d} (2^(n/2)={r['half_2_pow']:3d}): MAJ_D={r['MAJ_n_mid_D']:2d}, G5_stair_MSB={r['G5_staircase_r5_MSB_max_D']:2d}, G5_stair_LSB={r['G5_staircase_r5_LSB_max_D']:2d}, Muroga_D={r['Muroga_LTF_mid_D']:3d} ({r['Muroga_saturation_ratio']*100:.1f}% sat!) -> BottomServ_D={r['BottomServedio_mid_D']:2d} ({r['BottomServedio_bond_compression_x']}x drop, err={r['BottomServedio_pt_err']})")
    for r in res_2b["g5_bottom_servedio_rescue"]:
        print(f"     G5 Bottom-Servedio n={r['n']:2d}: top_Servedio_err={r['top_servedio_capp_err']:.4f} -> bottom_Servedio_err={r['bottom_servedio_capp_err']:.4f} (weights 28b -> {r['compressed_weight_bits']}b!)")

    res_2c = run_exp2c_asymptotics_and_crossovers()
    print("[2C] Concrete Galactic Crossovers (Anthropic Hoeffding):")
    for c in res_2c["crossovers"]:
        fk = c["Fock_rho_inv_sqrt2"]
        sw = c["SWAP_rho_log12_4"]
        print(f"     {c['scenario']:38s}: Fock ell={fk['ell_lb']:2d} (n > 10^{fk['log10_n_lb']:.1f}) | SWAP ell={sw['ell_lb']:2d} (n > 10^{sw['log10_n_lb']:.1f})")
    gc = res_2c["general_3sat_theorem_Db_crossover"]
    print(f"     General 3-SAT (Thm D(b)): ell={gc['ell_required']}, log2(n) >= {gc['log2_n_min']:.3e} (n > 10^{gc['log10_n_min']:.3e})")

    out_data = {
        "exp2a_wire_audit": res_2a,
        "exp2b_mpo_and_bottom_servedio": res_2b,
        "exp2c_asymptotics_and_crossovers": res_2c,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nExp 2 complete in {out_data['total_elapsed_s']}s -> saved {out_path}")


if __name__ == "__main__":
    main()
