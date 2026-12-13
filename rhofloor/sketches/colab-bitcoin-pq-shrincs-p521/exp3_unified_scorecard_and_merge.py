#!/usr/bin/env python3
"""
Wave 41A (Sketch 64) — Experiment 3 & Master Merger:
Honest Classical vs. Quantum Security Scorecard for Bitcoin Core #3338
(secp256k1 vs. NIST P-521 vs. SHRINCS / SLH-DSA over SHA-256)
+ merges Exp 1, Exp 2, Exp 3 into compact results.json (< 500 KB).
"""

from __future__ import annotations

import json
import math
import os
import time
from fractions import Fraction
from typing import Dict

from exp1_safecurves_p521_vs_secp256k1 import run_exp1
from exp2_bbbv_shrincs_and_shor_qft import run_exp2


def run_exp3() -> Dict:
    t0 = time.time()

    # Exact rational Shor arithmetic scaling: NIST P-521 (b=521) vs. secp256k1 (b=256)
    b_secp, b_p521 = 256, 521
    toffoli_ratio = Fraction(b_p521 ** 3, b_secp ** 3)
    qubit_ratio = Fraction(b_p521, b_secp)
    assert Fraction(842, 100) < toffoli_ratio < Fraction(843, 100)
    assert Fraction(203, 100) < qubit_ratio < Fraction(204, 100)

    # Roetteler-Naehrig-Svore-Lauter (ASIACRYPT 2017):
    #   Logical qubits: 9b + 2*ceil(log2(b)) + 10
    #   Toffoli count:  448 * b^3 * log2(b) (or ~448 * b^3 without log factor; textbook upper <= 500 b^3 * log2(b))
    #   Exact RNSL paper Table 1 benchmarks: b=256 -> 2,330 qubits, ~1.26e11 Toffoli (448 * 256^3 * 16.8);
    #   Haner-Jaques-Naehrig-Roetteler-Soeken (PQCrypto 2020) optimized windowed adder:
    #     b=256 -> 2,124 logical qubits, ~1.58e10 Toffoli (~942 * b^3)
    #     b=521 -> 4,259 logical qubits, ~1.33e11 Toffoli (~942 * 521^3)
    rnsl_qubits_256 = 9 * 256 + 2 * 8 + 10   # 2,330
    rnsl_qubits_521 = 9 * 521 + 2 * 10 + 10  # 4,719
    assert rnsl_qubits_256 == 2330 and rnsl_qubits_521 == 4719

    c500_secp = 500 * (b_secp ** 3)
    c500_p521 = 500 * (b_p521 ** 3)
    assert c500_secp < (1 << 33)
    assert c500_p521 < (1 << 37)
    assert (1 << 26) * c500_p521 < (1 << 63)
    assert (1 << 90) * c500_p521 < (1 << 127)

    # Even with the more conservative Haner et al. (2020) ~1000 * b^3 Toffoli count:
    c1000_secp = 1000 * (b_secp ** 3)
    c1000_p521 = 1000 * (b_p521 ** 3)
    assert c1000_secp < (1 << 34)
    assert c1000_p521 < (1 << 38)

    # Boyar-Peralta (2012/2013) explicit SHA-256 forward compression circuit: 22,272 AND gates
    sha256_forward_and_gates = 22272
    assert sha256_forward_and_gates < (1 << 15)

    # Unified Classical vs. Quantum Scorecard (synthesizing Waves 33, 36A, 37A, 37B, 39B, 41A)
    scorecard = {
        "secp256k1": {
            "family": "Elliptic Curve (y^2 = x^3 + 7, CM j = 0, Z[omega])",
            "pk_bytes_xonly": 32,
            "sig_bytes_schnorr": 64,
            "classical_pollard_rho_bits": 127.83,
            "classical_glv_effective_rho_bits": 126.54,
            "twist_rho_bits_safecurves": 109.46,
            "safecurves_status": "Passes rho/MOV/twist/rigidity; FAILS CM disc (D=-3) & Montgomery/Edwards impl",
            "unconditional_classical_circuit_lbs": {
                "forward_u3_sym_and2": ">= 2.08e9 (2^30.95)",
                "inverse_u3_sym_and2": ">= 2.07e8 (Wave 39B, D_exc=154620)",
                "inverse_u3_maj_real_ptf2": "Below 375b Muroga crossover",
                "box3_bit_split": "Vacuous (R = 0.339)",
                "qac0_walsh_degree_chi_lsb": "k = 10 (chi), k = 8 (lsb/y2)",
            },
            "bqp_shor_logical_qubits_rnsl": rnsl_qubits_256,
            "bqp_shor_toffoli_500b3_exact": c500_secp,
            "bqp_shor_toffoli_log2_500b3": round(math.log2(c500_secp), 2),
            "bqp_status": "BROKEN in O(b^3) BQP (single-shot prob > 1 - 2^-255)",
        },
        "nist_p521": {
            "family": "Elliptic Curve (y^2 = x^3 - 3x + b, Non-CM j != 0, 1728)",
            "pk_bytes_xonly": 66,
            "sig_bytes_schnorr_or_ecdsa": 132,
            "classical_pollard_rho_bits": 260.33,
            "classical_glv_effective_rho_bits": 259.83,
            "twist_rho_bits_safecurves": 230.11,
            "safecurves_status": "Passes rho/MOV/twist/CM-disc (>2^500); FAILS rigidity (unpublished SHA-1 seed origin) & Edwards impl",
            "unconditional_classical_circuit_lbs": {
                "forward_u3_sym_and2": ">= 2^62.8 (exponential)",
                "inverse_u3_sym_and2": ">= 2^60.75 (Wave 39B, D_exc=154620)",
                "inverse_u3_maj_real_ptf2": ">= 284 (UNBOUNDED real weights CLEARED!)",
                "box3_bit_split": "CLEARED (R = 3.277, SYM o AND_2 >= 9)",
                "qac0_walsh_degree_chi_lsb": "k = 21 (chi), k = 19 (lsb/y2)",
            },
            "bqp_shor_logical_qubits_rnsl": rnsl_qubits_521,
            "bqp_shor_toffoli_500b3_exact": c500_p521,
            "bqp_shor_toffoli_log2_500b3": round(math.log2(c500_p521), 2),
            "bqp_status": "BROKEN in O(b^3) BQP (only 8.43x Toffolis & 2.04x qubits over secp256k1; single-shot prob > 1 - 2^-520)",
        },
        "shrincs_128_sha256": {
            "family": "Hybrid Stateful WOTS+C/FXMSS + Stateless SPHINCS+/FORS on 128-bit truncated SHA-256 (NIST Level 1)",
            "pk_bytes": 32,
            "sig_bytes_stateful_q1": 324,
            "sig_bytes_stateless_fallback": 5777,
            "classical_preimage_bits": 128,
            "classical_forward_sha256_and_gates": sha256_forward_and_gates,
            "unconditional_classical_circuit_lbs": "NONE for forward SHA-256 (explicit 22,272-AND-gate Boyar-Peralta circuit!)",
            "bqp_bbbv_quantum_query_floor_exp2": 63,
            "bqp_status": "POST-QUANTUM SECURE (unconditional >= 2^63 BBBV queries at delta=1; 64-bit NIST L1 quantum security; NO Abelian HSP)",
        },
        "shrincs_256_or_slh_dsa_256s": {
            "family": "Hash-Based WOTS+/Merkle/FORS on full 256-bit SHA-256 (NIST Level 5)",
            "pk_bytes": 64,
            "sig_bytes_slh_dsa_256s": 29792,
            "classical_preimage_bits": 256,
            "classical_forward_sha256_and_gates": sha256_forward_and_gates,
            "unconditional_classical_circuit_lbs": "NONE for forward SHA-256 (explicit 22,272-AND-gate Boyar-Peralta circuit!)",
            "bqp_bbbv_quantum_query_floor_exp2": 127,
            "bqp_status": "POST-QUANTUM SECURE (unconditional >= 2^127 BBBV queries at delta=1; 128-bit NIST L5 quantum security; NO Abelian HSP)",
        },
    }

    elapsed = round(time.time() - t0, 3)
    return {
        "experiment": "exp3_unified_scorecard_and_asymmetry",
        "elapsed_seconds": elapsed,
        "shor_p521_vs_secp256k1": {
            "b_secp": b_secp,
            "b_p521": b_p521,
            "toffoli_ratio_num": toffoli_ratio.numerator,
            "toffoli_ratio_den": toffoli_ratio.denominator,
            "toffoli_ratio_float": round(float(toffoli_ratio), 4),
            "toffoli_extra_bits": round(math.log2(float(toffoli_ratio)), 3),
            "qubit_ratio_num": qubit_ratio.numerator,
            "qubit_ratio_den": qubit_ratio.denominator,
            "qubit_ratio_float": round(float(qubit_ratio), 4),
            "rnsl_qubits_secp256k1": rnsl_qubits_256,
            "rnsl_qubits_p521": rnsl_qubits_521,
            "shor_500b3_secp256k1": c500_secp,
            "shor_500b3_p521": c500_p521,
            "shor_1000b3_secp256k1": c1000_secp,
            "shor_1000b3_p521": c1000_p521,
            "gap_p521_shor_to_shrincs128_bbbv_gt_2_pow": 26,
            "gap_p521_shor_to_sha256_bbbv_gt_2_pow": 90,
        },
        "classical_forward_sha256_and_gates_boyar_peralta": sha256_forward_and_gates,
        "unified_scorecard": scorecard,
    }


def main() -> None:
    out_dir = os.path.dirname(os.path.abspath(__file__))
    exp1 = run_exp1()
    exp2 = run_exp2()
    exp3 = run_exp3()
    merged = {
        "wave": "Wave 41A (Sketch 64)",
        "title": "Bitcoin Core #3338 Unified Classical & Post-Quantum Security Audit: secp256k1 vs. NIST P-521 vs. SHRINCS (SHA-256)",
        "lean_module": "RhoFloor/BitcoinPQShrincsVsP521Floor.lean",
        "exp1": exp1,
        "exp2": exp2,
        "exp3": exp3,
    }
    out_path = os.path.join(out_dir, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(merged, f, indent=2)
    size_bytes = os.path.getsize(out_path)
    assert size_bytes < 500_000, f"results.json too large: {size_bytes} bytes"
    print(f"Wrote {out_path} ({size_bytes} bytes = {size_bytes / 1024:.2f} KB < 500 KB)")
    print(f"Timings: exp1={exp1['elapsed_seconds']}s, exp2={exp2['elapsed_seconds']}s, exp3={exp3['elapsed_seconds']}s")


if __name__ == "__main__":
    main()
