#!/usr/bin/env python3
"""
Wave 44A (Sketch 73) — Experiment 3:
Exact Bitcoin Block-Weight (4,000,000 WU), SegWit 4x Witness Discount,
UTXO Migration Throughput Arithmetic (100M & 180M UTXOs @ 144 blocks/day),
Commit-Reveal 2-Tx Emergency Rescue Weight, and Unified Merge into compact results.json.

Pure Python stdlib (exact integer and Fraction arithmetic).
"""

from __future__ import annotations

import json
import os
import time
from fractions import Fraction
from typing import Dict, List, Tuple

MAX_BLOCK_WEIGHT = 4_000_000
BLOCKS_PER_DAY = 144
UTXO_100M = 100_000_000
UTXO_180M = 180_000_000

# All 8 Bitcoin Core #3338 signature/hybrid candidates: (id, label, pk_bytes, sig_bytes)
SCHEMES: List[Tuple[str, str, int, int]] = [
    ("bip340", "BIP-340 (secp256k1)", 32, 64),
    ("p521", "NIST P-521 (secp521r1)", 66, 132),
    ("shrincs_stateful", "SHRINCS-stateful", 32, 324),
    ("hybrid_bip340_shrincs_stateful", "Hybrid BIP-340 + SHRINCS-stateful", 64, 388),
    ("falcon512", "Falcon-512", 897, 666),
    ("mldsa44", "ML-DSA-44", 1312, 2420),
    ("hybrid_bip340_mldsa44", "Hybrid BIP-340 + ML-DSA-44", 1344, 2484),
    ("shrincs_stateless", "SHRINCS-stateless", 32, 7856),
]

# Transaction base-byte geometries (non-witness bytes; multiplied by 4 for WU):
#   41 B: per-input marginal non-witness cost in batched k-in-1-out consolidation sweep
#   94 B: 1-in-1-out single-UTXO migration tx (4 ver + 1 vin + 41 in + 1 vout + 43 out + 4 locktime)
#  137 B: 1-in-2-out standard payment tx (94 + 43 second 32B-program output)
GEOMETRIES: List[Tuple[str, str, int]] = [
    ("batched_input_41B", "Batched-input marginal (41 B base/input)", 41),
    ("migration_1in1out_94B", "1-in-1-out migration tx (94 B base)", 94),
    ("standard_1in2out_137B", "1-in-2-out standard tx (137 B base)", 137),
]


def tx_weight(base_bytes: int, witness_bytes: int) -> int:
    return 4 * base_bytes + witness_bytes


def tx_weight_no_discount(base_bytes: int, witness_bytes: int) -> int:
    return 4 * (base_bytes + witness_bytes)


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def run_part4_block_weight() -> Dict[str, object]:
    geometry_tables: Dict[str, List[Dict[str, object]]] = {}

    for geom_id, geom_label, base_b in GEOMETRIES:
        rows: List[Dict[str, object]] = []
        for sid, label, pk_b, sig_b in SCHEMES:
            wit_b = pk_b + sig_b
            wu = tx_weight(base_b, wit_b)
            wu_nodisc = tx_weight_no_discount(base_b, wit_b)
            vbytes_ceil = ceil_div(wu, 4)

            per_blk = MAX_BLOCK_WEIGHT // wu
            per_blk_nodisc = MAX_BLOCK_WEIGHT // wu_nodisc

            days_100m = ceil_div(UTXO_100M, per_blk * BLOCKS_PER_DAY)
            days_180m = ceil_div(UTXO_180M, per_blk * BLOCKS_PER_DAY)
            days_100m_nodisc = ceil_div(UTXO_100M, per_blk_nodisc * BLOCKS_PER_DAY)
            days_180m_nodisc = ceil_div(UTXO_180M, per_blk_nodisc * BLOCKS_PER_DAY)

            # Realistic partial blockspace allocation (50% and 25% of block weight for migration)
            per_blk_50pct = (MAX_BLOCK_WEIGHT // 2) // wu
            per_blk_25pct = (MAX_BLOCK_WEIGHT // 4) // wu
            days_100m_50pct = ceil_div(UTXO_100M, per_blk_50pct * BLOCKS_PER_DAY)
            days_180m_50pct = ceil_div(UTXO_180M, per_blk_50pct * BLOCKS_PER_DAY)
            days_100m_25pct = ceil_div(UTXO_100M, per_blk_25pct * BLOCKS_PER_DAY)
            days_180m_25pct = ceil_div(UTXO_180M, per_blk_25pct * BLOCKS_PER_DAY)

            speedup_frac = Fraction(wu_nodisc, wu)
            tps_frac = Fraction(per_blk, 600)

            rows.append(
                {
                    "id": sid,
                    "label": label,
                    "base_bytes": base_b,
                    "pk_bytes": pk_b,
                    "sig_bytes": sig_b,
                    "witness_bytes": wit_b,
                    "tx_weight_wu": wu,
                    "tx_weight_no_discount_wu": wu_nodisc,
                    "tx_vbytes_ceil": vbytes_ceil,
                    "tx_per_block": per_blk,
                    "tx_per_block_no_discount": per_blk_nodisc,
                    "tps_exact_num": tps_frac.numerator,
                    "tps_exact_den": tps_frac.denominator,
                    "segwit_discount_ratio_num": speedup_frac.numerator,
                    "segwit_discount_ratio_den": speedup_frac.denominator,
                    "days_100m_100pct": days_100m,
                    "days_180m_100pct": days_180m,
                    "days_100m_no_discount": days_100m_nodisc,
                    "days_180m_no_discount": days_180m_nodisc,
                    "days_100m_50pct": days_100m_50pct,
                    "days_180m_50pct": days_180m_50pct,
                    "days_100m_25pct": days_100m_25pct,
                    "days_180m_25pct": days_180m_25pct,
                }
            )

        # Verify strict monotonically increasing weight & strict decreasing capacity
        for i in range(len(rows) - 1):
            assert rows[i]["tx_weight_wu"] < rows[i + 1]["tx_weight_wu"]  # type: ignore[operator]
            assert rows[i]["tx_per_block"] > rows[i + 1]["tx_per_block"]  # type: ignore[operator]
            assert rows[i]["days_100m_100pct"] < rows[i + 1]["days_100m_100pct"]  # type: ignore[operator]
            assert rows[i]["days_180m_100pct"] < rows[i + 1]["days_180m_100pct"]  # type: ignore[operator]

        geometry_tables[geom_id] = rows

    # Reference: P2TR Key-Path Spend (pk is already in scriptPubKey, witness is only 64 B sig)
    p2tr_keypath_1in1out_wu = tx_weight(94, 64)
    p2tr_keypath_per_blk = MAX_BLOCK_WEIGHT // p2tr_keypath_1in1out_wu
    p2tr_keypath_ref = {
        "label": "P2TR Key-Path BIP-340 (0 B wit pk + 64 B sig)",
        "base_bytes": 94,
        "witness_bytes": 64,
        "tx_weight_wu": p2tr_keypath_1in1out_wu,
        "tx_per_block": p2tr_keypath_per_blk,
        "days_100m_100pct": ceil_div(UTXO_100M, p2tr_keypath_per_blk * BLOCKS_PER_DAY),
        "days_180m_100pct": ceil_div(UTXO_180M, p2tr_keypath_per_blk * BLOCKS_PER_DAY),
    }

    # Commit-Reveal 2-Tx Emergency Rescue Weight (BIP-360 hash-locked spend):
    #   Phase 1 Commit Tx: 94 B base (or 1-in-1-out + 32 B commitment output ~ 94 B base) + 96 B fee-input witness = 472 WU
    #   Phase 2 Reveal Tx: 94 B base + (32 B pk + 32 B salt + 64 B optional sig = 128 B witness) = 504 WU
    #   Total 2-phase rescue weight per UTXO = 472 + 504 = 976 WU (or hash-only reveal without EC sig: 472 + 440 = 912 WU)
    cr_commit_wu = tx_weight(94, 96)
    cr_reveal_with_sig_wu = tx_weight(94, 32 + 32 + 64)
    cr_reveal_hash_only_wu = tx_weight(94, 32 + 32)
    cr_total_with_sig_wu = cr_commit_wu + cr_reveal_with_sig_wu
    cr_total_hash_only_wu = cr_commit_wu + cr_reveal_hash_only_wu
    cr_per_blk_with_sig = MAX_BLOCK_WEIGHT // cr_total_with_sig_wu
    cr_per_blk_hash_only = MAX_BLOCK_WEIGHT // cr_total_hash_only_wu

    commit_reveal_rescue_budget = {
        "phase1_commit_wu": cr_commit_wu,
        "phase2_reveal_with_sig_wu": cr_reveal_with_sig_wu,
        "phase2_reveal_hash_only_wu": cr_reveal_hash_only_wu,
        "total_rescue_with_sig_wu": cr_total_with_sig_wu,
        "total_rescue_hash_only_wu": cr_total_hash_only_wu,
        "rescues_per_block_with_sig": cr_per_blk_with_sig,
        "rescues_per_block_hash_only": cr_per_blk_hash_only,
        "days_100m_with_sig": ceil_div(UTXO_100M, cr_per_blk_with_sig * BLOCKS_PER_DAY),
        "days_180m_with_sig": ceil_div(UTXO_180M, cr_per_blk_with_sig * BLOCKS_PER_DAY),
        "days_100m_hash_only": ceil_div(UTXO_100M, cr_per_blk_hash_only * BLOCKS_PER_DAY),
        "days_180m_hash_only": ceil_div(UTXO_180M, cr_per_blk_hash_only * BLOCKS_PER_DAY),
    }

    # Exact hybrid overhead deltas (on 1-in-1-out 94 B migration tx):
    m94 = {r["id"]: r for r in geometry_tables["migration_1in1out_94B"]}
    hybrid_overheads = {
        "hybrid_shrincs_vs_shrincs_wu_delta": int(m94["hybrid_bip340_shrincs_stateful"]["tx_weight_wu"])
        - int(m94["shrincs_stateful"]["tx_weight_wu"]),
        "hybrid_shrincs_vs_shrincs_days_100m_delta": int(m94["hybrid_bip340_shrincs_stateful"]["days_100m_100pct"])
        - int(m94["shrincs_stateful"]["days_100m_100pct"]),
        "hybrid_mldsa44_vs_mldsa44_wu_delta": int(m94["hybrid_bip340_mldsa44"]["tx_weight_wu"])
        - int(m94["mldsa44"]["tx_weight_wu"]),
        "hybrid_mldsa44_vs_mldsa44_days_100m_delta": int(m94["hybrid_bip340_mldsa44"]["days_100m_100pct"])
        - int(m94["mldsa44"]["days_100m_100pct"]),
    }

    return {
        "constants": {
            "max_block_weight_wu": MAX_BLOCK_WEIGHT,
            "blocks_per_day": BLOCKS_PER_DAY,
            "utxo_100m": UTXO_100M,
            "utxo_180m": UTXO_180M,
        },
        "geometry_tables": geometry_tables,
        "p2tr_keypath_reference": p2tr_keypath_ref,
        "commit_reveal_rescue_budget": commit_reveal_rescue_budget,
        "hybrid_overheads_94B": hybrid_overheads,
    }


def main() -> None:
    t0 = time.perf_counter()
    base_dir = os.path.dirname(os.path.abspath(__file__))

    exp1_path = os.path.join(base_dir, "exp1_results.json")
    exp2_path = os.path.join(base_dir, "exp2_results.json")
    with open(exp1_path, "r", encoding="utf-8") as f:
        exp1_data = json.load(f)
    with open(exp2_path, "r", encoding="utf-8") as f:
        exp2_data = json.load(f)

    p4 = run_part4_block_weight()
    elapsed = time.perf_counter() - t0

    merged = {
        "wave": "44A",
        "sketch": 73,
        "title": "Bitcoin Core #3338 Migration Protocol Formalization: Hybrid AND-Combiner, Commit-Reveal, MuSig2/FROST Threshold Schnorr, & Exact Block-Weight Throughput",
        "exp1": exp1_data,
        "exp2": exp2_data,
        "exp3_block_weight_and_migration": {
            "elapsed_sec": round(elapsed, 4),
            **p4,
        },
    }

    out_path = os.path.join(base_dir, "results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(merged, f, indent=2)

    # Clean intermediate partial JSON files so only compact results.json remains
    os.remove(exp1_path)
    os.remove(exp2_path)

    size_bytes = os.path.getsize(out_path)
    assert size_bytes < 500_000, f"results.json too large: {size_bytes} B"

    print(f"[exp3] Completed in {elapsed:.4f}s; merged results.json = {size_bytes} B ({size_bytes / 1024:.2f} KB < 500 KB)")
    print("  1-in-1-out (94 B base) summary:")
    for row in p4["geometry_tables"]["migration_1in1out_94B"]:  # type: ignore[index]
        print(
            f"    {row['label']:34s} | wit={row['witness_bytes']:4d}B | WU={row['tx_weight_wu']:4d} | "
            f"tx/blk={row['tx_per_block']:5d} | 100M={row['days_100m_100pct']:4d}d | 180M={row['days_180m_100pct']:4d}d"
        )


if __name__ == "__main__":
    main()
