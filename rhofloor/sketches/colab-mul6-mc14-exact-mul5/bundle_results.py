#!/usr/bin/env python3
r"""
Wave 36E / Sketch 50 — Compact Results Bundler (`results.json < 500 KB`).

Packs ALL verified Mission 1A (Mul_6 >= 14), Mission 1B (Mul_{5,6} >= 13),
and Mission 2 (Mul_5 exact {12, 13} Rigid-Lift & Non-Bilinear SAT) witnesses
into a single self-contained, compact JSON artifact < 500 KB.
"""

from __future__ import annotations

import json
import os
import sys
from typing import Dict


def main() -> None:
    out_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))

    with open("/tmp/exp1_mul6_mul56_full.json") as f:
        exp1 = json.load(f)
    with open("/tmp/exp1b_ub_and_lag.json") as f:
        exp1b = json.load(f)
    with open("/tmp/exp2_mul5_rigid_lift.json") as f:
        exp2 = json.load(f)
    with open("/tmp/exp2b_h4_h21.json") as f:
        exp2b = json.load(f)
    with open("/tmp/exp3_colab_sat_results.json") as f:
        exp3 = json.load(f)

    # Compact cover summaries (just hex list + stats!)
    covers_compact = {}
    for k, v in exp1["covers"].items():
        covers_compact[k] = {
            "n_vectors": v["n_vectors"],
            "bad_all": v["bad_all"],
            "bad_t1_only": v["bad_t1_only"],
            "greedy_len": v["greedy_len"],
            "greedy_rem": v["greedy_rem"],
            "greedy_reps_hex": [x["h"] for x in v["greedy_orbits"]],
        }

    # Compact exp3 runs (keep full witness for EVERY SAT_VERIFIED hit, including positive control!)
    exp3_runs_compact = []
    for r in exp3["runs"]:
        rc = {k: v for k, v in r.items() if k != "witness"}
        if r.get("status") == "SAT_VERIFIED" and r.get("witness") is not None:
            rc["witness"] = r["witness"]
        exp3_runs_compact.append(rc)

    bundle: Dict = {
        "wave": "36E",
        "sketch": 50,
        "mission1_summaries": {
            "mul6": exp1["mul6_summary"],
            "mul56": exp1["mul56_summary"],
            "mul5": exp1["mul5_summary"],
            "mul45": exp1["mul45_summary"],
            "covers": covers_compact,
            "exp1_wall_s": exp1["total_wall_s"],
        },
        "mission1_certs": {
            "self_certs": exp1["self_certs"],
            "mul6_all_certs": exp1["mul6_all_certs"],
            "mul56_all_certs": exp1["mul56_all_certs"],
            "mul5_qcover_certs": exp1["mul5_qcover_certs"],
            "mul45_q3cover_certs": exp1["mul45_q3cover_certs"],
        },
        "upper_bounds": exp1b["upper_bounds"],
        "mul56_symplectic_lagrangians": {
            "all_15_self": exp1b["mul56_15_lagrangians"],
            "lag12_511_audit": exp1b["mul56_lag12_511_audit"],
        },
        "mission2_algebraic_rigid_lift": {
            "part2a_pure_a_16_pairs": exp2["part2a_pure_a_16_pairs"],
            "part2a_unsat_count": exp2["part2a_unsat_count"],
            "part2a_total_pairs": exp2["part2a_total_pairs"],
            "part2b_h4_511_planes": {
                k: v for k, v in exp2["part2b_h4_511_planes"].items() if k != "unsealed"
            } | {
                "tier4_last2_orbits": exp2b["h4_tier4_last2_orbits"],
                "total_non_b2_sealed": exp2b["h4_total_non_b2_sealed"],
                "h4_q12_slices": exp2b["h4_q12_slices"],
                "h4_q12_bad_q0": exp2b["h4_q12_bad_q0"],
            },
            "part2b_h21_mixed_511_audit": exp2b["h21_mixed_511_audit"],
            "part2b_h15b_dense_mixed_audit": exp2b["h15b_dense_mixed_audit"],
            "part2c_mul5_9plus3_depth1_rigid_lift": exp2["part2c_mul5_9plus3_depth1_rigid_lift"],
            "part2d_mul45_kara9_b4_lift_min_k": exp2["part2d_mul45_kara9_b4_lift_min_k"],
        },
        "mission2_colab_sat": {
            "solver": exp3["solver"],
            "n_sat": exp3["n_sat"],
            "n_unsat": exp3["n_unsat"],
            "n_timeout": exp3["n_timeout"],
            "total_wall_s": exp3["total_wall_s"],
            "runs": exp3_runs_compact,
        },
    }

    out_path = os.path.join(out_dir, "results.json")
    with open(out_path, "w") as f:
        json.dump(bundle, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"[BUNDLED] {out_path}: {sz:,} bytes ({sz/1024:.1f} KB, < 500 KB: {sz < 500_000})", flush=True)
    assert sz < 500_000, f"results.json exceeded 500 KB: {sz}"


if __name__ == "__main__":
    main()
