#!/usr/bin/env python3
r"""
Wave 33A / Sketch 38 — Experiment 2 (MISSION 2a — WORLD RECORD HUNT!):
  ATTACKING Mul_{4,5}'s LAST 1.37% (3,584 / 262,144) Q-ORB 3 GAP
  TOWARD UNCONDITIONAL 11 <= MC(Mul_{4,5}) <= 12!

  Breakthrough Idea (ALL 15 Lagrangian 2-Planes of Sp_4(F_2)!):
    Wave 31B's exp5 only tested 3 of the 15 Lagrangian 2-planes of a_0*b_0 + a_3*b_4
    (the 3 worst rational-variable cuts {a_0,b_4}, {b_0,a_3}, {b_0,b_4} that collapse
     Mul_{4,5} down to Mul_{3,4} with r_1=6, where only 12/127 planes are 1-slack sealed!).
    The other 12 Lagrangian 2-planes (including 11 NON-RATIONAL diagonal/mixed planes like
    {a_0+a_3, b_0+b_4}, {a_0+b_4, b_0+a_3}, {a_0+b_0+a_3, b_0+a_3+b_4}!) preserve r_1 = 7
    on d' = 7 and r_1 = 7 on d'' = 6!
    Across 15 Lagrangian 2-planes x 4 affine shifts x 3 factors (u_1, v_1, u_1+v_1+1),
    every (l_u, l_v) pair gets 180 codim-2/codim-3 chances to hit a 1-slack sealed subspace!
    AND every single 1-slack certificate is 100% ZERO-SAT pure algebraic (zerosat_engine.py)!
"""

from __future__ import annotations

import json
import os
import sys
import time
from collections import Counter
from typing import Dict, List, Sequence, Set, Tuple

sys.path.insert(0, "/content")
if "__file__" in globals():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.modules.pop("zerosat_engine", None)

from zerosat_engine import (
    certify_1slack_tier4_d6_tt,
    certify_1slack_zerosat,
    gf2_mat_mul,
    gf2_mat_mul_vec,
    gf2_rref,
    gf2_transpose,
    mul_pure_quads,
    restrict_quads_to_subspace_anf,
)


def enumerate_sp4_lagrangian_planes() -> List[Tuple[int, int]]:
    """
    Enumerate ALL 15 Lagrangian 2-planes of the 4-dim symplectic form
      w(x, y) = x0*y1 + x1*y0 + x2*y3 + x3*y2
    corresponding to Q(z) = z0*z1 + z2*z3 on (z0, z1, z2, z3) = (a0, b0, a3, b4).
    """
    def symp(u: int, v: int) -> int:
        return (
            (((u >> 0) & 1) & ((v >> 1) & 1))
            ^ (((u >> 1) & 1) & ((v >> 0) & 1))
            ^ (((u >> 2) & 1) & ((v >> 3) & 1))
            ^ (((u >> 3) & 1) & ((v >> 2) & 1))
        )

    planes: Set[Tuple[int, int]] = set()
    for u in range(1, 16):
        for v in range(u + 1, 16):
            if symp(u, v) == 0:
                arr = sorted((u, v, u ^ v))
                planes.add((arr[0], arr[1]))
    res = sorted(planes)
    assert len(res) == 15, f"Expected 15 Lagrangian planes, got {len(res)}"
    return res


def lift_4bit_to_9bit(m4: int, coords4: Sequence[int]) -> int:
    out = 0
    for i, c in enumerate(coords4):
        if (m4 >> i) & 1:
            out |= 1 << c
    return out


def lagrangian_linear_residue(h1_4: int, h2_4: int, c1: int, c2: int, coords4: Sequence[int]) -> Tuple[int, List[int], Dict[int, int]]:
    """
    Exact brute-force verification on F_2^4 of:
      (z0*z1 + z2*z3)|_{h1.z = c1, h2.z = c2} == delta . z + const (mod 2),
    where delta is supported on the 2 free coordinates among coords4!
    Returns (delta_9bit, free_coords_9bit, rref_eqs_4bit).
    """
    # Find all 4 points z in F_2^4 satisfying h1.z = c1 and h2.z = c2
    pts = [
        z for z in range(16)
        if ((h1_4 & z).bit_count() & 1) == c1 and ((h2_4 & z).bit_count() & 1) == c2
    ]
    assert len(pts) == 4
    vals = [(((z >> 0) & 1) & ((z >> 1) & 1)) ^ (((z >> 2) & 1) & ((z >> 3) & 1)) for z in pts]
    # Check affine-ness: XOR of all 4 values MUST be 0!
    assert (vals[0] ^ vals[1] ^ vals[2] ^ vals[3]) == 0, "Not Lagrangian!"

    # RREF [h1_4, h2_4] to get canonical 2 free coords among 0..3
    rref_eqs: Dict[int, int] = {}
    for eq in (h1_4, h2_4):
        x = eq
        while x:
            p = (x & -x).bit_length() - 1
            b = rref_eqs.get(p)
            if b is None:
                for q, brow in rref_eqs.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(rref_eqs.keys()):
                    if (rref_eqs[q] >> p) & 1:
                        rref_eqs[q] ^= x
                rref_eqs[p] = x
                break
            x ^= b
    free4 = [i for i in range(4) if i not in rref_eqs]
    assert len(free4) == 2

    # Find unique linear mask delta_4 supported on free4 + const c0 matching vals on pts
    found = None
    for d0 in (0, 1):
        for d1 in (0, 1):
            dm4 = (d0 << free4[0]) | (d1 << free4[1])
            diffs = [vals[k] ^ ((dm4 & pts[k]).bit_count() & 1) for k in range(4)]
            if len(set(diffs)) == 1:
                found = dm4
                break
        if found is not None:
            break
    assert found is not None
    delta_9 = lift_4bit_to_9bit(found, coords4)
    return delta_9, [coords4[i] for i in free4], rref_eqs


def project_lin_to_codim2(l_9: int, rref_eqs_9: Dict[int, int], free_vars_9: Sequence[int]) -> int:
    """Restrict linear form l_9 to { eq . x = 0 } (dropping constants), returning 7-bit mask over free_vars_9."""
    # Express each pivot var p in terms of free_vars_9 via rref_eqs_9[p] ^ (1 << p)
    pos = {v: i for i, v in enumerate(free_vars_9)}
    out = 0
    for v in range(9):
        if not ((l_9 >> v) & 1):
            continue
        if v in pos:
            out ^= 1 << pos[v]
        else:
            row = rref_eqs_9[v] ^ (1 << v)
            rem = row
            while rem:
                lsb = rem & -rem
                fv = lsb.bit_length() - 1
                rem ^= lsb
                out ^= 1 << pos[fv]
    return out


def build_codim2_rref9(h1_9: int, h2_9: int) -> Tuple[Dict[int, int], List[int]]:
    rref_eqs: Dict[int, int] = {}
    for eq in (h1_9, h2_9):
        x = eq
        while x:
            p = (x & -x).bit_length() - 1
            b = rref_eqs.get(p)
            if b is None:
                for q, brow in rref_eqs.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(rref_eqs.keys()):
                    if (rref_eqs[q] >> p) & 1:
                        rref_eqs[q] ^= x
                rref_eqs[p] = x
                break
            x ^= b
    free_vars = [i for i in range(9) if i not in rref_eqs]
    return rref_eqs, free_vars


def main() -> None:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("WAVE 33A / SKETCH 38 — EXP 2: ATTACKING Mul_{4,5} Q-ORB 3 VIA ALL 15 LAGRANGIAN 2-PLANES!", flush=True)
    print("=" * 92, flush=True)

    d9, q9 = mul_pure_quads(4, 5)
    coords4 = [0, 4, 3, 8]  # (a0, b0, a3, b4) on Mul_{4,5}
    lag_planes = enumerate_sp4_lagrangian_planes()

    # Exact symmetry matrices P45, R45 on Mul_{4,5} (9 bits: a0..a3 = 0..3, b0..b4 = 4..8)
    Pa4 = [sum((1 << i) for i in range(k, 4) if (i & k) == k) for k in range(4)]
    Pb5 = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra4 = [1 << (3 - i) for i in range(4)]
    Rb5 = [1 << (4 - i) for i in range(5)]
    P45 = [Pa4[i] for i in range(4)] + [Pb5[j] << 4 for j in range(5)]
    R45 = [Ra4[i] for i in range(4)] + [Rb5[j] << 4 for j in range(5)]
    PT45 = gf2_transpose(P45, 9)
    RP45_T = gf2_transpose(gf2_mat_mul(R45, P45, 9), 9)

    plane_summaries = []
    # Track which l_u in 0..511 are killed as we scan each Lagrangian plane!
    ok_0inf_all = [False] * 512
    ok_0inf_t12 = [False] * 512  # Tier 1+2 only (no Tier 3!)
    ok_0inf_univ = [False] * 512  # Tier 1 universal_qtrap only!

    # Also store per-plane sealed hyperplane masks for greedy min cover!
    plane_sealed_sets: List[Dict] = []

    for pi, (h1_4, h2_4) in enumerate(lag_planes):
        tp = time.time()
        h1_9 = lift_4bit_to_9bit(h1_4, coords4)
        h2_9 = lift_4bit_to_9bit(h2_4, coords4)
        rref9, free_vars9 = build_codim2_rref9(h1_9, h2_9)

        # Restrict Mul_{4,5} to this codim-2 subspace L (d' = 7)
        dL, qL = restrict_quads_to_subspace_anf(d9, q9, [h1_9, h2_9])
        assert dL == 7
        res_self = certify_1slack_zerosat(dL, qL, extract_pfaffians=False, allow_tier3=True)

        sealed_h3_all: Set[int] = set()
        sealed_h3_t12: Set[int] = set()
        sealed_h3_univ: Set[int] = set()
        if res_self["sealed"]:
            sealed_h3_all.add(0)
            if res_self["mode"] in ("universal_qtrap", "profile_qtrap"):
                sealed_h3_t12.add(0)
            if res_self["mode"] == "universal_qtrap":
                sealed_h3_univ.add(0)

        mode_cnt: Counter = Counter()
        r1_cnt: Counter = Counter()
        # Test ALL 127 hyperplanes h3 of L (codim-3 subspaces, d'' = 6)!
        for h3 in range(1, 128):
            dK, qK = restrict_quads_to_subspace_anf(dL, qL, [h3])
            r1_cnt[len(qK)] += 1
            rK = certify_1slack_tier4_d6_tt(dK, qK)
            mode_cnt[rK["mode"]] += 1
            if rK["sealed"]:
                sealed_h3_all.add(h3)
                if rK["mode"] in ("universal_qtrap", "profile_qtrap"):
                    sealed_h3_t12.add(h3)
                if rK["mode"] == "universal_qtrap":
                    sealed_h3_univ.add(h3)

        # Compute exact 4 affine-shift residues and update ok_0inf!
        deltas = [lagrangian_linear_residue(h1_4, h2_4, c1, c2, coords4)[0] for c1 in (0, 1) for c2 in (0, 1)]
        cov_all = set()
        cov_t12 = set()
        cov_univ = set()
        for l in range(512):
            for dm in deltas:
                h3_proj = project_lin_to_codim2(l ^ dm, rref9, free_vars9)
                if h3_proj in sealed_h3_all:
                    ok_0inf_all[l] = True
                    cov_all.add(l)
                if h3_proj in sealed_h3_t12:
                    ok_0inf_t12[l] = True
                    cov_t12.add(l)
                if h3_proj in sealed_h3_univ:
                    ok_0inf_univ[l] = True
                    cov_univ.add(l)

        bad_now = sum(1 for x in ok_0inf_all if not x)
        bad_t12_now = sum(1 for x in ok_0inf_t12 if not x)
        dtp = round(time.time() - tp, 2)
        print(
            f"  [Lag {pi+1:2d}/15] ({hex(h1_9):>5s},{hex(h2_9):>5s}) r1_L={len(qL)} self={res_self['sealed']}({res_self['mode']}) | "
            f"h3_sealed={len(sealed_h3_all - {0}):3d}/127 (t12={len(sealed_h3_t12-{0}):3d}, univ={len(sealed_h3_univ-{0}):2d}) | "
            f"cov_l={len(cov_all):3d} | cum_bad_0inf={bad_now:3d}/512 (t12={bad_t12_now:3d}) [{dtp}s]",
            flush=True,
        )
        plane_summaries.append({
            "idx": pi + 1,
            "h1_4": h1_4, "h2_4": h2_4,
            "h1_9": hex(h1_9), "h2_9": hex(h2_9),
            "r1_L": len(qL),
            "self_sealed": res_self["sealed"],
            "self_mode": res_self["mode"],
            "n_h3_sealed_all": len(sealed_h3_all - {0}),
            "n_h3_sealed_t12": len(sealed_h3_t12 - {0}),
            "n_h3_sealed_univ": len(sealed_h3_univ - {0}),
            "mode_hist": dict(mode_cnt),
            "r1_hist": {str(k): v for k, v in sorted(r1_cnt.items())},
            "cov_l_all": len(cov_all),
            "cov_l_t12": len(cov_t12),
            "time_s": dtp,
        })
        plane_sealed_sets.append({
            "idx": pi + 1,
            "h1_9": h1_9, "h2_9": h2_9,
            "deltas": deltas,
            "sealed_all": sorted(sealed_h3_all),
            "sealed_t12": sorted(sealed_h3_t12),
            "sealed_univ": sorted(sealed_h3_univ),
            "cov_all": cov_all,
            "cov_t12": cov_t12,
        })

    # Compute FINAL Q-Orb 3 survivor counts across ALL 262,144 pairs (l_u, l_v)!
    def eval_qorb3(ok_arr: Sequence[bool]) -> Tuple[int, int, List[Tuple[int, int]]]:
        bad_u = [l for l in range(512) if not ok_arr[l]]
        if not bad_u:
            return 0, 0, []
        ok_v = [ok_arr[gf2_mat_mul_vec(PT45, l)] for l in range(512)]
        ok_w = [ok_arr[gf2_mat_mul_vec(RP45_T, l)] for l in range(512)]
        bad_v = [l for l in range(512) if not ok_v[l]]
        surv = [(lu, lv) for lu in bad_u for lv in bad_v if not ok_w[lu ^ lv]]
        return len(bad_u), len(surv), surv

    bu_all, sv_all, surv_all = eval_qorb3(ok_0inf_all)
    bu_t12, sv_t12, surv_t12 = eval_qorb3(ok_0inf_t12)
    bu_univ, sv_univ, surv_univ = eval_qorb3(ok_0inf_univ)

    print("\n" + "=" * 92, flush=True)
    print(f"  [VERDICT Mul_{{4,5}} Q-ORB 3 — ALL 15 LAGRANGIAN 2-PLANES (100% ZERO-SAT!)]", flush=True)
    print(f"    ALL  (Tier 1+2+3): bad_0inf = {bu_all:3d}/512 | Q3 SURVIVORS = {sv_all:,} / 262,144!", flush=True)
    print(f"    T1+2 (No Tier 3) : bad_0inf = {bu_t12:3d}/512 | Q3 SURVIVORS = {sv_t12:,} / 262,144!", flush=True)
    print(f"    UNIV (Tier 1)    : bad_0inf = {bu_univ:3d}/512 | Q3 SURVIVORS = {sv_univ:,} / 262,144!", flush=True)
    if sv_all == 0:
        print("  >>> BREAKTHROUGH WORLD RECORD: UNCONDITIONAL 11 <= MC(Mul_{4,5}) <= 12 PROVED ZERO-SAT!! <<<", flush=True)
    print("=" * 92, flush=True)

    # Greedy min cover of Lagrangian planes (if bad_0inf == 0 or surv == 0!)
    rem = set(range(512))
    greedy_lag = []
    while rem:
        best = max(plane_sealed_sets, key=lambda p: len(p["cov_all"] & rem))
        gain = len(best["cov_all"] & rem)
        if gain == 0:
            break
        greedy_lag.append({"idx": best["idx"], "h1_9": hex(best["h1_9"]), "h2_9": hex(best["h2_9"]), "gain": gain})
        rem -= best["cov_all"]

    out = {
        "mul45_qorb3_15lagrangian": {
            "bad_0inf_all": bu_all,
            "surv_all": sv_all,
            "bad_0inf_t12": bu_t12,
            "surv_t12": sv_t12,
            "bad_0inf_univ": bu_univ,
            "surv_univ": sv_univ,
            "surv_all_sample": [(hex(a), hex(b)) for a, b in surv_all[:20]],
            "bad_0inf_all_list": [hex(l) for l in range(512) if not ok_0inf_all[l]],
            "greedy_lagrangian_cover": greedy_lag,
            "greedy_rem": len(rem),
        },
        "planes": plane_summaries,
        "sealed_tables": [
            {
                "idx": p["idx"],
                "h1_9": hex(p["h1_9"]), "h2_9": hex(p["h2_9"]),
                "deltas": [hex(x) for x in p["deltas"]],
                "sealed_all": p["sealed_all"],
                "sealed_t12": p["sealed_t12"],
            }
            for p in plane_sealed_sets
        ],
        "total_wall_s": round(time.time() - t0, 3),
    }
    with open("/tmp/exp2_mul45_qorb3.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"[SAVED] /tmp/exp2_mul45_qorb3.json ({os.path.getsize('/tmp/exp2_mul45_qorb3.json')} bytes) in {out['total_wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
