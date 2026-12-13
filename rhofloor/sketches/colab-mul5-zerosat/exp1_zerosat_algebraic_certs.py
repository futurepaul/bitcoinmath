#!/usr/bin/env python3
"""
Wave 33A / Sketch 38 — Experiment 1:
  ZERO-SAT ALGEBRAIC 1-SLACK CERTIFICATES FOR UNCONDITIONAL 12 <= MC(Mul_5) <= 13!

  ZERO SAT solvers! Pure Python stdlib GF(2) linear algebra + Pfaffians + ANF deg-2/3/4!
  Runs across:
    1. Self 1-slack sanity checks: Mul_4, Mul_{3,5}, Mul_{4,5}, Mul_5, Mul_{5,6}, Mul_6
    2. ALL 110/110 non-rational hyperplane orbits of Mul_5
    3. ALL 103/103 hyperplane orbits of Mul_{4,5}
    4. ALL 33/33 hyperplane orbits of Mul_4
    5. ALL 59/59 hyperplane orbits of Mul_{3,5}
    6. Greedy Minimum-Cover analysis for Q-Orb 1/2 (Mul_{4,5}) & Q-Orb 3 (Mul_4) -> Lean 4!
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
    certify_1slack_zerosat,
    enumerate_hyperplane_orbits,
    gf2_mat_mul,
    gf2_mat_mul_vec,
    gf2_transpose,
    mul_pure_quads,
    mul_symmetry_group,
    restrict_mul_to_subspace_anf,
)


def expand_orbits(na: int, nb: int, reps: Sequence[int]) -> Set[int]:
    d = na + nb
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    s: Set[int] = set()
    for h0 in reps:
        for gt in GT:
            s.add(gf2_mat_mul_vec(gt, h0))
    return s


def run_suite(na: int, nb: int, skip_r1_lt: int | None = None) -> Dict:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d = na + nb
    orbits = enumerate_hyperplane_orbits(na, nb)
    print(f"\n=== [{tname}] ZERO-SAT ALGEBRAIC 1-SLACK SUITE ({len(orbits)} orbits, {(1<<d)-1} planes) ===", flush=True)

    records = []
    mode_hist: Counter = Counter()
    c1_hist: Counter = Counter()
    tf_deg4_pure = 0
    sealed_orbits = 0
    sealed_planes = 0
    skipped = []
    failed = []

    for idx, (h, osz) in enumerate(orbits):
        d_H, q_H = restrict_mul_to_subspace_anf(na, nb, [h])
        if skip_r1_lt is not None and len(q_H) < skip_r1_lt:
            skipped.append({"h": hex(h), "osz": osz, "r1": len(q_H)})
            continue
        res = certify_1slack_zerosat(d_H, q_H)
        res["h"] = hex(h)
        res["h_int"] = h
        res["osz"] = osz
        records.append(res)
        mode_hist[res["mode"]] += 1
        if "case1" in res:
            c1_hist[res["case1"]["mode"]] += 1
        if res.get("typeF", {}).get("deg4_pure_ok"):
            tf_deg4_pure += 1
        if res["sealed"]:
            sealed_orbits += 1
            sealed_planes += osz
        else:
            failed.append({k: v for k, v in res.items() if k not in ("qtrap_basis", "qstar_basis", "case1")})
        if (idx + 1) % 25 == 0 or (idx + 1) == len(orbits):
            print(
                f"  ... {idx+1}/{len(orbits)} ({time.time()-t0:.2f}s): "
                f"sealed={sealed_orbits}/{idx+1-len(skipped)} (planes={sealed_planes}), "
                f"modes={dict(mode_hist)}, c1={dict(c1_hist)}",
                flush=True,
            )

    dt = round(time.time() - t0, 3)
    print(
        f"  [DONE {tname}] {dt}s | sealed={sealed_orbits}/{len(orbits)-len(skipped)} "
        f"(planes={sealed_planes}), modes={dict(mode_hist)}, c1={dict(c1_hist)}, "
        f"deg4_pure_typeF={tf_deg4_pure}",
        flush=True,
    )
    if failed:
        print(f"  [UNSEALED {tname}] ({len(failed)}): {[(f['h'], f['osz'], f['mode'], f['miss']) for f in failed[:12]]}", flush=True)
    return {
        "target": tname,
        "na": na,
        "nb": nb,
        "n_orbits": len(orbits),
        "sealed_orbits": sealed_orbits,
        "sealed_planes": sealed_planes,
        "skipped": skipped,
        "mode_hist": dict(mode_hist),
        "c1_hist": dict(c1_hist),
        "deg4_pure_typeF": tf_deg4_pure,
        "time_s": dt,
        "records": records,
    }


def proj(mask: int, coords: Sequence[int]) -> int:
    out = 0
    for idx, c in enumerate(coords):
        if (mask >> c) & 1:
            out |= 1 << idx
    return out


def compute_greedy_min_covers(m45_suite: Dict, m4_suite: Dict) -> Dict:
    """
    Find the SMALLEST set of Zero-SAT orbits of Mul_{4,5} & Mul_4
    (preferring Tier-1 universal_qtrap -> Tier-2 profile_qtrap -> Tier-3 l1_refined_qtrap)
    that STILL yield bad_q0 = 0/1024 (Q-Orb 1 & 2) and bad_u = 0/1024 (Q-Orb 3) on Mul_5!
    """
    def mode_tier(r: Dict) -> int:
        if r["mode"] == "universal_qtrap":
            if r["case1"]["mode"] == "universal_lambda" and r["typeF"]["deg4_pure_ok"]:
                return 0
            return 1
        if r["mode"] == "profile_qtrap":
            return 2
        return 3

    # 1. Mul_{4,5} cover for Mul_5 Q-Orb 1 & 2 (bad_q0 = 0/1024)
    c5_a0 = [1, 2, 3, 4, 5, 6, 7, 8, 9]
    c5_b0 = [6, 7, 8, 9, 0, 1, 2, 3, 4]
    G45 = mul_symmetry_group(4, 5)
    GT45 = [gf2_transpose(g, 9) for g in G45]

    l_to_45 = [
        {proj(l ^ (c << 5), c5_a0) for c in (0, 1)} | {proj(l ^ (c << 0), c5_b0) for c in (0, 1)}
        for l in range(1024)
    ]
    unc45 = {l for l in range(1024) if 0 not in l_to_45[l]}

    sealed45 = [r for r in m45_suite["records"] if r["sealed"]]
    univ45 = [r for r in sealed45 if r["mode"] == "universal_qtrap"]
    t12_45 = [r for r in sealed45 if r["mode"] in ("universal_qtrap", "profile_qtrap")]
    all45_planes = expand_orbits(4, 5, [r["h_int"] for r in sealed45]) | {0}
    t12_45_planes = expand_orbits(4, 5, [r["h_int"] for r in t12_45]) | {0}
    univ45_planes = expand_orbits(4, 5, [r["h_int"] for r in univ45]) | {0}
    bad_all45 = sum(1 for l in range(1024) if not (l_to_45[l] & all45_planes))
    bad_t12_45 = sum(1 for l in range(1024) if not (l_to_45[l] & t12_45_planes))
    bad_univ45 = sum(1 for l in range(1024) if not (l_to_45[l] & univ45_planes))

    cand_cov45 = []
    for r in sealed45:
        orb = {gf2_mat_mul_vec(gt, r["h_int"]) for gt in GT45}
        cov = {l for l in unc45 if l_to_45[l] & orb}
        cand_cov45.append((mode_tier(r), r["h_int"], r["h"], r["osz"], r["mode"], r["dim_qtrap"], r["case1"]["mode"], cov))

    chosen45 = []
    rem45 = set(unc45)
    while rem45:
        best = None
        best_key = (-999, -1)
        for item in cand_cov45:
            tier, hi, hs, osz, md, dqt, c1m, cov = item
            gain = len(cov & rem45)
            if gain == 0:
                continue
            key = (-tier, gain)
            if key > best_key:
                best_key = key
                best = item
        if best is None:
            break
        tier, hi, hs, osz, md, dqt, c1m, cov = best
        chosen45.append({"h": hs, "osz": osz, "mode": md, "dim_qtrap": dqt, "c1": c1m, "tier": tier})
        rem45 -= cov

    # 2. Mul_4 cover for Mul_5 Q-Orb 3 (bad_u = 0/1024 AND 0/1,048,576 survivors using Mul_4 ALONE!)
    c_K1 = [1, 2, 3, 4, 5, 6, 7, 8]
    c_K2 = [0, 1, 2, 3, 6, 7, 8, 9]
    G4 = mul_symmetry_group(4, 4)
    GT4 = [gf2_transpose(g, 8) for g in G4]
    l_to_4 = [
        {proj(l ^ (c0 << 5) ^ (c4 << 4), c_K1) for c0 in (0, 1) for c4 in (0, 1)}
        | {proj(l ^ (c0 << 0) ^ (c4 << 9), c_K2) for c0 in (0, 1) for c4 in (0, 1)}
        for l in range(1024)
    ]
    unc4 = {l for l in range(1024) if 0 not in l_to_4[l]}
    sealed4 = [r for r in m4_suite["records"] if r["sealed"]]
    t12_4 = [r for r in sealed4 if r["mode"] in ("universal_qtrap", "profile_qtrap")]
    all4_planes = expand_orbits(4, 4, [r["h_int"] for r in sealed4]) | {0}
    t12_4_planes = expand_orbits(4, 4, [r["h_int"] for r in t12_4]) | {0}

    Pa5 = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra5 = [1 << (4 - i) for i in range(5)]
    P5 = [Pa5[i] for i in range(5)] + [Pa5[j] << 5 for j in range(5)]
    R5 = [Ra5[i] for i in range(5)] + [Ra5[j] << 5 for j in range(5)]
    PT5 = gf2_transpose(P5, 10)
    RP5_T = gf2_transpose(gf2_mat_mul(R5, P5, 10), 10)

    def qorb3_survivors(m4_set: Set[int]) -> Tuple[int, int]:
        ok_u = [bool(l_to_4[l] & m4_set) for l in range(1024)]
        bad_u = [l for l in range(1024) if not ok_u[l]]
        if not bad_u:
            return 0, 0
        ok_v = [ok_u[gf2_mat_mul_vec(PT5, l)] for l in range(1024)]
        ok_w = [ok_u[gf2_mat_mul_vec(RP5_T, l)] for l in range(1024)]
        bad_v = [l for l in range(1024) if not ok_v[l]]
        surv = sum(1 for lu in bad_u for lv in bad_v if not ok_w[lu ^ lv])
        return len(bad_u), surv

    bu_all4, surv_all4 = qorb3_survivors(all4_planes)
    bu_t12_4, surv_t12_4 = qorb3_survivors(t12_4_planes)

    cand_cov4 = []
    for r in sealed4:
        orb = {gf2_mat_mul_vec(gt, r["h_int"]) for gt in GT4}
        cov = {l for l in unc4 if l_to_4[l] & orb}
        cand_cov4.append((mode_tier(r), r["h_int"], r["h"], r["osz"], r["mode"], r["dim_qtrap"], r["case1"]["mode"], cov))

    chosen4 = []
    rem4 = set(unc4)
    while rem4:
        best = None
        best_key = (-999, -1)
        for item in cand_cov4:
            tier, hi, hs, osz, md, dqt, c1m, cov = item
            gain = len(cov & rem4)
            if gain == 0:
                continue
            key = (-tier, gain)
            if key > best_key:
                best_key = key
                best = item
        if best is None:
            break
        tier, hi, hs, osz, md, dqt, c1m, cov = best
        chosen4.append({"h": hs, "osz": osz, "mode": md, "dim_qtrap": dqt, "c1": c1m, "tier": tier})
        rem4 -= cov

    chosen4_3f = []
    cur_m4 = {0}
    for item in chosen4:
        chosen4_3f.append(item)
        cur_m4 |= expand_orbits(4, 4, [int(item["h"], 16)])
        bu, sv = qorb3_survivors(cur_m4)
        if sv == 0:
            break

    print("\n=== GREEDY MINIMUM ZERO-SAT COVERS FOR MC(Mul_5) >= 12 ===", flush=True)
    print(f"  Mul_{{4,5}} Q-Orb 1&2: bad_all={bad_all45}/1024, bad_t12={bad_t12_45}/1024, bad_univ={bad_univ45}/1024 | greedy min cover = {len(chosen45)} orbits (rem={len(rem45)})", flush=True)
    print(f"  Mul_4     Q-Orb 3  : all=(bad_u={bu_all4}, surv={surv_all4}), t12=(bad_u={bu_t12_4}, surv={surv_t12_4})", flush=True)
    print(f"  Mul_4     greedy min cover: bad_u=0 needs {len(chosen4)} orbits (rem={len(rem4)}); 3-factor surv=0 needs ONLY {len(chosen4_3f)} orbits!", flush=True)

    return {
        "mul45_q12": {
            "bad_all": bad_all45,
            "bad_t12": bad_t12_45,
            "bad_univ": bad_univ45,
            "n_sealed": len(sealed45),
            "n_t12": len(t12_45),
            "n_univ": len(univ45),
            "greedy_cover_len": len(chosen45),
            "greedy_rem": len(rem45),
            "greedy_cover": chosen45,
        },
        "mul4_q3": {
            "bad_u_all": bu_all4,
            "surv_all": surv_all4,
            "bad_u_t12": bu_t12_4,
            "surv_t12": surv_t12_4,
            "n_sealed": len(sealed4),
            "n_t12": len(t12_4),
            "greedy_bad_u_0_len": len(chosen4),
            "greedy_rem": len(rem4),
            "greedy_cover_bad_u_0": chosen4,
            "greedy_3factor_surv_0_len": len(chosen4_3f),
            "greedy_cover_3factor_surv_0": chosen4_3f,
        },
    }


def main() -> None:
    t_all = time.time()
    print("=" * 92, flush=True)
    print("WAVE 33A / SKETCH 38 — EXP 1: PURE-STDLIB ZERO-SAT ALGEBRAIC 1-SLACK CERTIFIER", flush=True)
    print("=" * 92, flush=True)

    # 1. Self 1-slack checks!
    print("\n=== [SELF 1-SLACK SANITY CHECKS] ===", flush=True)
    self_results = {}
    for (na, nb) in [(4, 4), (3, 5), (4, 5), (5, 5), (5, 6), (6, 6)]:
        d, qs = mul_pure_quads(na, nb)
        r = certify_1slack_zerosat(d, qs)
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        print(
            f"  [{tname:9s}] d={d:2d}, r1={r['r1']:2d}, dim_Q*={r['dim_qstar']}, "
            f"sealed={r['sealed']}, mode={r['mode']}, dim_Qtrap={r.get('dim_qtrap')}, "
            f"c1={r.get('case1',{}).get('mode')}, deg4_pure_F={r.get('typeF',{}).get('deg4_pure_ok')}, "
            f"t={r['time_s']}s",
            flush=True,
        )
        self_results[tname] = {k: v for k, v in r.items() if k != "case1"} | {
            "case1_mode": r.get("case1", {}).get("mode"),
            "case1_lambda": r.get("case1", {}).get("lambda"),
            "n_minors4": len(r.get("case1", {}).get("minors4", [])),
            "n_minors6": len(r.get("case1", {}).get("minors6", [])),
        }

    # 2. Hyperplane suites: Mul_4, Mul_{3,5}, Mul_{4,5}, Mul_5!
    m4_suite = run_suite(4, 4)
    m35_suite = run_suite(3, 5)
    m45_suite = run_suite(4, 5)
    m5_suite = run_suite(5, 5, skip_r1_lt=9)

    # 3. Greedy minimum covers for Lean 4!
    covers = compute_greedy_min_covers(m45_suite, m4_suite)

    # Save full compact summary
    def strip_suite(s: Dict) -> Dict:
        return {
            k: v for k, v in s.items() if k != "records"
        } | {
            "records_compact": [
                {
                    "h": r["h"],
                    "osz": r["osz"],
                    "d": r["d"],
                    "r1": r["r1"],
                    "dim_qstar": r["dim_qstar"],
                    "miss": r["miss"],
                    "sealed": r["sealed"],
                    "mode": r["mode"],
                    "dim_qtrap": r.get("dim_qtrap"),
                    "qstar_basis": r.get("qstar_basis"),
                    "qtrap_basis": r.get("qtrap_basis"),
                    "c1_mode": r.get("case1", {}).get("mode"),
                    "c1_lambda": r.get("case1", {}).get("lambda"),
                    "n_m4": len(r.get("case1", {}).get("minors4", [])),
                    "n_m6": len(r.get("case1", {}).get("minors6", [])),
                    "deg4_pure_F": r.get("typeF", {}).get("deg4_pure_ok"),
                    "n_gates": r.get("n_gates"),
                    "max_dim_w": r.get("max_dim_w"),
                    "time_s": r["time_s"],
                }
                for r in s["records"]
            ]
        }

    out = {
        "self_checks": self_results,
        "mul4": strip_suite(m4_suite),
        "mul35": strip_suite(m35_suite),
        "mul45": strip_suite(m45_suite),
        "mul5_nonrat": strip_suite(m5_suite),
        "greedy_covers": covers,
        "total_wall_s": round(time.time() - t_all, 3),
    }
    with open("/tmp/exp1_zerosat_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[SAVED] /tmp/exp1_zerosat_results.json ({os.path.getsize('/tmp/exp1_zerosat_results.json')} bytes) in {out['total_wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
