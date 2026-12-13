#!/usr/bin/env python3
r"""
Wave 33A / Sketch 38 — Experiment 3 (MISSION 2b + BONUS Mul_6 ZERO-SAT PUSH):
  1. HOMOMORPHISM DROP-BY-1 TWICE (3-slack -> 2-slack -> 1-slack) ON Mul_5
     TOWARD EXACT MC(Mul_5) = 13!
     (a) Test 2-slack Case 1+2 closure (all 511 codim-2 hyperplanes H cap H', d''=8)
         on representative non-rational Mul_5 hyperplane orbits across ALL 4 structural
         classes: (9,4,1,1) h=0xd, (9,5,2,1) h=0x3, (9,6,2,1) h=0x2, (9,6,2,2) h=0x4,
         plus generic dense orbits (h=0x3ff, h=0x15b, h=0x277)!
     (b) Test whether ANY non-rational hyperplane of Mul_{4,5} (d'=8, r1=8) has ALL 255
         of its hyperplanes (d''=7) 1-slack sealed (the exact stepping stone for Q-Orb 1&2
         of Mul_5 3-slack -> 2-slack!).
     (c) Test whether ANY non-rational Lagrangian codim-3 subspace of Mul_5 (d''=7, r1=8)
         has ALL 127 of its hyperplanes (d'''=6) 1-slack sealed (the exact stepping stone
         for Q-Orb 3 of Mul_5 3-slack -> 2-slack!).
  2. BONUS ZERO-SAT BENCHMARK ON Mul_{5,6} & Mul_6 HYPERPLANES (toward Zero-SAT MC(Mul_6) >= 14!).
"""

from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
import sys
import time
from typing import Dict, List, Sequence, Tuple

sys.path.insert(0, "/content")
if "__file__" in globals():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.modules.pop("zerosat_engine", None)

from zerosat_engine import (
    QuadSpace,
    certify_1slack_zerosat,
    certify_case1_zerosat,
    enumerate_hyperplane_orbits,
    mul_pure_quads,
    restrict_mul_to_subspace_anf,
    restrict_quads_to_subspace_anf,
)


def _audit_case1_one(args: Tuple[int, Tuple[int, ...], int]) -> Tuple[int, int, Dict]:
    d, qms, h = args
    dH, qH = restrict_quads_to_subspace_anf(d, qms, [h])
    qs = QuadSpace(dH, qH)
    if qs.miss <= 0:
        return h, len(qH), {"r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": 0, "mode": "0slack_full", "c1_ok": False}
    c1 = certify_case1_zerosat(qs, extract_pfaffians=False)
    if not c1["case1_ok"]:
        return h, len(qH), {"r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss, "mode": "case1_fail", "c1_ok": False}
    return h, len(qH), {"r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss, "mode": "case1_pass", "c1_ok": True}


def _audit_one_h(args: Tuple[int, Tuple[int, ...], int, bool, bool, int]) -> Tuple[int, int, Dict]:
    d, qms, h, allow_tier2, allow_tier3, max_t1 = args
    dH, qH = restrict_quads_to_subspace_anf(d, qms, [h])
    r = certify_1slack_zerosat(
        dH, qH, extract_pfaffians=False, allow_tier2=allow_tier2, allow_tier3=allow_tier3, max_tier1_dim=max_t1
    )
    return h, len(qH), {
        "sealed": r["sealed"], "r1": r["r1"], "dim_qstar": r["dim_qstar"],
        "miss": r["miss"], "mode": r["mode"],
    }


def audit_all_hyperplanes_of_map(
    label: str, d: int, qms: Sequence[int], stop_after_fails: int = 0, allow_tier2: bool = False, allow_tier3: bool = False
) -> Dict:
    """
    Two-phase exact audit of ALL 2^d - 1 hyperplanes of a quadratic map (d, qms):
      Phase 1: Exact 0-slack + exact Case 1 (`0slack_full` / `case1_fail`) across ALL 2^d-1 planes (< 3s!).
      Phase 2: Safe Tier-1 (`max_tier1_dim=6`) on Case-1-passing planes; escalates to Tier 2+3 ONLY if hard_fails == 0!
    """
    t0 = time.time()
    total = (1 << d) - 1
    qms_t = tuple(qms)
    n_workers = os.cpu_count() or 1

    # Phase 1: Ultra-fast exact 0-slack + Case 1 across ALL 2^d - 1 hyperplanes!
    c1_tasks = [(d, qms_t, h) for h in range(1, 1 << d)]
    if n_workers > 1 and "__file__" in globals():
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            c1_results = list(ex.map(_audit_case1_one, c1_tasks, chunksize=16))
    else:
        c1_results = [_audit_case1_one(t) for t in c1_tasks]

    r1_hist: Counter = Counter()
    mode_hist: Counter = Counter()
    hard_fails = 0
    fails: List[Dict] = []
    pass_hs: List[int] = []
    for h, r1_h, r in c1_results:
        r1_hist[r1_h] += 1
        if r["c1_ok"]:
            pass_hs.append(h)
        else:
            hard_fails += 1
            mode_hist[r["mode"]] += 1
            fails.append({"h": hex(h), "r1": r["r1"], "dim_qstar": r["dim_qstar"], "miss": r["miss"], "mode": r["mode"]})

    # Phase 2: Tier-1 (capped at dim_qtrap<=6 for speed) on Case-1-passing planes; escalate if hard_fails == 0!
    print(f"    ... [{label:28s}] Phase 1 done ({time.time()-t0:.1f}s): hard_fails={hard_fails} ({dict(mode_hist)}), c1_pass={len(pass_hs)}/{total}", flush=True)
    sealed = 0
    if pass_hs:
        t1_tasks = [(d, qms_t, h, allow_tier2, allow_tier3, 6) for h in pass_hs]
        if n_workers > 1 and "__file__" in globals():
            with ProcessPoolExecutor(max_workers=n_workers) as ex:
                t1_results = list(ex.map(_audit_one_h, t1_tasks, chunksize=8))
        else:
            t1_results = [_audit_one_h(t) for t in t1_tasks]

        if not allow_tier2 and hard_fails == 0:
            unsealed_hs = [h for h, _, r in t1_results if not r["sealed"]]
            if unsealed_hs and len(unsealed_hs) <= 25:
                print(f"    [ESCALATING {label}] 0 hard_fails! Checking {len(unsealed_hs)} tier1_unsealed planes at Tier 2+3...", flush=True)
                esc_tasks = [(d, qms_t, h, True, True, 0) for h in unsealed_hs]
                if n_workers > 1 and "__file__" in globals():
                    with ProcessPoolExecutor(max_workers=n_workers) as ex:
                        esc_map = {h: (r1_h, r) for h, r1_h, r in ex.map(_audit_one_h, esc_tasks)}
                else:
                    esc_map = {h: (r1_h, r) for h, r1_h, r in (_audit_one_h(t) for t in esc_tasks)}
                t1_results = [(h, esc_map[h][0], esc_map[h][1]) if h in esc_map else (h, r1_h, r) for (h, r1_h, r) in t1_results]
            elif unsealed_hs:
                print(f"    [NOTE {label}] 0 hard_fails! {len(unsealed_hs)} tier1_unsealed planes (>25, skipping auto-T2).", flush=True)

        for h, _, r in t1_results:
            mode_hist[r["mode"]] += 1
            if r["sealed"]:
                sealed += 1
            else:
                fails.append({"h": hex(h), "r1": r["r1"], "dim_qstar": r["dim_qstar"], "miss": r["miss"], "mode": r["mode"]})

    checked = total
    dt = round(time.time() - t0, 2)
    print(
        f"  [{label:28s}] d={d} r1={len(qms)} | {total:3d} planes: "
        f"hard_fails={hard_fails:3d} c1_pass={len(pass_hs):3d} t1_sealed={sealed:3d} | modes={dict(mode_hist)} [{dt}s]",
        flush=True,
    )
    if fails:
        print(f"    sample fails: {fails[:4]}", flush=True)
    return {
        "label": label,
        "d": d,
        "r1": len(qms),
        "total_planes": total,
        "checked": checked,
        "c1_pass": len(pass_hs),
        "sealed": sealed,
        "hard_fails": hard_fails,
        "n_fails": len(fails),
        "all_sealed": (len(fails) == 0),
        "mode_hist": dict(mode_hist),
        "r1_hist": {str(k): v for k, v in sorted(r1_hist.items())},
        "fails_sample": fails[:8],
        "time_s": dt,
    }


def main() -> None:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("WAVE 33A / SKETCH 38 — EXP 3: Mul_5 3-SLACK (-> EXACT 13!) & Mul_6 ZERO-SAT PROBES", flush=True)
    print("=" * 92, flush=True)

    # ------------------------------------------------------------------
    # PART 3A: Non-rational hyperplanes of Mul_5 (d=9, r1=9) -> test ALL 511 codim-2 planes!
    # ------------------------------------------------------------------
    print("\n=== [PART 3A] Mul_5 NON-RATIONAL HYPERPLANES: FULL 511-PLANE CODIM-2 1-SLACK AUDIT ===", flush=True)
    # Test representative orbits across all 4 structural classes of Mul_5:
    #   h=0xd   : (9,4,1,1) F_4 defect orbit (hardest!)
    #   h=0x3   : (9,5,2,1) weight-2 defect orbit
    #   h=0x2   : (9,6,2,1) single-var non-rat (a_1 = 0)
    #   h=0x4   : (9,6,2,2) middle-var (a_2 = 0)
    #   h=0x21  : (9,6,2,1) mixed a+b (a_0 + b_0 = 0)
    #   h=0x15b : (9,6,2,1) dense generic non-rat
    #   h=0x3ff : (9,6,2,1) all-ones sum (A(1) + B(1) = 0)
    part3a = []
    for label, h_m5 in [
        ("Mul5 h=0xd (F4, miss=4)", 0xD),
        ("Mul5 h=0x3 (w2, miss=5)", 0x3),
        ("Mul5 h=0x2 (a1=0, m=6)", 0x2),
        ("Mul5 h=0x4 (a2=0, m=6)", 0x4),
        ("Mul5 h=0x21 (a0+b0)", 0x21),
        ("Mul5 h=0x15b (dense)", 0x15B),
        ("Mul5 h=0x3ff (A1+B1)", 0x3FF),
    ]:
        dH, qH = restrict_mul_to_subspace_anf(5, 5, [h_m5])
        # Full 511-plane audit with allow_tier3=False so hard_fails (0slack/case1) are 100% exact!
        res = audit_all_hyperplanes_of_map(label, dH, qH, stop_after_fails=0, allow_tier3=False)
        res["h_m5"] = hex(h_m5)
        part3a.append(res)

    # ------------------------------------------------------------------
    # PART 3B: Non-rational hyperplanes of Mul_{4,5} (d=8, r1=8) -> test ALL 255 codim-2 planes!
    # ------------------------------------------------------------------
    print("\n=== [PART 3B] Mul_{4,5} HYPERPLANES (d=8, r1=8): FULL 255-PLANE 1-SLACK AUDIT ===", flush=True)
    part3b = []
    for label, h_m45 in [
        ("Mul45 h=0x2 (a1=0)", 0x2),
        ("Mul45 h=0x11 (a0+b0)", 0x11),
        ("Mul45 h=0x25 (mixed)", 0x25),
        ("Mul45 h=0xab (dense)", 0xAB),
        ("Mul45 h=0x1ff (A1+B1)", 0x1FF),
        ("Mul45 h=0x57 (dense2)", 0x57),
    ]:
        dH, qH = restrict_mul_to_subspace_anf(4, 5, [h_m45])
        res = audit_all_hyperplanes_of_map(label, dH, qH, stop_after_fails=0)
        res["h_m45"] = hex(h_m45)
        part3b.append(res)

    # ------------------------------------------------------------------
    # PART 3C: Non-rational Lagrangian codim-2/3 subspaces of Mul_5 (d=8/7, r1=8) -> audit!
    # ------------------------------------------------------------------
    print("\n=== [PART 3C] Mul_5 NON-RAT LAGRANGIAN CODIM-2/3 (d=8/7, r1=8): HYPERPLANE AUDIT ===", flush=True)
    # On Mul_5: a0=bit0, b0=bit5, a4=bit4, b4=bit9.
    # Mixed cross-diagonal Lagrangian plane (exact analogue of Mul_{4,5} Lag 12!):
    #   b0 + a4 = 0 (0x30), a0 + b4 = 0 (0x201)!
    part3c = []
    for label, eqs in [
        ("Mul5 Lag12 {b0+a4,a0+b4}", [0x30, 0x201]),
        ("Mul5 LagDiag {a0+a4,b0+b4}", [0x11, 0x220]),
        ("Mul5 Lag12+a2 {0x30,0x201,4}", [0x30, 0x201, 0x4]),
        ("Mul5 Lag12+0x6c {0x30,0x201,6c}", [0x30, 0x201, 0x6C]),
        ("Mul5 Lag12+0xda {0x30,0x201,da}", [0x30, 0x201, 0xDA]),
        ("Mul5 LagDiag+0xda", [0x11, 0x220, 0xDA]),
    ]:
        dK, qK = restrict_mul_to_subspace_anf(5, 5, eqs)
        res = audit_all_hyperplanes_of_map(label, dK, qK, stop_after_fails=0)
        res["eqs"] = [hex(e) for e in eqs]
        part3c.append(res)

    # ------------------------------------------------------------------
    # PART 3D: BONUS — Zero-SAT Algebraic Probes on Mul_{5,6} & Mul_6 Hyperplanes!
    # ------------------------------------------------------------------
    print("\n=== [PART 3D] BONUS: ZERO-SAT ALGEBRAIC PROBES ON Mul_{5,6} & Mul_6 HYPERPLANES ===", flush=True)
    part3d = {"mul56": [], "mul6": []}
    for h56 in [0x2, 0x3, 0x4, 0x5, 0x9, 0xD, 0xE, 0xF, 0x22, 0x23, 0x24, 0x25]:
        dH, qH = restrict_mul_to_subspace_anf(5, 6, [h56])
        r = certify_1slack_zerosat(dH, qH, extract_pfaffians=False, allow_tier3=False)
        print(
            f"  [Mul_{{5,6}} h={hex(h56):>4s}] d={dH} r1={r['r1']} Q*={r['dim_qstar']} "
            f"sealed={r['sealed']} mode={r['mode']} dim_qt={r.get('dim_qtrap')} "
            f"c1={r.get('case1',{}).get('mode')} d4F={r.get('typeF',{}).get('deg4_pure_ok')} t={r['time_s']}s",
            flush=True,
        )
        part3d["mul56"].append({
            "h": hex(h56), "r1": r["r1"], "dim_qstar": r["dim_qstar"],
            "sealed": r["sealed"], "mode": r["mode"], "dim_qtrap": r.get("dim_qtrap"),
            "c1_mode": r.get("case1", {}).get("mode"),
            "deg4_pure_F": r.get("typeF", {}).get("deg4_pure_ok"),
            "time_s": r["time_s"],
        })

    for h6 in [0x2, 0x4, 0x5, 0x6, 0x9, 0xA, 0xB, 0x12]:
        dH, qH = restrict_mul_to_subspace_anf(6, 6, [h6])
        r = certify_1slack_zerosat(dH, qH, extract_pfaffians=False, allow_tier3=False)
        print(
            f"  [Mul_6     h={hex(h6):>4s}] d={dH} r1={r['r1']} Q*={r['dim_qstar']} "
            f"sealed={r['sealed']} mode={r['mode']} dim_qt={r.get('dim_qtrap')} "
            f"c1={r.get('case1',{}).get('mode')} d4F={r.get('typeF',{}).get('deg4_pure_ok')} t={r['time_s']}s",
            flush=True,
        )
        part3d["mul6"].append({
            "h": hex(h6), "r1": r["r1"], "dim_qstar": r["dim_qstar"],
            "sealed": r["sealed"], "mode": r["mode"], "dim_qtrap": r.get("dim_qtrap"),
            "c1_mode": r.get("case1", {}).get("mode"),
            "deg4_pure_F": r.get("typeF", {}).get("deg4_pure_ok"),
            "time_s": r["time_s"],
        })

    out = {
        "part3a_mul5_codim2": part3a,
        "part3b_mul45_codim2": part3b,
        "part3c_mul5_lag_codim3": part3c,
        "part3d_mul56_mul6_zerosat_probes": part3d,
        "total_wall_s": round(time.time() - t0, 3),
    }
    with open("/tmp/exp3_3slack_mul6.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[SAVED] /tmp/exp3_3slack_mul6.json ({os.path.getsize('/tmp/exp3_3slack_mul6.json')} bytes) in {out['total_wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
