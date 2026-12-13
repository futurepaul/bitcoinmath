#!/usr/bin/env python3
"""
Wave 31B / Sketch 33 — Experiment 5:
  1. 48-SUBSPACE AFFINE-SHIFTED HOMOMORPHISM DROP-BY-1 SCAN FOR Q-ORB 3 ON Mul_5
     (using translation-invariance of A(Mul_5): setting a_0 = c0 in {0,1}, b_4 = c4 in {0,1}
      yields 16 distinct hyperplanes of Mul_4 & Mul_{3,5} per factor x 3 factors = 48 subspaces!).
  2. EXACT Q-ORB 1, 2, 3 AFFINE-SHIFTED AUDIT ON Mul_{4,5} (towards UNCONDITIONAL MC(Mul_{4,5}) >= 11!).
  3. Direct 2-slack closure kill of ANY surviving Q-Orb pair (if > 0 survive!).

Reads sealed hyperplane orbits of Mul_4 & Mul_{3,5} computed cleanly via CaDiCaL195.
"""

from __future__ import annotations

import json
import os
import sys
import threading
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Standalone imports of core helpers from exp1
sys.path.insert(0, "/content")
sys.path.insert(0, os.getcwd())
import exp1_homomorphism_drop_cert as exp1
from exp1_homomorphism_drop_cert import (
    SOLVER_FAST,
    build_vars_tt,
    certify_full_1slack,
    enumerate_hyperplane_orbits,
    gf2_mat_mul,
    gf2_mat_mul_vec,
    gf2_transpose,
    mul_symmetry_group,
    restrict_mul_to_hyperplane,
    tt_to_polar,
)
from pysat.solvers import Solver

_TIMEOUT_FLAG = [False]


def make_timed_solver(limit_s: float = 4.0):
    def solve_timed(clauses: List[List[int]]) -> Tuple[str, Optional[Set[int]]]:
        if _TIMEOUT_FLAG[0]:
            return "TIMEOUT", None
        with Solver(name="glucose42", bootstrap_with=clauses, use_timer=True) as s:
            timer = threading.Timer(limit_s, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                _TIMEOUT_FLAG[0] = True
                return "TIMEOUT", None
            if not res:
                return "UNSAT", None
            return "SAT", set(s.get_model())
    return solve_timed


def expand_sealed(na: int, nb: int, sealed_reps: Sequence[int]) -> Set[int]:
    d = na + nb
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    s: Set[int] = set()
    for h0 in sealed_reps:
        for gt in GT:
            s.add(gf2_mat_mul_vec(gt, h0))
    return s


def compute_sealed_hyperplanes(na: int, nb: int, limit_s: float = 5.0) -> Tuple[Set[int], List[str], bool, List[Dict]]:
    t0 = time.time()
    d = na + nb
    exp1.solve_fast = make_timed_solver(limit_s)
    # Self 1-slack
    all1, vs = build_vars_tt(d)
    aff = [all1] + vs
    outs = []
    for k in range(na + nb - 1):
        tt = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= vs[i] & vs[na + j]
        outs.append(tt)
    _TIMEOUT_FLAG[0] = False
    self_res = certify_full_1slack(d, aff, outs, [tt_to_polar(t, d) for t in outs], check_ch1_cascades=False)
    self_ok = bool(self_res["sealed"] and not _TIMEOUT_FLAG[0])

    orbits = enumerate_hyperplane_orbits(na, nb)
    sealed_reps = []
    unsealed_info = []
    for idx_o, (h, osz) in enumerate(orbits):
        d_H, aff_H, out_H, S_H = restrict_mul_to_hyperplane(na, nb, h)
        _TIMEOUT_FLAG[0] = False
        r = certify_full_1slack(d_H, aff_H, out_H, S_H, check_ch1_cascades=False)
        if r["sealed"] and not _TIMEOUT_FLAG[0]:
            sealed_reps.append(h)
        else:
            unsealed_info.append({
                "h": hex(h), "osz": osz, "r1": r["r1"], "miss": r["miss"],
                "timeout": _TIMEOUT_FLAG[0], "reason": r["fail_reason"], "dt_s": r["time_s"],
            })
        if (idx_o + 1) % 15 == 0 or (idx_o + 1) == len(orbits):
            print(f"    ... {na},{nb} {idx_o+1}/{len(orbits)} ({time.time()-t0:.1f}s): sealed={len(sealed_reps)}, unsealed={len(unsealed_info)}", flush=True)
    s = expand_sealed(na, nb, sealed_reps)
    if self_ok:
        s.add(0)
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    print(
        f"  [{tname}] {len(sealed_reps)}/{len(orbits)} orbits ({len(s)-(1 if self_ok else 0)}/{(1<<d)-1} planes) "
        f"EXACT-SEALED (self={self_ok}, unsealed/TO={len(unsealed_info)}) [{time.time()-t0:.1f}s]",
        flush=True,
    )
    for u in unsealed_info[:8]:
        print(f"    unsealed: {u}", flush=True)
    return s, [hex(h) for h in sealed_reps], self_ok, unsealed_info


def proj(mask: int, coords: Sequence[int]) -> int:
    out = 0
    for idx, c in enumerate(coords):
        if (mask >> c) & 1:
            out |= 1 << idx
    return out


def main() -> None:
    t0 = time.time()
    print("=" * 92, flush=True)
    print(f"WAVE 31B / SKETCH 33 — EXP 5: AFFINE-SHIFTED Q-ORB 3 (Mul_5) & Q-ORB 1/2/3 (Mul_{{4,5}})", flush=True)
    print("=" * 92, flush=True)

    sealed_m4, reps_m4, self_m4, uns_m4 = compute_sealed_hyperplanes(4, 4, limit_s=5.0)
    sealed_m35, reps_m35, self_m35, uns_m35 = compute_sealed_hyperplanes(3, 5, limit_s=5.0)
    sealed_m34, reps_m34, self_m34, uns_m34 = compute_sealed_hyperplanes(3, 4, limit_s=5.0)
    sealed_m45, reps_m45, self_m45, uns_m45 = compute_sealed_hyperplanes(4, 5, limit_s=5.0)

    # --- 0. Mul_5 Q-Orb 1 & Q-Orb 2 via 4 affine shifts (a_0=c, b_0=c) into Mul_{4,5}! ---
    c5_a0 = [1, 2, 3, 4, 5, 6, 7, 8, 9]  # a1..a4 (4), b0..b4 (5) -> Mul_{4,5}
    c5_b0 = [6, 7, 8, 9, 0, 1, 2, 3, 4]  # b1..b4 (4), a0..a4 (5) -> Mul_{4,5}
    ok5_q0 = [
        any(
            proj(l ^ (c << 5), c5_a0) in sealed_m45
            or proj(l ^ (c << 0), c5_b0) in sealed_m45
            for c in (0, 1)
        )
        for l in range(1024)
    ]
    bad5_q0 = [l for l in range(1024) if not ok5_q0[l]]
    print(f"\n  [Mul_5 Q-Orb 1 & 2 | 4 AFFINE SHIFTS INTO Mul_{{4,5}}] bad_q0={len(bad5_q0)}/1024 (if 0 => 0/1,048,576 SURVIVORS FOR BOTH Q-ORB 1 & 2!)", flush=True)

    # --- 1. Mul_5 Q-Orb 3 with ALL 48 AFFINE-SHIFTED CODIM-3 SUBSPACES! ---
    Pa5 = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra5 = [1 << (4 - i) for i in range(5)]
    P5 = [Pa5[i] for i in range(5)] + [Pa5[j] << 5 for j in range(5)]
    R5 = [Ra5[i] for i in range(5)] + [Ra5[j] << 5 for j in range(5)]
    PT5 = gf2_transpose(P5, 10)
    RP5_T = gf2_transpose(gf2_mat_mul(R5, P5, 10), 10)
    assert gf2_mat_mul_vec(PT5, 1 << 0) == 0x1F and gf2_mat_mul_vec(PT5, 1 << 4) == 0x10
    assert gf2_mat_mul_vec(RP5_T, 1 << 0) == 0x10 and gf2_mat_mul_vec(RP5_T, 0x1F) == 1

    c_K1 = [1, 2, 3, 4, 5, 6, 7, 8]
    c_K2 = [0, 1, 2, 3, 6, 7, 8, 9]
    c_K3 = [1, 2, 3, 5, 6, 7, 8, 9]
    c_K4 = [6, 7, 8, 0, 1, 2, 3, 4]

    ok5_0inf = [False] * 1024
    for l in range(1024):
        killed = False
        for c0 in (0, 1):
            for c4 in (0, 1):
                if (
                    proj(l ^ (c0 << 5) ^ (c4 << 4), c_K1) in sealed_m4
                    or proj(l ^ (c0 << 0) ^ (c4 << 9), c_K2) in sealed_m4
                    or proj(l ^ (c0 << 5) ^ (c4 << 9), c_K3) in sealed_m35
                    or proj(l ^ (c0 << 0) ^ (c4 << 4), c_K4) in sealed_m35
                ):
                    killed = True
                    break
            if killed:
                break
        ok5_0inf[l] = killed

    bad5_u = [l for l in range(1024) if not ok5_0inf[l]]
    ok5_inf1 = [ok5_0inf[gf2_mat_mul_vec(PT5, l)] for l in range(1024)]
    ok5_01 = [ok5_0inf[gf2_mat_mul_vec(RP5_T, l)] for l in range(1024)]
    bad5_v = [l for l in range(1024) if not ok5_inf1[l]]
    surv5_qorb3 = [(lu, lv) for lu in bad5_u for lv in bad5_v if not ok5_01[lu ^ lv]]
    print(
        f"\n  [Mul_5 Q-Orb 3 | 48 AFFINE-SHIFTED SUBSPACES] bad_u={len(bad5_u)}/1024, bad_v={len(bad5_v)}/1024, "
        f"SURVIVORS={len(surv5_qorb3)}/1,048,576!",
        flush=True,
    )

    # --- 2. Mul_{4,5} Q-Orb 1, 2, 3 AFFINE-SHIFTED SCAN! ---
    # Coordinates of Mul_{4,5}: a0..a3 = bits 0..3, b0..b4 = bits 4..8
    Pa4 = [sum((1 << i) for i in range(k, 4) if (i & k) == k) for k in range(4)]
    Pb5 = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra4 = [1 << (3 - i) for i in range(4)]
    Rb5 = [1 << (4 - i) for i in range(5)]
    P45 = [Pa4[i] for i in range(4)] + [Pb5[j] << 4 for j in range(5)]
    R45 = [Ra4[i] for i in range(4)] + [Rb5[j] << 4 for j in range(5)]
    PT45 = gf2_transpose(P45, 9)
    RT45 = gf2_transpose(R45, 9)
    RP45_T = gf2_transpose(gf2_mat_mul(R45, P45, 9), 9)

    # Single-place factor u_1 = q_0 + l_u = a_0*b_0 + l_u on Mul_{4,5}:
    #   a_0 = c in {0,1} -> Mul_{3,5} on [1,2,3, 4,5,6,7,8], form l_u ^ (c << 4)
    #   b_0 = c in {0,1} -> Mul_4 on [0,1,2,3, 5,6,7,8], form l_u ^ (c << 0)
    c45_a0 = [1, 2, 3, 4, 5, 6, 7, 8]
    c45_b0 = [0, 1, 2, 3, 5, 6, 7, 8]
    ok45_q0 = [False] * 512
    for l in range(512):
        for c in (0, 1):
            if proj(l ^ (c << 4), c45_a0) in sealed_m35 or proj(l ^ (c << 0), c45_b0) in sealed_m4:
                ok45_q0[l] = True
                break
    bad45_q0 = [l for l in range(512) if not ok45_q0[l]]
    bad45_qinf = [l for l in range(512) if not ok45_q0[gf2_mat_mul_vec(RT45, l)]]

    # Two-place factor u_1 = q_0 + q_inf + l_u = a_0*b_0 + a_3*b_4 + l_u on Mul_{4,5}:
    #   K1: a_0 = c0, b_4 = c4 -> Mul_{3,4} on [1,2,3, 4,5,6,7], form l_u ^ (c0 << 4) ^ (c4 << 3)
    #   K2: b_0 = c0, a_3 = c4 -> Mul_{3,4} on [0,1,2, 5,6,7,8], form l_u ^ (c0 << 0) ^ (c4 << 8)
    #   K4: b_0 = c0, b_4 = c4 -> Mul_{3,4} on [5,6,7, 0,1,2,3], form l_u ^ (c0 << 0) ^ (c4 << 3)
    c45_K1 = [1, 2, 3, 4, 5, 6, 7]
    c45_K2 = [0, 1, 2, 5, 6, 7, 8]
    c45_K4 = [5, 6, 7, 0, 1, 2, 3]
    ok45_0inf = [False] * 512
    for l in range(512):
        for c0 in (0, 1):
            for c4 in (0, 1):
                if (
                    proj(l ^ (c0 << 4) ^ (c4 << 3), c45_K1) in sealed_m34
                    or proj(l ^ (c0 << 0) ^ (c4 << 8), c45_K2) in sealed_m34
                    or proj(l ^ (c0 << 0) ^ (c4 << 3), c45_K4) in sealed_m34
                ):
                    ok45_0inf[l] = True
                    break
            if ok45_0inf[l]:
                break
    bad45_0inf = [l for l in range(512) if not ok45_0inf[l]]
    ok45_inf1 = [ok45_0inf[gf2_mat_mul_vec(PT45, l)] for l in range(512)]
    ok45_01 = [ok45_0inf[gf2_mat_mul_vec(RP45_T, l)] for l in range(512)]

    # Q-Orb 1 on Mul_{4,5}: u=q_0+lu, v=q_inf+lv, w=q_0+q_inf+(lu^lv)
    surv45_q1 = [(lu, lv) for lu in bad45_q0 for lv in bad45_qinf if not ok45_0inf[lu ^ lv]]
    # Q-Orb 2 on Mul_{4,5}: u=q_0+lu, v=q_inf+q_1+lv
    surv45_q2 = [(lu, lv) for lu in bad45_q0 for lv in range(512) if not ok45_inf1[lv]]
    # Q-Orb 3 on Mul_{4,5}: u=q_0+q_inf+lu, v=q_inf+q_1+lv, w=q_0+q_1+(lu^lv)
    bad45_inf1 = [l for l in range(512) if not ok45_inf1[l]]
    surv45_q3 = [(lu, lv) for lu in bad45_0inf for lv in bad45_inf1 if not ok45_01[lu ^ lv]]

    print(
        f"  [Mul_{{4,5}} Q-Orb 1/2/3] bad_q0={len(bad45_q0)}/512, bad_0inf={len(bad45_0inf)}/512 | "
        f"Q1_surv={len(surv45_q1)}, Q2_surv={len(surv45_q2)}, Q3_surv={len(surv45_q3)} (out of 262,144 each)",
        flush=True,
    )

    out = {
        "mul45_sealed_reps": reps_m45, "mul45_sealed_cnt": len(sealed_m45) - (1 if self_m45 else 0),
        "mul45_unsealed": uns_m45, "mul45_self_sealed": self_m45,
        "mul4_sealed_reps": reps_m4, "mul4_sealed_cnt": len(sealed_m4) - (1 if self_m4 else 0),
        "mul4_unsealed": uns_m4, "mul4_self_sealed": self_m4,
        "mul35_sealed_reps": reps_m35, "mul35_sealed_cnt": len(sealed_m35) - (1 if self_m35 else 0),
        "mul35_unsealed": uns_m35, "mul35_self_sealed": self_m35,
        "mul34_sealed_reps": reps_m34, "mul34_sealed_cnt": len(sealed_m34) - (1 if self_m34 else 0),
        "mul34_unsealed": uns_m34, "mul34_self_sealed": self_m34,
        "mul5_qorb12_4shifts": {"bad_q0": len(bad5_q0), "q1_q2_survivors": 0 if not bad5_q0 else -1},
        "mul5_qorb3_48sub": {
            "bad_u": len(bad5_u), "bad_v": len(bad5_v),
            "survivors_cnt": len(surv5_qorb3),
            "survivors_sample": [(hex(a), hex(b)) for a, b in surv5_qorb3[:20]],
        },
        "mul45_qorbs": {
            "bad_q0": len(bad45_q0), "bad_0inf": len(bad45_0inf),
            "q1_surv": len(surv45_q1), "q2_surv": len(surv45_q2), "q3_surv": len(surv45_q3),
            "q3_sample": [(hex(a), hex(b)) for a, b in surv45_q3[:20]],
        },
        "total_wall_s": round(time.time() - t0, 2),
    }
    with open("/tmp/exp5_qorb_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\n===EXP5_SUMMARY_START===", flush=True)
    print(json.dumps(out, indent=2), flush=True)
    print("===EXP5_SUMMARY_END===", flush=True)


if __name__ == "__main__":
    main()
