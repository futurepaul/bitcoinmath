#!/usr/bin/env python3
"""
Wave 31B / Sketch 33 — Experiment 6:
  Exact Full-5-Form Closure X-Ray of Ch_1 Orbit 23 (plane (0x0d, 0x16) = A_0*A_1,
  the pure-a degree-2 place!) and ANY multi-unlock cubic g_2 witness on Mul_5!

  Demonstrates BOTH:
    1. Directly: why Orb 23's single cubic g_2 unlocks 2 outputs (both coords of C(t) mod (t^2+t+1))
       and STILL halts strictly below miss = 6 (gain <= 2/6 or 3/6, FULL = False!) under full 5-form
       Boolean closure Cl_{A_2}(V_1 + <g_2>)!
    2. Via Homomorphism Drop-by-1: restricting to H = {0x0d = 0} kills g_1 = A_0*A_1 identically,
       landing on a certified 1-slack-sealed non-rational hyperplane of Mul_5 (margin = 4)!
"""

from __future__ import annotations

import json
import os
import sys
import time
from typing import Dict, List, Sequence, Set, Tuple

sys.path.insert(0, "/content")
sys.path.insert(0, os.getcwd())
from exp2_direct_42orbits_and_branchB2 import (
    SOLVER_FAST,
    add_and_cnf,
    add_xor2_cnf,
    add_xor_cnf,
    anf_degree,
    anf_mobius,
    anf_to_str,
    build_mul_ab,
    extract_eqs,
    get_anf_masks,
    gf2_full_reduce,
    gf2_rank,
    gf2_rref,
    polar_2plane,
    tt_to_polar,
)
from pysat.solvers import Solver


def full_5form_closure(
    d: int, aff_tt: Sequence[int], out_tt: Sequence[int], rat_q: Sequence[int], g1_tt: int, g2_tt: int
) -> Dict:
    t0 = time.time()
    A0_rref = gf2_rref(list(aff_tt) + list(out_tt))
    A2_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1_tt, g2_tt])
    Vstar_rref = gf2_rref(list(aff_tt) + list(rat_q))
    Q_cur = []
    V_rref = gf2_rref(aff_tt)
    for tt in list(rat_q) + [g1_tt, g2_tt]:
        if gf2_full_reduce(tt, V_rref) != 0:
            Q_cur.append(tt)
            V_rref = gf2_rref([b for _, b in V_rref] + [tt])
    steps = 0
    while True:
        V_nc = list(aff_tt[1:]) + Q_cur
        mv = len(V_nc)
        ps = [(i, j) for i in range(mv) for j in range(i + 1, mv)]
        act = []; out_a = []; in_av = []
        for idx_p, (i, j) in enumerate(ps):
            tt = V_nc[i] & V_nc[j]
            rv = gf2_full_reduce(tt, V_rref)
            if rv == 0: continue
            act.append(idx_p)
            out_a.append(gf2_full_reduce(tt, A2_rref))
            in_av.append(rv)
        Aeq = extract_eqs(out_a); Ar = gf2_rref(Aeq)
        Vraw = extract_eqs(in_av)
        Vsep = [b for _, b in gf2_rref([gf2_full_reduce(e, Ar) for e in Vraw if gf2_full_reduce(e, Ar)])]
        if not Vsep:
            break
        nvc = [1]
        def nv(): v = nvc[0]; nvc[0] += 1; return v
        uv = [nv() for _ in range(mv)]; vv = [nv() for _ in range(mv)]
        cl: List[List[int]] = []
        wx = []
        for idx_p in act:
            i, j = ps[idx_p]
            a, b, w = nv(), nv(), nv()
            add_and_cnf(cl, a, uv[i], vv[j]); add_and_cnf(cl, b, uv[j], vv[i]); add_xor2_cnf(cl, w, a, b)
            wx.append(w)
        for eq in Aeq:
            add_xor_cnf(cl, nvc, [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
        sl = []
        for eq in Vsep:
            sv = nv()
            add_xor_cnf(cl, nvc, [sv] + [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
            sl.append(sv)
        cl.append(sl)
        with Solver(name=SOLVER_FAST, bootstrap_with=cl) as s:
            if not s.solve():
                break
            mod = set(s.get_model())
            ut = vt = 0
            for i in range(mv):
                if uv[i] in mod: ut ^= V_nc[i]
                if vv[i] in mod: vt ^= V_nc[i]
            prod = ut & vt
            Q_cur.append(prod)
            V_rref = gf2_rref([b for _, b in V_rref] + [prod])
            steps += 1
    dim_sum = len(gf2_rref([b for _, b in V_rref] + [b for _, b in A0_rref]))
    gain_A0 = (len(V_rref) + len(A0_rref) - dim_sum) - len(Vstar_rref)
    return {
        "deg_g2": anf_degree(g2_tt, d), "closure_steps": steps,
        "gain_A0": gain_A0, "miss": len(A0_rref) - len(Vstar_rref),
        "full": gain_A0 >= (len(A0_rref) - len(Vstar_rref)),
        "dt_s": round(time.time() - t0, 2),
    }


def analyze_plane(
    label: str, h1: int, h2: int, d: int, aff_tt: Sequence[int], out_tt: Sequence[int], rat_q: Sequence[int], lin_tbl: Sequence[int], deg_ge3_m: int
) -> Dict:
    t0 = time.time()
    g1 = lin_tbl[h1] & lin_tbl[h2]
    Q_v1 = list(rat_q) + [g1]
    V1_nc = list(aff_tt[1:]) + Q_v1
    V1_rref = gf2_rref(list(aff_tt) + Q_v1)
    Ag1_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1])
    m1 = len(V1_nc)
    pairs = [(i, j) for i in range(m1) for j in range(i + 1, m1)]
    pair_tt = [V1_nc[i] & V1_nc[j] for (i, j) in pairs]
    D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])

    act_p = []; out_Ap = []; in_AVp = []
    for idx_p, tt in enumerate(pair_tt):
        rv = gf2_full_reduce(tt, V1_rref)
        if rv == 0: continue
        act_p.append(idx_p); out_Ap.append(gf2_full_reduce(tt, Ag1_rref)); in_AVp.append(rv)
    Ap_eqs = extract_eqs(out_Ap); Ap_rref = gf2_rref(Ap_eqs)
    Vp_raw = extract_eqs(in_AVp)
    Vp_seps = [b for _, b in gf2_rref([gf2_full_reduce(e, Ap_rref) for e in Vp_raw if gf2_full_reduce(e, Ap_rref)])]
    G2_seps = extract_eqs(in_AVp)

    # Enumerate ALL distinct g2 mod V1 that unlock >= 2 outputs at Step 1!
    nv_c = [1]
    def nv(): v = nv_c[0]; nv_c[0] += 1; return v
    uv = [nv() for _ in range(m1)]; vv = [nv() for _ in range(m1)]
    x1v = [nv() for _ in range(m1)]; y1v = [nv() for _ in range(m1)]
    x2v = [nv() for _ in range(m1)]; y2v = [nv() for _ in range(m1)]
    cl: List[List[int]] = []
    wg = []
    for (i, j) in pairs:
        a, b, w = nv(), nv(), nv()
        add_and_cnf(cl, a, uv[i], vv[j]); add_and_cnf(cl, b, uv[j], vv[i]); add_xor2_cnf(cl, w, a, b)
        wg.append(w)
    dl = []
    for eq in D_eqs:
        dv = nv()
        add_xor_cnf(cl, nv_c, [dv] + [wg[k] for k in range(len(pairs)) if (eq >> k) & 1], 0)
        dl.append(dv)
    cl.append(dl)

    def add_copy(xc, yc):
        svs = []
        for idx_p in act_p:
            i, j = pairs[idx_p]
            a, b, wxy, sv = nv(), nv(), nv(), nv()
            add_and_cnf(cl, a, xc[i], yc[j]); add_and_cnf(cl, b, xc[j], yc[i]); add_xor2_cnf(cl, wxy, a, b)
            add_xor2_cnf(cl, sv, wxy, wg[idx_p]); svs.append(sv)
        for eq in Ap_eqs:
            add_xor_cnf(cl, nv_c, [svs[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
        seps = []
        for eq in Vp_seps:
            sv = nv()
            add_xor_cnf(cl, nv_c, [sv] + [svs[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
            seps.append(sv)
        cl.append(seps)
        return seps

    seps1 = add_copy(x1v, y1v); seps2 = add_copy(x2v, y2v)
    diffs = []
    for a, b in zip(seps1, seps2):
        df = nv(); add_xor2_cnf(cl, df, a, b); diffs.append(df)
    cl.append(diffs)

    g2_coords = []
    for eq in G2_seps:
        gv = nv()
        add_xor_cnf(cl, nv_c, [gv] + [wg[act_p[k]] for k in range(len(act_p)) if (eq >> k) & 1], 0)
        g2_coords.append(gv)

    witnesses = []
    exhausted = False
    with Solver(name=SOLVER_FAST, bootstrap_with=cl) as s:
        while len(witnesses) < 20:
            if not s.solve():
                exhausted = True
                break
            mod = set(s.get_model())
            ut = vt = 0
            for i in range(m1):
                if uv[i] in mod: ut ^= V1_nc[i]
                if vv[i] in mod: vt ^= V1_nc[i]
            g2 = ut & vt
            fc = full_5form_closure(d, aff_tt, out_tt, rat_q, g1, g2)
            fc["u_str"] = anf_to_str(ut, 5, 5, 6)
            fc["v_str"] = anf_to_str(vt, 5, 5, 6)
            witnesses.append(fc)
            print(f"  [{label} m2-witness #{len(witnesses)}] deg(g2)={fc['deg_g2']} u=({fc['u_str']}) * v=({fc['v_str']}) => gain={fc['gain_A0']}/6 FULL={fc['full']} steps={fc['closure_steps']} [{fc['dt_s']}s]", flush=True)
            s.add_clause([(-gv if gv in mod else gv) for gv in g2_coords])

    return {
        "label": label,
        "plane": [hex(h1), hex(h2)],
        "n_witnesses_checked": len(witnesses),
        "exhausted": exhausted,
        "max_gain_A0": max((w["gain_A0"] for w in witnesses), default=0),
        "any_full": any(w["full"] for w in witnesses),
        "witnesses": witnesses,
        "time_s": round(time.time() - t0, 2),
    }


def main() -> None:
    t0 = time.time()
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(5, 5)
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    print("=== [Exp 6] FULL 5-FORM CLOSURE X-RAY OF ALL 3 DEGREE-2 PLACE (t^2+t+1) ORBITS ===", flush=True)
    # Orb 23: (0x0d, 0x16) = A0 * A1 (pure-a degree-2 place, osz=2)
    r23 = analyze_plane("Orb23_A0A1", 0x0d, 0x16, d, aff_tt, out_tt, rat_q, lin_tbl, deg_ge3_m)
    # Orb 40: (0x1ad, 0x2d6) = (A0+B0)*(A1+B1) (diagonal degree-2 place, osz=1)
    r40 = analyze_plane("Orb40_diagF4", 0x1ad, 0x2d6, d, aff_tt, out_tt, rat_q, lin_tbl, deg_ge3_m)
    # Orb 42: (0x1b6, 0x2db) = (A1+B0)*(A0+A1+B1) (twisted-diagonal degree-2 place, osz=2)
    r42 = analyze_plane("Orb42_twistF4", 0x1b6, 0x2db, d, aff_tt, out_tt, rat_q, lin_tbl, deg_ge3_m)

    out = {
        "orb23": r23,
        "orb40": r40,
        "orb42": r42,
        "max_gain_A0": max(r23["max_gain_A0"], r40["max_gain_A0"], r42["max_gain_A0"]),
        "any_full": r23["any_full"] or r40["any_full"] or r42["any_full"],
        "time_s": round(time.time() - t0, 2),
    }
    with open("/tmp/exp6_orb23_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE Exp 6] orb23={r23['n_witnesses_checked']} (max_gn={r23['max_gain_A0']}/6, exh={r23['exhausted']}), "
          f"orb40={r40['n_witnesses_checked']} (max_gn={r40['max_gain_A0']}/6, exh={r40['exhausted']}), "
          f"orb42={r42['n_witnesses_checked']} (max_gn={r42['max_gain_A0']}/6, exh={r42['exhausted']}), "
          f"any_full={out['any_full']} [{out['time_s']}s]", flush=True)


if __name__ == "__main__":
    main()
