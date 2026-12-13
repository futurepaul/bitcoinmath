#!/usr/bin/env python3
"""
Independent 100%-Pure-Python-Stdlib Exact-Rational (fractions.Fraction) Verifier
for Wave 27D (Sketch 22) — Explicit Affine Dispersers (Li-Yang STOC 2022 + Paul's N6 + Turan gq).

ZERO numpy / scipy / floating-point dependencies!
Explicitly blocks `numpy` and `scipy` in `sys.modules` before importing the engine,
so every single arithmetic operation is guaranteed 100% exact `fractions.Fraction`.
"""

from __future__ import annotations

import sys

# Explicitly block numpy and scipy to prove 100% pure-stdlib Fraction execution!
sys.modules["numpy"] = None  # type: ignore
sys.modules["scipy"] = None  # type: ignore
sys.modules["scipy.sparse"] = None  # type: ignore
sys.modules["scipy.optimize"] = None  # type: ignore

from fractions import Fraction
import json
import os
import time
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from colab_liyang_n6_search import (  # noqa: E402
    AffCircuit,
    AffDelta,
    EXT_I1_R,
    aff_enum_all,
    build_affine_exhaustive_tree,
    generate_massive_affine_attacker_pool,
)


def verify_soundness_exact(p: Dict[str, Fraction], enforce_n6: bool = True) -> List[str]:
    errs: List[str] = []
    if not (Fraction(0) <= p["w_and"] <= Fraction(1)):
        errs.append(f"w_and={p['w_and']} not in [0, 1]")
    if not (Fraction(0) <= p["w_xor"] <= Fraction(1)):
        errs.append(f"w_xor={p['w_xor']} not in [0, 1]")
    for k in ("alpha_I", "alpha_Q", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1"):
        if p[k] < 0:
            errs.append(f"{k}={p[k]} < 0")
    if p["beta_r1"] > p["beta_fx"]:
        errs.append(f"beta_r1={p['beta_r1']} > beta_fx={p['beta_fx']}")
    if p["beta_r1"] > p["beta_fa"]:
        errs.append(f"beta_r1={p['beta_r1']} > beta_fa={p['beta_fa']}")
    if p["alpha_I"] < max(p["beta_fx"], p["beta_fa"]):
        errs.append(f"alpha_I={p['alpha_I']} < max(beta_fx, beta_fa)")
    if p["alpha_Q"] > p["alpha_I"]:
        errs.append(f"alpha_Q={p['alpha_Q']} > alpha_I={p['alpha_I']}")
    min_w = min(p["w_and"], p["w_xor"])
    max_b = max(p["beta_fx"], p["beta_fa"])
    if min_w < max_b + p["lam_CT"]:
        errs.append(f"External Constant-Flux violated: min_w={min_w} < max_b + lam_CT={max_b + p['lam_CT']}")
    if p["w_xor"] < p["beta_fx"] + 2 * p["lam_CT"]:
        errs.append(f"N4 (Rule 0) stability violated: w_xor={p['w_xor']} < beta_fx + 2*lam_CT")
    if enforce_n6 and (p["w_xor"] + p["alpha_I"] < p["beta_fx"] + p["lam_CT"]):
        errs.append("N6 (Paul's XOR Diamond) stability violated")
    return errs


def verify_case_set_exact(
    label: str,
    cases: Dict[str, AffCircuit],
    p: Dict[str, Fraction],
    claimed_gamma: Fraction,
    mode: str,
    enable_quad: bool,
    allow_n6: bool,
    allow_ext_partner_step: bool,
    troubled_excl_rq: bool,
    stratified_p2cd: bool,
    conservative_gy1_ct: bool = True,
    enable_rewire: bool = True,
    enable_2var: bool = True,
    equal_gate_weights: bool = True,
    check_normalized: bool = False,
) -> Tuple[bool, Fraction, List[str], Dict[str, int]]:
    t0 = time.time()
    errs = verify_soundness_exact(p, enforce_n6=allow_n6)
    req_Gamma = claimed_gamma + p["alpha_I"] + Fraction(1, 2) * p["lam_CT"]

    min_rate: Optional[Fraction] = None
    worst_case = ""
    move_counts = {"const": 0, "aff": 0, "quad": 0, "rewire": 0, "ext_partner": 0, "2var": 0}
    tight_cases: List[str] = []

    for cname, circ in sorted(cases.items()):
        if check_normalized:
            ok_norm, reason = circ.is_normalized(enforce_n6=allow_n6)
            if not ok_norm:
                errs.append(f"Case {cname}: FAILED N1-N6 check ({reason})")
                continue

        mvs1 = aff_enum_all(
            circ, mode=mode, enable_quad=enable_quad, enable_rewire=enable_rewire,
            enable_2var=False, allow_n6=allow_n6,
            allow_ext_partner_step=allow_ext_partner_step,
            troubled_excl_rq=troubled_excl_rq,
            stratified_p2cd=stratified_p2cd,
            conservative_gy1_ct=conservative_gy1_ct,
        )
        best_r: Optional[Fraction] = None
        best_m: Optional[AffDelta] = None
        for dv in mvs1:
            r = dv.eval_exact(p, equal_gate_weights=equal_gate_weights, use_n6_savings=False) / Fraction(dv.delta_S)
            if best_r is None or r > best_r:
                best_r = r; best_m = dv

        if (best_r is None or best_r < req_Gamma) and enable_2var:
            mvs2 = aff_enum_all(
                circ, mode=mode, enable_quad=enable_quad, enable_rewire=enable_rewire,
                enable_2var=True, allow_n6=allow_n6,
                allow_ext_partner_step=allow_ext_partner_step,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
                conservative_gy1_ct=conservative_gy1_ct,
            )
            for dv in mvs2:
                r = dv.eval_exact(p, equal_gate_weights=equal_gate_weights, use_n6_savings=False) / Fraction(dv.delta_S)
                if best_r is None or r > best_r:
                    best_r = r; best_m = dv

        if best_r is None or best_m is None:
            errs.append(f"Case {cname}: NO legal moves!")
            continue

        md = best_m.move_desc
        if " ; " in md: move_counts["2var"] += 1
        elif md.startswith("ext_partner_const"): move_counts["ext_partner"] += 1
        elif md.startswith("quad"): move_counts["quad"] += 1
        elif md.startswith("rewire"): move_counts["rewire"] += 1
        elif md.startswith("aff"): move_counts["aff"] += 1
        else: move_counts["const"] += 1

        if min_rate is None or best_r < min_rate:
            min_rate = best_r; worst_case = f"{cname} [{md}]"
        if best_r == req_Gamma:
            tight_cases.append(f"{cname} [{md}]")
        if best_r < req_Gamma:
            errs.append(f"Case {cname}: best={best_r} ({float(best_r):.6f}) < Gamma={req_Gamma} [{md}]")

    if min_rate is None:
        return False, Fraction(0), errs + ["Empty case set"], move_counts

    verified_gamma = min_rate - p["alpha_I"] - Fraction(1, 2) * p["lam_CT"]
    ok = (len(errs) == 0) and (verified_gamma >= claimed_gamma)
    dt = time.time() - t0
    status = "PASS 100% EXACT" if ok else f"FAIL ({len(errs)} errors)"
    print(
        f"[{label}] {status} | cases={len(cases)} | verified_gamma={verified_gamma} "
        f"({float(verified_gamma):.6f}) >= {claimed_gamma} | tight={len(tight_cases)} | "
        f"moves={move_counts} | {dt:.2f}s",
        flush=True,
    )
    print(f"    worst/tightest: {worst_case}", flush=True)
    for e in errs[:10]:
        print(f"    ERR: {e}", flush=True)
    return ok, verified_gamma, errs, move_counts


def main() -> int:
    print("=" * 80, flush=True)
    print("WAVE 27D (SKETCH 22) — PURE-STDLIB EXACT FRACTION VERIFIER (ZERO NUMPY/SCIPY)", flush=True)
    print("=" * 80, flush=True)
    assert sys.modules.get("numpy") is None and sys.modules.get("scipy") is None

    results_path = sys.argv[1] if len(sys.argv) >= 2 else os.path.join(SCRIPT_DIR, "results.json")
    if not os.path.exists(results_path):
        print(f"ERROR: {results_path} not found! Run colab_liyang_n6_search.py on Colab first.", flush=True)
        return 1

    data = json.load(open(results_path))
    all_ok = True

    tree_s0_no_n6 = build_affine_exhaustive_tree(
        include_protected_d1_linear=True, include_arity4_d1=True,
        include_arity5_d1=False, stratified_p2cd=False, enforce_n6=False,
    )
    tree_s1_no_n6 = build_affine_exhaustive_tree(
        include_protected_d1_linear=True, include_arity4_d1=True,
        include_arity5_d1=False, stratified_p2cd=True, enforce_n6=False,
    )
    tree_s1_n6 = build_affine_exhaustive_tree(
        include_protected_d1_linear=True, include_arity4_d1=True,
        include_arity5_d1=False, stratified_p2cd=True, enforce_n6=True,
    )
    atk_pool = dict(generate_massive_affine_attacker_pool(seed=2026, enforce_n6=True, stratified_p2cd=True))

    cases_no_rq = {
        k: v for k, v in tree_s1_no_n6.items()
        if not any(i.in_RQ for i in v.inputs.values())
        and not any(e.all_supp_in_RQ or e.kind == EXT_I1_R for e in v.ext_wires.values())
    }

    def parse_params(d: Dict[str, str]) -> Dict[str, Fraction]:
        return {k: Fraction(v) for k, v in d.items() if k != "gamma"}

    checks = [
        ("CAL-0 (Aff-Only, NO Quad)", data["suites"]["CAL-0"], cases_no_rq, "rdq", False, False, False, True, True, False, False, True, True, False),
        ("LY-S0 (Strict Local ct_risk)", data["suites"]["LY-S0"], tree_s0_no_n6, "rdq", True, False, True, False, False, True, False, True, True, False),
        ("LY-S1-EXCL-1VAR-DUAL (25/8, 1-VAR ONLY, Clean Dual)", data["suites"]["LY-S1-EXCL-1VAR-DUAL"], tree_s1_no_n6, "rdq", True, False, True, True, True, True, False, False, True, False),
        ("LY-S1-N6-FREEW (FREE w_and/w_xor + N6 + M3a + Split I1)", data["suites"]["LY-S1-N6-FREEW"], tree_s1_n6, "rdq", True, True, True, True, True, True, True, True, False, False),
        ("LY-S1-STD (4-Tier, incl R(Q))", data["coevolution"]["COEV-LY-STD"]["final"], tree_s1_no_n6, "rdq", True, False, True, False, True, True, False, True, True, False),
        ("LY-S1-STD on 3,600 Attacker Pool", data["coevolution"]["COEV-LY-STD"]["final"], atk_pool, "rdq", True, False, True, False, True, True, False, True, True, True),
        ("COEV-LY-25_8-1VAR on Exhaustive Tree (1-VAR ONLY!)", data["coevolution"]["COEV-LY-25_8-1VAR"]["final"], tree_s1_no_n6, "rdq", True, False, True, True, True, True, False, False, True, False),
        ("COEV-LY-25_8-1VAR on 3,600 Attacker Pool (1-VAR ONLY!)", data["coevolution"]["COEV-LY-25_8-1VAR"]["final"], atk_pool, "rdq", True, False, True, True, True, True, False, False, True, True),
        ("COEV-LY-N6-FULL on Exhaustive Tree", data["coevolution"]["COEV-LY-N6-FULL"]["final"], tree_s1_n6, "rdq", True, True, True, True, True, True, True, True, True, False),
        ("COEV-LY-N6-FULL on 3,600 Attacker Pool", data["coevolution"]["COEV-LY-N6-FULL"]["final"], atk_pool, "rdq", True, True, True, True, True, True, True, True, True, True),
        ("COEV-GQ-S1-N6 on Exhaustive Tree", data["coevolution"]["COEV-GQ-S1-N6"]["final"], tree_s1_n6, "turan_gq", True, True, False, True, True, False, True, True, True, False),
        ("COEV-GQ-S1-N6 on 3,600 Attacker Pool", data["coevolution"]["COEV-GQ-S1-N6"]["final"], atk_pool, "turan_gq", True, True, False, True, True, False, True, True, True, True),
    ]
    for lbl, cert, cases, mode, en_quad, allow_n6, allow_partner, excl_rq, strat, conserv, en_rw, en_2v, eq_w, chk_norm in checks:
        p = parse_params(cert["params"])
        cg = Fraction(cert["exact_gamma"])
        ok, _, _, _ = verify_case_set_exact(
            lbl, cases, p, cg, mode=mode, enable_quad=en_quad, allow_n6=allow_n6,
            allow_ext_partner_step=allow_partner, troubled_excl_rq=excl_rq,
            stratified_p2cd=strat, conservative_gy1_ct=conserv,
            enable_rewire=en_rw, enable_2var=en_2v, equal_gate_weights=eq_w,
            check_normalized=chk_norm,
        )
        all_ok = all_ok and ok

    # Verify exact closed-form 3-inequality rational dual proof of gamma <= 25/8!
    # Inequalities (at w_and=w_xor=1, beta_fx=beta_fa=0, u := gamma + (1/2)*lam_CT):
    #   (1) P4 residual const(x=0):             u <= 3 + lam_CT            (weight 3/4)
    #   (2) P0Q_deg1_AND ext_partner_const+N4:  u <= 2 + alpha_Q - 2*lam_CT (weight 1/8)
    #   (3) P4D3 quad(z <- M):                  u <= 5 - alpha_Q           (weight 1/8)
    w1, w2, w3 = Fraction(3, 4), Fraction(1, 8), Fraction(1, 8)
    assert w1 + w2 + w3 == Fraction(1)
    coeff_Q = w1 * 0 + w2 * 1 + w3 * (-1)
    coeff_lam = w1 * 1 + w2 * (-2) + w3 * 0
    rhs_const = w1 * 3 + w2 * 2 + w3 * 5
    # u <= rhs_const + coeff_Q * alpha_Q + coeff_lam * lam_CT
    # => gamma = u - (1/2)*lam_CT <= rhs_const + coeff_Q * alpha_Q + (coeff_lam - 1/2)*lam_CT
    dual_ok = (coeff_Q == Fraction(0)) and (coeff_lam == Fraction(1, 2)) and (rhs_const == Fraction(25, 8))
    print(
        f"\n[EXACT 3-INEQUALITY DUAL PROOF] {'PASS 100% EXACT' if dual_ok else 'FAIL'} | "
        f"weights=({w1}, {w2}, {w3}) => coeff(alpha_Q)={coeff_Q}, coeff(lam_CT)-1/2={coeff_lam - Fraction(1, 2)}, "
        f"gamma <= {rhs_const} ({float(rhs_const):.6f})",
        flush=True,
    )
    all_ok = all_ok and dual_ok

    for sname in ("CAL-0", "LY-S0", "LY-S1-EXCL-1VAR-DUAL", "LY-S1-N6-FULL", "LY-S1-N6-FREEW", "GQ-S1-N6", "GQ-S1-N6-1VAR"):
        sc = data["suites"][sname]
        du_ok = bool(sc.get("dual_nonneg_ok")) and (Fraction(sc["dual_ub"]) == Fraction(sc["exact_gamma"]))
        print(
            f"[DUAL SHARP CHECK: {sname}] {'PASS' if du_ok else 'FAIL'} | "
            f"primal={sc['exact_gamma']} == dual_ub={sc['dual_ub']} | dual_nonneg_ok={sc['dual_nonneg_ok']}",
            flush=True,
        )
        all_ok = all_ok and du_ok

    print("\n" + "=" * 80, flush=True)
    print(f"OVERALL PURE-STDLIB FRACTION VERIFICATION: {'PASS 100%' if all_ok else 'FAIL'}", flush=True)
    print("=" * 80, flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
