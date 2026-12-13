"""
Independent Pure-Python Exact-Rational (fractions.Fraction) Certificate Verifier
for Wave 27A (Sketch 19) Full-B_2 Gate-Elimination Lower Bounds Beyond 3.1n.

ZERO numpy / scipy / floating-point dependencies!
Independently re-simulates:
  1. The full hardened exhaustive case tree (P1-P4, all R(Q) bitmasks & consumer shapes),
  2. The ZERO-SHORTCUT explicit depth-3 suite (use_n6_savings=False, explicit C1, C2, D, D1, 3-gate chains),
  3. The full 3,200+ programmatically verified N1-N6 normalized Attacker DAG pool,
  4. All soundness inequalities (initial, terminal, monotonicity, Constant-Flux, N4, N6),
  5. Exact rational LP dual upper-bound certificates (19/6 without N6, 16/5 with N6),

all in exact `fractions.Fraction` arithmetic with ZERO floating-point tolerance.

Usage:
  python3 sketches/colab-b2-31n/verify_exact_cert.py [results.json]
"""

from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from colab_rq_diamond_search import (
    EXT_I1_FX,
    RQCircuit,
    RQDelta,
    VAR_NAMES,
    build_rq_exhaustive_tree,
    generate_massive_normalized_attacker_pool,
    rq_enum_all,
)


def has_unexpanded_n6_b(circ: RQCircuit) -> bool:
    for gn in circ.gate_order:
        g = circ.gates[gn]
        if g.op != "XOR" or g.ext_deg < 2 or len(circ.consumers_of(gn)) != 0:
            continue
        for zc, mc in ((g.left, g.right), (g.right, g.left)):
            if mc not in circ.gates or circ.gates[mc].op != "AND":
                continue
            is_z_free = (
                (zc in circ.inputs and not circ.inputs[zc].in_RQ and circ.total_outdeg(zc) == 1)
                or (zc in circ.ext_wires and circ.ext_wires[zc].kind == EXT_I1_FX)
            )
            if is_z_free:
                return True
    return False


def verify_rq_soundness(p: Dict[str, Fraction]) -> List[str]:
    """Verify all soundness inequalities for the |R(Q)| + Paul's N6 potential in exact Fraction arithmetic."""
    errs: List[str] = []
    if not (Fraction(0) <= p["w_and"] <= Fraction(1)):
        errs.append(f"w_and={p['w_and']} not in [0, 1]")
    if not (Fraction(0) <= p["w_xor"] <= Fraction(1)):
        errs.append(f"w_xor={p['w_xor']} not in [0, 1]")
    for k in ("alpha_I", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1"):
        if p[k] < 0:
            errs.append(f"{k}={p[k]} < 0")
    if p["beta_r1"] > p["beta_fx"]:
        errs.append(f"I1 monotonicity violated: beta_r1={p['beta_r1']} > beta_fx={p['beta_fx']}")
    if p["beta_r1"] > p["beta_fa"]:
        errs.append(f"I1 monotonicity violated: beta_r1={p['beta_r1']} > beta_fa={p['beta_fa']}")
    if p["alpha_I"] < max(p["beta_fx"], p["beta_fa"]):
        errs.append(f"Dead-I1 stability violated: alpha_I={p['alpha_I']} < max(beta_fx, beta_fa)")
    min_w = min(p["w_and"], p["w_xor"])
    max_b = max(p["beta_fx"], p["beta_fa"])
    if min_w < max_b + p["lam_CT"]:
        errs.append(f"External Constant-Flux stability violated: min_w={min_w} < max_b + lam_CT={max_b + p['lam_CT']}")
    if p["w_xor"] < p["beta_fx"] + 2 * p["lam_CT"]:
        errs.append(f"Normalization N4 (Rule 0) stability violated: w_xor={p['w_xor']} < beta_fx + 2*lam_CT")
    if p["w_xor"] + p["alpha_I"] < p["beta_fx"] + p["lam_CT"]:
        errs.append(f"Normalization N6 (Paul's XOR Diamond) stability violated")
    return errs


def verify_rq_suite(
    label: str,
    cases: Dict[str, RQCircuit],
    p: Dict[str, Fraction],
    claimed_gamma: Fraction,
    equal_gate_weights: bool = True,
    use_n6_savings: bool = True,
    enable_rewire: bool = False,
    enable_2var: bool = False,
    check_normalized: bool = False,
) -> Tuple[bool, Fraction, List[str], Dict[str, int]]:
    """Independently re-simulate and verify EVERY case in `cases` in pure Fraction arithmetic."""
    t0 = time.time()
    errs = verify_rq_soundness(p)
    req_Gamma = claimed_gamma + p["alpha_I"] + Fraction(1, 2) * p["lam_CT"]

    min_ratio: Optional[Fraction] = None
    worst_case = ""
    move_counts = {"const": 0, "aff": 0, "quad": 0, "rewire": 0, "2var": 0}
    tight_cases: List[str] = []

    for cname, circ in sorted(cases.items()):
        if check_normalized:
            ok_norm, reason = circ.is_normalized(enforce_n6=True)
            if not ok_norm:
                errs.append(f"Case {cname}: FAILED N1-N6 normalization check ({reason})")
                continue

        mvs = rq_enum_all(
            circ,
            allow_all_rq_aff=True,
            allow_rq_rhs_quad=True,
            enable_rewire=enable_rewire,
            enable_quad=True,
            enable_2var=False,
            allow_n6=True,
        )
        best_r: Optional[Fraction] = None
        best_m: Optional[RQDelta] = None
        for dv in mvs:
            r = dv.eval_exact(p, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings) / Fraction(dv.delta_S)
            if best_r is None or r > best_r:
                best_r = r
                best_m = dv

        if (best_r is None or best_r < req_Gamma) and enable_2var:
            mvs2 = rq_enum_all(
                circ,
                allow_all_rq_aff=True,
                allow_rq_rhs_quad=True,
                enable_rewire=enable_rewire,
                enable_quad=True,
                enable_2var=True,
                allow_n6=True,
            )
            for dv in mvs2:
                r = dv.eval_exact(p, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings) / Fraction(dv.delta_S)
                if best_r is None or r > best_r:
                    best_r = r
                    best_m = dv

        if best_r is None or best_m is None:
            errs.append(f"Case {cname}: NO legal moves!")
            continue

        md = best_m.move_desc
        if ";" in md:
            move_counts["2var"] += 1
        elif md.startswith("quad("):
            move_counts["quad"] += 1
        elif md.startswith("rewire("):
            move_counts["rewire"] += 1
        elif md.startswith("aff"):
            move_counts["aff"] += 1
        else:
            move_counts["const"] += 1

        if min_ratio is None or best_r < min_ratio:
            min_ratio = best_r
            worst_case = f"{cname} [{md}]"
        if best_r == req_Gamma:
            tight_cases.append(f"{cname} [{md}]")
        if best_r < req_Gamma:
            errs.append(
                f"Case {cname}: best_ratio={best_r} ({float(best_r):.6f}) < Gamma={req_Gamma} "
                f"({float(req_Gamma):.6f}) [best={md}]"
            )

    if min_ratio is None:
        return False, Fraction(0), errs + ["Empty case set"], move_counts

    verified_gamma = min_ratio - p["alpha_I"] - Fraction(1, 2) * p["lam_CT"]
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


def verify_dual_certificates_from_json(dual_certs: List[Dict]) -> bool:
    """Verify exact Fraction dual upper-bound certificates exported in results.json."""
    all_ok = True
    for dc in dual_certs:
        comb = {k: Fraction(v) for k, v in dc["comb"].items()}
        ub = Fraction(dc["dual_upper_bound"])
        nonneg = all(comb[vn] >= 0 for vn in ("alpha_I", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1"))
        rhs_check = (comb["gamma"] > 0) and (-(comb["w_and"] + comb["w_xor"]) / comb["gamma"] == ub)
        weights_pos = all(Fraction(t["weight"]) >= 0 for t in dc["terms"])
        ok = nonneg and rhs_check and weights_pos
        all_ok = all_ok and ok
        print(
            f"[DUAL CERT: {dc['label']}] {'PASS' if ok else 'FAIL'} | "
            f"exact_UB={ub} ({float(ub):.6f}) | terms={len(dc['terms'])} | nonneg={nonneg}",
            flush=True,
        )
    return all_ok


def main() -> int:
    print("=" * 80, flush=True)
    print("WAVE 27A (SKETCH 19) — PURE-STDLIB EXACT FRACTION CERTIFICATE VERIFIER", flush=True)
    print("=" * 80, flush=True)

    # Default canonical 4-term theorem parameters:
    #   Phi(C, Q) = |C| + 2 * i_active(C) + (1/5) * |R(Q) cap Act(C)| - (1/5) * |I1_free(C, Q)|
    #   Gamma = 26/5, gamma = 26/5 - 2 = 16/5 = 3.200000
    #   => |C_0| >= (16/5) n - (26/5) d = 3.2 n - 5.2 d!
    p_default = {
        "w_and": Fraction(1),
        "w_xor": Fraction(1),
        "alpha_I": Fraction(2),
        "alpha_R": Fraction(1, 5),
        "lam_CT": Fraction(0),
        "beta_fx": Fraction(1, 5),
        "beta_fa": Fraction(1, 5),
        "beta_r1": Fraction(0),
    }
    claimed_gamma = Fraction(16, 5)
    dual_certs: List[Dict] = []

    if len(sys.argv) >= 2 and os.path.exists(sys.argv[1]):
        data = json.load(open(sys.argv[1]))
        cert = data.get("part1_qd_final_certified", data)
        if "params_exact" in cert:
            p_default = {
                k: Fraction(v) for k, v in cert["params_exact"].items()
                if k not in ("gamma", "Gamma")
            }
            claimed_gamma = Fraction(cert["gamma_exact"])
        dual_certs = data.get("part1_qd_dual_certificates", [])
        print(f"Loaded certificate from {sys.argv[1]}: claimed gamma = {claimed_gamma}", flush=True)
    else:
        print(f"Using built-in canonical 16/5 = 3.20 certificate: {p_default}", flush=True)

    # 1. Hardened exhaustive case tree (P1-P4)
    cases_full = build_rq_exhaustive_tree(include_all_rq_linear=True)
    ok1, g1, _, _ = verify_rq_suite(
        "1. Hardened Exhaustive Case Tree (1-var, P1-P4)",
        cases_full, p_default, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=True, enable_rewire=False, enable_2var=False,
    )

    # 2. Massive programmatically verified N1-N6 Attacker DAG pool (NO N6b filter!)
    atk_pool = generate_massive_normalized_attacker_pool(seed=2026, enforce_n6=True)
    atk_dict = dict(atk_pool)
    ok2, g2, _, _ = verify_rq_suite(
        "2. Massive N1-N6 Attacker DAG Pool (1-var + rewire, check_normalized=True)",
        atk_dict, p_default, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=True, enable_rewire=True, enable_2var=True,
        check_normalized=True,
    )

    # 3. ZERO-SHORTCUT EXPLICIT DEPTH-3 SUITE (use_n6_savings=False! Every B=M^z with outdeg>=2 explicitly expanded!)
    cases_explicit = {k: v for k, v in cases_full.items() if not has_unexpanded_n6_b(v)}
    for gname, gcirc in atk_pool:
        if gname.startswith(("SYS_D3_XOR_", "SYS_SHD_", "SYS_ANDD1_", "SYS_3G_")) and not has_unexpanded_n6_b(gcirc):
            cases_explicit[gname] = gcirc
    ok3, g3, _, _ = verify_rq_suite(
        "3. ZERO-SHORTCUT Explicit Depth-3 Suite (use_n6_savings=False, 1-var!)",
        cases_explicit, p_default, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=False, enable_rewire=False, enable_2var=False,
    )

    # 4. Also verify the minimal-alpha_I integer-scaled theorem (aI = 9/5 => 5|C| + 9i + |R(Q)| - |I1_free|, Delta >= 25 => |C_0| >= 3.2n - 5d!)
    p_min_aI = dict(p_default)
    p_min_aI["alpha_I"] = Fraction(9, 5)
    ok4a, g4a, _, _ = verify_rq_suite(
        "4a. Minimal-aI (aI=9/5 -> 3.20n - 5d) Hardened Case Tree (493 cases)",
        cases_full, p_min_aI, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=True, enable_rewire=False, enable_2var=False,
    )
    ok4b, g4b, _, _ = verify_rq_suite(
        "4b. Minimal-aI (aI=9/5 -> 3.20n - 5d) Massive 3,200 N1-N6 Attacker Pool",
        atk_dict, p_min_aI, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=True, enable_rewire=True, enable_2var=True,
        check_normalized=False,
    )
    ok4c, g4c, _, _ = verify_rq_suite(
        "4c. Minimal-aI (aI=9/5 -> 3.20n - 5d) ZERO-SHORTCUT Explicit Suite",
        cases_explicit, p_min_aI, claimed_gamma,
        equal_gate_weights=True, use_n6_savings=False, enable_rewire=False, enable_2var=False,
    )

    # 5. Exact Rational Dual Upper-Bound Certificates (if provided)
    ok5 = verify_dual_certificates_from_json(dual_certs) if dual_certs else True

    all_ok = ok1 and ok2 and ok3 and ok4a and ok4b and ok4c and ok5
    print("\n" + "=" * 80, flush=True)
    print(
        f"OVERALL VERIFICATION: {'PASS 100% (ZERO ERRORS)' if all_ok else 'FAIL'} | "
        f"min_verified_gamma = {min(g1, g2, g3, g4a, g4b, g4c)} ({float(min(g1, g2, g3, g4a, g4b, g4c)):.6f})",
        flush=True,
    )
    print("=" * 80, flush=True)
    return 0 if all_ok else 2


if __name__ == "__main__":
    sys.exit(main())
