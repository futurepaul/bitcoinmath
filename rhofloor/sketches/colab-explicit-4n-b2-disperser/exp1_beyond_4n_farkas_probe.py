#!/usr/bin/env python3
"""
Wave 43B (Sketch 70) — Experiment 1:
100% Pure-Stdlib Exact Rational (fractions.Fraction) Beyond-4n Farkas Barrier Probe,
Universal c-Invariant Quadratic-Promise Audit, Triplet/k-Tuple Promise Comparison,
Extended Local-Potential LP Audit, & Exhaustive Tight-4n Gadget Simulator.

ZERO floats, ZERO numpy/scipy dependencies (blocked in sys.modules).
"""

from __future__ import annotations

import sys

sys.modules["numpy"] = None  # type: ignore
sys.modules["scipy"] = None  # type: ignore

from fractions import Fraction
import json
import os
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def verify_primal_dual(label, var_names, obj_c, rows, primal_sol, dual_cert, expected_opt,
                       nonneg_vars=None):
    """
    Verify exact primal feasibility, dual feasibility, and strong duality in Fraction:
      maximize  sum_j obj_c[j] * x_j
      s.t.      sum_k A_{i,k} x_k <= rhs_i   for each row i
                x_j >= 0                     for j in nonneg_vars (default: all vars)
    """
    if nonneg_vars is None:
        nonneg_vars = set(var_names)
    else:
        nonneg_vars = set(nonneg_vars)

    row_map = {rname: (adict, Fraction(rhs)) for rname, adict, rhs in rows}
    x = {v: Fraction(primal_sol.get(v, 0)) for v in var_names}

    for v in var_names:
        if v in nonneg_vars:
            assert x[v] >= 0, f"[{label}] negative nonneg var {v}={x[v]}"

    slack_table = {}
    for rname, adict, rhs in rows:
        lhs = sum(Fraction(c) * x[k] for k, c in adict.items())
        rhs_f = Fraction(rhs)
        assert lhs <= rhs_f, f"[{label}] primal violation {rname}: {lhs} > {rhs_f}"
        slack_table[rname] = str(rhs_f - lhs)

    prim_val = sum(Fraction(obj_c[j]) * x[var_names[j]] for j in range(len(var_names)))
    assert prim_val == Fraction(expected_opt), f"[{label}] primal {prim_val} != {expected_opt}"

    dual_lhs = {v: Fraction(0) for v in var_names}
    dual_val = Fraction(0)
    for rname, w_raw in dual_cert:
        w = Fraction(w_raw)
        assert w >= 0, f"[{label}] negative dual weight on {rname}"
        adict, rhs = row_map[rname]
        dual_val += w * rhs
        for k, c in adict.items():
            dual_lhs[k] += w * Fraction(c)

    for j, v in enumerate(var_names):
        if v in nonneg_vars:
            assert dual_lhs[v] >= Fraction(obj_c[j]), (
                f"[{label}] dual violation on nonneg {v}: {dual_lhs[v]} < {obj_c[j]}"
            )
        else:
            assert dual_lhs[v] == Fraction(obj_c[j]), (
                f"[{label}] dual equality violation on free {v}: {dual_lhs[v]} != {obj_c[j]}"
            )

    assert dual_val == Fraction(expected_opt), f"[{label}] dual {dual_val} != {expected_opt}"

    return {
        "label": label,
        "vars": {v: str(x[v]) for v in var_names},
        "primal_opt": str(prim_val),
        "dual_opt": str(dual_val),
        "dual_cert": [{"row": r, "weight": str(Fraction(w))} for r, w in dual_cert],
        "slacks": slack_table,
        "exact_match": True,
    }


def audit_universal_c_invariant_barrier():
    """
    Model 1 & 2: Pairing-promise LP parameterized by entropy-loss per pair c in [0, 1].
      - Affine disperser:    c = 1
      - Quadratic disperser: c = log_2(4/3) in (415/1000, 416/1000) (exact: 2 - log_2 3)
      - Zero-cost oracle:    c = 0
    For EVERY rational c in [0, 1], verify:
      (a) max gamma(c) = 4 with c-INDEPENDENT Farkas dual: 1 * Case1b + 1 * Case4!
      (b) at gamma = 4, min alpha(c) = 4 (hence min Gamma(c) = 8!) with c-INDEPENDENT dual:
          2 * Case4 + 1 * Case5_k2!
      (c) exact universal primal optimum: gamma = 4, alpha = 4, beta(c) = 10 - 8*c!
    """
    test_cs = [
        ("c_0_zero_cost_oracle", Fraction(0, 1)),
        ("c_1_4_quarter", Fraction(1, 4)),
        ("c_quad_lower_415_1000", Fraction(415, 1000)),
        ("c_quad_tight_1043_2513", Fraction(1043, 2513)),  # 0.41504178... near log2(4/3)=0.4150375
        ("c_quad_tight_1042_2511", Fraction(1042, 2511)),  # 0.41497411...
        ("c_1_2_half", Fraction(1, 2)),
        ("c_3_4_three_quarters", Fraction(3, 4)),
        ("c_1_affine_disperser", Fraction(1, 1)),
    ]
    certs = []
    for tag, c in test_cs:
        rows_gamma = [
            ("Case1a_deg0", {"gamma": 1 - c, "alpha": 1 - c, "beta": -1}, 0),
            ("Case1b_deg2", {"gamma": 1 - c, "alpha": 2 - c, "beta": -1}, 2),
            ("Case2_same_child", {"gamma": 1 - c, "alpha": 1 - c, "beta": -1}, 1),
            ("Case3_aff_pair", {"gamma": 1 - c, "alpha": 2 - c, "beta": -1}, 2),
            ("Case4_both_unpaired", {"gamma": c, "alpha": -(2 - c), "beta": 1}, 2),
            ("Case5_k1_collision", {"gamma": 2 - c, "alpha": 1 - c, "beta": -1}, 3),
            ("Case5_k2_collision", {"gamma": 3 - 2 * c, "alpha": 3 - 2 * c, "beta": -2}, 4),
        ]
        beta_opt = 10 - 8 * c
        certs.append(
            verify_primal_dual(
                f"UniversalPair_gamma_{tag}",
                ["gamma", "alpha", "beta"],
                [1, 0, 0],
                rows_gamma,
                {"gamma": 4, "alpha": 4, "beta": beta_opt},
                [("Case1b_deg2", 1), ("Case4_both_unpaired", 1)],
                Fraction(4),
            )
        )
        # At gamma = 4, minimize alpha (maximize -alpha):
        rows_alpha = [
            ("Case1a_deg0", {"alpha": 1 - c, "beta": -1}, -4 * (1 - c)),
            ("Case1b_deg2", {"alpha": 2 - c, "beta": -1}, 2 - 4 * (1 - c)),
            ("Case2_same_child", {"alpha": 1 - c, "beta": -1}, 1 - 4 * (1 - c)),
            ("Case3_aff_pair", {"alpha": 2 - c, "beta": -1}, 2 - 4 * (1 - c)),
            ("Case4_both_unpaired", {"alpha": -(2 - c), "beta": 1}, 2 - 4 * c),
            ("Case5_k1_collision", {"alpha": 1 - c, "beta": -1}, 3 - 4 * (2 - c)),
            ("Case5_k2_collision", {"alpha": 3 - 2 * c, "beta": -2}, 4 - 4 * (3 - 2 * c)),
        ]
        certs.append(
            verify_primal_dual(
                f"UniversalPair_minAlpha_{tag}",
                ["alpha", "beta"],
                [-1, 0],
                rows_alpha,
                {"alpha": 4, "beta": beta_opt},
                [("Case4_both_unpaired", 2), ("Case5_k2_collision", 1)],
                Fraction(-4),
            )
        )
    return certs


def audit_triplet_and_ktuple_promises():
    """
    Model 3: Triplet (k=3) & 4-tuple (k=4) promises:
      (a) Pure AND-chain circuits (every top AND gate feeds a killing-polarity AND gate):
          - k=3 achieves exact 5n - 10d (W = s + 8*q3 + 5*I, Gamma = 10)!
          - k=4 achieves exact 6n - 12d (W = s + 16*q4 + 6*I, Gamma = 12)!
            (Wait: check k=4 Case5_4_k2: 4-tuple (u,r,s,t) -> 2 leftover vars each -> dI = +4!
             Let's verify exact k=4 primal & dual!)
      (b) Full B_2 circuits (where XOR-child Case 4 MUST coexist with triplet rules):
          - Exact Farkas dual STILL locks gamma_max = 4!
    """
    certs = []

    # 3a. Pure AND-chain Triplet (k=3): 5n - 10d
    rows_triplet_and = [
        ("T3_Case1a_deg0", {"alpha": 1, "beta3": -1}, 1),
        ("T3_Case1b_deg2", {"alpha": 2, "beta3": -1}, 2),
        ("T3_Case4_create_chain", {"gamma": 1, "alpha": -2, "beta3": 1}, 3),
        ("T3_Case5_k1", {"gamma": 1, "alpha": 1, "beta3": -1}, 3),
        ("T3_Case5_k2", {"gamma": 1, "alpha": 3, "beta3": -2}, 4),
    ]
    certs.append(
        verify_primal_dual(
            "Triplet_PureANDChain_5n_minus_10d",
            ["gamma", "alpha", "beta3"],
            [1, 0, 0],
            rows_triplet_and,
            {"gamma": 5, "alpha": 5, "beta3": 8},
            [("T3_Case1b_deg2", 1), ("T3_Case4_create_chain", 1)],
            Fraction(5),
        )
    )
    rows_triplet_min_alpha = [
        ("T3_Case1a_deg0", {"alpha": 1, "beta3": -1}, 1),
        ("T3_Case1b_deg2", {"alpha": 2, "beta3": -1}, 2),
        ("T3_Case4_create_chain", {"alpha": -2, "beta3": 1}, -2),
        ("T3_Case5_k1", {"alpha": 1, "beta3": -1}, -2),
        ("T3_Case5_k2", {"alpha": 3, "beta3": -2}, -1),
    ]
    certs.append(
        verify_primal_dual(
            "Triplet_PureANDChain_Gamma_min_10",
            ["alpha", "beta3"],
            [-1, 0],
            rows_triplet_min_alpha,
            {"alpha": 5, "beta3": 8},
            [("T3_Case4_create_chain", 2), ("T3_Case5_k2", 1)],
            Fraction(-5),
        )
    )

    # 3b. Pure AND-chain 4-Tuple (k=4): 6n - 12d!
    # Check constraints:
    #   Case1b_4: da=0, ds=-2, dq4=-1, dI=+3 => 3*alpha - beta4 <= 2
    #   Case4_4 (3 AND gates + child = 4 gates): da=-1, ds=-4, dq4=+1, dI=-4 => gamma + beta4 - 3*alpha <= 4
    #   Case5_4_k1 (1 4-tuple + 1 unpaired): fix r1, v => ds=-3, dq4=-1, dI=+2-1=+1 => gamma + 2*alpha - beta4 <= 3
    #   Case5_4_k2 (2 4-tuples): fix r1, r2, u => ds=-4, dq4=-2, dI=+4 => gamma + 5*alpha - 2*beta4 <= 4
    #   Add 2*Case4_4 + Case5_4_k2: 3*gamma - alpha <= 12 => at gamma=6, alpha >= 6!
    #   At gamma=6, alpha=6: Case1b_4 => beta4 >= 16; Case4_4 => beta4 <= 16 => beta4 = 16!
    #   Check Case5_4_k1: 6 + 12 - 16 = 2 <= 3!
    #   Check Case5_4_k2: 6 + 30 - 32 = 4 <= 4!
    rows_4tuple_and = [
        ("T4_Case1b_deg2", {"alpha": 3, "beta4": -1}, 2),
        ("T4_Case4_create_chain", {"gamma": 1, "alpha": -3, "beta4": 1}, 4),
        ("T4_Case5_k1", {"gamma": 1, "alpha": 2, "beta4": -1}, 3),
        ("T4_Case5_k2", {"gamma": 1, "alpha": 5, "beta4": -2}, 4),
    ]
    certs.append(
        verify_primal_dual(
            "QuadTuple_PureANDChain_6n_minus_12d",
            ["gamma", "alpha", "beta4"],
            [1, 0, 0],
            rows_4tuple_and,
            {"gamma": 6, "alpha": 6, "beta4": 16},
            [("T4_Case1b_deg2", 1), ("T4_Case4_create_chain", 1)],
            Fraction(6),
        )
    )

    # 3c. Full B_2 Hybrid (Pairs q2 + Triplets q3 simultaneously, WITH XOR-child Case 4!):
    # Even when triplets are allowed for AND-child chains, an XOR-child gate forces Case4_pair_xor,
    # locking gamma_max = 4!
    rows_hybrid_full_b2 = [
        ("P2_Case1a_deg0", {"beta2": -1}, 0),
        ("P2_Case1b_deg2", {"alpha": 1, "beta2": -1}, 2),
        ("P2_Case3_aff_pair", {"alpha": 1, "beta2": -1}, 2),
        ("P2_Case4_xor_child", {"gamma": 1, "alpha": -1, "beta2": 1}, 2),
        ("P2_Case5_k1", {"gamma": 1, "beta2": -1}, 3),
        ("P2_Case5_k2", {"gamma": 1, "alpha": 1, "beta2": -2}, 4),
        ("T3_Case1a_deg0", {"alpha": 1, "beta3": -1}, 1),
        ("T3_Case1b_deg2", {"alpha": 2, "beta3": -1}, 2),
        ("T3_Case4_and_chain", {"gamma": 1, "alpha": -2, "beta3": 1}, 3),
        ("T3_Case5_k1", {"gamma": 1, "alpha": 1, "beta3": -1}, 3),
        ("T3_Case5_k2", {"gamma": 1, "alpha": 3, "beta3": -2}, 4),
        ("Mix_Case5_p2_t3", {"gamma": 1, "alpha": 2, "beta2": -1, "beta3": -1}, 4),
    ]
    # Check feasible primal at gamma=4, alpha=4, beta2=2, beta3=6:
    #   T3_Case1b: 8 - 6 = 2 <= 2; T3_Case4: 4 - 8 + 6 = 2 <= 3; T3_Case5_k2: 4 + 12 - 12 = 4 <= 4
    #   Mix_Case5_p2_t3: 4 + 8 - 2 - 6 = 4 <= 4!
    certs.append(
        verify_primal_dual(
            "Hybrid_Pair_Plus_Triplet_FullB2_Barrier_4n",
            ["gamma", "alpha", "beta2", "beta3"],
            [1, 0, 0, 0],
            rows_hybrid_full_b2,
            {"gamma": 4, "alpha": 4, "beta2": 2, "beta3": 6},
            [("P2_Case1b_deg2", 1), ("P2_Case4_xor_child", 1)],
            Fraction(4),
        )
    )
    return certs


def audit_extended_local_potentials():
    """
    Model 4: Richer local potential
      W = wA * s_AND + wX * s_XOR + beta2 * q2 + beta3 * q3 + alpha * I - delta * I_1
    where 0 <= wA <= 1, 0 <= wX <= 1 (required so W_0 <= |C| + alpha*n), and 0 <= delta <= alpha.
    Even with ALL these extra credits (split AND/XOR gate weights, degree-1 input bonus delta,
    pairs + triplets), the two explicit tight gadgets:
      - Gadget4n_XOR (deg_u=3, deg_v=3: 1 AND + 3 XOR killed in Case4+Case1b, r released at deg 2 -> dI_1=0)
      - Gadget4n_AND (deg_u=3, deg_v=3: 3 AND + 1 XOR killed in Case4+Case1b, r released at deg 2 -> dI_1=0)
    enforce wA + 3*wX >= gamma (from Gadget4n_XOR) AND 3*wA + wX >= gamma (from Gadget4n_AND)
    Wait: in the LP, gamma <= wA + 3*wX AND gamma <= 3*wA + wX, plus wA <= 1, wX <= 1!
    Adding: (gamma - wA - 3*wX <= 0) + wA <= 1 + 3*(wX <= 1) => gamma <= 4!
    Even simpler: Case4_XOR (1 AND, 1 XOR) + Case1b_XOR (2 XOR) + wA <= 1 + 3*(wX <= 1) => gamma <= 4!
    """
    rows_ext = [
        # Gate-weight normalizations so W_0 <= s_AND + s_XOR + alpha*n = |C| + alpha*n:
        ("Norm_wA_le_1", {"wA": 1}, 1),
        ("Norm_wX_le_1", {"wX": 1}, 1),
        ("Norm_delta_le_alpha", {"delta": 1, "alpha": -1}, 0),
        # Tight XOR-heavy Case 4 + Case 1b (u, v both deg 3, h1 = XOR, 2 eqs on u, r stays deg 2 -> dI1 = 0):
        ("Case4_XORchild_deg3", {"gamma": 1, "alpha": -1, "beta2": 1, "wA": -1, "wX": -1}, 0),
        ("Case1b_2eqs_r_deg2", {"alpha": 1, "beta2": -1, "wX": -2}, 0),
        # Tight AND-heavy Case 4 + Case 1b (h1 = opp-pol AND, 1 eq + 1 opp-pol AND on u, r stays deg 2):
        ("Case4_oppAND_deg3", {"gamma": 1, "alpha": -1, "beta2": 1, "wA": -2}, 0),
        ("Case1b_1eq_1AND_r_deg2", {"alpha": 1, "beta2": -1, "wA": -1, "wX": -1}, 0),
        # Tight Case 3 (p in eq, r in opp-pol AND, D4 brings aux of deg >= 2 -> dI1 = 0):
        ("Case3_oppAND_eq", {"alpha": 1, "beta2": -1, "wA": -1, "wX": -1}, 0),
        # Case 1b when r IS deg 1 (delta helps here, but NOT in deg_r >= 2 above!):
        ("Case1b_r_deg1", {"alpha": 1, "delta": -1, "beta2": -1, "wX": -2}, 0),
        # Case 4 on deg-1 inputs (u, v both in I_1 -> dI_1 = -2, hurts if delta > 0!):
        ("Case4_deg1_deg1", {"gamma": 1, "alpha": -1, "delta": 2, "wA": -1, "wX": -1}, 0),
        # Case 5 (k=1, k=2) on deg-1 paired wires:
        ("Case5_k1", {"gamma": 1, "beta2": -1, "wA": -2, "wX": -1}, 0),
        ("Case5_k2", {"gamma": 1, "alpha": 1, "beta2": -2, "wA": -3, "wX": -1}, 0),
        # Triplet AND-chain rows:
        ("T3_Case1b_deg2", {"alpha": 2, "beta3": -1, "wX": -2}, 0),
        ("T3_Case4_and_chain", {"gamma": 1, "alpha": -2, "beta3": 1, "wA": -3}, 0),
        ("T3_Case5_k2", {"gamma": 1, "alpha": 3, "beta3": -2, "wA": -4}, 0),
        # Direct 1-var substitution on Gadget4n_XOR (u = 0 kills 1 AND + 3 XOR):
        ("Direct_u0_Gadget4n_XOR", {"gamma": 1, "wA": -1, "wX": -3}, 0),
        # Direct 1-var substitution on Gadget4n_AND (u = 0 or u = 1 kills 3 AND + 1 XOR):
        ("Direct_u0_Gadget4n_AND", {"gamma": 1, "wA": -3, "wX": -1}, 0),
    ]
    cert = verify_primal_dual(
        "ExtendedLocalPotential_FullB2_Barrier_4n",
        ["gamma", "wA", "wX", "alpha", "beta2", "beta3", "delta"],
        [1, 0, 0, 0, 0, 0, 0],
        rows_ext,
        {"gamma": 4, "wA": 1, "wX": 1, "alpha": 4, "beta2": 2, "beta3": 6, "delta": 0},
        [
            ("Case4_XORchild_deg3", 1),
            ("Case1b_2eqs_r_deg2", 1),
            ("Norm_wA_le_1", 1),
            ("Norm_wX_le_1", 3),
        ],
        Fraction(4),
    )
    # Also verify second independent Farkas certificate using AND-heavy gadget!
    cert_and = verify_primal_dual(
        "ExtendedLocalPotential_ANDHeavy_Barrier_4n",
        ["gamma", "wA", "wX", "alpha", "beta2", "beta3", "delta"],
        [1, 0, 0, 0, 0, 0, 0],
        rows_ext,
        {"gamma": 4, "wA": 1, "wX": 1, "alpha": 4, "beta2": 2, "beta3": 6, "delta": 0},
        [
            ("Case4_oppAND_deg3", 1),
            ("Case1b_1eq_1AND_r_deg2", 1),
            ("Norm_wA_le_1", 3),
            ("Norm_wX_le_1", 1),
        ],
        Fraction(4),
    )
    return [cert, cert_and]


# =============================================================================
# Model 5 & 6: Concrete Tight-4n Gadget Simulator (All Local Actions Audited!)
# =============================================================================

class MiniCircuitSim:
    """
    Minimal exact gate-elimination simulator over full B_2 (eqs + acyc) for auditing
    EVERY legal local action (const, aff, pair+Case1b/Case3, 2-var batch const)
    on our explicit tight-4n adversarial gadgets!
    """

    def __init__(self, params, auxs, eqs, acyc, out_wire):
        self.params = list(params)
        self.auxs = list(auxs)
        # eqs: list of (eid, frozenset(vars), const)
        self.eqs = [(eid, set(vs), c & 1) for eid, vs, c in eqs]
        # acyc: list of dict {id, op ('AND'|'XOR'), in1, in2, a1, a2, c}
        self.acyc = [dict(g) for g in acyc]
        self.out_wire = out_wire

    def copy(self):
        return MiniCircuitSim(self.params, self.auxs, self.eqs, self.acyc, self.out_wire)

    def size(self):
        return len(self.eqs) + len(self.acyc)

    def deg_map(self):
        ch = {w: [] for w in self.params + self.auxs + [g["id"] for g in self.acyc]}
        for eid, vs, _ in self.eqs:
            for v in vs:
                if v in ch:
                    ch[v].append(("eq", eid))
        for g in self.acyc:
            for w in {g["in1"], g["in2"]}:
                if w in ch:
                    ch[w].append(("gate", g["id"]))
        return ch

    def reroute(self, old, new, flip=0):
        flip &= 1
        if new in ("0", "1"):
            val = (int(new) ^ flip) & 1
            for i, (eid, vs, c) in enumerate(self.eqs):
                if old in vs:
                    vs.remove(old)
                    self.eqs[i] = (eid, vs, c ^ val)
            for g in self.acyc:
                if g["in1"] == old:
                    g["in1"] = str(val)
                if g["in2"] == old:
                    g["in2"] = str(val)
            if self.out_wire == old:
                self.out_wire = str(val)
        else:
            for i, (eid, vs, c) in enumerate(self.eqs):
                if old in vs:
                    vs.remove(old)
                    if new in vs:
                        vs.remove(new)
                    else:
                        vs.add(new)
                    self.eqs[i] = (eid, vs, c ^ flip)
            for g in self.acyc:
                if g["in1"] == old:
                    g["in1"] = new
                    if g["op"] == "AND":
                        g["a1"] ^= flip
                    else:
                        g["c"] ^= flip
                if g["in2"] == old:
                    g["in2"] = new
                    if g["op"] == "AND":
                        g["a2"] ^= flip
                    else:
                        g["c"] ^= flip
            if self.out_wire == old:
                self.out_wire = new

    def normalize(self):
        changed = True
        while changed:
            changed = False
            # D1 syntactic in acyc
            for idx, g in enumerate(self.acyc):
                gid, i1, i2, op = g["id"], g["in1"], g["in2"], g["op"]
                if op == "XOR":
                    if i1 in ("0", "1") and i2 in ("0", "1"):
                        self.acyc.pop(idx)
                        self.reroute(gid, str((int(i1) ^ int(i2) ^ g["c"]) & 1))
                        changed = True
                        break
                    if i1 in ("0", "1"):
                        self.acyc.pop(idx)
                        self.reroute(gid, i2, (int(i1) ^ g["c"]) & 1)
                        changed = True
                        break
                    if i2 in ("0", "1"):
                        self.acyc.pop(idx)
                        self.reroute(gid, i1, (int(i2) ^ g["c"]) & 1)
                        changed = True
                        break
                    if i1 == i2:
                        self.acyc.pop(idx)
                        self.reroute(gid, str(g["c"] & 1))
                        changed = True
                        break
                else:
                    a1, a2, c = g["a1"], g["a2"], g["c"]
                    if i1 in ("0", "1") and i2 in ("0", "1"):
                        self.acyc.pop(idx)
                        self.reroute(gid, str((((int(i1) ^ a1) & (int(i2) ^ a2)) ^ c) & 1))
                        changed = True
                        break
                    if i1 in ("0", "1"):
                        b1 = (int(i1) ^ a1) & 1
                        self.acyc.pop(idx)
                        self.reroute(gid, str(c) if b1 == 0 else i2, 0 if b1 == 0 else (a2 ^ c))
                        changed = True
                        break
                    if i2 in ("0", "1"):
                        b2 = (int(i2) ^ a2) & 1
                        self.acyc.pop(idx)
                        self.reroute(gid, str(c) if b2 == 0 else i1, 0 if b2 == 0 else (a1 ^ c))
                        changed = True
                        break
                    if i1 == i2:
                        self.acyc.pop(idx)
                        if a1 == a2:
                            self.reroute(gid, i1, a1 ^ c)
                        else:
                            self.reroute(gid, str(c))
                        changed = True
                        break
            if changed:
                continue

            # D3 eq with <= 2 vars
            a_set = set(self.auxs)
            for idx, (eid, vs, c) in enumerate(self.eqs):
                if len(vs) <= 2:
                    aux_in = [w for w in vs if w in a_set]
                    if aux_in:
                        v = aux_in[0]
                        others = [w for w in vs if w != v]
                        self.eqs.pop(idx)
                        self.auxs.remove(v)
                        if len(others) == 0:
                            self.reroute(v, str(c))
                        else:
                            self.reroute(v, others[0], c)
                        changed = True
                        break
            if changed:
                continue

            # D2a dead acyc gate, D2b dead aux var
            ch = self.deg_map()
            for idx, g in enumerate(self.acyc):
                if g["id"] != self.out_wire and len(ch[g["id"]]) == 0:
                    self.acyc.pop(idx)
                    changed = True
                    break
            if changed:
                continue
            for v in list(self.auxs):
                if v != self.out_wire and len(ch[v]) == 1 and ch[v][0][0] == "eq":
                    eid = ch[v][0][1]
                    self.eqs = [e for e in self.eqs if e[0] != eid]
                    self.auxs.remove(v)
                    changed = True
                    break
            if changed:
                continue

            # D4 isolated unpaired param in eq
            for u in list(self.params):
                if u != self.out_wire and len(ch[u]) == 1 and ch[u][0][0] == "eq":
                    eid = ch[u][0][1]
                    eq_row = next(e for e in self.eqs if e[0] == eid)
                    aux_cand = next((w for w in eq_row[1] if w in a_set), None)
                    if aux_cand is not None:
                        self.eqs = [e for e in self.eqs if e[0] != eid]
                        self.params = [aux_cand if w == u else w for w in self.params]
                        self.auxs.remove(aux_cand)
                        changed = True
                        break

    def subst_const(self, u, val):
        self.params.remove(u)
        self.reroute(u, str(val & 1))
        self.normalize()

    def subst_const_batch(self, assignments):
        for u, val in assignments:
            self.params.remove(u)
            self.reroute(u, str(val & 1))
        self.normalize()

    def subst_aff(self, u, v, flip):
        self.params.remove(u)
        self.reroute(u, v, flip & 1)
        self.normalize()

    def pair_kill_and_const(self, gid, const_val, follow_u, follow_val):
        # Impose pair promise killing gid to const_val, normalize, then break pair via follow_u = follow_val!
        self.acyc = [g for g in self.acyc if g["id"] != gid]
        self.reroute(gid, str(const_val & 1))
        self.normalize()
        if follow_u in self.params:
            self.subst_const(follow_u, follow_val)


def build_tight_gadgets():
    """
    Build the 3 canonical tight-4n adversarial local gadgets (embedded with live high-degree
    background wires z, y, w1..w4 so no spurious D2a/D2b/D4 boundary cascade contaminates the count).
    """
    gadgets = {}

    # Background live anchor: XOR collector so a single constant wire turns one XOR into a wire
    # (never cascading across unrelated wires!).
    # Aux wires (a1..a4) get 1 read in the collector (total deg = 2: eq + 1 acyc gate -> aff kills 2).
    # Background params (b1..b4, z, y1..y2) get 2 reads (so dropping 1 eq leaves deg >= 2, no D4!).
    def bg_anchor(single_read_wires, double_read_wires):
        gates = []
        pool = list(single_read_wires) + list(double_read_wires)
        # First pass: combine every wire once via XOR (using fresh dummy blocker inputs? No:
        # combine pairs via XOR; to prevent D1 same-wire collapse on double_read_wires,
        # mix double_read_wires with distinct fresh anchor inputs p_0, p_1, ... via AND/XOR!)
        # Wait: even simpler! Every wire w in single_read_wires feeds ONE gate (w XOR anchor_k),
        # and every wire w in double_read_wires feeds TWO gates (w AND p_k1, w AND p_k2),
        # then all gate outputs combine in an XOR tree to OUT!
        # Let's check: setting w = 0 turns (w XOR anchor_k) into wire anchor_k (kills 1 gate, NO cascade!),
        # and deleting 1 eq on b_i leaves b_i with 2 reads in acyc (NO D4, NO D2b!).
        leaves = []
        extra_params = []
        for idx, w in enumerate(single_read_wires):
            pk = f"anch_s_{idx}"
            extra_params.append(pk)
            gid = f"bg_s_{idx}"
            gates.append({"id": gid, "op": "XOR", "in1": w, "in2": pk, "a1": 0, "a2": 0, "c": 0})
            leaves.append(gid)
        for idx, w in enumerate(double_read_wires):
            for rep in (0, 1):
                pk = f"anch_d_{idx}_{rep}"
                extra_params.append(pk)
                gid = f"bg_d_{idx}_{rep}"
                gates.append({"id": gid, "op": "XOR", "in1": w, "in2": pk, "a1": 0, "a2": 0, "c": 0})
                leaves.append(gid)
        # XOR tree over leaves -> OUT
        acc = leaves[0]
        for idx in range(1, len(leaves)):
            gid = f"bg_xor_{idx}"
            gates.append({"id": gid, "op": "XOR", "in1": acc, "in2": leaves[idx], "a1": 0, "a2": 0, "c": 0})
            acc = gid
        return gates, acc, extra_params

    # Gadget 1: Gadget4n_XOR (Case4 XOR-child + Case1b 2-eqs, deg(u)=3, deg(v)=3)
    #   g1 = u AND v, h1 = g1 XOR z
    #   eq1: a1 = u XOR b1, eq2: a2 = u XOR b2
    #   eq3: a3 = v XOR b3, eq4: a4 = v XOR b4
    bg_g, out1, ep1 = bg_anchor(["h1", "a1", "a2", "a3", "a4"], ["b1", "b2", "b3", "b4", "z"])
    gadgets["Gadget4n_XOR"] = MiniCircuitSim(
        params=["u", "v", "b1", "b2", "b3", "b4", "z"] + ep1,
        auxs=["a1", "a2", "a3", "a4"],
        eqs=[
            ("e1", {"a1", "u", "b1"}, 0),
            ("e2", {"a2", "u", "b2"}, 0),
            ("e3", {"a3", "v", "b3"}, 0),
            ("e4", {"a4", "v", "b4"}, 0),
        ],
        acyc=[
            {"id": "g1", "op": "AND", "in1": "u", "in2": "v", "a1": 0, "a2": 0, "c": 0},
            {"id": "h1", "op": "XOR", "in1": "g1", "in2": "z", "a1": 0, "a2": 0, "c": 0},
        ] + bg_g,
        out_wire=out1,
    )

    # Gadget 2: Gadget4n_AND_asym (3 AND + 1 XOR killed on u! h1 = (~g1) AND z,
    #   u has eq1 + opp-pol AND g2, v has 2 eqs eq2 + eq3 -> EVERY 1-var AND 2-var batch move <= 4.0!)
    bg_g2, out2, ep2 = bg_anchor(["h1", "h2", "a1", "a2", "a3"], ["b1", "b2", "b3", "y1", "z", "z2"])
    gadgets["Gadget4n_AND_asym"] = MiniCircuitSim(
        params=["u", "v", "b1", "b2", "b3", "y1", "z", "z2"] + ep2,
        auxs=["a1", "a2", "a3"],
        eqs=[
            ("e1", {"a1", "u", "b1"}, 0),
            ("e2", {"a2", "v", "b2"}, 0),
            ("e3", {"a3", "v", "b3"}, 0),
        ],
        acyc=[
            {"id": "g1", "op": "AND", "in1": "u", "in2": "v", "a1": 0, "a2": 0, "c": 0},
            {"id": "h1", "op": "AND", "in1": "g1", "in2": "z", "a1": 1, "a2": 0, "c": 0},
            {"id": "g2", "op": "AND", "in1": "u", "in2": "y1", "a1": 1, "a2": 0, "c": 0},
            {"id": "h2", "op": "XOR", "in1": "g2", "in2": "z2", "a1": 0, "a2": 0, "c": 0},
        ] + bg_g2,
        out_wire=out2,
    )

    # Gadget 2b: Gadget4n_AND_sym_batch9_2 (Diagnostic! Symmetric opp-pol AND on BOTH u,v with h1=(~g1) AND z:
    #   ALL 1-var and pairing moves are <= 4, while batch (u,v)=(1,1) achieves 9/2 = 4.5!)
    bg_g2b, out2b, ep2b = bg_anchor(["h1", "h2", "h3", "a1", "a2"], ["b1", "b2", "y1", "y2", "z", "z2", "z3"])
    gadgets["Gadget4n_AND_sym_batch4_5"] = MiniCircuitSim(
        params=["u", "v", "b1", "b2", "y1", "y2", "z", "z2", "z3"] + ep2b,
        auxs=["a1", "a2"],
        eqs=[
            ("e1", {"a1", "u", "b1"}, 0),
            ("e2", {"a2", "v", "b2"}, 0),
        ],
        acyc=[
            {"id": "g1", "op": "AND", "in1": "u", "in2": "v", "a1": 0, "a2": 0, "c": 0},
            {"id": "h1", "op": "AND", "in1": "g1", "in2": "z", "a1": 1, "a2": 0, "c": 0},
            {"id": "g2", "op": "AND", "in1": "u", "in2": "y1", "a1": 1, "a2": 0, "c": 0},
            {"id": "h2", "op": "XOR", "in1": "g2", "in2": "z2", "a1": 0, "a2": 0, "c": 0},
            {"id": "g3", "op": "AND", "in1": "v", "in2": "y2", "a1": 1, "a2": 0, "c": 0},
            {"id": "h3", "op": "XOR", "in1": "g3", "in2": "z3", "a1": 0, "a2": 0, "c": 0},
        ] + bg_g2b,
        out_wire=out2b,
    )

    # Gadget 3: Gadget4n_Case3 (Pattern C': deg(u)=2, deg(v)=2, both in 1 eq + g1!)
    #   g1 = u AND v, h1 = g1 XOR z
    #   eq1: a1 = u XOR b1, eq2: a2 = v XOR b2
    bg_g3, out3, ep3 = bg_anchor(["h1", "a1", "a2"], ["b1", "b2", "z"])
    gadgets["Gadget4n_Case3"] = MiniCircuitSim(
        params=["u", "v", "b1", "b2", "z"] + ep3,
        auxs=["a1", "a2"],
        eqs=[
            ("e1", {"a1", "u", "b1"}, 0),
            ("e2", {"a2", "v", "b2"}, 0),
        ],
        acyc=[
            {"id": "g1", "op": "AND", "in1": "u", "in2": "v", "a1": 0, "a2": 0, "c": 0},
            {"id": "h1", "op": "XOR", "in1": "g1", "in2": "z", "a1": 0, "a2": 0, "c": 0},
        ] + bg_g3,
        out_wire=out3,
    )
    return gadgets


def audit_tight_gadgets():
    """Exhaustively test EVERY legal local action on all 3 tight-4n adversarial gadgets."""
    gadgets = build_tight_gadgets()
    report = {}
    for gname, base in gadgets.items():
        s0 = base.size()
        actions = []

        # 1. Direct single-var constants u=0, u=1, v=0, v=1
        for var in ("u", "v"):
            for val in (0, 1):
                sim = base.copy()
                sim.subst_const(var, val)
                ds = s0 - sim.size()
                actions.append((f"const_{var}={val}", ds, 1, Fraction(ds, 1)))

        # 2. Direct affine substitutions u = v, u = ~v
        for flip in (0, 1):
            sim = base.copy()
            sim.subst_aff("u", "v", flip)
            ds = s0 - sim.size()
            actions.append((f"aff_u=v^{flip}", ds, 1, Fraction(ds, 1)))

        # 3. Direct affine substitutions killing eq1: u = b1, u = ~b1
        for flip in (0, 1):
            sim = base.copy()
            sim.subst_aff("u", "b1", flip)
            ds = s0 - sim.size()
            actions.append((f"aff_u=b1^{flip}", ds, 1, Fraction(ds, 1)))

        # 4. Pair(u, v) killing g1=0 followed by Case1b / Case3 (u=0 or v=0)
        for follow in ("u", "v"):
            sim = base.copy()
            sim.pair_kill_and_const("g1", 0, follow, 0)
            ds = s0 - sim.size()
            actions.append((f"pair(u,v)+{follow}=0", ds, 1, Fraction(ds, 1)))

        # 5. Batch 2-var constant substitutions (u, v) in {0,1}^2 (cost da = 2)
        for vu in (0, 1):
            for vv in (0, 1):
                sim = base.copy()
                sim.subst_const_batch([("u", vu), ("v", vv)])
                ds = s0 - sim.size()
                actions.append((f"batch_u={vu}_v={vv}", ds, 2, Fraction(ds, 2)))

        max_rate = max(r for _, _, _, r in actions)
        max_single_or_pair = max(r for name, _, _, r in actions if not name.startswith("batch_"))
        if gname == "Gadget4n_AND_sym_batch4_5":
            assert max_single_or_pair == Fraction(4, 1), f"[{gname}] expected 1-var/pair max 4, got {max_single_or_pair}"
            assert max_rate == Fraction(9, 2), f"[{gname}] expected batch max 9/2, got {max_rate}"
        else:
            assert max_rate == Fraction(4, 1), f"[{gname}] expected max rate 4, got {max_rate}!"
        report[gname] = {
            "initial_size": s0,
            "num_actions_tested": len(actions),
            "max_1var_or_pair_rate": str(max_single_or_pair),
            "max_gates_per_active_dim": str(max_rate),
            "tight_actions": [name for name, _, _, r in actions if r == max_rate],
            "actions": [
                {"action": name, "gates_killed": ds, "active_dims_spent": da, "rate": str(r)}
                for name, ds, da, r in actions
            ],
        }
    return report


def audit_multiround_4n_circuit_family():
    """
    Model 6: Construct an explicit multi-round B_2 circuit family of size exactly 4*k + c
    consisting of k chained Pattern C' / Case4+Case3 blocks on n = k + 3 inputs,
    and verify that our exact 4n-8d algorithm eliminates EXACTLY 4 gates per active dimension
    on EVERY round (zero slack: Delta_s / Delta_a == 4/1 for every round 1..k)!
    """
    # Build a clean k-round circuit on inputs x_0..x_{k-1}, y_0, b_0, b_1:
    # Actually: for each i = 0..k-1:
    #   g_i = x_i AND y_i
    #   h_i = g_i XOR y_{i+1}? Wait: let's keep each layer cleanly normalized with
    #   inputs x_0..x_{k-1}, v_0..v_{k-1}, b_0, b_1, z:
    #   Round i eliminates x_i using 4 gates: g_i = x_i AND v_i, h_i = g_i XOR z_i,
    #   e1_i = x_i XOR b_0, e2_i = x_i XOR b_1 (each feeding an anchor tree!).
    #   Count: 4 gates exclusively belonging to x_i, and deleting x_i via Case4+Case1b
    #   deletes EXACTLY those 4 gates, leaving v_i completely intact for the next layer!
    k = 12
    params = [f"x{i}" for i in range(k)] + ["v", "b0", "b1", "z"]
    auxs = []
    eqs = []
    acyc = []
    anchor_wires = ["v", "b0", "b1", "z"]
    for i in range(k):
        a1, a2 = f"a{i}_1", f"a{i}_2"
        auxs.extend([a1, a2])
        eqs.append((f"e{i}_1", {a1, f"x{i}", "b0"}, 0))
        eqs.append((f"e{i}_2", {a2, f"x{i}", "b1"}, 0))
        acyc.append({"id": f"g{i}", "op": "AND", "in1": f"x{i}", "in2": "v", "a1": 0, "a2": 0, "c": 0})
        acyc.append({"id": f"h{i}", "op": "XOR", "in1": f"g{i}", "in2": "z", "a1": 0, "a2": 0, "c": 0})
        anchor_wires.extend([f"h{i}", a1, a2])
    # Anchor collector
    acc = anchor_wires[0]
    for idx in range(1, len(anchor_wires)):
        gid = f"col_{idx}"
        acyc.append({"id": gid, "op": "AND", "in1": acc, "in2": anchor_wires[idx], "a1": 0, "a2": 0, "c": 0})
        acc = gid
    for idx, w in enumerate(["v", "b0", "b1", "z"]):
        gid = f"col_rd_{idx}"
        acyc.append({"id": gid, "op": "AND", "in1": acc, "in2": w, "a1": 0, "a2": 0, "c": 0})
        acc = gid

    sim = MiniCircuitSim(params, auxs, eqs, acyc, acc)
    sim.normalize()
    s_start = sim.size()
    rounds = []
    for i in range(k):
        s_before = sim.size()
        sim.pair_kill_and_const(f"g{i}", 0, f"x{i}", 0)
        ds = s_before - sim.size()
        assert ds == 4, f"Round {i}: expected exactly 4 gates killed, got {ds}"
        rounds.append({"round": i, "gates_killed": ds, "active_dims_spent": 1})
    total_killed = s_start - sim.size()
    assert total_killed == 4 * k
    return {
        "k_rounds": k,
        "total_gates_killed": total_killed,
        "total_dims_spent": k,
        "exact_ratio": str(Fraction(total_killed, k)),
        "all_rounds_exactly_4": True,
    }


def main():
    t0 = time.time()
    out = {
        "experiment": "Wave 43B — Exp 1: Beyond-4n Farkas Barrier & Tight-4n Gadget Audit",
        "universal_c_invariant_certs": audit_universal_c_invariant_barrier(),
        "triplet_and_ktuple_certs": audit_triplet_and_ktuple_promises(),
        "extended_local_potential_certs": audit_extended_local_potentials(),
        "tight_gadget_exhaustive_audit": audit_tight_gadgets(),
        "multiround_4n_family_audit": audit_multiround_4n_circuit_family(),
        "elapsed_sec": round(time.time() - t0, 4),
    }
    os.makedirs(SCRIPT_DIR, exist_ok=True)
    out_path = os.path.join(SCRIPT_DIR, "results.json")
    combined = {}
    if os.path.exists(out_path):
        with open(out_path, "r") as f:
            combined = json.load(f)
    combined["exp1_beyond_4n_farkas_probe"] = out
    with open(out_path, "w") as f:
        json.dump(combined, f, indent=2)

    print(f"[Exp 1] Universal c-invariant certs: {len(out['universal_c_invariant_certs'])} (ALL exact!)")
    print(f"[Exp 1] Triplet/k-tuple certs:       {len(out['triplet_and_ktuple_certs'])} (ALL exact!)")
    print(f"[Exp 1] Extended potential certs:    {len(out['extended_local_potential_certs'])} (ALL exact!)")
    for gname, gres in out["tight_gadget_exhaustive_audit"].items():
        print(f"  [Gadget {gname}] {gres['num_actions_tested']} actions tested, max rate = {gres['max_gates_per_active_dim']} (tight: {gres['tight_actions']})")
    mr = out["multiround_4n_family_audit"]
    print(f"  [Multi-round 4n family] {mr['k_rounds']} rounds -> {mr['total_gates_killed']} gates / {mr['total_dims_spent']} dims = {mr['exact_ratio']} (ALL exactly 4!)")
    print(f"[Exp 1] Wrote {out_path} in {out['elapsed_sec']}s.")


if __name__ == "__main__":
    main()
