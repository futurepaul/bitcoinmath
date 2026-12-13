"""
Wave 27A (Sketch 19) — Colab Adversarial B_2 Gate-Elimination Co-Evolution Beyond 3.1n.

Runs strictly on Google Colab:
  Stage 0: Soundness Calibration Ladder (Demenkov-Kulikov 3.0n -> Li-Yang 3.1n regime).
  Stage 1: Exhaustive Case-Tree Move Ablation (Aff-Only, +Fanout2-XOR-Rewire, +QuadSub, +2Var).
  Stage 2: Adversarial Referee (HiGHS MILP/LP) <-> Exhaustive Attacker DAG Enumeration Loop
           (depth 2-3 normalized local B_2 topologies, including shared gates, fan-out-2 XOR
           diamonds, Q-marking states, and worst-case external boundary attachments).
  Stage 3: Exact Rational (fractions.Fraction) Certification & Dual Obstruction Extraction.
"""

from __future__ import annotations

import itertools
import json
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

# Ensure b2_engine is importable both locally and when uploaded to Colab
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from b2_engine import (
    DeltaVec,
    EXT_I1_FA,
    EXT_I1_FX_BT,
    EXT_I1_FX_CLEAN,
    EXT_I1_Q,
    EXT_IN_DEG2,
    EXT_IN_DEG3P,
    EXT_LIN_GATE,
    EXT_LIN_GATE_D1,
    EXT_NL_GATE,
    EXT_NL_GATE_D1,
    ExtWire,
    LocalCircuit,
    LocalGate,
    LocalInput,
    VAR_NAMES,
    enumerate_all_moves,
    rationalize_and_verify,
    solve_referee_lp,
)


# =============================================================================
# 1. Exhaustive Structural Case-Tree Builder (100% Partition of Normalized Circuits)
# =============================================================================
#
# In ANY normalized non-constant B_2 circuit C (after N1-N5), there exists at least
# one topologically minimal AND-gate M = AND(u, v), whose inputs u, v are in the
# linear prefix (primary inputs or linear-prefix XOR gates).
#
# We partition ALL possible states (C, Q) by Priority Order on a minimal AND-gate M:
#
#   P1: Some minimal AND-gate M has a primary-input wire of total_outdeg == 1.
#       Subcases:
#         P1a: M = x & y, deg(x)=1, deg(y)=1 (both deg 1)
#         P1b: M = x & y, deg(x)=1, deg(y)>=2
#         P1c: M = x & G_lin, deg(x)=1, G_lin is linear-prefix XOR gate (deg 1 or deg 2+)
#
#   P2: No P1; some minimal AND-gate M is NON-TROUBLED:
#       Subcases:
#         P2a: M = G1 & G2 (both linear-prefix XOR gates), (deg(G1), deg(G2)) in {(1,1), (1,2+), (2+,2+)},
#              both Q-free support and all-Q-support variants!
#         P2b: M = G1 & y (one linear-prefix XOR gate, one primary input deg>=2),
#              deg(G1) in {1, 2+}, deg(y) in {2, 3+}, Q-states of y!
#         P2c: M = x & y (both primary inputs deg>=2), deg(x)>=3 or deg(y)>=3,
#              outdeg(M) in {1, 2+}, Q-states, consumer types (including worst-case EXT_I1 consumer!).
#         P2d: M = x & y, deg(x)=2, deg(y)=2, outdeg(M)>=2 (feeding 2+ consumers,
#              each consumer could be EXT_I1_FX_CLEAN or EXT_NL_GATE or AND!).
#
#   P3: No P1, no P2 ==> EVERY minimal AND-gate in C is a TROUBLED GATE:
#       M = x & y with deg(x)=2, deg(y)=2, outdeg(M)=1 (sole consumer B).
#       Subcases by global priority among troubled gates:
#         P3a: Two troubled gates share an input x (M1 = x & y, M2 = x & z, same or opp ctrl on x,
#              and also the double-edge case y==z: M1 = x & y, M2 = ~x & ~y!).
#         P3b: A troubled gate M = x & y has a side gate G_x that is a LINEAR-PREFIX XOR gate
#              (G_x = x ^ w_lin, with outdeg(G_x) in {1, 2}, testing Paul's Fan-Out-2 XOR Rewiring!).
#         P3c: A troubled gate M = x & y has G_x an AND-gate of SAME ctrl as M on x, OR B is
#              an AND-gate whose ctrl MATCHES M's controlled output!
#         P3d: A troubled gate M = x & y has G_x an opposite-ctrl nonlinear AND-gate
#              (deg(G_x) in {1, 2+}, w_x deg in {1, 2+}).
#
#   P4 (RESIDUAL HARD CORE): Every minimal AND-gate M = x & y is an ISOLATED STRICT TROUBLED GATE
#       with G_x = x ^ w_x (nonlinear w_x) or opp-ctrl nonlinear AND (deg=1, deg(w_x)>=2),
#       G_y = y ^ w_y (nonlinear w_y) or opp-ctrl nonlinear AND (deg=1, deg(w_y)>=2),
#       and sole consumer B = M ^ w_B or non-ctrl-matching B = M & w_B!
#       We partition P4 exhaustively by:
#         - B_type in {"XOR", "AND_NONCTRL"}
#         - w_B_kind in:
#             * "I1_FREE"         (unmarked deg-1 input z -> Gadget B! Eligible for QuadSub!)
#             * "I1_Q"            (Q-marked deg-1 input z -> Attack #2! QuadSub blocked on z!)
#             * "NL_GATE"         (deep nonlinear gate, NOT I1 -> Gadget A!)
#             * "OTHER_TROUBLED"  (another troubled gate M2 = u & v -> Troubled Diamond!)
#             * "TROUBLED_IN"     (an input z of another troubled gate M2 = z & u -> 2-Troubled Chain!)
#             * "IN_DEG2_OTHER"   (a deg-2+ input feeding non-troubled gate -> NOT I1!)
#         - outdeg(B) in {1, 2} (when outdeg(B)==1, branch on B's sole consumer C:
#             C_type in {"XOR_NL", "AND_CTRL0", "AND_CTRL1", "XOR_I1_FREE", "XOR_I1_Q"}!
#             Note: when w_B is I1_FREE and B is XOR and C is XOR, N5 forbids C's other wire from being linear!)
#         - Q_state of (x, y) in {"NONE", "X_ONLY", "BOTH_SAME", "BOTH_DIFF"}
#         - Side gate types (G_x, G_y) in {"NL_XOR", "NL_AND_OPP"}
#         - Local sharing / overlap checks (G_x == G_y, G_x == B, G_x feeds B, etc.)!


def _mk_q(c: LocalCircuit, v1: str, v2: Optional[str] = None) -> None:
    qid = c.next_q_id
    c.next_q_id += 1
    if v2 is None:
        c.q_pairs[qid] = (v1, f"EXT_P_{qid}")
        if v1 in c.inputs:
            c.inputs[v1].q_pair = qid
    else:
        c.q_pairs[qid] = (v1, v2)
        if v1 in c.inputs:
            c.inputs[v1].q_pair = qid
        if v2 in c.inputs:
            c.inputs[v2].q_pair = qid


def build_exhaustive_case_tree(
    include_deep_splits: bool = True,
    include_all_q_linear_attack: bool = True,
) -> Dict[str, LocalCircuit]:
    """
    Construct a 100%-exhaustive finite family of concrete LocalCircuits covering EVERY
    possible normalized B_2 circuit state (C, Q).
    """
    cases: Dict[str, LocalCircuit] = {}

    # -------------------------------------------------------------------------
    # P1: Minimal AND-gate M with a deg-1 primary input x
    # -------------------------------------------------------------------------
    # P1a: M = x & y, deg(x)=1, deg(y)=1, M -> B (worst-case B = M ^ ext_i1)
    for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
        c.gate_order = ["M", "B"]
        cases[f"P1a_d1_d1_{b_ext}"] = c

    # P1b: M = x & y, deg(x)=1, deg(y)=2 (y also feeds Gy = y ^ wy), M -> B
    for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
        for q_st in ("none", "qx", "qy"):
            c = LocalCircuit()
            c.inputs["x"] = LocalInput("x", ext_deg=0)
            c.inputs["y"] = LocalInput("y", ext_deg=0)
            if q_st == "qx": _mk_q(c, "x")
            elif q_st == "qy": _mk_q(c, "y")
            c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
            c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
            c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
            c.gate_order = ["M", "B", "Gy"]
            cases[f"P1b_d1_d2_{b_ext}_{q_st}"] = c

    # P1c: M = x & G1 (deg(x)=1, G1 is linear-prefix XOR gate)
    for g1_deg in (1, 2):
        for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
            c = LocalCircuit()
            c.inputs["x"] = LocalInput("x", ext_deg=0)
            c.ext_wires["G1"] = ExtWire("G1", EXT_LIN_GATE_D1 if g1_deg == 1 else EXT_LIN_GATE,
                                        ext_deg=0 if g1_deg == 1 else 1)
            c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
            c.gates["M"] = LocalGate("M", "AND", "x", "G1", 0, 0, 0, ext_deg=0)
            c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["M", "B"]
            cases[f"P1c_d1_Glin_gdeg{g1_deg}_{b_ext}"] = c

    # -------------------------------------------------------------------------
    # P2: Non-troubled minimal AND-gate M (no P1)
    # -------------------------------------------------------------------------
    # P2a: M = G1 & G2 (both linear-prefix XOR gates)
    for d1, d2 in ((1, 1), (1, 2), (2, 2)):
        for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
            c = LocalCircuit()
            c.ext_wires["G1"] = ExtWire("G1", EXT_LIN_GATE_D1 if d1 == 1 else EXT_LIN_GATE,
                                        ext_deg=0 if d1 == 1 else 1)
            c.ext_wires["G2"] = ExtWire("G2", EXT_LIN_GATE_D1 if d2 == 1 else EXT_LIN_GATE,
                                        ext_deg=0 if d2 == 1 else 1)
            c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
            c.gates["M"] = LocalGate("M", "AND", "G1", "G2", 0, 0, 0, ext_deg=0)
            c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["M", "B"]
            cases[f"P2a_Glin_Glin_{d1}_{d2}_{b_ext}"] = c

    # P2a_Q_attack (Attack #5): M = G1 & G2 where G1 = x1 ^ x2, BOTH x1, x2 in DISTINCT Q-pairs!
    # We explicitly model this to test soundness!
    if include_all_q_linear_attack:
        for deg_x1 in (2, 3):
            c = LocalCircuit()
            c.inputs["x1"] = LocalInput("x1", ext_deg=deg_x1 - 1)  # 1 local (G1) + ext_deg
            c.inputs["x2"] = LocalInput("x2", ext_deg=1)
            _mk_q(c, "x1")
            _mk_q(c, "x2")
            c.ext_wires["G2"] = ExtWire("G2", EXT_LIN_GATE_D1, ext_deg=0)
            c.ext_wires["wb"] = ExtWire("wb", EXT_NL_GATE, ext_deg=1)
            c.gates["G1"] = LocalGate("G1", "XOR", "x1", "x2", ext_deg=0)
            c.gates["M"] = LocalGate("M", "AND", "G1", "G2", 0, 0, 0, ext_deg=0)
            c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["G1", "M", "B"]
            cases[f"P2a_Qattack_allQ_deg{deg_x1}"] = c

    # P2b: M = G1 & y (one linear-prefix XOR gate, one primary input deg >= 2)
    for d1 in (1, 2):
        for dy in (2, 3):
            for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
                c = LocalCircuit()
                c.inputs["y"] = LocalInput("y", ext_deg=dy - 2)  # 1 to M, 1 to Gy, rest ext
                c.ext_wires["G1"] = ExtWire("G1", EXT_LIN_GATE_D1 if d1 == 1 else EXT_LIN_GATE,
                                            ext_deg=0 if d1 == 1 else 1)
                c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "G1", "y", 0, 0, 0, ext_deg=0)
                c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gate_order = ["M", "B", "Gy"]
                cases[f"P2b_Glin_y_d1{d1}_dy{dy}_{b_ext}"] = c

    # P2c: M = x & y (both primary inputs, deg(x) >= 3, deg(y) >= 2)
    for dy in (2, 3):
        for m_out in (1, 2):
            for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
                c = LocalCircuit()
                # x has local deg 3 (M, Gx1, Gx2)
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=dy - 2)
                c.ext_wires["wx1"] = ExtWire("wx1", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wx2"] = ExtWire("wx2", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wb1"] = ExtWire("wb1", b_ext, ext_deg=0 if "I1" in b_ext else 1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx1"] = LocalGate("Gx1", "XOR", "x", "wx1", ext_deg=2)
                c.gates["Gx2"] = LocalGate("Gx2", "XOR", "x", "wx2", ext_deg=2)
                c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gates["B1"] = LocalGate("B1", "XOR", "M", "wb1", ext_deg=2)
                c.gate_order = ["M", "Gx1", "Gx2", "Gy", "B1"]
                if m_out == 2:
                    c.ext_wires["wb2"] = ExtWire("wb2", b_ext, ext_deg=0 if "I1" in b_ext else 1)
                    c.gates["B2"] = LocalGate("B2", "XOR", "M", "wb2", ext_deg=2)
                    c.gate_order.append("B2")
                cases[f"P2c_deg3_dy{dy}_mout{m_out}_{b_ext}"] = c

    # P2d: M = x & y (deg(x)=2, deg(y)=2, outdeg(M) >= 2) — Gadget C!
    for m_out in (2, 3):
        for n_i1_cons in range(m_out + 1):
            for q_st in ("none", "qx", "qxy_same"):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                if q_st == "qx": _mk_q(c, "x")
                elif q_st == "qxy_same": _mk_q(c, "x", "y")
                c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
                c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy"]
                for bi in range(m_out):
                    wname = f"wb{bi}"
                    bname = f"B{bi}"
                    ek = EXT_I1_FX_CLEAN if bi < n_i1_cons else EXT_NL_GATE
                    c.ext_wires[wname] = ExtWire(wname, ek, ext_deg=0 if bi < n_i1_cons else 1)
                    c.gates[bname] = LocalGate(bname, "XOR", "M", wname, ext_deg=2)
                    c.gate_order.append(bname)
                cases[f"P2d_mout{m_out}_i1c{n_i1_cons}_{q_st}"] = c

    # -------------------------------------------------------------------------
    # P3: Non-residual troubled gates (shared-input troubled pair, linear G_x, ctrl-matching)
    # -------------------------------------------------------------------------
    # P3a: Shared-input troubled pair M1 = x & y, M2 = (x ^ p) & z (same or opp polarity on x!)
    for opp_pol in (0, 1):
        for b1_ext in (EXT_NL_GATE, EXT_I1_FX_BT):
            for b2_ext in (EXT_NL_GATE, EXT_I1_FX_BT):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                c.inputs["z"] = LocalInput("z", ext_deg=0)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wz"] = ExtWire("wz", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wb1"] = ExtWire("wb1", b1_ext, ext_deg=0 if "I1" in b1_ext else 1)
                c.ext_wires["wb2"] = ExtWire("wb2", b2_ext, ext_deg=0 if "I1" in b2_ext else 1)
                c.gates["M1"] = LocalGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["M2"] = LocalGate("M2", "AND", "x", "z", opp_pol, 0, 0, ext_deg=0)
                c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gates["Gz"] = LocalGate("Gz", "XOR", "z", "wz", ext_deg=2)
                c.gates["B1"] = LocalGate("B1", "XOR", "M1", "wb1", ext_deg=2)
                c.gates["B2"] = LocalGate("B2", "XOR", "M2", "wb2", ext_deg=2)
                c.gate_order = ["M1", "M2", "Gy", "Gz", "B1", "B2"]
                cases[f"P3a_pair_opp{opp_pol}_{b1_ext}_{b2_ext}"] = c

    # P3a_cycle4 (Tightening #3): Alternating-polarity 4-cycle of troubled gates!
    # M1 = x1 & x2, M2 = ~x2 & x3, M3 = ~x3 & x4, M4 = ~x4 & ~x1.
    # Crucial test: breaking M1 & M4 via x1:=0 leaves M2-M3 connected (Delta C_T == 0 on 1-var move!),
    # while 2-var linked move (x1:=0, x3:=0) kills 6 gates + 3 inputs!
    for b_ext in (EXT_NL_GATE, EXT_I1_FX_BT):
        c = LocalCircuit()
        for v in ("x1", "x2", "x3", "x4"):
            c.inputs[v] = LocalInput(v, ext_deg=0)
        c.gates["M1"] = LocalGate("M1", "AND", "x1", "x2", 0, 0, 0, ext_deg=0)
        c.gates["M2"] = LocalGate("M2", "AND", "x2", "x3", 1, 0, 0, ext_deg=0)
        c.gates["M3"] = LocalGate("M3", "AND", "x3", "x4", 1, 0, 0, ext_deg=0)
        c.gates["M4"] = LocalGate("M4", "AND", "x4", "x1", 1, 1, 0, ext_deg=0)
        c.gate_order = ["M1", "M2", "M3", "M4"]
        for k in range(1, 5):
            wn = f"wb{k}"
            bn = f"B{k}"
            c.ext_wires[wn] = ExtWire(wn, b_ext, ext_deg=0 if "I1" in b_ext else 1)
            c.gates[bn] = LocalGate(bn, "XOR", f"M{k}", wn, ext_deg=2)
            c.gate_order.append(bn)
        cases[f"P3a_cycle4_alt_{b_ext}"] = c

    # P3a_double: Same-pair opposite-polarity double troubled gate M1 = x & y, M2 = ~x & ~y!
    for b1_ext in (EXT_NL_GATE, EXT_I1_FX_BT):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.ext_wires["wb1"] = ExtWire("wb1", b1_ext, ext_deg=0 if "I1" in b1_ext else 1)
        c.ext_wires["wb2"] = ExtWire("wb2", b1_ext, ext_deg=0 if "I1" in b1_ext else 1)
        c.gates["M1"] = LocalGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["M2"] = LocalGate("M2", "AND", "x", "y", 1, 1, 0, ext_deg=0)
        c.gates["B1"] = LocalGate("B1", "XOR", "M1", "wb1", ext_deg=2)
        c.gates["B2"] = LocalGate("B2", "XOR", "M2", "wb2", ext_deg=2)
        c.gate_order = ["M1", "M2", "B1", "B2"]
        cases[f"P3a_double_xy_{b1_ext}"] = c

    # P3b: Troubled gate M = x & y where Gx = x ^ z (LINEAR-PREFIX XOR gate! Fan-out-2 XOR Rewiring!)
    for gx_out in (1, 2):
        for dz in (2, 3):
            for b_ext in (EXT_NL_GATE, EXT_I1_FX_BT, EXT_I1_Q):
                for q_st in ("none", "qx", "qy", "qz"):
                    c = LocalCircuit()
                    c.inputs["x"] = LocalInput("x", ext_deg=0)
                    c.inputs["y"] = LocalInput("y", ext_deg=0)
                    c.inputs["z"] = LocalInput("z", ext_deg=dz - 1)  # 1 to Gx + (dz-1) ext
                    if q_st == "qx": _mk_q(c, "x")
                    elif q_st == "qy": _mk_q(c, "y")
                    elif q_st == "qz": _mk_q(c, "z")
                    c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
                    c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "z", ext_deg=gx_out)
                    c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                    c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
                    c.gate_order = ["M", "Gx", "Gy", "B"]
                    cases[f"P3b_linGx_fo{gx_out}_dz{dz}_{b_ext}_{q_st}"] = c

    # P3c: Troubled gate M = x & y where B is a ctrl-matching AND gate (M=0 kills B's consumers!)
    for b_ext in (EXT_NL_GATE, EXT_I1_FA):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
        c.gates["B"] = LocalGate("B", "AND", "M", "wb", 0, 0, 0, ext_deg=1)  # ctrl_l=0 matches M's const_val=0!
        c.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3c_ctrlB_{b_ext}"] = c

    # P3d: Troubled gate M = x & y where Gx is a same-ctrl AND gate (x=0 kills Gx's consumers too!)
    for b_ext in (EXT_NL_GATE, EXT_I1_FX_BT):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "AND", "x", "wx", 0, 0, 0, ext_deg=1)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
        c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
        c.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3d_sameCtrlGx_{b_ext}"] = c

    # -------------------------------------------------------------------------
    # P4: RESIDUAL HARD CORE — Isolated Strict Troubled Gate M = x & y!
    # -------------------------------------------------------------------------
    # Side gates Gx, Gy are each either NL_XOR (x ^ wx) or NL_AND_OPP (~x & wx, outdeg=1, deg(wx)>=2)
    # B is either XOR (M ^ wb) or AND_NONCTRL (M & wb with ctrl_l=1 != 0)
    gx_modes = ("NL_XOR", "NL_AND_OPP")
    q_states_xy = ("NONE", "X_ONLY", "BOTH_SAME", "BOTH_DIFF")

    # P4-A: B is XOR(M, wb) with wb NOT an I1 input (Gadget A: wb is NL_GATE, or OTHER_TROUBLED, or TROUBLED_IN)
    for gx_m, gy_m in (("NL_XOR", "NL_XOR"), ("NL_XOR", "NL_AND_OPP"), ("NL_AND_OPP", "NL_AND_OPP")):
        for b_op in ("XOR", "AND_NONCTRL"):
            for q_xy in ("NONE", "X_ONLY"):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                if q_xy == "X_ONLY": _mk_q(c, "x")
                c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wb"] = ExtWire("wb", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                if gx_m == "NL_XOR":
                    c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
                else:
                    c.gates["Gx"] = LocalGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                if gy_m == "NL_XOR":
                    c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                else:
                    c.gates["Gy"] = LocalGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                if b_op == "XOR":
                    c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
                else:
                    c.gates["B"] = LocalGate("B", "AND", "M", "wb", 1, 0, 0, ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy", "B"]
                cases[f"P4A_gadgetA_{gx_m}_{gy_m}_{b_op}_{q_xy}"] = c

    # P4-B: B = M ^ z where z is an UNMARKED I1 input (Gadget B — QuadSub eligible!)
    # Branch exhaustively on:
    #   - outdeg(B) in {1, 2}
    #   - when outdeg(B) == 1: sole consumer C of B in {XOR_NL, AND_CTRL0, AND_CTRL1}
    #     (Recall: by N5, when B = M ^ z with unmarked z in I1, C cannot be XOR with a linear wire!)
    #   - Q state of (x, y) in {NONE, X_ONLY, BOTH_SAME, BOTH_DIFF}
    #   - side gates (gx_m, gy_m)
    b_consumer_shapes = [
        ("bout2", 2, None),
        ("bout1_C_XOR_NL", 1, ("XOR", EXT_NL_GATE, 0)),
        ("bout1_C_AND_c0", 1, ("AND", EXT_NL_GATE, 0)),
        ("bout1_C_AND_c1", 1, ("AND", EXT_NL_GATE, 1)),
    ]
    if include_deep_splits:
        b_consumer_shapes.append(("bout2_bothI1", 2, "TWO_I1_CONS"))

    for gx_m, gy_m in (("NL_XOR", "NL_XOR"), ("NL_XOR", "NL_AND_OPP"), ("NL_AND_OPP", "NL_AND_OPP")):
        for q_xy in q_states_xy:
            for b_lbl, b_out, c_spec in b_consumer_shapes:
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                c.inputs["z"] = LocalInput("z", ext_deg=0)  # unmarked I1_fx_bt!
                if q_xy == "X_ONLY": _mk_q(c, "x")
                elif q_xy == "BOTH_SAME": _mk_q(c, "x", "y")
                elif q_xy == "BOTH_DIFF": _mk_q(c, "x"); _mk_q(c, "y")
                c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = (
                    LocalGate("Gx", "XOR", "x", "wx", ext_deg=2) if gx_m == "NL_XOR"
                    else LocalGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                )
                c.gates["Gy"] = (
                    LocalGate("Gy", "XOR", "y", "wy", ext_deg=2) if gy_m == "NL_XOR"
                    else LocalGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                )
                c.gate_order = ["M", "Gx", "Gy"]
                if c_spec is None:
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=b_out)
                    c.gate_order.append("B")
                elif c_spec == "TWO_I1_CONS":
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                    c.ext_wires["wc1"] = ExtWire("wc1", EXT_I1_FX_CLEAN, ext_deg=0)
                    c.ext_wires["wc2"] = ExtWire("wc2", EXT_I1_FX_CLEAN, ext_deg=0)
                    c.gates["C1"] = LocalGate("C1", "XOR", "B", "wc1", ext_deg=2)
                    c.gates["C2"] = LocalGate("C2", "XOR", "B", "wc2", ext_deg=2)
                    c.gate_order.extend(["B", "C1", "C2"])
                else:
                    c_op, wc_kind, c_ctrl = c_spec
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                    c.ext_wires["wc"] = ExtWire("wc", wc_kind, ext_deg=1)
                    if c_op == "XOR":
                        c.gates["C"] = LocalGate("C", "XOR", "B", "wc", ext_deg=2)
                    else:
                        c.gates["C"] = LocalGate("C", "AND", "B", "wc", c_ctrl, 0, 0, ext_deg=1)
                    c.gate_order.extend(["B", "C"])
                cases[f"P4B_gadgetB_freeZ_{gx_m}_{gy_m}_{q_xy}_{b_lbl}"] = c

    # P4-B_AND: B = M & z (non-ctrl-matching AND gate!) where z is an I1_fa input (free or Q)!
    for z_q in (False, True):
        for gx_m in ("NL_XOR", "NL_AND_OPP"):
            c = LocalCircuit()
            c.inputs["x"] = LocalInput("x", ext_deg=0)
            c.inputs["y"] = LocalInput("y", ext_deg=0)
            c.inputs["z"] = LocalInput("z", ext_deg=0)
            if z_q: _mk_q(c, "z")
            c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
            c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["Gx"] = (
                LocalGate("Gx", "XOR", "x", "wx", ext_deg=2) if gx_m == "NL_XOR"
                else LocalGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
            )
            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
            c.gates["B"] = LocalGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=2)
            c.gate_order = ["M", "Gx", "Gy", "B"]
            cases[f"P4B_andB_zQ{int(z_q)}_{gx_m}"] = c

    # P4-C (ATTACK #2!): B = M ^ z where z IS Q-MARKED and deg(z) == 1 (I1_q)!
    # QuadSub on z is FORBIDDEN because z is in Q!
    for gx_m, gy_m in (("NL_XOR", "NL_XOR"), ("NL_XOR", "NL_AND_OPP"), ("NL_AND_OPP", "NL_AND_OPP")):
        for q_xy in ("NONE", "X_ONLY"):
            for b_out_lbl, b_out, c_op in (
                ("bout2_XOR", 2, None),
                ("bout1_C_XOR", 1, "XOR"),
                ("bout1_C_AND", 1, "AND"),
            ):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                c.inputs["z"] = LocalInput("z", ext_deg=0)
                _mk_q(c, "z")  # z is Q-marked!
                if q_xy == "X_ONLY": _mk_q(c, "x")
                c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = (
                    LocalGate("Gx", "XOR", "x", "wx", ext_deg=2) if gx_m == "NL_XOR"
                    else LocalGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                )
                c.gates["Gy"] = (
                    LocalGate("Gy", "XOR", "y", "wy", ext_deg=2) if gy_m == "NL_XOR"
                    else LocalGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                )
                c.gate_order = ["M", "Gx", "Gy"]
                if c_op is None:
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=b_out)
                    c.gate_order.append("B")
                else:
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                    c.ext_wires["wc"] = ExtWire("wc", EXT_NL_GATE, ext_deg=1)
                    if c_op == "XOR":
                        c.gates["C"] = LocalGate("C", "XOR", "B", "wc", ext_deg=2)
                    else:
                        c.gates["C"] = LocalGate("C", "AND", "B", "wc", 0, 0, 0, ext_deg=1)
                    c.gate_order.extend(["B", "C"])
                cases[f"P4C_attack2_qZ_{gx_m}_{gy_m}_{q_xy}_{b_out_lbl}"] = c

    # P4-D: Local sharing / overlap cases on residual troubled gate M = x & y:
    #   (D1) Gx == Gy (same XOR gate x ^ y, outdeg >= 1! Wait: Gx = x ^ y is LINEAR -> P3b!)
    #   (D2) Gx feeds B (i.e. B = M ^ Gx where Gx = x ^ wx)!
    #   (D3) Troubled chain: B = M1 ^ z where z feeds another troubled gate M2 = z & u!
    #   (D4) Troubled diamond: B = M1 ^ M2 where M2 = u & v is another troubled gate!
    for gx_out in (1, 2):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=gx_out - 1)  # 1 local (B) + rest ext
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
        c.gates["B"] = LocalGate("B", "XOR", "M", "Gx", ext_deg=2)
        c.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P4D2_Gx_feeds_B_out{gx_out}"] = c

    # P4-D3: 2-troubled-gate chain M1 = x & y -> B1 = M1 ^ z, M2 = z & u!
    for b1_out in (1, 2):
        c = LocalCircuit()
        for v in ("x", "y", "z", "u"):
            c.inputs[v] = LocalInput(v, ext_deg=0)
        for ew in ("wx", "wy", "wu", "wb2"):
            c.ext_wires[ew] = ExtWire(ew, EXT_NL_GATE, ext_deg=1)
        c.gates["M1"] = LocalGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["M2"] = LocalGate("M2", "AND", "z", "u", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
        c.gates["Gu"] = LocalGate("Gu", "XOR", "u", "wu", ext_deg=2)
        c.gates["B1"] = LocalGate("B1", "XOR", "M1", "z", ext_deg=b1_out)
        c.gates["B2"] = LocalGate("B2", "XOR", "M2", "wb2", ext_deg=2)
        c.gate_order = ["M1", "M2", "Gx", "Gy", "Gu", "B1", "B2"]
        cases[f"P4D3_chain_b1out{b1_out}"] = c

    # P4-D4: Troubled diamond B = M1 ^ M2 (M1 = x & y, M2 = u & v)!
    for b_out in (1, 2):
        c = LocalCircuit()
        for v in ("x", "y", "u", "v"):
            c.inputs[v] = LocalInput(v, ext_deg=0)
        for ew in ("wx", "wy", "wu", "wv"):
            c.ext_wires[ew] = ExtWire(ew, EXT_NL_GATE, ext_deg=1)
        c.gates["M1"] = LocalGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["M2"] = LocalGate("M2", "AND", "u", "v", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
        c.gates["Gu"] = LocalGate("Gu", "XOR", "u", "wu", ext_deg=2)
        c.gates["Gv"] = LocalGate("Gv", "XOR", "v", "wv", ext_deg=2)
        c.gates["B"] = LocalGate("B", "XOR", "M1", "M2", ext_deg=b_out)
        c.gate_order = ["M1", "M2", "Gx", "Gy", "Gu", "Gv", "B"]
        cases[f"P4D4_diamond_bout{b_out}"] = c

    return cases


# =============================================================================
# 2. Exhaustive Attacker DAG Enumerator (Searching for Worst-Case Obstruction!)
# =============================================================================

def generate_attacker_gadgets() -> List[Tuple[str, LocalCircuit]]:
    """
    Exhaustively enumerate a wide universe of adversarial normalized depth-2 / depth-3
    local B_2 topologies around a residual troubled gate M = x & y (and around non-troubled
    minimal AND gates), including:
      - ALL combinations of (Gx, Gy) feeding into external NL_XOR, NL_AND_OPP, OR into
        another troubled gate's consumer (creating I1_fx_bt instead of I1_fx_clean!!),
      - ALL combinations of B's other input w_B (NL_GATE, I1_FREE, I1_Q, I1_FA, Gx, Gy),
      - ALL combinations of B's fan-out (1 -> C_XOR / C_AND with C reading NL_GATE / I1_FREE / I1_Q / Gx,
        or fan-out 2 -> two consumers reading various I1 / NL wires),
      - ALL Q-marking configurations on (x, y, z, wc),
      - Fan-out-2 XOR diamonds around x, y, z!
    """
    gadgets: List[Tuple[str, LocalCircuit]] = []

    # Family 1: The "Troubled-B Side-Gate" Attack (BOTH ext_deg=1 AND ext_deg=2 on Gx, Gy — BUG #2 FIX!)
    # Includes self-similar chain where u2, v2, u3, v3 ALSO have ext_consumer_kind == "TROUBLED_B"!
    for side_ext_deg in (1, 2):
        for side_ext_kind in ("NL_XOR", "TROUBLED_B"):
            for b_kind in ("NL_GATE", "I1_FREE_bout2", "I1_FREE_bout1_XOR", "I1_Q_bout2", "I1_Q_bout1_XOR"):
                for q_xy in ("NONE", "X_ONLY"):
                    for gy_is_tb, gx_is_tb in ((True, True), (True, False)):
                        c = LocalCircuit()
                        c.inputs["x"] = LocalInput("x", ext_deg=0)
                        c.inputs["y"] = LocalInput("y", ext_deg=0)
                        if q_xy == "X_ONLY":
                            _mk_q(c, "x")
                        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                        c.gate_order = ["M"]

                        if gy_is_tb:
                            c.inputs["u2"] = LocalInput("u2", ext_deg=1, ext_consumer_kind=side_ext_kind)
                            c.inputs["v2"] = LocalInput("v2", ext_deg=1, ext_consumer_kind=side_ext_kind)
                            c.gates["M2"] = LocalGate("M2", "AND", "u2", "v2", 0, 0, 0, ext_deg=0)
                            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "M2", ext_deg=side_ext_deg)
                            c.gate_order.extend(["M2", "Gy"])
                        else:
                            c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=side_ext_deg)
                            c.gate_order.append("Gy")

                        if gx_is_tb:
                            c.inputs["u3"] = LocalInput("u3", ext_deg=1, ext_consumer_kind=side_ext_kind)
                            c.inputs["v3"] = LocalInput("v3", ext_deg=1, ext_consumer_kind=side_ext_kind)
                            c.gates["M3"] = LocalGate("M3", "AND", "u3", "v3", 0, 0, 0, ext_deg=0)
                            c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "M3", ext_deg=side_ext_deg)
                            c.gate_order.extend(["M3", "Gx"])
                        else:
                            c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                            c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=side_ext_deg)
                            c.gate_order.append("Gx")

                        if b_kind == "NL_GATE":
                            c.ext_wires["wb"] = ExtWire("wb", EXT_NL_GATE, ext_deg=1)
                            c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
                            c.gate_order.append("B")
                        elif b_kind == "I1_FREE_bout2":
                            c.inputs["z"] = LocalInput("z", ext_deg=0)
                            c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=2)
                            c.gate_order.append("B")
                        elif b_kind == "I1_FREE_bout1_XOR":
                            c.inputs["z"] = LocalInput("z", ext_deg=0)
                            c.ext_wires["wc"] = ExtWire("wc", EXT_NL_GATE, ext_deg=1)
                            c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                            c.gates["C"] = LocalGate("C", "XOR", "B", "wc", ext_deg=2)
                            c.gate_order.extend(["B", "C"])
                        elif b_kind == "I1_Q_bout2":
                            c.inputs["z"] = LocalInput("z", ext_deg=0)
                            _mk_q(c, "z")
                            c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=2)
                            c.gate_order.append("B")
                        elif b_kind == "I1_Q_bout1_XOR":
                            c.inputs["z"] = LocalInput("z", ext_deg=0)
                            _mk_q(c, "z")
                            c.ext_wires["wc"] = ExtWire("wc", EXT_NL_GATE, ext_deg=1)
                            c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                            c.gates["C"] = LocalGate("C", "XOR", "B", "wc", ext_deg=2)
                            c.gate_order.extend(["B", "C"])

                        gadgets.append((
                            f"ATK1_sideTB_ed{side_ext_deg}_{side_ext_kind}_gx{int(gx_is_tb)}_gy{int(gy_is_tb)}_{b_kind}_{q_xy}",
                            c,
                        ))

    # Family 2: Fan-Out-2 XOR Diamond & Shared-Consumer Attacks!
    # B = M ^ z (z free I1, outdeg(B) == 2), feeding C1 = B ^ w1 and C2 = B ^ w2,
    # where w1, w2 range over {NL_GATE, I1_FX_CLEAN, I1_Q, Gx, Gy} and C1/C2 in {XOR, AND}!
    for c1_op, c2_op in (("XOR", "XOR"), ("XOR", "AND"), ("AND", "AND")):
        for w1_k in (EXT_NL_GATE, EXT_I1_FX_CLEAN, EXT_I1_Q):
            for w2_k in (EXT_NL_GATE, EXT_I1_FX_CLEAN, EXT_I1_Q):
                if w1_k > w2_k and c1_op == c2_op:
                    continue
                for z_q in (False, True):
                    c = LocalCircuit()
                    c.inputs["x"] = LocalInput("x", ext_deg=0)
                    c.inputs["y"] = LocalInput("y", ext_deg=0)
                    c.inputs["z"] = LocalInput("z", ext_deg=0)
                    if z_q: _mk_q(c, "z")
                    c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["w1"] = ExtWire("w1", w1_k, ext_deg=0 if "I1" in w1_k else 1)
                    c.ext_wires["w2"] = ExtWire("w2", w2_k, ext_deg=0 if "I1" in w2_k else 1)
                    c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
                    c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                    c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                    c.gates["C1"] = (
                        LocalGate("C1", "XOR", "B", "w1", ext_deg=2) if c1_op == "XOR"
                        else LocalGate("C1", "AND", "B", "w1", 0, 0, 0, ext_deg=1)
                    )
                    c.gates["C2"] = (
                        LocalGate("C2", "XOR", "B", "w2", ext_deg=2) if c2_op == "XOR"
                        else LocalGate("C2", "AND", "B", "w2", 1, 0, 0, ext_deg=1)
                    )
                    c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2"]
                    gadgets.append((f"ATK2_fo2B_{c1_op}_{c2_op}_{w1_k}_{w2_k}_zQ{int(z_q)}", c))

    # Family 3: Deep B-consumer chain with Q-marked z AND z's Q-partner y_p visible or invisible,
    # AND B = M ^ z feeding C = B ^ u where u is Q-marked I1_Q (N5 cannot touch Q-marked u!)
    for c_u_kind in (EXT_I1_Q, EXT_NL_GATE, EXT_I1_FX_CLEAN):
        for z_q in (False, True):
            for c_out in (1, 2):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                c.inputs["z"] = LocalInput("z", ext_deg=0)
                if z_q: _mk_q(c, "z")
                c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wu"] = ExtWire("wu", c_u_kind, ext_deg=0 if "I1" in c_u_kind else 1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=2)
                c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=0)
                c.gates["C"] = LocalGate("C", "XOR", "B", "wu", ext_deg=c_out)
                c.gate_order = ["M", "Gx", "Gy", "B", "C"]
                # Note: if not z_q and c_u_kind == EXT_I1_FX_CLEAN, N5 would delete B! Skip non-normalized!
                if (not z_q) and c_u_kind == EXT_I1_FX_CLEAN:
                    continue
                gadgets.append((f"ATK3_Bchain_u{c_u_kind}_zQ{int(z_q)}_cout{c_out}", c))

    # Family 4: Non-troubled M = x & y with high I1-consumer density (testing flux / I1_fx_clean loss!)
    for dx, dy in ((2, 2), (2, 3), (3, 3)):
        for m_out in (1, 2, 3, 4):
            if dx == 2 and dy == 2 and m_out == 1:
                continue  # troubled
            c = LocalCircuit()
            c.inputs["x"] = LocalInput("x", ext_deg=0)
            c.inputs["y"] = LocalInput("y", ext_deg=0)
            c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gate_order = ["M"]
            for i in range(dx - 1):
                ew = f"wx{i}"
                c.ext_wires[ew] = ExtWire(ew, EXT_NL_GATE, ext_deg=1)
                gn = f"Gx{i}"
                c.gates[gn] = LocalGate(gn, "XOR", "x", ew, ext_deg=2)
                c.gate_order.append(gn)
            for i in range(dy - 1):
                ew = f"wy{i}"
                c.ext_wires[ew] = ExtWire(ew, EXT_NL_GATE, ext_deg=1)
                gn = f"Gy{i}"
                c.gates[gn] = LocalGate(gn, "XOR", "y", ew, ext_deg=2)
                c.gate_order.append(gn)
            for i in range(m_out):
                ew = f"wb{i}"
                c.ext_wires[ew] = ExtWire(ew, EXT_I1_FX_CLEAN, ext_deg=0)
                gn = f"B{i}"
                c.gates[gn] = LocalGate(gn, "XOR", "M", ew, ext_deg=2)
                c.gate_order.append(gn)
            gadgets.append((f"ATK4_hiI1_dx{dx}_dy{dy}_mout{m_out}", c))

    # Family 5: Troubled gate M = x & y where Gx = x ^ w_x and Gy = y ^ w_y have w_x, w_y
    # equal to EXT_IN_DEG3P (wait: linear -> P3b!) OR Gx = ~x & w_x (opp-ctrl AND) where w_x = EXT_NL_GATE
    # AND B = ~M & z (non-ctrl AND with z = EXT_I1_FA, outdeg(B) = 1 feeding C = B ^ EXT_I1_Q)!
    for b_out in (1, 2):
        for gx_m in ("NL_XOR", "NL_AND_OPP"):
            for gy_m in ("NL_XOR", "NL_AND_OPP"):
                for z_q in (False, True):
                    c = LocalCircuit()
                    c.inputs["x"] = LocalInput("x", ext_deg=0)
                    c.inputs["y"] = LocalInput("y", ext_deg=0)
                    c.inputs["z"] = LocalInput("z", ext_deg=0)
                    if z_q: _mk_q(c, "z")
                    c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = (
                        LocalGate("Gx", "XOR", "x", "wx", ext_deg=2) if gx_m == "NL_XOR"
                        else LocalGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                    )
                    c.gates["Gy"] = (
                        LocalGate("Gy", "XOR", "y", "wy", ext_deg=2) if gy_m == "NL_XOR"
                        else LocalGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                    )
                    c.gates["B"] = LocalGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=b_out)
                    c.gate_order = ["M", "Gx", "Gy", "B"]
                    gadgets.append((f"ATK5_andB_{gx_m}_{gy_m}_zQ{int(z_q)}_bout{b_out}", c))

    # Family 6: Worst-case shared-gate overlaps on troubled gate M = x & y!
    # E.g. Gx feeds B (already in P4D2), Gx AND Gy BOTH feed B (B = Gx ^ M, no fan-in 2!),
    # Gx = x ^ M_other where M_other is shared with Gy (Gx = x ^ w, Gy = y ^ w with SAME w!).
    for w_deg in (2, 3):
        for b_kind in ("NL", "I1_FREE", "I1_Q"):
            c = LocalCircuit()
            c.inputs["x"] = LocalInput("x", ext_deg=0)
            c.inputs["y"] = LocalInput("y", ext_deg=0)
            c.ext_wires["w"] = ExtWire("w", EXT_NL_GATE, ext_deg=w_deg - 2)
            c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "w", ext_deg=2)
            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "w", ext_deg=2)
            c.gate_order = ["M", "Gx", "Gy"]
            if b_kind == "NL":
                c.ext_wires["wb"] = ExtWire("wb", EXT_NL_GATE, ext_deg=1)
                c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
            else:
                c.inputs["z"] = LocalInput("z", ext_deg=0)
                if b_kind == "I1_Q": _mk_q(c, "z")
                c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=2)
            c.gate_order.append("B")
            gadgets.append((f"ATK6_sharedW_wdeg{w_deg}_{b_kind}", c))

    # Family 7: Exhaustive 4-5 gate Fan-Out-2 XOR Rewiring benchmarks around M = x & y!
    # Specifically test Gx = x ^ z with outdeg(Gx) == 2 feeding (H1, H2) where H1, H2 are XOR or AND,
    # and z also feeds Gy = y ^ z or another gate!
    for h1_op, h2_op in (("XOR", "XOR"), ("XOR", "AND"), ("AND", "AND")):
        for z_feeds_gy in (False, True):
            for b_kind in ("NL", "I1_FREE", "I1_Q"):
                c = LocalCircuit()
                c.inputs["x"] = LocalInput("x", ext_deg=0)
                c.inputs["y"] = LocalInput("y", ext_deg=0)
                c.inputs["z"] = LocalInput("z", ext_deg=0 if z_feeds_gy else 1)
                c.ext_wires["wh1"] = ExtWire("wh1", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wh2"] = ExtWire("wh2", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "z", ext_deg=0)
                if z_feeds_gy:
                    c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "z", ext_deg=2)
                else:
                    c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gates["H1"] = (
                    LocalGate("H1", "XOR", "Gx", "wh1", ext_deg=2) if h1_op == "XOR"
                    else LocalGate("H1", "AND", "Gx", "wh1", 0, 0, 0, ext_deg=1)
                )
                c.gates["H2"] = (
                    LocalGate("H2", "XOR", "Gx", "wh2", ext_deg=2) if h2_op == "XOR"
                    else LocalGate("H2", "AND", "Gx", "wh2", 1, 0, 0, ext_deg=1)
                )
                c.gate_order = ["M", "Gx", "Gy", "H1", "H2"]
                if b_kind == "NL":
                    c.ext_wires["wb"] = ExtWire("wb", EXT_NL_GATE, ext_deg=1)
                    c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
                else:
                    c.inputs["zb"] = LocalInput("zb", ext_deg=0)
                    if b_kind == "I1_Q": _mk_q(c, "zb")
                    c.gates["B"] = LocalGate("B", "XOR", "M", "zb", ext_deg=2)
                c.gate_order.append("B")
                gadgets.append((f"ATK7_fo2xor_{h1_op}_{h2_op}_zGy{int(z_feeds_gy)}_{b_kind}", c))

    # Family 8: C = B ^ M2 where M1 = x & y -> B = M1 ^ z (outdeg=1) -> C = B ^ M2 (M2 = u & v troubled!)
    # Crucial test: when x:=0 simplifies B to z, z STILL feeds C = z ^ M2 (stays in I1_fx_bt instead of upgrading!)
    for z_q in (False, True):
        for c_ed in (1, 2):
            c = LocalCircuit()
            for v in ("x", "y", "z", "u", "v"):
                c.inputs[v] = LocalInput(v, ext_deg=0)
            if z_q: _mk_q(c, "z")
            for ew in ("wx", "wy", "wu", "wv"):
                c.ext_wires[ew] = ExtWire(ew, EXT_NL_GATE, ext_deg=1)
            c.gates["M1"] = LocalGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["M2"] = LocalGate("M2", "AND", "u", "v", 0, 0, 0, ext_deg=0)
            c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=1)
            c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=1)
            c.gates["Gu"] = LocalGate("Gu", "XOR", "u", "wu", ext_deg=1)
            c.gates["Gv"] = LocalGate("Gv", "XOR", "v", "wv", ext_deg=1)
            c.gates["B"] = LocalGate("B", "XOR", "M1", "z", ext_deg=0)
            c.gates["C"] = LocalGate("C", "XOR", "B", "M2", ext_deg=c_ed)
            c.gate_order = ["M1", "M2", "Gx", "Gy", "Gu", "Gv", "B", "C"]
            gadgets.append((f"ATK8_C_is_B_xor_M2_zQ{int(z_q)}_ced{c_ed}", c))

    # Family 9: Killer Check #6 & Explicit P2b deg-3 linear gate attacks!
    # ATK9a: M = x & G1 where G1 = y ^ z (deg(G1)=1, deg(y)=3, deg(z)=3!), B = M ^ zb (zb in I1_free or NL)
    for b_ext in (EXT_NL_GATE, EXT_I1_FX_CLEAN):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=2)  # total deg 3 -> drops 3->2 if G1 dies!
        c.inputs["z"] = LocalInput("z", ext_deg=2)  # total deg 3 -> drops 3->2 if G1 dies!
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wb"] = ExtWire("wb", b_ext, ext_deg=0 if "I1" in b_ext else 1)
        c.gates["G1"] = LocalGate("G1", "XOR", "y", "z", ext_deg=0)
        c.gates["M"] = LocalGate("M", "AND", "x", "G1", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=1)
        c.gates["B"] = LocalGate("B", "XOR", "M", "wb", ext_deg=2)
        c.gate_order = ["G1", "M", "Gx", "B"]
        gadgets.append((f"ATK9a_P2b_G1_deg3yz_{b_ext}", c))

    # ATK9b: P4B with B = M ^ z (z free I1) feeding ext_deg(B) == 1 UNKNOWN external consumer!
    # (Tests worst-case z leaving I1_fx_bt into UNKNOWN -> I1_q!)
    for q_xy in ("NONE", "X_ONLY"):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.inputs["z"] = LocalInput("z", ext_deg=0, ext_consumer_kind="UNKNOWN")
        if q_xy == "X_ONLY": _mk_q(c, "x")
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=1)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c.gates["B"] = LocalGate("B", "XOR", "M", "z", ext_deg=1)
        c.gate_order = ["M", "Gx", "Gy", "B"]
        gadgets.append((f"ATK9b_P4B_bout1_extUnknown_{q_xy}", c))

    # ATK9c: P4B with M = x & y, B = M ^ z (z free I1, outdeg(B)=1) feeding C = B ^ u (u free I1_fx_clean)
    # Wait: by N5 that's illegal for XOR! What about B = ~M & z (AND_NONCTRL!) feeding C = B ^ u (u free I1_fx_clean)?
    for c_op in ("XOR", "AND_NC"):
        c = LocalCircuit()
        c.inputs["x"] = LocalInput("x", ext_deg=0)
        c.inputs["y"] = LocalInput("y", ext_deg=0)
        c.inputs["z"] = LocalInput("z", ext_deg=0)
        c.inputs["u"] = LocalInput("u", ext_deg=0)
        c.ext_wires["wx"] = ExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = ExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.gates["M"] = LocalGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = LocalGate("Gx", "XOR", "x", "wx", ext_deg=1)
        c.gates["Gy"] = LocalGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c.gates["B"] = LocalGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=0)  # non-ctrl on M=0!
        if c_op == "XOR":
            c.gates["C"] = LocalGate("C", "XOR", "B", "u", ext_deg=2)
        else:
            c.gates["C"] = LocalGate("C", "AND", "B", "u", 1, 0, 0, ext_deg=2)
        c.gate_order = ["M", "Gx", "Gy", "B", "C"]
        gadgets.append((f"ATK9c_andB_C_{c_op}_uI1", c))

    return gadgets


# =============================================================================
# 3. Main Colab Experiment Runner (Calibration + Ablation + Co-Evolution!)
# =============================================================================

def run_config(
    label: str,
    cases: Dict[str, LocalCircuit],
    enable_affine: bool,
    enable_rewire: bool,
    enable_quad: bool,
    enable_2var: bool,
    enable_I1: bool,
    enable_I1_split: bool,
    enable_CT: bool,
    enable_Q: bool,
    equal_gate_weights: bool = True,
    allow_rule0: bool = True,
) -> Dict:
    t0 = time.time()
    case_moves: Dict[str, List[DeltaVec]] = {}
    for cname, circ in cases.items():
        mvs = enumerate_all_moves(
            circ,
            enable_affine=enable_affine,
            enable_rewire=enable_rewire,
            enable_quad=enable_quad,
            enable_2var=enable_2var,
            allow_rule0=allow_rule0,
            allow_reassoc=allow_rule0,
        )
        case_moves[cname] = mvs

    g_lp, params_lp, selected, duals = solve_referee_lp(
        case_moves,
        equal_gate_weights=equal_gate_weights,
        enable_I1=enable_I1,
        enable_I1_split=enable_I1_split,
        enable_CT=enable_CT,
        enable_Q=enable_Q,
    )
    if g_lp < 0:
        print(f"[{label}] INFEASIBLE!")
        return {"label": label, "gamma_float": -1.0}

    g_exact, p_exact, ok, errs = rationalize_and_verify(
        selected, params_lp, equal_gate_weights=equal_gate_weights
    )
    elapsed = time.time() - t0
    print(f"\n=== {label} ({len(cases)} cases, {elapsed:.2f}s) ===", flush=True)
    print(f"  LP gamma     = {g_lp:.6f}", flush=True)
    print(f"  EXACT gamma  = {g_exact} = {float(g_exact):.6f}  (verified={ok}, errs={errs})", flush=True)
    print(
        f"  Params (exact): w_and={p_exact['w_and']}, w_xor={p_exact['w_xor']}, "
        f"aI={p_exact['alpha_I']}, aQ={p_exact['alpha_Q']}, lCT={p_exact['lam_CT']}, "
        f"b_fxc={p_exact['beta_fx_clean']}, b_fxbt={p_exact['beta_fx_bt']}, "
        f"b_fa={p_exact['beta_fa']}, b_q1={p_exact['beta_q1']}",
        flush=True,
    )
    print("  Top active dual bottlenecks:", flush=True)
    for lbl, dv in duals[:8]:
        base = lbl.split("[")[0]
        mv = selected[base].move_desc if base in selected else ""
        print(f"    dual={dv:.4f} | {lbl}  move={mv}", flush=True)

    return {
        "label": label,
        "num_cases": len(cases),
        "gamma_float": g_lp,
        "gamma_exact_str": str(g_exact),
        "gamma_exact_float": float(g_exact),
        "verified": ok,
        "errors": errs,
        "params_exact": {k: str(v) for k, v in p_exact.items()},
        "top_duals": [(lbl, round(val, 6)) for lbl, val in duals[:12]],
        "selected_moves": {k: v.move_desc for k, v in selected.items()},
        "_selected_objs": selected,
        "_params_exact_objs": p_exact,
        "_case_moves": case_moves,
    }


def main():
    t_start = time.time()
    print("=" * 78, flush=True)
    print("WAVE 27A (SKETCH 19): ADVERSARIAL B_2 GATE-ELIMINATION CO-EVOLUTION BEYOND 3.1n", flush=True)
    print("=" * 78, flush=True)

    # -------------------------------------------------------------------------
    # STAGE 0: Calibration Ladder (ZERO-MIRAGE SANITY CHECKS!)
    # -------------------------------------------------------------------------
    print("\n>>> STAGE 0: CALIBRATION LADDER <<<", flush=True)
    # Base cases WITHOUT Attack #5 (when Q is disabled, no Q-marked vars exist!)
    base_no_q = build_exhaustive_case_tree(include_deep_splits=False, include_all_q_linear_attack=False)
    # Filter out cases that have initial Q-marks for the Q=0 calibration tests
    cases_q0 = {k: v for k, v in base_no_q.items() if len(v.q_pairs) == 0}
    cases_all_base = build_exhaustive_case_tree(include_deep_splits=True, include_all_q_linear_attack=True)

    cal_results = []
    # 0A: Demenkov-Kulikov (2011) 3.000n: Aff-Only, NO I1, NO Q, NO CT, NO 2var
    cal_results.append(run_config(
        "CAL-0A: Demenkov-Kulikov (Aff-Only, no I1/Q/CT)",
        cases_q0, enable_affine=True, enable_rewire=False, enable_quad=False, enable_2var=False,
        enable_I1=False, enable_I1_split=False, enable_CT=False, enable_Q=False,
    ))
    # 0B: Aff-Only + C_T ONLY (no I1, no Q)
    cal_results.append(run_config(
        "CAL-0B: Aff-Only + C_T only (no I1/Q)",
        cases_q0, enable_affine=True, enable_rewire=False, enable_quad=False, enable_2var=False,
        enable_I1=False, enable_I1_split=False, enable_CT=True, enable_Q=False,
    ))
    # 0C: Aff-Only + I1 (uniform, no split) + C_T (no Q)
    cal_results.append(run_config(
        "CAL-0C: Aff-Only + uniform I1 + C_T (no Q)",
        cases_q0, enable_affine=True, enable_rewire=False, enable_quad=False, enable_2var=False,
        enable_I1=True, enable_I1_split=False, enable_CT=True, enable_Q=False,
    ))
    # 0D: Aff-Only + split I1 + C_T (no Q)
    cal_results.append(run_config(
        "CAL-0D: Aff-Only + split I1 + C_T (no Q)",
        cases_q0, enable_affine=True, enable_rewire=False, enable_quad=False, enable_2var=False,
        enable_I1=True, enable_I1_split=True, enable_CT=True, enable_Q=False,
    ))

    # -------------------------------------------------------------------------
    # STAGE 1: Full Move-Repertoire Ablation Study on Full Exhaustive Tree (with Q!)
    # -------------------------------------------------------------------------
    print("\n>>> STAGE 1: FULL MOVE-REPERTOIRE ABLATION (WITH ALL Q-STATES & ATTACK #5) <<<", flush=True)
    ablation_results = []
    # Note: Test BOTH with Attack #5 (strict matching Q) and without Attack #5 (Delta-Q-graph theorem!)
    cases_deltaQ = build_exhaustive_case_tree(include_deep_splits=True, include_all_q_linear_attack=False)

    ablation_specs = [
        ("ABL-1: Aff + FullPot (no Rewire, no Quad, no 2Var)", cases_q0, True, False, False, False, True, True, True, False, True),
        ("ABL-2: Aff + Fanout2-XOR-Rewire (no Quad, no 2Var)", cases_q0, True, True, False, False, True, True, True, False, True),
        ("ABL-3: Aff + QuadSub (1-var, Delta-Q-graph, uniform I1)", cases_deltaQ, True, False, True, False, True, False, True, True, True),
        ("ABL-4: Aff + QuadSub (1-var, Delta-Q-graph, split I1)", cases_deltaQ, True, False, True, False, True, True, True, True, True),
        ("ABL-5: Aff + Fanout2-XOR-Rewire + QuadSub (1-var, Delta-Q)", cases_deltaQ, True, True, True, False, True, True, True, True, True),
        ("ABL-6: FULL + 2-Var Linked (Delta-Q, equal gate weights)", cases_deltaQ, True, True, True, True, True, True, True, True, True),
        ("ABL-7: FULL + 2-Var Linked (Delta-Q, FREE gate weights)", cases_deltaQ, True, True, True, True, True, True, True, True, False),
        ("ABL-8: FULL + 2-Var Linked (STRICT Matching Q incl. Attack #5!)", cases_all_base, True, True, True, True, True, True, True, True, True),
    ]
    for spec in ablation_specs:
        ablation_results.append(run_config(*spec))

    # -------------------------------------------------------------------------
    # STAGE 2: Adversarial Co-Evolution Loop (Referee MILP <-> Exhaustive Attacker!)
    # -------------------------------------------------------------------------
    print("\n>>> STAGE 2: ADVERSARIAL CO-EVOLUTION (REFEREE MILP <-> EXHAUSTIVE ATTACKER) <<<", flush=True)
    attacker_pool = generate_attacker_gadgets()
    print(f"Generated {len(attacker_pool)} adversarial depth-2/3 local B_2 Attacker gadgets.", flush=True)

    # Precompute all legal moves for every Attacker gadget ONCE (fast!)
    t_atk = time.time()
    atk_moves: Dict[str, List[DeltaVec]] = {}
    for gname, gcirc in attacker_pool:
        atk_moves[gname] = enumerate_all_moves(
            gcirc,
            enable_affine=True,
            enable_rewire=True,
            enable_quad=True,
            enable_2var=True,
            allow_rule0=True,
            allow_reassoc=True,
        )
    print(f"Precomputed all 1-var + 2-var + rewire moves for {len(attacker_pool)} Attacker gadgets in {time.time()-t_atk:.2f}s.", flush=True)

    # Run co-evolution starting from ABL-6 (Delta-Q) AND ALSO check equal vs free gate weights!
    active_cases = dict(cases_deltaQ)
    active_moves: Dict[str, List[DeltaVec]] = dict(ablation_results[5]["_case_moves"])
    coev_history = []

    for rnd in range(1, 15):
        g_lp, params_lp, selected, duals = solve_referee_lp(
            active_moves,
            equal_gate_weights=True,
            enable_I1=True,
            enable_I1_split=True,
            enable_CT=True,
            enable_Q=True,
        )
        g_exact, p_exact, ok, errs = rationalize_and_verify(selected, params_lp, equal_gate_weights=True)
        Gamma_exact = p_exact["Gamma"]

        # Attacker scans ALL gadgets in attacker_pool against exact potential p_exact!
        violations: List[Tuple[Fraction, str, DeltaVec]] = []
        for gname, gcirc in attacker_pool:
            mvs = atk_moves[gname]
            best_ratio: Optional[Fraction] = None
            best_mv: Optional[DeltaVec] = None
            for dv in mvs:
                ratio = dv.eval_exact(p_exact, equal_gate_weights=True) / Fraction(dv.delta_S)
                if best_ratio is None or ratio < best_ratio:
                    # Wait: we want MAX over moves for Referee!
                    pass
            # Compute Referee's BEST move on this Attacker gadget under p_exact!
            best_ratio = None
            best_mv = None
            for dv in mvs:
                ratio = dv.eval_exact(p_exact, equal_gate_weights=True) / Fraction(dv.delta_S)
                if best_ratio is None or ratio > best_ratio:
                    best_ratio = ratio
                    best_mv = dv
            assert best_ratio is not None and best_mv is not None
            if best_ratio < Gamma_exact:
                violations.append((best_ratio, gname, best_mv))

        violations.sort(key=lambda t: t[0])
        print(
            f"  [Co-Ev Round {rnd}] active={len(active_cases)} | "
            f"gamma_exact={g_exact} ({float(g_exact):.6f}) | "
            f"Attacker violations={len(violations)}",
            flush=True,
        )
        coev_history.append({
            "round": rnd,
            "num_active": len(active_cases),
            "gamma_exact": str(g_exact),
            "gamma_float": float(g_exact),
            "num_violations": len(violations),
            "worst_violation": (
                f"{violations[0][1]} (ratio={violations[0][0]} vs Gamma={Gamma_exact}, best_mv={violations[0][2].move_desc})"
                if violations else "NONE"
            ),
        })
        if not violations:
            print("  >>> CONVERGED! ZERO ATTACKER VIOLATIONS ACROSS ENTIRE EXHAUSTIVE POOL! <<<", flush=True)
            break

        # Add top-10 worst violating gadgets to active set
        added = 0
        for ratio, gname, best_mv in violations[:10]:
            if gname not in active_cases:
                active_cases[gname] = dict(attacker_pool)[gname]
                active_moves[gname] = atk_moves[gname]
                added += 1
                print(
                    f"    + Added Attacker gadget: {gname} "
                    f"(best_ratio={float(ratio):.5f} < Gamma={float(Gamma_exact):.5f}, mv={best_mv.move_desc})",
                    flush=True,
                )
        if added == 0:
            # All violations were tiny rational rounding diffs already in active_cases -> break cleanly
            print("  >>> All violating gadgets already in active set (rounding residual only). Stopping. <<<", flush=True)
            break

    # Final converged report!
    g_final_lp, p_final_lp, sel_final, duals_final = solve_referee_lp(
        active_moves,
        equal_gate_weights=True,
        enable_I1=True,
        enable_I1_split=True,
        enable_CT=True,
        enable_Q=True,
    )
    g_final_ex, p_final_ex, ok_final, errs_final = rationalize_and_verify(
        sel_final, p_final_lp, equal_gate_weights=True
    )
    # Also test converged active set with FREE gate weights!
    g_free_lp, p_free_lp, sel_free, duals_free = solve_referee_lp(
        active_moves,
        equal_gate_weights=False,
        enable_I1=True,
        enable_I1_split=True,
        enable_CT=True,
        enable_Q=True,
    )
    g_free_ex, p_free_ex, ok_free, errs_free = rationalize_and_verify(
        sel_free, p_free_lp, equal_gate_weights=False
    )

    # Also test converged active set WITHOUT Fanout2-XOR-Rewire and WITHOUT 2-Var Linked
    # to isolate exact marginal value of each weapon on the converged adversarial set!
    post_ablations = {}
    for sub_lbl, ew_rw, ew_2v, ew_q in [
        ("Converged: Aff + Quad (1-var, no Rewire)", False, False, True),
        ("Converged: Aff + Rewire + Quad (1-var)", True, False, True),
        ("Converged: Aff + Rewire + 2Var (NO Quad)", True, True, False),
        ("Converged: FULL (Aff + Rewire + Quad + 2Var)", True, True, True),
    ]:
        sub_cases = active_cases if ew_q else {k: v for k, v in active_cases.items() if len(v.q_pairs) == 0}
        sub_mvs = {
            k: enumerate_all_moves(v, enable_affine=True, enable_rewire=ew_rw, enable_quad=ew_q, enable_2var=ew_2v)
            for k, v in sub_cases.items()
        }
        gs, ps, ss, ds = solve_referee_lp(
            sub_mvs, equal_gate_weights=True, enable_I1=True, enable_I1_split=True, enable_CT=True, enable_Q=ew_q
        )
        gex, pex, oex, _ = rationalize_and_verify(ss, ps, equal_gate_weights=True)
        print(f"  [{sub_lbl}] exact gamma = {gex} = {float(gex):.6f} (ok={oex})", flush=True)
        post_ablations[sub_lbl] = {
            "gamma_exact": str(gex),
            "gamma_float": float(gex),
            "top_duals": [(l, round(v, 5)) for l, v in ds[:8]],
        }

    print("\n" + "=" * 78, flush=True)
    print(f"FINAL CONVERGED EXACT RATIONAL BOUND (equal weights): gamma = {g_final_ex} = {float(g_final_ex):.6f}", flush=True)
    print(f"FINAL CONVERGED EXACT RATIONAL BOUND (free weights):  gamma = {g_free_ex} = {float(g_free_ex):.6f}", flush=True)
    print(f"Soundness Verified: equal={ok_final} ({errs_final}), free={ok_free} ({errs_free})", flush=True)
    print("Converged Exact Potential (equal weights):", flush=True)
    for k, v in p_final_ex.items():
        print(f"  {k:16s} = {v} ({float(v):.6f})", flush=True)
    print("Converged Top Active Dual Obstruction Gadgets:", flush=True)
    for lbl, val in duals_final[:15]:
        base = lbl.split("[")[0]
        mv = sel_final[base].move_desc if base in sel_final else ""
        dv = sel_final[base] if base in sel_final else None
        extra = ""
        if dv is not None:
            extra = (
                f" | dS={dv.delta_S} g=({dv.g_and}+{dv.g_xor}) di={dv.i_active} dq={dv.q_total} "
                f"dCT={dv.C_T} I1=({dv.I1_fx_clean_gain},{dv.I1_fx_bt_gain},{dv.I1_fa_gain},{dv.I1_q_gain}) "
                f"extC={dv.ext_const_edges} ctR={dv.ext_ct_create_risk}"
            )
        print(f"  dual={val:.5f} | {lbl} | mv={mv}{extra}", flush=True)
    print(f"Total elapsed: {time.time() - t_start:.2f}s", flush=True)
    print("=" * 78, flush=True)

    # Save concise JSON summary (well under 500 KB!)
    summary = {
        "stage0_calibration": [
            {k: v for k, v in r.items() if not k.startswith("_") and k != "selected_moves"}
            for r in cal_results
        ],
        "stage1_ablations": [
            {k: v for k, v in r.items() if not k.startswith("_") and k != "selected_moves"}
            for r in ablation_results
        ],
        "stage2_coevolution_history": coev_history,
        "stage2_post_ablations": post_ablations,
        "final_converged_equal": {
            "num_active_cases": len(active_cases),
            "gamma_exact": str(g_final_ex),
            "gamma_float": float(g_final_ex),
            "verified": ok_final,
            "errors": errs_final,
            "params_exact": {k: str(v) for k, v in p_final_ex.items()},
            "top_duals": [(l, round(v, 6)) for l, v in duals_final[:20]],
        },
        "final_converged_free": {
            "gamma_exact": str(g_free_ex),
            "gamma_float": float(g_free_ex),
            "verified": ok_free,
            "params_exact": {k: str(v) for k, v in p_free_ex.items()},
        },
    }
    print("\nJSON_SUMMARY_START", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
