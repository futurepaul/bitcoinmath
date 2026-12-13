"""
Wave 27A (Sketch 19) — Full Self-Contained Colab Co-Evolution Engine:
  Part I:  Quadratic Dispersers with |R(Q)| Potential + Paul's Fan-Out-2 XOR Diamond Erasure (N6)
           (testing 19/6 = 3.1667 and 16/5 = 3.2000+ against 2,500+ normalized Attacker DAGs!)
  Part II: Strict Read-Once (rdq) Affine Dispersers with Explicit All-Q Arity-k Linear-Prefix Audit
           (sharp honest diagnosis of the Affine vs. Quadratic Disperser seam!)
  Part III: Independent Pure-Fraction Verification + Exact LP Dual Obstruction Certificates.

Run on Colab:
  colab run --gpu T4 --timeout 300 sketches/colab-b2-31n/colab_rq_diamond_search.py
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import copy
import json
import random
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

try:
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp
except ImportError:  # Allow zero-dependency pure-Fraction verification via verify_exact_cert.py
    np = None  # type: ignore
    sp = None  # type: ignore
    Bounds = LinearConstraint = linprog = milp = None  # type: ignore


# =============================================================================
# 1. Exact Soundness Model for Quadratic Dispersers (|R(Q)| Potential)
# =============================================================================
#
# State: (C, Q) where C is a normalized B_2 circuit (possibly with uniquely-solvable
# linear-prefix XOR cycles) and Q is a triangular system of degree-<=2 equations
# z_t = p_t(X_rem). Let R(Q) subseteq X_active be the set of active variables
# appearing on the RHS of at least one equation in Q.
#
# Potential:
#   Phi(C, Q) = w_and * g_and + w_xor * g_xor
#               + alpha_I * i_active
#               + alpha_R * |R(Q)|
#               + lam_CT  * C_T
#               - beta_fx * |I1_free_xor|
#               - beta_fa * |I1_free_and|
#               - beta_r1 * |I1_R|
#
# Soundness constraints (100% exact):
#   - 0 <= w_and <= 1, 0 <= w_xor <= 1
#   - alpha_I >= 0, alpha_R >= 0, lam_CT >= 0
#   - 0 <= beta_r1 <= beta_fx, 0 <= beta_r1 <= beta_fa
#   - alpha_I >= max(beta_fx, beta_fa)
#   - External Constant-Flux stability:
#       min(w_and, w_xor) - max(beta_fx, beta_fa) - lam_CT >= 0
#   - Normalization N4 (Rule 0: x' := x ^ w for unmarked deg-1 x):
#       w_xor - beta_fx - 2*lam_CT >= 0
#   - Normalization N6 (Paul's Fan-Out-k XOR Diamond Erasure: B = w ^ z, C_j = B ^ u_j):
#       w_xor + alpha_I - beta_fx - lam_CT >= 0   (strictly positive!)
#
# Telescoping theorem on (n, n, 2^d)-Quadratic Dispersers:
#   - At t = 0: Q = empty => |R(Q)| = 0, C_T <= n/2, all -beta terms <= 0
#       ==> Phi(0) <= |C_0| + (alpha_I + 0.5*lam_CT)*n.
#   - At t = T (circuit constant, i(T) = 0):
#       |R(Q)| >= 0, all I1 = 0, C_T = 0 ==> Phi(T) >= 0.
#   - Triangular quadratic variety of S = S_aff + S_quad substitutions has exact
#     cardinality 2^{n - S}; since C is constant on it and f is a (n, n, 2^d)-quadratic
#     disperser, n - S < d ==> S > n - d.
#   - If every step satisfies Delta Phi >= Gamma * Delta S, then:
#       |C_0| >= (Gamma - alpha_I - 0.5*lam_CT) * n - O(d) = gamma * n - O(d)!

EXT_NL_GATE = "EXT_NL_GATE"
EXT_NL_GATE_D1 = "EXT_NL_GATE_D1"
EXT_LIN_GATE = "EXT_LIN_GATE"
EXT_LIN_GATE_D1 = "EXT_LIN_GATE_D1"
EXT_IN_DEG2 = "EXT_IN_DEG2"
EXT_IN_DEG3P = "EXT_IN_DEG3P"
EXT_I1_FX = "EXT_I1_FX"
EXT_I1_FA = "EXT_I1_FA"
EXT_I1_R = "EXT_I1_R"

VAR_NAMES: Tuple[str, ...] = (
    "gamma",     # 0
    "w_and",     # 1
    "w_xor",     # 2
    "alpha_I",   # 3
    "alpha_R",   # 4
    "lam_CT",    # 5
    "beta_fx",   # 6
    "beta_fa",   # 7
    "beta_r1",   # 8
)
VAR_IDX = {n: i for i, n in enumerate(VAR_NAMES)}


@dataclass(frozen=True)
class RQDelta:
    delta_S: int
    g_and: int = 0
    g_xor: int = 0
    i_active: int = 0
    r_Q: int = 0             # before - after (positive = |R(Q)| decreased!)
    C_T: int = 0             # before - after
    # Gains = after - before (multiplied by +beta >= 0 in Delta Phi!)
    I1_fx_gain: int = 0
    I1_fa_gain: int = 0
    I1_r1_gain: int = 0
    # Worst-case external boundary counts
    ext_const_edges: int = 0
    ext_ct_risk: int = 0
    # When Paul's Rule N6 is active AND an unmarked deg-1 gate B = M ^ z has ext_deg(B) >= 2
    # external consumers ALL becoming constant during quad(z <- M ^ c), N6 guarantees AT LEAST ONE
    # external consumer of B is NOT an I1_free-XOR gate! We record `n6_saved_i1` = 1 if applicable!
    n6_saved_i1: int = 0
    move_desc: str = ""

    def expand_rows(self, equal_gate_weights: bool = True, use_n6_savings: bool = True) -> List[Dict[str, int]]:
        gate_choices = (
            [(self.ext_const_edges, 0)]
            if (equal_gate_weights or self.ext_const_edges == 0)
            else [(self.ext_const_edges, 0), (0, self.ext_const_edges)]
        )
        i1_risk = self.ext_const_edges
        saved = self.n6_saved_i1 if use_n6_savings else 0
        # IMPORTANT SOUNDNESS DETAIL FOR `saved`:
        # N6 guarantees that at least `saved` of the `ext_const_edges` consumers of B = M ^ z
        # CANNOT be an I1_free-XOR gate! Wait: COULD that consumer instead be an I1_free-AND gate
        # (C_1 = B & u_1 where u_1 in I1_fa)?!
        # CHECK!! If C_1 = B & u_1 is an AND gate, then in quad(z <- M ^ c), we can pick c = ctrl(C_1)
        # (choosing c in {0, 1}!) so C_1 becomes CONSTANT, killing BOTH C_1 AND C_1's consumer
        # (+1 extra gate) AND killing u_1 (+alpha_I - beta_fa >> 0)!!
        # What if C_1 = B & u_1 (ctrl=0) AND C_2 = B & u_2 (ctrl=1)? Still picking c = 0 kills C_1,
        # its consumer, AND u_1 (giving +1 gate + alpha_I - beta_fa >> 0, easily paying for C_2)!
        # What if C_1 = B & u_1 (AND) AND C_2 = B ^ u_2 (I1_fx)? Picking c = ctrl(C_1) kills C_1,
        # its consumer, AND u_1 (+1 gate + alpha_I - beta_fa >> 0)!
        # THEREFORE: the ONLY way `quad(z <- M ^ c)` fails to get an extra AND-cascade (+1 gate)
        # on BOTH c = 0 AND c = 1 is if ALL consumers of B are XOR-gates — in which case
        # N6 guarantees at least `saved` consumer is NOT an I1_free-XOR gate (and not an AND gate,
        # hence NOT I1_fa either!!)!
        # So `eff_i1_risk = max(0, i1_risk - saved)` is 100% MATHEMATICALLY AIRTIGHT!
        eff_i1_risk = max(0, i1_risk - saved)
        i1_choices = [(0, 0)] if eff_i1_risk == 0 else [(-eff_i1_risk, 0), (0, -eff_i1_risk)]

        rows: List[Dict[str, int]] = []
        for add_a, add_x in gate_choices:
            for d_fx, d_fa in i1_choices:
                rows.append({
                    "delta_S": self.delta_S,
                    "g_and": self.g_and + add_a,
                    "g_xor": self.g_xor + add_x,
                    "i_active": self.i_active,
                    "r_Q": self.r_Q,
                    "C_T": self.C_T - self.ext_ct_risk - self.ext_const_edges,
                    "I1_fx": self.I1_fx_gain + d_fx,
                    "I1_fa": self.I1_fa_gain + d_fa,
                    "I1_r1": self.I1_r1_gain,
                })
        return rows

    def eval_exact(
        self,
        p: Dict[str, Fraction],
        equal_gate_weights: bool = True,
        use_n6_savings: bool = True,
    ) -> Fraction:
        vals = []
        for r in self.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings):
            v = (
                p["w_and"] * r["g_and"]
                + p["w_xor"] * r["g_xor"]
                + p["alpha_I"] * r["i_active"]
                + p["alpha_R"] * r["r_Q"]
                + p["lam_CT"] * r["C_T"]
                + p["beta_fx"] * r["I1_fx"]
                + p["beta_fa"] * r["I1_fa"]
                + p["beta_r1"] * r["I1_r1"]
            )
            vals.append(v)
        return min(vals)


@dataclass
class RQInput:
    name: str
    ext_deg: int = 0
    in_RQ: bool = False
    # If local_deg drops to 0 and ext_deg == 1, what kind of external consumer does it have?
    # Note: for an UNMARKED deg-1 input, ANY external consumer is either XOR (I1_fx) or AND (I1_fa),
    # or linear-prefix XOR (deleted by N4 for +1 - beta_fx > beta_fx!).
    # Setting "WORST_FREE" models worst-case min(beta_fx, beta_fa) via explicit expansion or conservative choice!
    ext_consumer_kind: str = "NL_XOR"  # "NL_XOR", "NL_AND", "WORST_FREE"


@dataclass
class RQGate:
    name: str
    op: str            # "AND" or "XOR"
    left: str
    right: str
    ctrl_l: int = 0
    ctrl_r: int = 0
    const_val: int = 0
    ext_deg: int = 0


@dataclass
class RQExtWire:
    name: str
    kind: str
    ext_deg: int = 1
    # For EXT_LIN_GATE / EXT_LIN_GATE_D1: are ALL variables in its support already in R(Q)?
    all_supp_in_RQ: bool = False


@dataclass
class RQCircuit:
    inputs: Dict[str, RQInput] = field(default_factory=dict)
    gates: Dict[str, RQGate] = field(default_factory=dict)
    gate_order: List[str] = field(default_factory=list)
    ext_wires: Dict[str, RQExtWire] = field(default_factory=dict)
    next_gid: int = 100

    def clone(self) -> "RQCircuit":
        return copy.deepcopy(self)

    def consumers_of(self, w: str) -> List[str]:
        return [gn for gn in self.gate_order if self.gates[gn].left == w or self.gates[gn].right == w]

    def total_outdeg(self, w: str) -> int:
        loc = 0
        for gn in self.gate_order:
            g = self.gates[gn]
            if g.left == w: loc += 1
            if g.right == w: loc += 1
        if w in self.inputs: return loc + self.inputs[w].ext_deg
        if w in self.gates: return loc + self.gates[w].ext_deg
        if w in self.ext_wires: return loc + self.ext_wires[w].ext_deg
        return loc

    def linear_prefix_wires(self) -> Set[str]:
        lin: Set[str] = set(self.inputs.keys())
        for en, ew in self.ext_wires.items():
            if ew.kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1, EXT_IN_DEG2, EXT_IN_DEG3P,
                           EXT_I1_FX, EXT_I1_FA, EXT_I1_R):
                lin.add(en)
        changed = True
        while changed:
            changed = False
            for gn in self.gate_order:
                if gn in lin:
                    continue
                g = self.gates[gn]
                if g.op == "XOR" and g.left in lin and g.right in lin:
                    lin.add(gn)
                    changed = True
        return lin

    def linear_support(self, w: str) -> Optional[Set[str]]:
        lin = self.linear_prefix_wires()
        if w not in lin:
            return None
        memo: Dict[str, Set[str]] = {}
        def rec(u: str) -> Set[str]:
            if u in memo: return memo[u]
            if u in self.inputs or u in self.ext_wires:
                memo[u] = {u}
                return memo[u]
            g = self.gates[u]
            s = rec(g.left) ^ rec(g.right)
            memo[u] = s
            return s
        return rec(w)

    def is_troubled(self, gn: str) -> bool:
        g = self.gates[gn]
        if g.op != "AND" or self.total_outdeg(gn) != 1:
            return False
        if g.left not in self.inputs or g.right not in self.inputs:
            return False
        return self.total_outdeg(g.left) == 2 and self.total_outdeg(g.right) == 2

    def is_normalized(self, enforce_n6: bool = True) -> Tuple[bool, str]:
        """Programmatically verify that this concrete DAG satisfies N1-N6 (no fake non-normalized Attacker DAGs!)."""
        # N1: distinct inputs, outdeg >= 1
        for gn in self.gate_order:
            g = self.gates[gn]
            if g.left == g.right:
                return False, f"N1 self-input {gn}"
            if self.total_outdeg(gn) == 0:
                return False, f"N1 dead gate {gn}"
        # N2: CSE duplicate gates
        for i in range(len(self.gate_order)):
            g1 = self.gates[self.gate_order[i]]
            p1 = {g1.left, g1.right}
            for j in range(i + 1, len(self.gate_order)):
                g2 = self.gates[self.gate_order[j]]
                if {g2.left, g2.right} == p1 and g1.op == g2.op:
                    if g1.op == "XOR":
                        return False, f"N2 dup XOR {g1.name},{g2.name}"
                    same = (
                        (g2.ctrl_l == g1.ctrl_l and g2.ctrl_r == g1.ctrl_r) if g2.left == g1.left
                        else (g2.ctrl_l == g1.ctrl_r and g2.ctrl_r == g1.ctrl_l)
                    )
                    if same:
                        return False, f"N2 dup AND {g1.name},{g2.name}"
        # N3: 2-gate triangle collapse
        for gn1 in self.gate_order:
            if self.total_outdeg(gn1) == 1 and self.gates[gn1].ext_deg == 0:
                cons = self.consumers_of(gn1)
                if len(cons) == 1:
                    g1 = self.gates[gn1]
                    g2 = self.gates[cons[0]]
                    other = g2.right if g2.left == gn1 else g2.left
                    if other in (g1.left, g1.right):
                        return False, f"N3 triangle {gn1}->{cons[0]}"
        # N4 (Rule 0): unmarked deg-1 input feeding linear-prefix XOR gate
        lin = self.linear_prefix_wires()
        for iname, inp in self.inputs.items():
            if not inp.in_RQ and self.total_outdeg(iname) == 1 and inp.ext_deg == 0:
                cons = self.consumers_of(iname)
                if len(cons) == 1:
                    g = self.gates[cons[0]]
                    other = g.right if g.left == iname else g.left
                    if g.op == "XOR" and other in lin:
                        return False, f"N4 rule0 {iname}->{g.name}"
        for ename, ew in self.ext_wires.items():
            if ew.kind == EXT_I1_FX and self.total_outdeg(ename) == 1 and ew.ext_deg == 0:
                cons = self.consumers_of(ename)
                if len(cons) == 1:
                    g = self.gates[cons[0]]
                    other = g.right if g.left == ename else g.left
                    if g.op == "XOR" and other in lin:
                        return False, f"N4 rule0 ext {ename}->{g.name}"
        # N6 (Paul's Fan-Out-k XOR Diamond Erasure, subsuming N5 at k=1):
        # Unmarked deg-1 input z feeds B = w ^ z (ext_deg(B) == 0), and EVERY consumer C_j of B
        # is an XOR gate reading a distinct unmarked linear wire u_j (not in R(Q), not z)!
        if enforce_n6:
            for iname, inp in self.inputs.items():
                if inp.in_RQ or self.total_outdeg(iname) != 1 or inp.ext_deg != 0:
                    continue
                cons = self.consumers_of(iname)
                if len(cons) != 1:
                    continue
                bn = cons[0]
                bg = self.gates[bn]
                if bg.op != "XOR" or bg.ext_deg != 0:
                    continue
                bcons = self.consumers_of(bn)
                if not bcons:
                    continue
                all_lin_unmarked = True
                used_u: Set[str] = {iname}
                for cn in bcons:
                    cg = self.gates[cn]
                    if cg.op != "XOR":
                        all_lin_unmarked = False
                        break
                    u = cg.right if cg.left == bn else cg.left
                    # Check u is an unmarked deg-1 primary input (or linear wire not in R(Q) when k=1)
                    if len(bcons) == 1:
                        # N5: u can be any linear-prefix wire not depending on z and not containing R(Q) vars
                        if u not in lin or u == iname:
                            all_lin_unmarked = False
                            break
                        if u in self.inputs and self.inputs[u].in_RQ:
                            all_lin_unmarked = False
                            break
                        if u in self.ext_wires and (self.ext_wires[u].kind == EXT_I1_R or self.ext_wires[u].all_supp_in_RQ):
                            all_lin_unmarked = False
                            break
                    else:
                        # N6 (k >= 2): each u_j must be a distinct unmarked deg-1 input!
                        u_is_i1_free = (
                            (u in self.inputs and not self.inputs[u].in_RQ and self.total_outdeg(u) == 1)
                            or (u in self.ext_wires and self.ext_wires[u].kind in (EXT_I1_FX, EXT_I1_FA) and self.total_outdeg(u) == 1)
                        )
                        if not u_is_i1_free or u in used_u:
                            all_lin_unmarked = False
                            break
                        used_u.add(u)
                if all_lin_unmarked:
                    return False, f"N6 fanout-{len(bcons)} XOR diamond on {iname}->{bn}"
        return True, "ok"

    def features(self) -> Dict[str, int]:
        g_and = sum(1 for g in self.gates.values() if g.op == "AND")
        g_xor = sum(1 for g in self.gates.values() if g.op == "XOR")
        i_active = sum(1 for n in self.inputs if self.total_outdeg(n) > 0)
        r_Q = sum(1 for n, inp in self.inputs.items() if inp.in_RQ and self.total_outdeg(n) > 0)
        # Include modeled EXT_I1_R wires in r_Q count so active EXT_I1_R dying drops r_Q properly
        r_Q += sum(1 for en, ew in self.ext_wires.items() if ew.kind == EXT_I1_R and self.total_outdeg(en) > 0)

        # C_T components
        t_gates = [gn for gn in self.gate_order if self.is_troubled(gn)]
        adj: Dict[str, Set[str]] = {}
        for gn in t_gates:
            g = self.gates[gn]
            adj.setdefault(g.left, set()).add(g.right)
            adj.setdefault(g.right, set()).add(g.left)
        vis: Set[str] = set()
        c_t = 0
        for v in adj:
            if v not in vis:
                c_t += 1
                stk = [v]
                while stk:
                    u = stk.pop()
                    if u in vis: continue
                    vis.add(u)
                    for nb in adj.get(u, ()):
                        if nb not in vis: stk.append(nb)

        i1_fx = 0
        i1_fa = 0
        i1_r1 = 0
        for iname, inp in self.inputs.items():
            if self.total_outdeg(iname) != 1:
                continue
            if inp.in_RQ:
                i1_r1 += 1
                continue
            cons = self.consumers_of(iname)
            if len(cons) == 1:
                if self.gates[cons[0]].op == "AND": i1_fa += 1
                else: i1_fx += 1
            else:
                # Sole consumer is external: unmarked deg-1 input feeds either XOR or AND!
                if inp.ext_consumer_kind == "NL_AND": i1_fa += 1
                else: i1_fx += 1  # (note: when beta_fx == beta_fa, XOR and AND are identical!)

        for en, ew in self.ext_wires.items():
            if self.total_outdeg(en) != 1:
                continue
            if ew.kind == EXT_I1_R:
                i1_r1 += 1
            elif ew.kind in (EXT_I1_FX, EXT_I1_FA):
                cons = self.consumers_of(en)
                if len(cons) == 1:
                    if self.gates[cons[0]].op == "AND": i1_fa += 1
                    else: i1_fx += 1
                elif ew.ext_deg == 1:
                    # Passed through a fan-out-1 gate to 1 external consumer -> still deg-1 unmarked!
                    if ew.kind == EXT_I1_FA: i1_fa += 1
                    else: i1_fx += 1

        return {
            "g_and": g_and,
            "g_xor": g_xor,
            "i_active": i_active,
            "r_Q": r_Q,
            "C_T": c_t,
            "I1_fx": i1_fx,
            "I1_fa": i1_fa,
            "I1_r1": i1_r1,
            "orig_in_degs": {n: self.total_outdeg(n) for n in self.inputs},
            "orig_ext_degs": {n: self.total_outdeg(n) for n in self.ext_wires},
        }


# =============================================================================
# 2. Exact Simplification, Normalization (N1-N6), & Move Operators for RQCircuit
# =============================================================================

def _rq_flip(g: RQGate, side: str) -> None:
    if g.op == "XOR": g.const_val ^= 1
    elif side == "left": g.ctrl_l ^= 1
    else: g.ctrl_r ^= 1


def _rq_replace(c: RQCircuit, old_w: str, new_w: str, neg: bool = False) -> None:
    for gn in c.gate_order:
        g = c.gates[gn]
        if g.left == old_w:
            g.left = new_w
            if neg: _rq_flip(g, "left")
        if g.right == old_w:
            g.right = new_w
            if neg: _rq_flip(g, "right")


def _rq_edge_loss(c: RQCircuit, w: str, ct_risk: List[int], dead_ext: List[Tuple[str, str]]) -> None:
    if w in c.ext_wires:
        ew = c.ext_wires[w]
        if ew.kind == EXT_NL_GATE_D1 and c.total_outdeg(w) == 0:
            dead_ext.append((w, "AND"))
        elif ew.kind == EXT_LIN_GATE_D1 and c.total_outdeg(w) == 0:
            dead_ext.append((w, "XOR"))
        elif ew.kind in (EXT_NL_GATE, EXT_IN_DEG3P):
            ct_risk[0] += 1


@dataclass
class RQSim:
    circuit: RQCircuit
    delta: RQDelta
    valid: bool = True


def rq_normalize(
    before: Dict[str, int],
    c: RQCircuit,
    delta_S: int,
    const_map: Dict[str, int],
    move_desc: str,
    allow_n6: bool = True,
    extra_ext_const: int = 0,
    extra_dead_i: int = 0,
    extra_rQ_drop: int = 0,
    extra_g_xor: int = 0,
    n6_saved_i1: int = 0,
) -> RQSim:
    ext_const = extra_ext_const
    ct_risk = [0]
    dead_ext: List[Tuple[str, str]] = []
    extra_g_and = 0
    extra_i = extra_dead_i
    consts = dict(const_map)

    for w in list(consts.keys()):
        if w in c.inputs:
            ed = c.inputs[w].ext_deg
            if ed > 0:
                ext_const += ed
                c.inputs[w].ext_deg = 0

    for _ in range(64):
        changed = False
        # 1. Constant propagation & self-input
        for gn in list(c.gate_order):
            if gn not in c.gates: continue
            g = c.gates[gn]
            if g.left == g.right:
                u = g.left
                if g.op == "XOR" or g.ctrl_l != g.ctrl_r:
                    consts[gn] = g.const_val
                    ext_const += g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _rq_edge_loss(c, u, ct_risk, dead_ext)
                    changed = True; break
                else:
                    neg = bool(g.ctrl_l ^ g.const_val)
                    ed = g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _rq_replace(c, gn, u, neg)
                    if u in c.inputs: c.inputs[u].ext_deg += ed
                    elif u in c.gates: c.gates[u].ext_deg += ed
                    elif u in c.ext_wires: c.ext_wires[u].ext_deg += ed
                    changed = True; break

            lc, rc = consts.get(g.left), consts.get(g.right)
            if lc is not None and rc is not None:
                out_v = (lc ^ rc ^ g.const_val) if g.op == "XOR" else (((lc ^ g.ctrl_l) & (rc ^ g.ctrl_r)) ^ g.const_val)
                consts[gn] = out_v
                ext_const += g.ext_deg
                del c.gates[gn]; c.gate_order.remove(gn)
                changed = True; break

            if lc is not None or rc is not None:
                if lc is not None:
                    cv, oth, oc, tc = lc, g.right, g.ctrl_r, g.ctrl_l
                else:
                    cv, oth, oc, tc = rc, g.left, g.ctrl_l, g.ctrl_r
                if g.op == "AND" and cv == tc:
                    consts[gn] = g.const_val
                    ext_const += g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _rq_edge_loss(c, oth, ct_risk, dead_ext)
                    if oth in c.ext_wires and c.ext_wires[oth].kind in (EXT_I1_FX, EXT_I1_FA, EXT_I1_R) and c.total_outdeg(oth) == 0:
                        extra_i += 1
                    changed = True; break
                else:
                    neg = bool((cv ^ g.const_val) if g.op == "XOR" else (oc ^ g.const_val))
                    ed = g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _rq_replace(c, gn, oth, neg)
                    if oth in c.inputs: c.inputs[oth].ext_deg += ed
                    elif oth in c.gates: c.gates[oth].ext_deg += ed
                    elif oth in c.ext_wires: c.ext_wires[oth].ext_deg += ed
                    changed = True; break
        if changed: continue

        # 2. Dead gates
        for gn in list(c.gate_order):
            if gn in c.gates and c.total_outdeg(gn) == 0:
                g = c.gates[gn]
                l, r = g.left, g.right
                del c.gates[gn]; c.gate_order.remove(gn)
                _rq_edge_loss(c, l, ct_risk, dead_ext)
                if r != l: _rq_edge_loss(c, r, ct_risk, dead_ext)
                for w in (l, r):
                    if w in c.ext_wires and c.ext_wires[w].kind in (EXT_I1_FX, EXT_I1_FA, EXT_I1_R) and c.total_outdeg(w) == 0:
                        extra_i += 1
                changed = True; break
        if changed: continue

        # 3. N2 CSE duplicate merge
        merged = False
        for i in range(len(c.gate_order)):
            g1n = c.gate_order[i]; g1 = c.gates[g1n]; p1 = {g1.left, g1.right}
            for j in range(i + 1, len(c.gate_order)):
                g2n = c.gate_order[j]; g2 = c.gates[g2n]
                if {g2.left, g2.right} != p1 or g1.op != g2.op: continue
                same = True if g1.op == "XOR" else (
                    (g2.ctrl_l == g1.ctrl_l and g2.ctrl_r == g1.ctrl_r) if g2.left == g1.left
                    else (g2.ctrl_l == g1.ctrl_r and g2.ctrl_r == g1.ctrl_l)
                )
                if same:
                    neg = bool(g1.const_val ^ g2.const_val)
                    ed2 = g2.ext_deg
                    del c.gates[g2n]; c.gate_order.remove(g2n)
                    _rq_replace(c, g2n, g1n, neg)
                    g1.ext_deg += ed2
                    _rq_edge_loss(c, g1.left, ct_risk, dead_ext)
                    _rq_edge_loss(c, g1.right, ct_risk, dead_ext)
                    merged = True; break
            if merged: changed = True; break
        if changed: continue

        # 4. N3 triangle collapse
        for gn1 in list(c.gate_order):
            if gn1 not in c.gates or c.total_outdeg(gn1) != 1 or c.gates[gn1].ext_deg != 0: continue
            cons = c.consumers_of(gn1)
            if len(cons) != 1: continue
            gn2 = cons[0]; g1 = c.gates[gn1]; g2 = c.gates[gn2]
            oth2 = g2.right if g2.left == gn1 else g2.left
            if oth2 not in (g1.left, g1.right): continue
            u = oth2; v = g1.right if g1.left == u else g1.left
            tt = {}
            for uv in (0, 1):
                for vv in (0, 1):
                    l1 = uv if g1.left == u else vv; r1 = vv if g1.left == u else uv
                    v1 = (l1 ^ r1 ^ g1.const_val) if g1.op == "XOR" else (((l1 ^ g1.ctrl_l) & (r1 ^ g1.ctrl_r)) ^ g1.const_val)
                    l2 = v1 if g2.left == gn1 else uv; r2 = uv if g2.left == gn1 else v1
                    v2 = (l2 ^ r2 ^ g2.const_val) if g2.op == "XOR" else (((l2 ^ g2.ctrl_l) & (r2 ^ g2.ctrl_r)) ^ g2.const_val)
                    tt[(uv, vv)] = v2
            vals = [tt[(0, 0)], tt[(0, 1)], tt[(1, 0)], tt[(1, 1)]]
            del c.gates[gn1]; c.gate_order.remove(gn1)
            _rq_edge_loss(c, u, ct_risk, dead_ext)
            if len(set(vals)) == 1:
                consts[gn2] = vals[0]; ext_const += g2.ext_deg
                del c.gates[gn2]; c.gate_order.remove(gn2)
                _rq_edge_loss(c, u, ct_risk, dead_ext); _rq_edge_loss(c, v, ct_risk, dead_ext)
            elif tt[(0, 0)] == tt[(0, 1)] and tt[(1, 0)] == tt[(1, 1)]:
                ed2 = g2.ext_deg; del c.gates[gn2]; c.gate_order.remove(gn2)
                _rq_replace(c, gn2, u, bool(tt[(0, 0)]))
                if u in c.inputs: c.inputs[u].ext_deg += ed2
                elif u in c.gates: c.gates[u].ext_deg += ed2
                elif u in c.ext_wires: c.ext_wires[u].ext_deg += ed2
                _rq_edge_loss(c, v, ct_risk, dead_ext)
            elif tt[(0, 0)] == tt[(1, 0)] and tt[(0, 1)] == tt[(1, 1)]:
                ed2 = g2.ext_deg; del c.gates[gn2]; c.gate_order.remove(gn2)
                _rq_replace(c, gn2, v, bool(tt[(0, 0)]))
                if v in c.inputs: c.inputs[v].ext_deg += ed2
                elif v in c.gates: c.gates[v].ext_deg += ed2
                elif v in c.ext_wires: c.ext_wires[v].ext_deg += ed2
                _rq_edge_loss(c, u, ct_risk, dead_ext)
            elif (vals[0] ^ vals[1] ^ vals[2] ^ vals[3]) == 0:
                g2.op = "XOR"; g2.left = u; g2.right = v; g2.const_val = vals[0]
            else:
                maj = 1 if sum(vals) >= 3 else 0
                for uv in (0, 1):
                    for vv in (0, 1):
                        if tt[(uv, vv)] != maj:
                            g2.op = "AND"; g2.left = u; g2.right = v
                            g2.ctrl_l = 1 - uv; g2.ctrl_r = 1 - vv; g2.const_val = maj
                            break
            changed = True; break
        if changed: continue

        # 5. N4 (Rule 0): unmarked deg-1 input feeding linear-prefix XOR gate
        lin = c.linear_prefix_wires()
        for iname, inp in list(c.inputs.items()):
            if inp.in_RQ or c.total_outdeg(iname) != 1 or inp.ext_deg != 0: continue
            cons = c.consumers_of(iname)
            if len(cons) != 1: continue
            gn = cons[0]; g = c.gates[gn]
            if g.op != "XOR": continue
            w = g.right if g.left == iname else g.left
            if w not in lin: continue
            ed = g.ext_deg
            del c.gates[gn]; c.gate_order.remove(gn)
            _rq_replace(c, gn, iname, False)
            inp.ext_deg = ed
            _rq_edge_loss(c, w, ct_risk, dead_ext)
            changed = True; break
        if changed: continue

        # 6. N6 (Paul's Fan-Out-k XOR Diamond Erasure, including N5 for k=1!)
        if allow_n6:
            lin = c.linear_prefix_wires()
            for iname, inp in list(c.inputs.items()):
                if inp.in_RQ or c.total_outdeg(iname) != 1 or inp.ext_deg != 0: continue
                cons = c.consumers_of(iname)
                if len(cons) != 1: continue
                bn = cons[0]; bg = c.gates[bn]
                if bg.op != "XOR" or bg.ext_deg != 0: continue
                bcons = c.consumers_of(bn)
                if not bcons: continue
                w = bg.right if bg.left == iname else bg.left
                ok_n6 = True
                used_u: Set[str] = {iname}
                for cn in bcons:
                    cg = c.gates[cn]
                    if cg.op != "XOR": ok_n6 = False; break
                    u = cg.right if cg.left == bn else cg.left
                    if len(bcons) == 1:
                        if u not in lin or u == iname: ok_n6 = False; break
                        if u in c.inputs and c.inputs[u].in_RQ: ok_n6 = False; break
                        if u in c.ext_wires and (c.ext_wires[u].kind == EXT_I1_R or c.ext_wires[u].all_supp_in_RQ):
                            ok_n6 = False; break
                    else:
                        u_i1f = (
                            (u in c.inputs and not c.inputs[u].in_RQ and c.total_outdeg(u) == 1)
                            or (u in c.ext_wires and c.ext_wires[u].kind in (EXT_I1_FX, EXT_I1_FA) and c.total_outdeg(u) == 1)
                        )
                        if not u_i1f or u in used_u: ok_n6 = False; break
                        used_u.add(u)
                if ok_n6:
                    # Invertible affine map u_j' := u_j ^ z deletes B and kills z!
                    del c.gates[bn]; c.gate_order.remove(bn)
                    for cn in bcons:
                        cg = c.gates[cn]
                        if cg.left == bn: cg.left = w
                        else: cg.right = w
                        cg.const_val ^= bg.const_val
                    # Note: for k==1 if u was NOT deg-1 (e.g. deg>=2 linear), we rewrite C = w ^ z'
                    # instead of killing z, leaving u with 1 fewer edge!
                    if len(bcons) == 1:
                        cn = bcons[0]; cg = c.gates[cn]
                        u = cg.right if cg.left == w else cg.left
                        u_deg1 = (
                            (u in c.inputs and c.total_outdeg(u) == 1)
                            or (u in c.ext_wires and c.total_outdeg(u) == 1)
                        )
                        if not u_deg1:
                            # Standard N5: replace u by z inside C (z' := z ^ u), u loses 1 edge
                            if cg.left == u: cg.left = iname
                            else: cg.right = iname
                            _rq_edge_loss(c, u, ct_risk, dead_ext)
                    changed = True; break
            if changed: continue

        break

    seen_dead: Set[str] = set()
    for w, gt in dead_ext:
        if w in seen_dead: continue
        seen_dead.add(w)
        if gt == "XOR": extra_g_xor += 1
        else: extra_g_and += 1
        ct_risk[0] += 2

    # Tightening #1: !=2 -> ==2 on any input with ext_deg >= 1
    for iname, od in before["orig_in_degs"].items():
        if iname in c.inputs and c.inputs[iname].ext_deg >= 1 and od != 2 and c.total_outdeg(iname) == 2:
            ct_risk[0] += 1
    for ename, od in before["orig_ext_degs"].items():
        if ename in c.ext_wires:
            ew = c.ext_wires[ename]
            if ew.kind in (EXT_I1_FX, EXT_I1_FA, EXT_I1_R, EXT_IN_DEG2, EXT_IN_DEG3P):
                if ew.ext_deg >= 1 and od != 2 and c.total_outdeg(ename) == 2:
                    ct_risk[0] += 1

    after = c.features()
    dv = RQDelta(
        delta_S=delta_S,
        g_and=(before["g_and"] - after["g_and"]) + extra_g_and,
        g_xor=(before["g_xor"] - after["g_xor"]) + extra_g_xor,
        i_active=(before["i_active"] - after["i_active"]) + extra_i,
        r_Q=(before["r_Q"] - after["r_Q"]) + extra_rQ_drop,
        C_T=before["C_T"] - after["C_T"],
        I1_fx_gain=after["I1_fx"] - before["I1_fx"],
        I1_fa_gain=after["I1_fa"] - before["I1_fa"],
        I1_r1_gain=after["I1_r1"] - before["I1_r1"],
        ext_const_edges=ext_const,
        ext_ct_risk=ct_risk[0],
        n6_saved_i1=n6_saved_i1,
        move_desc=move_desc,
    )
    return RQSim(c, dv, valid=True)


def rq_const(orig: RQCircuit, var: str, val: int, allow_n6: bool = True) -> RQSim:
    if var not in orig.inputs or orig.total_outdeg(var) == 0:
        return RQSim(orig, RQDelta(1), valid=False)
    before = orig.features()
    c = orig.clone()
    return rq_normalize(before, c, 1, {var: val}, f"const({var}={val})", allow_n6=allow_n6)


def rq_affine_local(
    orig: RQCircuit,
    gn: str,
    val: int,
    allow_all_rq: bool = True,
    allow_n6: bool = True,
    allow_arity2_all_rq: bool = False,
) -> List[RQSim]:
    """
    Affine substitution on local linear-prefix XOR gate G := val.
    On Quadratic Dispersers (`allow_all_rq=True`):
      - If G has an unmarked input x_u in supp(G), eliminate x_u (Delta r_Q = 0).
      - If ALL inputs in supp(G) are in R(Q), eliminate any x_1 in supp(G):
        x_1 leaves R(Q) (Delta r_Q = +1!), and ZERO new variables enter R(Q)!
    On Strict Affine Dispersers (`allow_all_rq=False`):
      - If `allow_arity2_all_rq=True` (Delta-Q-Graph Lemma), arity-2 G = x ^ y is allowed!
      - Arity >= 3 all-R(Q) affine substitutions are forbidden!
    """
    if gn not in orig.gates or orig.gates[gn].op != "XOR":
        return []
    supp = orig.linear_support(gn)
    if not supp:
        return []
    g = orig.gates[gn]
    sims: List[RQSim] = []

    # Case 1: G = x ^ y (two local primary inputs)
    if g.left in orig.inputs and g.right in orig.inputs:
        x, y = g.left, g.right
        rx, ry = orig.inputs[x].in_RQ, orig.inputs[y].in_RQ
        if rx and ry and not (allow_all_rq or allow_arity2_all_rq):
            return []
        if not rx and ry:
            cands = [(x, y)]
        elif rx and not ry:
            cands = [(y, x)]
        else:
            cands = [(x, y), (y, x)]
        for elim, keep in cands:
            before = orig.features()
            c = orig.clone()
            neg = bool(val ^ g.const_val)
            ed_e = c.inputs[elim].ext_deg
            ed_g = c.gates[gn].ext_deg
            c.inputs[elim].ext_deg = 0
            c.inputs[keep].ext_deg += ed_e
            del c.gates[gn]; c.gate_order.remove(gn)
            _rq_replace(c, elim, keep, neg)
            r = rq_normalize(before, c, 1, {gn: val}, f"aff({gn}={val},{elim}<-{keep}^{int(neg)})",
                             allow_n6=allow_n6, extra_ext_const=ed_g)
            if r.valid:
                sims.append(r)
        return sims

    # Case 2: Direct local input x_p feeding G = x_p ^ w_other
    # First prefer unmarked x_p; if all in R(Q) and allow_all_rq, eliminate R(Q) input (only if w_other all in R(Q)!)
    for want_unmarked in (True, False):
        if (not want_unmarked) and (not allow_all_rq):
            continue
        for si, so in ((g.left, g.right), (g.right, g.left)):
            if si not in orig.inputs: continue
            if want_unmarked and orig.inputs[si].in_RQ: continue
            if (not want_unmarked) and (not orig.inputs[si].in_RQ): continue
            sup_o = orig.linear_support(so)
            if sup_o is None or si in sup_o: continue
            if not want_unmarked:
                all_o_rq = all(
                    (w in orig.inputs and orig.inputs[w].in_RQ)
                    or (w in orig.ext_wires and orig.ext_wires[w].all_supp_in_RQ)
                    for w in sup_o
                )
                if not all_o_rq: continue
            before = orig.features()
            c = orig.clone()
            neg = bool(val ^ g.const_val)
            ed_e = c.inputs[si].ext_deg
            ed_g = c.gates[gn].ext_deg
            c.inputs[si].ext_deg = 0
            if so in c.gates: c.gates[so].ext_deg += ed_e
            elif so in c.inputs: c.inputs[so].ext_deg += ed_e
            elif so in c.ext_wires: c.ext_wires[so].ext_deg += ed_e
            del c.gates[gn]; c.gate_order.remove(gn)
            _rq_replace(c, si, so, neg)
            r = rq_normalize(before, c, 1, {gn: val}, f"aff({gn}={val},{si}<-{so}^{int(neg)})",
                             allow_n6=allow_n6, extra_ext_const=ed_g)
            if r.valid:
                sims.append(r)
        if sims:
            return sims

    # Case 3: Deeper linear-prefix gate G (path reversal to an eligible input in supp(G))
    all_rq = all(
        (w in orig.inputs and orig.inputs[w].in_RQ)
        or (w in orig.ext_wires and orig.ext_wires[w].all_supp_in_RQ)
        for w in supp
    )
    if all_rq and not allow_all_rq:
        return []
    if any(w in orig.ext_wires and orig.ext_wires[w].kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1) for w in (g.left, g.right)) or (
        g.left in orig.gates or g.right in orig.gates
    ):
        before = orig.features()
        c = orig.clone()
        ed_g = c.gates[gn].ext_deg
        del c.gates[gn]; c.gate_order.remove(gn)
        local_supp_cands = [w for w in supp if w in c.inputs and (all_rq or not c.inputs[w].in_RQ)]
        if local_supp_cands:
            xp = local_supp_cands[0]
            c.inputs[xp].ext_deg = 0
            rw_name = f"ext_rw_{xp}"
            c.ext_wires[rw_name] = RQExtWire(rw_name, EXT_LIN_GATE, ext_deg=1)
            _rq_replace(c, xp, rw_name, False)
            r = rq_normalize(before, c, 1, {gn: val}, f"aff_pathrev({gn}={val},elim={xp})",
                             allow_n6=allow_n6, extra_ext_const=ed_g)
            if r.valid:
                sims.append(r)
        else:
            r = rq_normalize(before, c, 1, {gn: val}, f"aff_pathrev({gn}={val})",
                             allow_n6=allow_n6, extra_ext_const=ed_g,
                             extra_dead_i=1, extra_rQ_drop=(1 if all_rq else 0))
            if r.valid:
                sims.append(r)
    return sims


def rq_affine_ext(orig: RQCircuit, ename: str, val: int, allow_all_rq: bool = True, allow_n6: bool = True) -> RQSim:
    if ename not in orig.ext_wires:
        return RQSim(orig, RQDelta(1), valid=False)
    ew = orig.ext_wires[ename]
    if ew.kind not in (EXT_LIN_GATE, EXT_LIN_GATE_D1) or orig.total_outdeg(ename) == 0:
        return RQSim(orig, RQDelta(1), valid=False)
    if ew.all_supp_in_RQ and not allow_all_rq:
        return RQSim(orig, RQDelta(1), valid=False)
    before = orig.features()
    c = orig.clone()
    ed = c.ext_wires[ename].ext_deg
    c.ext_wires[ename].ext_deg = 0
    return rq_normalize(
        before, c, 1, {ename: val}, f"aff_ext({ename}={val})",
        allow_n6=allow_n6, extra_ext_const=ed,
        extra_dead_i=1, extra_rQ_drop=(1 if ew.all_supp_in_RQ else 0), extra_g_xor=1,
    )


def rq_quad(orig: RQCircuit, z_wire: str, b_gate: str, val: int, allow_rq_rhs: bool = True, allow_n6: bool = True) -> RQSim:
    """
    Quadratic substitution z <- M ^ val (Delta S = 1).
    - On Quadratic Dispersers (`allow_rq_rhs=True`): ONLY requires z not in R(Q)!
      x and y MAY already be in R(Q) (and any newly added x/y increases |R(Q)| by 1 each)!
    - On Strict Read-Once Affine Dispersers (`allow_rq_rhs=False`): requires x, y, z ALL not in R(Q)!
    - Paul's Rule N6 Payoff: If z is an unmarked deg-1 input feeding B = M ^ z, AND B has
      ext_deg(B) >= 2 (with 0 local consumers, i.e., all consumers of B are external),
      Rule N6 guarantees that AT LEAST ONE external consumer of B is NOT an I1_free-XOR gate
      (or is an AND gate that gives +1 extra gate on the right choice of `val`), so we credit
      `n6_saved_i1 = 1`!
    """
    if b_gate not in orig.gates: return RQSim(orig, RQDelta(1), valid=False)
    bg = orig.gates[b_gate]
    if bg.op != "XOR" or z_wire not in (bg.left, bg.right): return RQSim(orig, RQDelta(1), valid=False)
    m_name = bg.right if bg.left == z_wire else bg.left
    if m_name not in orig.gates: return RQSim(orig, RQDelta(1), valid=False)
    mg = orig.gates[m_name]
    if mg.op != "AND" or mg.left not in orig.inputs or mg.right not in orig.inputs:
        return RQSim(orig, RQDelta(1), valid=False)
    x, y = mg.left, mg.right
    if x == y or z_wire in (x, y): return RQSim(orig, RQDelta(1), valid=False)
    if (not allow_rq_rhs) and (orig.inputs[x].in_RQ or orig.inputs[y].in_RQ):
        return RQSim(orig, RQDelta(1), valid=False)

    is_loc_z = z_wire in orig.inputs
    is_ext_z = z_wire in orig.ext_wires and orig.ext_wires[z_wire].kind == EXT_I1_FX
    if is_loc_z:
        if orig.inputs[z_wire].in_RQ: return RQSim(orig, RQDelta(1), valid=False)
    elif not is_ext_z:
        return RQSim(orig, RQDelta(1), valid=False)

    # Check if N6 applies to B's unmodeled external consumers!
    z_is_deg1_unmarked = (
        (is_loc_z and orig.total_outdeg(z_wire) == 1)
        or is_ext_z
    )
    b_local_cons = orig.consumers_of(b_gate)
    n6_saved = 0
    if allow_n6 and z_is_deg1_unmarked and bg.ext_deg >= 2 and len(b_local_cons) == 0:
        n6_saved = 1

    before = orig.features()
    c = orig.clone()
    neg = bool(val ^ bg.const_val)
    ed_b = c.gates[b_gate].ext_deg

    # Mark x, y in R(Q) (any already in R(Q) stays True -> Delta r_Q counts ONLY newly marked ones!)
    c.inputs[x].in_RQ = True
    c.inputs[y].in_RQ = True

    del c.gates[b_gate]; c.gate_order.remove(b_gate)
    extra_i = 0
    if is_loc_z:
        ed_z = c.inputs[z_wire].ext_deg
        c.inputs[z_wire].ext_deg = 0
        c.gates[m_name].ext_deg += ed_z
        _rq_replace(c, z_wire, m_name, neg)
    else:
        extra_i = 1

    return rq_normalize(
        before, c, 1, {b_gate: val}, f"quad({z_wire}<-{m_name}^{int(neg)},{b_gate}={val})",
        allow_n6=allow_n6, extra_ext_const=ed_b, extra_dead_i=extra_i, n6_saved_i1=n6_saved,
    )


def rq_rewire_fo2_xor(orig: RQCircuit, gn: str, pv: str) -> Optional[RQCircuit]:
    """Paul's Fan-Out-2 XOR Rewiring (zero-cost invertible basis change x' := x ^ w)."""
    if gn not in orig.gates or pv not in orig.inputs: return None
    g = orig.gates[gn]
    if g.op != "XOR" or orig.inputs[pv].in_RQ or pv not in (g.left, g.right): return None
    w = g.right if g.left == pv else g.left
    lin = orig.linear_prefix_wires()
    if w not in lin: return None
    sup_w = orig.linear_support(w)
    if sup_w is None or pv in sup_w: return None
    cons = orig.consumers_of(pv)
    if orig.inputs[pv].ext_deg != 0 or len(cons) != 2: return None
    og_name = cons[0] if cons[1] == gn else cons[1]
    # Check cycle-free
    vis: Set[str] = set(); stk = [w]
    while stk:
        u = stk.pop()
        if u in vis: continue
        vis.add(u)
        if u in orig.gates: stk.extend([orig.gates[u].left, orig.gates[u].right])
    if og_name in vis: return None

    c = orig.clone()
    gc = c.gates[gn]; ed_g = gc.ext_deg; cv = gc.const_val
    new_gn = f"rw_{c.next_gid}"; c.next_gid += 1
    del c.gates[gn]; c.gate_order.remove(gn)
    og = c.gates[og_name]
    if og.left == pv: og.left = new_gn
    if og.right == pv: og.right = new_gn
    _rq_replace(c, gn, pv, False)
    c.inputs[pv].ext_deg = ed_g
    idx = c.gate_order.index(og_name)
    c.gates[new_gn] = RQGate(new_gn, "XOR", pv, w, const_val=cv, ext_deg=0)
    c.gate_order.insert(idx, new_gn)
    return c


def rq_enum_1step(
    orig: RQCircuit,
    allow_all_rq_aff: bool = True,
    allow_rq_rhs_quad: bool = True,
    enable_rewire: bool = True,
    enable_quad: bool = True,
    allow_n6: bool = True,
    allow_arity2_all_rq_aff: bool = False,
) -> List[RQSim]:
    out: List[RQSim] = []
    for iname in orig.inputs:
        if orig.total_outdeg(iname) > 0:
            for val in (0, 1):
                r = rq_const(orig, iname, val, allow_n6=allow_n6)
                if r.valid: out.append(r)
    lin = orig.linear_prefix_wires()
    for gn in orig.gate_order:
        if gn in lin and orig.gates[gn].op == "XOR":
            for val in (0, 1):
                for r in rq_affine_local(
                    orig, gn, val,
                    allow_all_rq=allow_all_rq_aff,
                    allow_n6=allow_n6,
                    allow_arity2_all_rq=allow_arity2_all_rq_aff,
                ):
                    if r.valid: out.append(r)
    for en, ew in orig.ext_wires.items():
        if ew.kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1) and orig.total_outdeg(en) > 0:
            for val in (0, 1):
                r = rq_affine_ext(orig, en, val, allow_all_rq=allow_all_rq_aff, allow_n6=allow_n6)
                if r.valid: out.append(r)
    if enable_rewire:
        before = orig.features()
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR": continue
            for pv in (g.left, g.right):
                rw = rq_rewire_fo2_xor(orig, gn, pv)
                if rw is None: continue
                for iname in rw.inputs:
                    if rw.total_outdeg(iname) > 0:
                        for val in (0, 1):
                            r = rq_normalize(before, rw.clone(), 1, {iname: val},
                                             f"rewire({gn},{pv})+const({iname}={val})", allow_n6=allow_n6)
                            if r.valid: out.append(r)
    if enable_quad:
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR": continue
            for zc in (g.left, g.right):
                for val in (0, 1):
                    r = rq_quad(orig, zc, gn, val, allow_rq_rhs=allow_rq_rhs_quad, allow_n6=allow_n6)
                    if r.valid: out.append(r)
    return out


def rq_enum_all(
    orig: RQCircuit,
    allow_all_rq_aff: bool = True,
    allow_rq_rhs_quad: bool = True,
    enable_rewire: bool = True,
    enable_quad: bool = True,
    enable_2var: bool = True,
    allow_n6: bool = True,
    allow_arity2_all_rq_aff: bool = False,
) -> List[RQDelta]:
    s1 = rq_enum_1step(
        orig, allow_all_rq_aff, allow_rq_rhs_quad, enable_rewire, enable_quad, allow_n6, allow_arity2_all_rq_aff
    )
    all_d: List[RQDelta] = [r.delta for r in s1]
    if enable_2var:
        for r1 in s1:
            c1 = r1.circuit
            if not any(c1.total_outdeg(i) > 0 for i in c1.inputs): continue
            d1 = r1.delta
            s2 = rq_enum_1step(
                c1, allow_all_rq_aff, allow_rq_rhs_quad, False, enable_quad, allow_n6, allow_arity2_all_rq_aff
            )
            for r2 in s2:
                d2 = r2.delta
                all_d.append(RQDelta(
                    delta_S=d1.delta_S + d2.delta_S,
                    g_and=d1.g_and + d2.g_and,
                    g_xor=d1.g_xor + d2.g_xor,
                    i_active=d1.i_active + d2.i_active,
                    r_Q=d1.r_Q + d2.r_Q,
                    C_T=d1.C_T + d2.C_T,
                    I1_fx_gain=d1.I1_fx_gain + d2.I1_fx_gain,
                    I1_fa_gain=d1.I1_fa_gain + d2.I1_fa_gain,
                    I1_r1_gain=d1.I1_r1_gain + d2.I1_r1_gain,
                    ext_const_edges=d1.ext_const_edges + d2.ext_const_edges,
                    ext_ct_risk=d1.ext_ct_risk + d2.ext_ct_risk,
                    n6_saved_i1=d1.n6_saved_i1 + d2.n6_saved_i1,
                    move_desc=f"{d1.move_desc} ; {d2.move_desc}",
                ))
    uniq: Dict[Tuple, RQDelta] = {}
    for d in all_d:
        key = (
            d.delta_S, d.g_and, d.g_xor, d.i_active, d.r_Q, d.C_T,
            d.I1_fx_gain, d.I1_fa_gain, d.I1_r1_gain,
            d.ext_const_edges, d.ext_ct_risk, d.n6_saved_i1,
        )
        if key not in uniq or len(d.move_desc) < len(uniq[key].move_desc):
            uniq[key] = d
    return list(uniq.values())


# =============================================================================
# 3. Exhaustive Case Tree + 2,500+ Randomized/Systematic Normalized Attacker DAGs!
# =============================================================================

def build_rq_exhaustive_tree(include_all_rq_linear: bool = True) -> Dict[str, RQCircuit]:
    cases: Dict[str, RQCircuit] = {}

    # P1: Minimal AND-gate M with deg-1 primary input x (both bout=1,2 and XOR/AND_NC)
    for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
        for dy in (1, 2):
            for be in (EXT_NL_GATE, EXT_I1_FX):
                for b_out in (1, 2):
                    c = RQCircuit()
                    c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c.ext_wires["wb"] = RQExtWire("wb", be, ext_deg=0 if "I1" in be else 1)
                    c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=b_out)
                    c.gate_order = ["M", "B"]
                    if dy == 2:
                        c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                        c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=2)
                        c.gate_order.append("Gy")
                    cases[f"P1_dy{dy}_bo{b_out}_rx{int(rx)}_ry{int(ry)}_{be}"] = c

    # P1c: M = x & G1 (deg(x)=1, G1 linear gate, BOTH rx in {0, 1}!)
    for rx in (False, True):
        for g1d in (1, 2):
            for g1rq in (False, True):
                c = RQCircuit()
                c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                c.ext_wires["G1"] = RQExtWire("G1", EXT_LIN_GATE_D1 if g1d == 1 else EXT_LIN_GATE,
                                              ext_deg=0 if g1d == 1 else 1, all_supp_in_RQ=g1rq)
                c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FX, ext_deg=0)
                c.gates["M"] = RQGate("M", "AND", "x", "G1", 0, 0, 0, ext_deg=0)
                c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gate_order = ["M", "B"]
                cases[f"P1c_rx{int(rx)}_g1d{g1d}_g1rq{int(g1rq)}"] = c

    # P2a: M = G1 & G2 (both linear-prefix XOR gates, including ALL-R(Q) arity 2, 3, 4!)
    for d1, d2 in ((1, 1), (1, 2), (2, 2)):
        for r1, r2 in ((False, False), (True, False), (True, True)):
            if (r1 and r2) and not include_all_rq_linear:
                continue
            for be in (EXT_NL_GATE, EXT_I1_FX):
                c = RQCircuit()
                c.ext_wires["G1"] = RQExtWire("G1", EXT_LIN_GATE_D1 if d1 == 1 else EXT_LIN_GATE,
                                              ext_deg=0 if d1 == 1 else 1, all_supp_in_RQ=r1)
                c.ext_wires["G2"] = RQExtWire("G2", EXT_LIN_GATE_D1 if d2 == 1 else EXT_LIN_GATE,
                                              ext_deg=0 if d2 == 1 else 1, all_supp_in_RQ=r2)
                c.ext_wires["wb"] = RQExtWire("wb", be, ext_deg=0 if "I1" in be else 1)
                c.gates["M"] = RQGate("M", "AND", "G1", "G2", 0, 0, 0, ext_deg=0)
                c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gate_order = ["M", "B"]
                cases[f"P2a_d{d1}_{d2}_r{int(r1)}_{int(r2)}_{be}"] = c

    # Explicit concrete ALL-R(Q) linear-prefix arity 2, 3, 4 gates (Killer Check #6!)
    if include_all_rq_linear:
        for arity in (2, 3, 4):
            c = RQCircuit()
            for k in range(1, arity + 1):
                c.inputs[f"x{k}"] = RQInput(f"x{k}", ext_deg=1, in_RQ=True)
            c.gates["L1"] = RQGate("L1", "XOR", "x1", "x2", ext_deg=0)
            c.gate_order = ["L1"]
            prev = "L1"
            for k in range(3, arity + 1):
                ln = f"L{k-1}"
                c.gates[ln] = RQGate(ln, "XOR", prev, f"x{k}", ext_deg=0)
                c.gate_order.append(ln)
                prev = ln
            c.ext_wires["G2"] = RQExtWire("G2", EXT_LIN_GATE_D1, ext_deg=0, all_supp_in_RQ=True)
            c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FX, ext_deg=0)
            c.gates["M"] = RQGate("M", "AND", prev, "G2", 0, 0, 0, ext_deg=0)
            c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order.extend(["M", "B"])
            cases[f"P2a_ALL_RQ_arity{arity}"] = c

    # P2b: M = G1 & y (linear gate + primary input deg >= 2)
    for d1 in (1, 2):
        for dy in (2, 3):
            for r1, ry in ((False, False), (True, False), (True, True)):
                c = RQCircuit()
                c.inputs["y"] = RQInput("y", ext_deg=dy - 2, in_RQ=ry)
                c.ext_wires["G1"] = RQExtWire("G1", EXT_LIN_GATE_D1 if d1 == 1 else EXT_LIN_GATE,
                                              ext_deg=0 if d1 == 1 else 1, all_supp_in_RQ=r1)
                c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FX, ext_deg=0)
                c.gates["M"] = RQGate("M", "AND", "G1", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=2)
                c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gate_order = ["M", "Gy", "B"]
                cases[f"P2b_d1{d1}_dy{dy}_r1{int(r1)}_ry{int(ry)}"] = c

    # P2c (deg(x) >= 3) & P2d (outdeg(M) >= 2)
    for dx, dy in ((3, 2), (3, 3)):
        for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
            c = RQCircuit()
            c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
            c.inputs["y"] = RQInput("y", ext_deg=dy - 2, in_RQ=ry)
            c.ext_wires["wx1"] = RQExtWire("wx1", EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wx2"] = RQExtWire("wx2", EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FX, ext_deg=0)
            c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["Gx1"] = RQGate("Gx1", "XOR", "x", "wx1", ext_deg=1)
            c.gates["Gx2"] = RQGate("Gx2", "XOR", "x", "wx2", ext_deg=1)
            c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
            c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["M", "Gx1", "Gx2", "Gy", "B"]
            cases[f"P2c_dx{dx}_dy{dy}_r{int(rx)}{int(ry)}"] = c

    for mout in (2, 3):
        for rx, ry in ((False, False), (True, False), (True, True)):
            c = RQCircuit()
            c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
            c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
            c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
            c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
            c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
            c.gate_order = ["M", "Gx", "Gy"]
            for k in range(mout):
                c.ext_wires[f"wb{k}"] = RQExtWire(f"wb{k}", EXT_I1_FX, ext_deg=0)
                c.gates[f"B{k}"] = RQGate(f"B{k}", "XOR", "M", f"wb{k}", ext_deg=2)
                c.gate_order.append(f"B{k}")
            cases[f"P2d_mout{mout}_r{int(rx)}{int(ry)}"] = c

    # P3a (shared troubled pair, 4-cycle, double xy), P3b (linear Gx), P3c/d (ctrl-matching)
    for opp in (0, 1):
        for rxyz in ((False, False, False), (True, True, True)):
            c = RQCircuit()
            for nm, rv in zip(("x", "y", "z"), rxyz):
                c.inputs[nm] = RQInput(nm, ext_deg=0, in_RQ=rv)
            for ew in ("wy", "wz"): c.ext_wires[ew] = RQExtWire(ew, EXT_NL_GATE, ext_deg=1)
            c.ext_wires["wb1"] = RQExtWire("wb1", EXT_I1_FX, ext_deg=0)
            c.ext_wires["wb2"] = RQExtWire("wb2", EXT_I1_FX, ext_deg=0)
            c.gates["M1"] = RQGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["M2"] = RQGate("M2", "AND", "x", "z", opp, 0, 0, ext_deg=0)
            c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
            c.gates["Gz"] = RQGate("Gz", "XOR", "z", "wz", ext_deg=1)
            c.gates["B1"] = RQGate("B1", "XOR", "M1", "wb1", ext_deg=2)
            c.gates["B2"] = RQGate("B2", "XOR", "M2", "wb2", ext_deg=2)
            c.gate_order = ["M1", "M2", "Gy", "Gz", "B1", "B2"]
            cases[f"P3a_pair_opp{opp}_r{int(rxyz[0])}"] = c

    for b_ext in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
        for r4 in (False, True):
            c = RQCircuit()
            for v in ("x1", "x2", "x3", "x4"): c.inputs[v] = RQInput(v, ext_deg=0, in_RQ=r4)
            c.gates["M1"] = RQGate("M1", "AND", "x1", "x2", 0, 0, 0, ext_deg=0)
            c.gates["M2"] = RQGate("M2", "AND", "x2", "x3", 1, 0, 0, ext_deg=0)
            c.gates["M3"] = RQGate("M3", "AND", "x3", "x4", 1, 0, 0, ext_deg=0)
            c.gates["M4"] = RQGate("M4", "AND", "x4", "x1", 1, 1, 0, ext_deg=0)
            c.gate_order = ["M1", "M2", "M3", "M4"]
            for k in range(1, 5):
                c.ext_wires[f"wb{k}"] = RQExtWire(f"wb{k}", b_ext, ext_deg=0 if "I1" in b_ext else 1)
                c.gates[f"B{k}"] = RQGate(f"B{k}", "XOR", f"M{k}", f"wb{k}", ext_deg=2)
                c.gate_order.append(f"B{k}")
            cases[f"P3a_cycle4_{b_ext}_r{int(r4)}"] = c

    for b1k in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
        for b2k in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
            if b2k < b1k: continue
            for rx, ry in ((False, False), (True, False), (True, True)):
                c = RQCircuit()
                c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                c.ext_wires["wb1"] = RQExtWire("wb1", b1k, ext_deg=0 if "I1" in b1k else 1)
                c.ext_wires["wb2"] = RQExtWire("wb2", b2k, ext_deg=0 if "I1" in b2k else 1)
                c.gates["M1"] = RQGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["M2"] = RQGate("M2", "AND", "x", "y", 1, 1, 0, ext_deg=0)
                c.gates["B1"] = RQGate("B1", "XOR", "M1", "wb1", ext_deg=2)
                c.gates["B2"] = RQGate("B2", "XOR", "M2", "wb2", ext_deg=2)
                c.gate_order = ["M1", "M2", "B1", "B2"]
                cases[f"P3a_double_{b1k}_{b2k}_r{int(rx)}{int(ry)}"] = c

    # P3b: Troubled M = x & y with linear Gx = x ^ z (ALL rz in {0,1} and B in {XOR, AND_NC}!)
    for gx_out in (1, 2):
        for dz in (2, 3):
            for be in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
                for b_op in ("XOR", "AND_NC"):
                    for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
                        for rz in (False, True):
                            c = RQCircuit()
                            c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                            c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                            c.inputs["z"] = RQInput("z", ext_deg=dz - 1, in_RQ=rz)
                            c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                            if b_op == "AND_NC" and be == EXT_I1_FX:
                                c.inputs["zb"] = RQInput("zb", ext_deg=0, in_RQ=False, ext_consumer_kind="NL_AND")
                                wb_n = "zb"
                            else:
                                c.ext_wires["wb"] = RQExtWire("wb", be, ext_deg=0 if "I1" in be else 1)
                                wb_n = "wb"
                            c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                            c.gates["Gx"] = RQGate("Gx", "XOR", "x", "z", ext_deg=gx_out)
                            c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                            c.gates["B"] = (
                                RQGate("B", "XOR", "M", wb_n, ext_deg=2)
                                if b_op == "XOR"
                                else RQGate("B", "AND", "M", wb_n, 1, 0, 0, ext_deg=2)
                            )
                            c.gate_order = ["M", "Gx", "Gy", "B"]
                            cases[f"P3b_fo{gx_out}_dz{dz}_{b_op}_{be}_r{int(rx)}{int(ry)}{int(rz)}"] = c

    # P3c (same-ctrl side AND gate Gx) & P3d (ctrl-matching consumer B = M & wb)
    for rx, ry in ((False, False), (True, False), (True, True)):
        c = RQCircuit()
        c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
        c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
        c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FX, ext_deg=0)
        c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = RQGate("Gx", "AND", "x", "wx", 0, 0, 0, ext_deg=1)  # SAME ctrl as M!
        c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2)
        c.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3c_same_ctrl_Gx_r{int(rx)}{int(ry)}"] = c

        c2 = RQCircuit()
        c2.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
        c2.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
        c2.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
        c2.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
        c2.ext_wires["wb"] = RQExtWire("wb", EXT_I1_FA, ext_deg=0)
        c2.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c2.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
        c2.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c2.gates["B"] = RQGate("B", "AND", "M", "wb", 0, 0, 0, ext_deg=1)  # ctrl_M == const_out(M) == 0!
        c2.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3d_ctrl_B_r{int(rx)}{int(ry)}"] = c2

    # P4 RESIDUAL HARD CORE: ALL 2^3 = 8 R(Q) bitmasks on (x, y, z) + ALL consumer shapes!
    for gx_m, gy_m in (("NL_XOR", "NL_XOR"), ("NL_XOR", "NL_AND_OPP"), ("NL_AND_OPP", "NL_AND_OPP")):
        # P4A: B = M ^ wb (or non-ctrl AND) with wb = EXT_NL_GATE
        for b_op in ("XOR", "AND_NC"):
            for rx, ry in ((False, False), (True, False), (True, True)):
                c = RQCircuit()
                c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wb"] = RQExtWire("wb", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else RQGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else RQGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2) if b_op == "XOR" else RQGate("B", "AND", "M", "wb", 1, 0, 0, ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy", "B"]
                cases[f"P4A_{gx_m}_{gy_m}_{b_op}_r{int(rx)}{int(ry)}"] = c

        # P4B/C: B = M ^ z (z deg-1 input, rz in {False, True}, ALL rx, ry in {False, True}!)
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for b_shape in ("bout2", "bout3", "bout1_ext", "bout1_C_XOR_NL", "bout1_C_AND_c0", "bout1_C_AND_c1"):
                    c = RQCircuit()
                    c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz, ext_consumer_kind="NL_XOR")
                    c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else RQGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                    c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else RQGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                    c.gate_order = ["M", "Gx", "Gy"]
                    if b_shape == "bout2":
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=2)
                        c.gate_order.append("B")
                    elif b_shape == "bout3":
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=3)
                        c.gate_order.append("B")
                    elif b_shape == "bout1_ext":
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=1)
                        c.gate_order.append("B")
                    elif b_shape == "bout1_C_XOR_NL":
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=0)
                        c.ext_wires["wc"] = RQExtWire("wc", EXT_NL_GATE, ext_deg=1)
                        c.gates["C"] = RQGate("C", "XOR", "B", "wc", ext_deg=2)
                        c.gate_order.extend(["B", "C"])
                    else:
                        cc = 0 if b_shape.endswith("c0") else 1
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=0)
                        c.ext_wires["wc"] = RQExtWire("wc", EXT_NL_GATE, ext_deg=1)
                        c.gates["C"] = RQGate("C", "AND", "B", "wc", cc, 0, 0, ext_deg=1)
                        c.gate_order.extend(["B", "C"])
                    cases[f"P4BC_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}_{b_shape}"] = c

        # P4_AND_B: B = (~M) & z (non-ctrl AND gate with z deg-1!)
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for b_out in (1, 2):
                    c = RQCircuit()
                    c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz, ext_consumer_kind="NL_AND")
                    c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else RQGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                    c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else RQGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                    c.gates["B"] = RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=b_out)
                    c.gate_order = ["M", "Gx", "Gy", "B"]
                    cases[f"P4AND_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}_bo{b_out}"] = c

        # P4BC_dz2: B = M ^ z where z has deg(z) = 2 (feeding B and Gz = z ^ wz)
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                c = RQCircuit()
                c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                c.ext_wires["wz"] = RQExtWire("wz", EXT_NL_GATE, ext_deg=1)
                c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else RQGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else RQGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                c.gates["Gz"] = RQGate("Gz", "XOR", "z", "wz", ext_deg=1)
                c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy", "Gz", "B"]
                cases[f"P4BC_dz2_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}"] = c

    return cases


def generate_massive_normalized_attacker_pool(seed: int = 2026, enforce_n6: bool = True) -> List[Tuple[str, RQCircuit]]:
    """
    Generate 2,500+ concrete, programmatically verified N1-N6-normalized local B_2 DAGs
    covering systematic depth-2/3 neighborhoods AND randomized adversarial topologies!
    """
    rng = random.Random(seed)
    pool: List[Tuple[str, RQCircuit]] = []
    seen_sigs: Set[str] = set()

    def try_add(name: str, c: RQCircuit) -> None:
        ok, _ = c.is_normalized(enforce_n6=enforce_n6)
        if not ok:
            return
        # Canonical lightweight signature
        sig = (
            tuple((n, inp.ext_deg, inp.in_RQ) for n, inp in sorted(c.inputs.items())),
            tuple((gn, c.gates[gn].op, c.gates[gn].left, c.gates[gn].right,
                   c.gates[gn].ctrl_l, c.gates[gn].ctrl_r, c.gates[gn].ext_deg) for gn in c.gate_order),
            tuple((en, ew.kind, ew.ext_deg, ew.all_supp_in_RQ) for en, ew in sorted(c.ext_wires.items())),
        )
        skey = repr(sig)
        if skey in seen_sigs:
            return
        seen_sigs.add(skey)
        pool.append((name, c))

    # 1. Systematic Depth-3 Fan-Out-2 Diamond & Mixed-Consumer Enumeration (ALL legal combos!)
    # B = M ^ z (or (~M) & z) with outdeg(B) == 2 feeding EXPLICIT local consumers C1, C2
    # where C1, C2 in {XOR, AND_c0, AND_c1} and w1, w2 in {EXT_NL_GATE, EXT_I1_FX, EXT_I1_FA, EXT_I1_R, Gx, Gy, x, y}!
    ext_w_choices = [EXT_NL_GATE, EXT_I1_FX, EXT_I1_FA, EXT_I1_R]
    for b_op in ("XOR", "AND_NC"):
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for c1_op in ("XOR", "AND_c0", "AND_c1"):
                    for c2_op in ("XOR", "AND_c0", "AND_c1"):
                        if c2_op < c1_op: continue
                        for w1_k in ext_w_choices:
                            for w2_k in ext_w_choices:
                                if c1_op == c2_op and w2_k < w1_k: continue
                                c = RQCircuit()
                                c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                                c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                                c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                                c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                                c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                                c.ext_wires["w1"] = RQExtWire("w1", w1_k, ext_deg=0 if "I1" in w1_k else 1)
                                c.ext_wires["w2"] = RQExtWire("w2", w2_k, ext_deg=0 if "I1" in w2_k else 1)
                                c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                                c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
                                c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                                c.gates["B"] = (
                                    RQGate("B", "XOR", "M", "z", ext_deg=0) if b_op == "XOR"
                                    else RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=0)
                                )
                                c.gates["C1"] = (
                                    RQGate("C1", "XOR", "B", "w1", ext_deg=2) if c1_op == "XOR"
                                    else RQGate("C1", "AND", "B", "w1", 0 if c1_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                )
                                c.gates["C2"] = (
                                    RQGate("C2", "XOR", "B", "w2", ext_deg=2) if c2_op == "XOR"
                                    else RQGate("C2", "AND", "B", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                )
                                c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2"]
                                try_add(f"SYS_D3_{b_op}_r{int(rx)}{int(ry)}{int(rz)}_{c1_op}_{c2_op}_{w1_k}_{w2_k}", c)

    # 2. Systematic Local Gate-Sharing Overlaps (B feeds Gx! Gx feeds B! Gx=Gy! Shared w!)
    for share_mode in ("B_to_Gx_fo2", "Gx_to_B", "shared_wx_wy", "B_to_C_to_Gx", "fo2_Gx_to_H1H2"):
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for b_op in ("XOR", "AND_NC"):
                    c = RQCircuit()
                    c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    if share_mode == "B_to_Gx_fo2":
                        c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=1) if b_op == "XOR" else RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=1)
                        c.gates["Gx"] = RQGate("Gx", "XOR", "x", "B", ext_deg=2)
                        c.gate_order = ["M", "Gy", "B", "Gx"]
                    elif share_mode == "Gx_to_B":
                        c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                        c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
                        c.gates["B"] = RQGate("B", "XOR", "M", "Gx", ext_deg=2) if b_op == "XOR" else RQGate("B", "AND", "M", "Gx", 1, 0, 0, ext_deg=2)
                        c.gate_order = ["M", "Gx", "Gy", "B"]
                    elif share_mode == "shared_wx_wy":
                        c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                        del c.ext_wires["wy"]
                        c.ext_wires["w"] = RQExtWire("w", EXT_NL_GATE, ext_deg=1)
                        c.gates["Gx"] = RQGate("Gx", "XOR", "x", "w", ext_deg=1)
                        c.gates["Gy"] = RQGate("Gy", "XOR", "y", "w", ext_deg=1)
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=2) if b_op == "XOR" else RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=2)
                        c.gate_order = ["M", "Gx", "Gy", "B"]
                    elif share_mode == "B_to_C_to_Gx":
                        c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                        c.ext_wires["wc"] = RQExtWire("wc", EXT_NL_GATE, ext_deg=1)
                        c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=0) if b_op == "XOR" else RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=0)
                        c.gates["C"] = RQGate("C", "XOR", "B", "wc", ext_deg=1)
                        c.gates["Gx"] = RQGate("Gx", "XOR", "x", "C", ext_deg=2)
                        c.gate_order = ["M", "Gy", "B", "C", "Gx"]
                    else:
                        c.inputs["z"] = RQInput("z", ext_deg=1, in_RQ=rz)
                        c.ext_wires["w1"] = RQExtWire("w1", EXT_NL_GATE, ext_deg=1)
                        c.ext_wires["w2"] = RQExtWire("w2", EXT_I1_FX, ext_deg=0)
                        c.ext_wires["wb"] = RQExtWire("wb", EXT_I1_R if rz else EXT_I1_FX, ext_deg=0)
                        c.gates["Gx"] = RQGate("Gx", "XOR", "x", "z", ext_deg=0)
                        c.gates["H1"] = RQGate("H1", "XOR", "Gx", "w1", ext_deg=1)
                        c.gates["H2"] = RQGate("H2", "XOR", "Gx", "w2", ext_deg=1)
                        c.gates["B"] = RQGate("B", "XOR", "M", "wb", ext_deg=2) if b_op == "XOR" else RQGate("B", "AND", "M", "wb", 1, 0, 0, ext_deg=2)
                        c.gate_order = ["M", "Gx", "Gy", "H1", "H2", "B"]
                    try_add(f"SYS_SHR_{share_mode}_{b_op}_r{int(rx)}{int(ry)}{int(rz)}", c)

    # 2b. Explicit 3-Gate M -> B -> Gx Chains (NO N6b filter! Testing true 3-gate complexity!)
    for b_op in ("XOR", "AND_NC"):
        for gx_op in ("XOR", "AND_c0", "AND_c1"):
            for gx_ed in (1, 2):
                for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
                    for rz in (False, True):
                        c = RQCircuit()
                        c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                        c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                        c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                        c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                        c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                        c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                        c.gates["B"] = (
                            RQGate("B", "XOR", "M", "z", ext_deg=0)
                            if b_op == "XOR"
                            else RQGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=0)
                        )
                        c.gates["Gx"] = (
                            RQGate("Gx", "XOR", "x", "B", ext_deg=gx_ed)
                            if gx_op == "XOR"
                            else RQGate("Gx", "AND", "x", "B", 0 if gx_op.endswith("0") else 1, 0, 0, ext_deg=gx_ed)
                        )
                        c.gate_order = ["M", "Gy", "B", "Gx"]
                        try_add(f"SYS_3G_{b_op}_{gx_op}_ed{gx_ed}_r{int(rx)}{int(ry)}{int(rz)}", c)

    # 2c. Explicit Shared Consumer D = op(C1, C2) and AND-Consumer D1 = C1 ^ v1 (v1 = EXT_I1_FX)!
    for rx, ry in ((False, False), (True, False), (True, True)):
        for rz in (False, True):
            for c1_ctrl in (0, 1):
                for w2_k in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
                    # Shared D = C1 ^ C2 where C1 = (B ^ c1_ctrl) & w1, C2 = B ^ w2
                    c = RQCircuit()
                    c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                    c.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["w1"] = RQExtWire("w1", EXT_NL_GATE, ext_deg=1)
                    c.ext_wires["w2"] = RQExtWire("w2", w2_k, ext_deg=0 if "I1" in w2_k else 1)
                    c.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
                    c.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    c.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=0)
                    c.gates["C1"] = RQGate("C1", "AND", "B", "w1", c1_ctrl, 0, 0, ext_deg=0)
                    c.gates["C2"] = RQGate("C2", "XOR", "B", "w2", ext_deg=0)
                    c.gates["D"] = RQGate("D", "XOR", "C1", "C2", ext_deg=2)
                    c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2", "D"]
                    try_add(f"SYS_SHD_c{c1_ctrl}_{w2_k}_r{int(rx)}{int(ry)}{int(rz)}", c)

                    # Explicit D1 = C1 ^ v1 (v1 = EXT_I1_FX) on AND consumer C1
                    c2 = RQCircuit()
                    c2.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
                    c2.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
                    c2.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=rz)
                    c2.ext_wires["wx"] = RQExtWire("wx", EXT_NL_GATE, ext_deg=1)
                    c2.ext_wires["wy"] = RQExtWire("wy", EXT_NL_GATE, ext_deg=1)
                    c2.ext_wires["w1"] = RQExtWire("w1", EXT_I1_FA, ext_deg=0)
                    c2.ext_wires["w2"] = RQExtWire("w2", w2_k, ext_deg=0 if "I1" in w2_k else 1)
                    c2.ext_wires["v1"] = RQExtWire("v1", EXT_I1_FX, ext_deg=0)
                    c2.gates["M"] = RQGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c2.gates["Gx"] = RQGate("Gx", "XOR", "x", "wx", ext_deg=1)
                    c2.gates["Gy"] = RQGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    c2.gates["B"] = RQGate("B", "XOR", "M", "z", ext_deg=0)
                    c2.gates["C1"] = RQGate("C1", "AND", "B", "w1", c1_ctrl, 0, 0, ext_deg=0)
                    c2.gates["C2"] = RQGate("C2", "XOR", "B", "w2", ext_deg=2)
                    c2.gates["D1"] = RQGate("D1", "XOR", "C1", "v1", ext_deg=2)
                    c2.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2", "D1"]
                    try_add(f"SYS_ANDD1_c{c1_ctrl}_{w2_k}_r{int(rx)}{int(ry)}{int(rz)}", c2)

    # 3. Randomized Exhaustive 4-to-7-Gate Adversarial DAG Generator (2,000+ unique normalized DAGs!)
    for trial in range(5000):
        if len(pool) >= 3200:
            break
        c = RQCircuit()
        # Base troubled gate M = x & y
        rx = rng.choice([False, True])
        ry = rng.choice([False, True])
        c.inputs["x"] = RQInput("x", ext_deg=0, in_RQ=rx)
        c.inputs["y"] = RQInput("y", ext_deg=0, in_RQ=ry)
        c.gates["M"] = RQGate("M", "AND", "x", "y", rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1), ext_deg=0)
        c.gate_order = ["M"]

        # Optional 2nd troubled gate M2 = u & v
        has_m2 = rng.random() < 0.35
        if has_m2:
            c.inputs["u"] = RQInput("u", ext_deg=1, in_RQ=rng.choice([False, True]))
            c.inputs["v"] = RQInput("v", ext_deg=1, in_RQ=rng.choice([False, True]))
            c.gates["M2"] = RQGate("M2", "AND", "u", "v", rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1), ext_deg=0)
            c.gate_order.append("M2")

        # Side gates Gx, Gy
        for side, var in (("Gx", "x"), ("Gy", "y")):
            op = rng.choice(["XOR", "AND"])
            # Pick other wire
            if has_m2 and rng.random() < 0.35:
                ow = "M2"
            else:
                ew_name = f"w_{side}"
                ew_k = rng.choice([EXT_NL_GATE, EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P])
                c.ext_wires[ew_name] = RQExtWire(ew_name, ew_k, ext_deg=1)
                ow = ew_name
            ed = rng.choice([1, 2])
            if op == "XOR":
                c.gates[side] = RQGate(side, "XOR", var, ow, ext_deg=ed)
            else:
                c.gates[side] = RQGate(side, "AND", var, ow, rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1), ext_deg=1)
            c.gate_order.append(side)

        # Consumer B of M
        b_op = rng.choice(["XOR", "XOR", "AND"])
        z_mode = rng.choice(["I1_FREE", "I1_R", "EXT_NL", "M2_IF_AVAIL", "Gx"])
        if z_mode == "M2_IF_AVAIL" and has_m2 and c.total_outdeg("M2") == 0:
            wb = "M2"
        elif z_mode == "Gx":
            wb = "Gx"
        elif z_mode in ("I1_FREE", "I1_R"):
            c.inputs["z"] = RQInput("z", ext_deg=0, in_RQ=(z_mode == "I1_R"))
            wb = "z"
        else:
            c.ext_wires["wb"] = RQExtWire("wb", EXT_NL_GATE, ext_deg=1)
            wb = "wb"

        # Ensure M2 has a consumer if created
        if has_m2 and c.total_outdeg("M2") == 0:
            c.gates["M2"].ext_deg = 1

        n_b_local = rng.choice([0, 1, 2])
        b_ext_deg = rng.choice([1, 2]) if n_b_local == 0 else (0 if n_b_local == 2 else rng.choice([0, 1]))
        if b_op == "XOR":
            c.gates["B"] = RQGate("B", "XOR", "M", wb, ext_deg=b_ext_deg)
        else:
            c.gates["B"] = RQGate("B", "AND", "M", wb, rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1), ext_deg=b_ext_deg)
        c.gate_order.append("B")

        for ci in range(n_b_local):
            cname = f"C{ci}"
            cop = rng.choice(["XOR", "AND"])
            wk = rng.choice([EXT_NL_GATE, EXT_I1_FX, EXT_I1_FA, EXT_I1_R])
            wn = f"wc{ci}"
            c.ext_wires[wn] = RQExtWire(wn, wk, ext_deg=0 if "I1" in wk else 1)
            if cop == "XOR":
                c.gates[cname] = RQGate(cname, "XOR", "B", wn, ext_deg=rng.choice([1, 2]))
            else:
                c.gates[cname] = RQGate(cname, "AND", "B", wn, rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1), ext_deg=1)
            c.gate_order.append(cname)

        try_add(f"RAND_DAG_{trial}", c)

    return pool


# =============================================================================
# 4. Exact MILP / LP Solver & Exact Rational Fraction Verifier
# =============================================================================

def solve_rq_milp(
    case_moves: Dict[str, List[RQDelta]],
    equal_gate_weights: bool = True,
    use_n6_savings: bool = True,
    enable_RQ: bool = True,
    enable_CT: bool = True,
    enable_I1: bool = True,
    max_alpha_I: float = 10.0,
) -> Tuple[float, Dict[str, float], Dict[str, RQDelta], List[Tuple[str, float]]]:
    case_list = sorted(case_moves.keys())
    # Prune strictly dominated moves
    pruned: Dict[str, List[RQDelta]] = {}
    for cname in case_list:
        mvs = case_moves[cname]
        keep = []
        for i, m1 in enumerate(mvs):
            dom = False
            for j, m2 in enumerate(mvs):
                if i == j or m1.delta_S != m2.delta_S: continue
                if (
                    m2.g_and >= m1.g_and and m2.g_xor >= m1.g_xor and m2.i_active >= m1.i_active
                    and m2.r_Q >= m1.r_Q and m2.C_T >= m1.C_T
                    and m2.I1_fx_gain >= m1.I1_fx_gain and m2.I1_fa_gain >= m1.I1_fa_gain
                    and m2.I1_r1_gain >= m1.I1_r1_gain
                    and m2.ext_const_edges >= m1.ext_const_edges
                    and (m2.ext_const_edges - (m2.n6_saved_i1 if use_n6_savings else 0)) <= (m1.ext_const_edges - (m1.n6_saved_i1 if use_n6_savings else 0))
                    and m2.ext_ct_risk <= m1.ext_ct_risk
                    and (
                        m2.g_and > m1.g_and or m2.g_xor > m1.g_xor or m2.i_active > m1.i_active
                        or m2.r_Q > m1.r_Q or m2.C_T > m1.C_T
                        or m2.I1_fx_gain > m1.I1_fx_gain or m2.I1_fa_gain > m1.I1_fa_gain
                        or m2.I1_r1_gain > m1.I1_r1_gain or m2.ext_ct_risk < m1.ext_ct_risk
                        or m2.ext_const_edges > m1.ext_const_edges
                    )
                ):
                    dom = True; break
            if not dom: keep.append(m1)
        pruned[cname] = keep if keep else mvs[:1]

    n_cont = len(VAR_NAMES)
    offsets: Dict[str, int] = {}
    tot_bin = 0
    for cn in case_list:
        offsets[cn] = n_cont + tot_bin
        tot_bin += len(pruned[cn])
    n_vars = n_cont + tot_bin
    BIG_M = 40.0

    ri, cj, vv, lbs, ubs = [], [], [], [], []
    rc = 0

    def add_row(ent: Dict[int, float], lb: float, ub: float):
        nonlocal rc
        for col, val in ent.items():
            if val != 0.0:
                ri.append(rc); cj.append(col); vv.append(val)
        lbs.append(lb); ubs.append(ub); rc += 1

    for cn in case_list:
        off = offsets[cn]
        add_row({off + k: 1.0 for k in range(len(pruned[cn]))}, 1.0, 1.0)
        for k, dv in enumerate(pruned[cn]):
            zc = off + k
            for r in dv.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings):
                dS = r["delta_S"]
                add_row({
                    VAR_IDX["gamma"]: float(dS),
                    VAR_IDX["w_and"]: -float(r["g_and"]),
                    VAR_IDX["w_xor"]: -float(r["g_xor"]),
                    VAR_IDX["alpha_I"]: float(dS - r["i_active"]),
                    VAR_IDX["alpha_R"]: -float(r["r_Q"]),
                    VAR_IDX["lam_CT"]: 0.5 * float(dS) - float(r["C_T"]),
                    VAR_IDX["beta_fx"]: -float(r["I1_fx"]),
                    VAR_IDX["beta_fa"]: -float(r["I1_fa"]),
                    VAR_IDX["beta_r1"]: -float(r["I1_r1"]),
                    zc: BIG_M,
                }, -np.inf, BIG_M)

    # Soundness constraints
    add_row({VAR_IDX["beta_fx"]: 1.0, VAR_IDX["beta_r1"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["beta_fa"]: 1.0, VAR_IDX["beta_r1"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["alpha_I"]: 1.0, VAR_IDX["beta_fx"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["alpha_I"]: 1.0, VAR_IDX["beta_fa"]: -1.0}, 0.0, np.inf)
    for gw in ("w_and", "w_xor"):
        for bw in ("beta_fx", "beta_fa"):
            add_row({VAR_IDX[gw]: 1.0, VAR_IDX[bw]: -1.0, VAR_IDX["lam_CT"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["w_xor"]: 1.0, VAR_IDX["beta_fx"]: -1.0, VAR_IDX["lam_CT"]: -2.0}, 0.0, np.inf)
    if equal_gate_weights:
        add_row({VAR_IDX["w_and"]: 1.0}, 1.0, 1.0)
        add_row({VAR_IDX["w_xor"]: 1.0}, 1.0, 1.0)

    lb_v = np.zeros(n_vars); ub_v = np.ones(n_vars)
    ub_v[VAR_IDX["gamma"]] = 6.0
    ub_v[VAR_IDX["alpha_I"]] = max_alpha_I
    ub_v[VAR_IDX["alpha_R"]] = 4.0 if enable_RQ else 0.0
    ub_v[VAR_IDX["lam_CT"]] = 1.0 if enable_CT else 0.0
    for bk in ("beta_fx", "beta_fa", "beta_r1"):
        ub_v[VAR_IDX[bk]] = 1.0 if enable_I1 else 0.0

    integ = np.zeros(n_vars, dtype=int); integ[n_cont:] = 1
    c_obj = np.zeros(n_vars); c_obj[VAR_IDX["gamma"]] = -1.0
    A_sp = sp.csc_matrix((vv, (ri, cj)), shape=(rc, n_vars))
    mres = milp(c=c_obj, integrality=integ, bounds=Bounds(lb_v, ub_v),
                constraints=LinearConstraint(A_sp, lbs, ubs), options={"time_limit": 120.0})
    if not mres.success:
        return -1.0, {}, {}, []

    selected = {
        cn: pruned[cn][max(range(len(pruned[cn])), key=lambda k: mres.x[offsets[cn] + k])]
        for cn in case_list
    }

    # Exact fixed LP for crisp duals
    A_ub, b_ub, labels = [], [], []
    for cn, dv in selected.items():
        for ridx, r in enumerate(dv.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)):
            dS = r["delta_S"]
            row = [0.0] * len(VAR_NAMES)
            row[VAR_IDX["gamma"]] = float(dS)
            row[VAR_IDX["w_and"]] = -float(r["g_and"])
            row[VAR_IDX["w_xor"]] = -float(r["g_xor"])
            row[VAR_IDX["alpha_I"]] = float(dS - r["i_active"])
            row[VAR_IDX["alpha_R"]] = -float(r["r_Q"])
            row[VAR_IDX["lam_CT"]] = 0.5 * float(dS) - float(r["C_T"])
            row[VAR_IDX["beta_fx"]] = -float(r["I1_fx"])
            row[VAR_IDX["beta_fa"]] = -float(r["I1_fa"])
            row[VAR_IDX["beta_r1"]] = -float(r["I1_r1"])
            A_ub.append(row); b_ub.append(0.0); labels.append(f"{cn}[{ridx}]")

    def add_ge(d: Dict[str, float], lbl: str):
        row = [0.0] * len(VAR_NAMES)
        for k, v in d.items(): row[VAR_IDX[k]] = -v
        A_ub.append(row); b_ub.append(0.0); labels.append(lbl)

    add_ge({"beta_fx": 1.0, "beta_r1": -1.0}, "SOUND:fx>=r1")
    add_ge({"beta_fa": 1.0, "beta_r1": -1.0}, "SOUND:fa>=r1")
    add_ge({"alpha_I": 1.0, "beta_fx": -1.0}, "SOUND:aI>=fx")
    add_ge({"alpha_I": 1.0, "beta_fa": -1.0}, "SOUND:aI>=fa")
    for gw in ("w_and", "w_xor"):
        for bw in ("beta_fx", "beta_fa"):
            add_ge({gw: 1.0, bw: -1.0, "lam_CT": -1.0}, f"SOUND:flux_{gw}_{bw}")
    add_ge({"w_xor": 1.0, "beta_fx": -1.0, "lam_CT": -2.0}, "SOUND:N4")

    A_eq, b_eq = [], []
    if equal_gate_weights:
        for gw in ("w_and", "w_xor"):
            r = [0.0] * len(VAR_NAMES); r[VAR_IDX[gw]] = 1.0
            A_eq.append(r); b_eq.append(1.0)

    bnds = [
        (0.0, 6.0), (0.0, 1.0), (0.0, 1.0), (0.0, max_alpha_I),
        (0.0, 4.0) if enable_RQ else (0.0, 0.0),
        (0.0, 1.0) if enable_CT else (0.0, 0.0),
        (0.0, 1.0) if enable_I1 else (0.0, 0.0),
        (0.0, 1.0) if enable_I1 else (0.0, 0.0),
        (0.0, 1.0) if enable_I1 else (0.0, 0.0),
    ]
    c_lp = [0.0] * len(VAR_NAMES); c_lp[VAR_IDX["gamma"]] = -1.0
    lres = linprog(c=c_lp, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                   A_eq=np.array(A_eq) if A_eq else None, b_eq=np.array(b_eq) if b_eq else None,
                   bounds=bnds, method="highs")
    if not lres.success:
        return -1.0, {}, selected, []
    params = {n: float(lres.x[i]) for i, n in enumerate(VAR_NAMES)}
    duals = []
    if hasattr(lres, "ineqlin") and lres.ineqlin is not None and lres.ineqlin.marginals is not None:
        for lbl, m in zip(labels, lres.ineqlin.marginals):
            if abs(m) > 1e-7: duals.append((lbl, abs(float(m))))
        duals.sort(key=lambda t: -t[1])
    return params["gamma"], params, selected, duals


def rq_rationalize_and_verify(
    selected: Dict[str, RQDelta],
    float_params: Dict[str, float],
    equal_gate_weights: bool = True,
    use_n6_savings: bool = True,
    max_denom: int = 10000,
) -> Tuple[Fraction, Dict[str, Fraction], bool, List[str]]:
    p = {k: Fraction(max(0.0, float_params.get(k, 0.0))).limit_denominator(max_denom)
         for k in VAR_NAMES if k != "gamma"}
    if equal_gate_weights:
        p["w_and"] = Fraction(1); p["w_xor"] = Fraction(1)
    p["beta_r1"] = min(p["beta_r1"], p["beta_fx"], p["beta_fa"])
    max_b = max(p["beta_fx"], p["beta_fa"])
    if p["alpha_I"] < max_b: p["alpha_I"] = max_b
    min_w = min(p["w_and"], p["w_xor"])
    if max_b + p["lam_CT"] > min_w: p["lam_CT"] = max(Fraction(0), min_w - max_b)
    if p["beta_fx"] + 2 * p["lam_CT"] > p["w_xor"]:
        p["lam_CT"] = max(Fraction(0), (p["w_xor"] - p["beta_fx"]) / 2)

    errs = []
    if not (Fraction(0) <= p["w_and"] <= Fraction(1)): errs.append("w_and")
    if not (Fraction(0) <= p["w_xor"] <= Fraction(1)): errs.append("w_xor")
    for k in ("alpha_I", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1"):
        if p[k] < 0: errs.append(f"{k}<0")
    if p["beta_r1"] > min(p["beta_fx"], p["beta_fa"]): errs.append("beta_r1")
    if p["alpha_I"] < max(p["beta_fx"], p["beta_fa"]): errs.append("alpha_I")
    if min(p["w_and"], p["w_xor"]) < max(p["beta_fx"], p["beta_fa"]) + p["lam_CT"]: errs.append("flux")
    if p["w_xor"] < p["beta_fx"] + 2 * p["lam_CT"]: errs.append("N4")

    min_G: Optional[Fraction] = None
    for cn, dv in selected.items():
        r = dv.eval_exact(p, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings) / Fraction(dv.delta_S)
        if min_G is None or r < min_G: min_G = r
    assert min_G is not None
    gam = min_G - p["alpha_I"] - Fraction(1, 2) * p["lam_CT"]
    p["gamma"] = gam; p["Gamma"] = min_G
    return gam, p, (len(errs) == 0), errs


# =============================================================================
# 5. Main Colab Campaign (Part I: Quadratic Dispersers, Part II: Affine Dispersers)
# =============================================================================

def run_suite(
    label: str,
    cases: Dict[str, RQCircuit],
    allow_all_rq_aff: bool,
    allow_rq_rhs_quad: bool,
    enable_rewire: bool,
    enable_quad: bool,
    enable_2var: bool,
    allow_n6: bool,
    use_n6_savings: bool,
    equal_gate_weights: bool = True,
    enable_RQ: bool = True,
    allow_arity2_all_rq_aff: bool = False,
    max_alpha_I: float = 10.0,
) -> Dict:
    t0 = time.time()
    cm = {
        cn: rq_enum_all(
            circ, allow_all_rq_aff, allow_rq_rhs_quad, enable_rewire,
            enable_quad, enable_2var, allow_n6, allow_arity2_all_rq_aff,
        )
        for cn, circ in cases.items()
    }
    empty_cases = [cn for cn, mvs in cm.items() if not mvs]
    if empty_cases:
        print(f"\n=== {label} ({len(cases)} cases) — INFEASIBLE (0 legal moves on {len(empty_cases)} cases: {empty_cases[:5]}) ===", flush=True)
        return {
            "label": label,
            "num_cases": len(cases),
            "gamma_exact": "INFEASIBLE",
            "gamma_float": -1.0,
            "verified": False,
            "empty_cases": empty_cases[:10],
        }
    glp, plp, sel, duals = solve_rq_milp(
        cm, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings,
        enable_RQ=enable_RQ, enable_CT=True, enable_I1=True, max_alpha_I=max_alpha_I,
    )
    if glp < 0 or not sel:
        print(f"\n=== {label} ({len(cases)} cases) — MILP INFEASIBLE ===", flush=True)
        return {
            "label": label,
            "num_cases": len(cases),
            "gamma_exact": "INFEASIBLE",
            "gamma_float": -1.0,
            "verified": False,
        }
    gex, pex, ok, errs = rq_rationalize_and_verify(
        sel, plp, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings
    )
    # Move-type breakdown
    mv_counts = {"const": 0, "aff": 0, "quad": 0, "rewire": 0, "2var": 0}
    for dv in sel.values():
        md = dv.move_desc
        if ";" in md: mv_counts["2var"] += 1
        elif md.startswith("quad("): mv_counts["quad"] += 1
        elif md.startswith("rewire("): mv_counts["rewire"] += 1
        elif md.startswith("aff"): mv_counts["aff"] += 1
        else: mv_counts["const"] += 1

    print(f"\n=== {label} ({len(cases)} cases, {time.time()-t0:.2f}s) ===", flush=True)
    print(f"  EXACT gamma = {gex} ({float(gex):.6f}) | verified={ok} errs={errs} | moves={mv_counts}", flush=True)
    print(
        f"  Params: w=({pex['w_and']},{pex['w_xor']}) aI={pex['alpha_I']} aR={pex['alpha_R']} "
        f"lCT={pex['lam_CT']} b_fx={pex['beta_fx']} b_fa={pex['beta_fa']} b_r1={pex['beta_r1']}",
        flush=True,
    )
    for lbl, dv in duals[:8]:
        base = lbl.split("[")[0]
        mv = sel[base].move_desc if base in sel else ""
        print(f"    dual={dv:.4f} | {lbl} | {mv}", flush=True)
    return {
        "label": label,
        "num_cases": len(cases),
        "gamma_exact": str(gex),
        "gamma_float": float(gex),
        "verified": ok,
        "move_counts": mv_counts,
        "params_exact": {k: str(v) for k, v in pex.items()},
        "top_duals": [(l, round(v, 6)) for l, v in duals[:12]],
        "_case_moves": cm,
        "_params_exact": pex,
        "_selected": sel,
    }


def extract_minimal_dual_certificate(
    label: str,
    selected: Dict[str, RQDelta],
    duals: List[Tuple[str, float]],
    equal_gate_weights: bool = True,
    use_n6_savings: bool = True,
) -> Dict:
    """
    Rationalize LP dual multipliers on the tightest cases + soundness rows and verify
    in EXACT Fraction arithmetic that the conic combination proves gamma <= target!
    """
    rat_duals = []
    for lbl, mv in duals:
        if mv > 1e-6:
            rat_duals.append((lbl, Fraction(mv).limit_denominator(1000)))
    # Build row vectors over VAR_NAMES
    rows: Dict[str, Dict[str, Fraction]] = {}
    for cn, dv in selected.items():
        for ridx, r in enumerate(dv.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)):
            dS = Fraction(r["delta_S"])
            rows[f"{cn}[{ridx}]"] = {
                "gamma": dS,
                "w_and": -Fraction(r["g_and"]),
                "w_xor": -Fraction(r["g_xor"]),
                "alpha_I": dS - Fraction(r["i_active"]),
                "alpha_R": -Fraction(r["r_Q"]),
                "lam_CT": Fraction(1, 2) * dS - Fraction(r["C_T"]),
                "beta_fx": -Fraction(r["I1_fx"]),
                "beta_fa": -Fraction(r["I1_fa"]),
                "beta_r1": -Fraction(r["I1_r1"]),
            }
    # Add soundness rows
    sound_defs = {
        "SOUND:fx>=r1": {"beta_fx": Fraction(-1), "beta_r1": Fraction(1)},
        "SOUND:fa>=r1": {"beta_fa": Fraction(-1), "beta_r1": Fraction(1)},
        "SOUND:aI>=fx": {"alpha_I": Fraction(-1), "beta_fx": Fraction(1)},
        "SOUND:aI>=fa": {"alpha_I": Fraction(-1), "beta_fa": Fraction(1)},
        "SOUND:N4": {"w_xor": Fraction(-1), "beta_fx": Fraction(1), "lam_CT": Fraction(2)},
    }
    for gw in ("w_and", "w_xor"):
        for bw in ("beta_fx", "beta_fa"):
            sound_defs[f"SOUND:flux_{gw}_{bw}"] = {gw: Fraction(-1), bw: Fraction(1), "lam_CT": Fraction(1)}
    for k, d in sound_defs.items():
        rows[k] = {vn: d.get(vn, Fraction(0)) for vn in VAR_NAMES}

    # Combine sum_i y_i * row_i <= 0
    comb = {vn: Fraction(0) for vn in VAR_NAMES}
    terms = []
    for lbl, y in rat_duals:
        if lbl not in rows:
            continue
        for vn in VAR_NAMES:
            comb[vn] += y * rows[lbl][vn]
        base = lbl.split("[")[0]
        terms.append({
            "constraint": lbl,
            "weight": str(y),
            "move": selected[base].move_desc if base in selected else "SOUNDNESS",
        })
    # For equal_gate_weights (w_and = w_xor = 1), RHS upper bound on comb["gamma"] * gamma is -(comb["w_and"] + comb["w_xor"])
    # provided comb[v] >= 0 for all nonnegative variables v in {alpha_I, alpha_R, lam_CT, beta_fx, beta_fa, beta_r1}!
    nonneg_ok = all(comb[vn] >= 0 for vn in ("alpha_I", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1"))
    ub = (-(comb["w_and"] + comb["w_xor"]) / comb["gamma"]) if comb["gamma"] > 0 else Fraction(-1)
    print(f"\n  [EXACT RATIONAL DUAL CERT: {label}]", flush=True)
    print(f"    comb[gamma]={comb['gamma']}, -(w_and+w_xor)={-(comb['w_and']+comb['w_xor'])}, dual_UB={ub} ({float(ub):.6f}), nonneg_ok={nonneg_ok}", flush=True)
    print(f"    slack_coeffs={{aI:{comb['alpha_I']}, aR:{comb['alpha_R']}, lCT:{comb['lam_CT']}, b_fx:{comb['beta_fx']}, b_fa:{comb['beta_fa']}, b_r1:{comb['beta_r1']}}}", flush=True)
    for t in terms:
        print(f"      y={t['weight']:>6s} | {t['constraint']} | {t['move']}", flush=True)
    return {
        "label": label,
        "dual_upper_bound": str(ub),
        "dual_upper_bound_float": float(ub),
        "nonneg_ok": nonneg_ok,
        "comb": {k: str(v) for k, v in comb.items()},
        "terms": terms,
    }


def main():
    t0 = time.time()
    print("=" * 80, flush=True)
    print("WAVE 27A (SKETCH 19) — HARDENED QUADRATIC DISPERSERS + PAUL'S N6 & AFFINE AUDIT", flush=True)
    print("=" * 80, flush=True)

    cases_full = build_rq_exhaustive_tree(include_all_rq_linear=True)
    cases_no_rq = {
        k: v for k, v in cases_full.items()
        if not any(i.in_RQ for i in v.inputs.values())
        and not any(e.all_supp_in_RQ or e.kind == EXT_I1_R for e in v.ext_wires.values())
    }

    # -------------------------------------------------------------------------
    # PART I: QUADRATIC DISPERSERS (|R(Q)| Potential + Paul's Rule N6!)
    # -------------------------------------------------------------------------
    print(f"\n>>> PART I: QUADRATIC DISPERSERS ABLATION LADDER ({len(cases_full)} hardened cases) <<<", flush=True)
    p1_results = []
    # I-0: Aff-Only (no Quad)
    p1_results.append(run_suite(
        "QD-0: Aff-Only (no Quad, no N6)", cases_no_rq,
        True, True, False, False, True, False, False, True, enable_RQ=False,
    ))
    # I-0b: Aff + Fanout2-XOR-Rewire + N6 (NO Quad!)
    p1_results.append(run_suite(
        "QD-0b: Aff + Rewire + N6 (NO Quad!)", cases_no_rq,
        True, True, True, False, True, True, True, True, enable_RQ=False,
    ))
    # I-1: Aff + Quad (|R(Q)|, NO N6, 1-var)
    p1_results.append(run_suite(
        "QD-1: Aff + Quad (|R(Q)|, NO N6, 1-var)", cases_full,
        True, True, False, True, False, False, False, True, enable_RQ=True,
    ))
    # I-2: Aff + Quad (|R(Q)|, WITH Paul's Fan-Out-k XOR Diamond Erasure N6, 1-var!)
    p1_results.append(run_suite(
        "QD-2: Aff + Quad (|R(Q)|) + PAUL'S RULE N6 (1-var, aI<=10)", cases_full,
        True, True, False, True, False, True, True, True, enable_RQ=True, max_alpha_I=10.0,
    ))
    # I-2b: Tight additive constant check (max_alpha_I = 2.0 => |C_0| >= 3.2n - 5.2d!)
    p1_results.append(run_suite(
        "QD-2-TIGHT: Aff + Quad (|R(Q)|) + PAUL'S N6 (1-var, aI<=2!)", cases_full,
        True, True, False, True, False, True, True, True, enable_RQ=True, max_alpha_I=2.0,
    ))
    # I-2c: Minimal alpha_I sweep (check aI<=9/5 = 1.8 and aI<=1.0!)
    p1_results.append(run_suite(
        "QD-2-MIN-aI18: Aff + Quad + N6 (1-var, aI<=1.8)", cases_full,
        True, True, False, True, False, True, True, True, enable_RQ=True, max_alpha_I=1.8,
    ))
    # I-3: Aff + Fanout2-XOR-Rewire + Quad + PAUL'S N6 + 2-Var (equal weights)
    p1_results.append(run_suite(
        "QD-3: FULL + PAUL'S N6 + Rewire + 2-Var (equal gate weights)", cases_full,
        True, True, True, True, True, True, True, True, enable_RQ=True, max_alpha_I=2.0,
    ))
    # I-4: FULL + PAUL'S N6 + Rewire + 2-Var (FREE gate weights)
    p1_results.append(run_suite(
        "QD-4: FULL + PAUL'S N6 + Rewire + 2-Var (FREE gate weights)", cases_full,
        True, True, True, True, True, True, True, False, enable_RQ=True, max_alpha_I=2.0,
    ))

    # -------------------------------------------------------------------------
    # PART I-B: ZERO-SHORTCUT EXPLICIT DEPTH-3 CHECK + 3,200+ ATTACKER CO-EVOLUTION!
    # -------------------------------------------------------------------------
    print("\n>>> PART I-B: ZERO-SHORTCUT EXPLICIT CHECK + 3,200+ NORMALIZED DAG ATTACKER CO-EVOLUTION <<<", flush=True)
    t_gen = time.time()
    atk_pool = generate_massive_normalized_attacker_pool(seed=2026, enforce_n6=True)
    print(f"Generated {len(atk_pool)} unique programmatically verified N1-N6 normalized Attacker DAGs (NO N6b!) in {time.time()-t_gen:.2f}s!", flush=True)

    # Zero-shortcut test: remove ANY abstract unexpanded ext_deg(B)=2 on B = M ^ z (z in I1_fx)
    # and replace with ALL explicit legal N1-N6 depth-3 consumer pairs (C1, C2) + shared D + D1 + 3G + explicit cycle4!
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

    cases_explicit = {k: v for k, v in cases_full.items() if not has_unexpanded_n6_b(v)}
    for gname, gcirc in atk_pool:
        if gname.startswith(("SYS_D3_XOR_", "SYS_SHD_", "SYS_ANDD1_", "SYS_3G_")) and not has_unexpanded_n6_b(gcirc):
            cases_explicit[gname] = gcirc
    # Also add explicit N1-N6 expanded P3a_cycle4_EXT_I1_FX_r0 (all legal C1, C2 pairs on B1!)
    for c1_op, c2_op, w1_k, w2_k in (
        ("XOR", "XOR", EXT_I1_FX, EXT_NL_GATE),
        ("XOR", "XOR", EXT_I1_FX, EXT_I1_R),
        ("XOR", "XOR", EXT_NL_GATE, EXT_NL_GATE),
        ("AND_c0", "XOR", EXT_I1_FA, EXT_I1_FX),
        ("AND_c0", "AND_c1", EXT_I1_FA, EXT_I1_FA),
    ):
        cc = RQCircuit()
        for v in ("x1", "x2", "x3", "x4"):
            cc.inputs[v] = RQInput(v, ext_deg=0, in_RQ=False)
        cc.gates["M1"] = RQGate("M1", "AND", "x1", "x2", 0, 0, 0, ext_deg=0)
        cc.gates["M2"] = RQGate("M2", "AND", "x2", "x3", 1, 0, 0, ext_deg=0)
        cc.gates["M3"] = RQGate("M3", "AND", "x3", "x4", 1, 0, 0, ext_deg=0)
        cc.gates["M4"] = RQGate("M4", "AND", "x4", "x1", 1, 1, 0, ext_deg=0)
        cc.gate_order = ["M1", "M2", "M3", "M4"]
        cc.inputs["z1"] = RQInput("z1", ext_deg=0, in_RQ=False)
        cc.gates["B1"] = RQGate("B1", "XOR", "M1", "z1", ext_deg=0)
        cc.ext_wires["w1"] = RQExtWire("w1", w1_k, ext_deg=0 if "I1" in w1_k else 1)
        cc.ext_wires["w2"] = RQExtWire("w2", w2_k, ext_deg=0 if "I1" in w2_k else 1)
        cc.gates["C1"] = RQGate("C1", "XOR", "B1", "w1", ext_deg=2) if c1_op == "XOR" else RQGate("C1", "AND", "B1", "w1", 0 if c1_op.endswith("0") else 1, 0, 0, ext_deg=1)
        cc.gates["C2"] = RQGate("C2", "XOR", "B1", "w2", ext_deg=2) if c2_op == "XOR" else RQGate("C2", "AND", "B1", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=1)
        cc.gate_order.extend(["B1", "C1", "C2"])
        for k in (2, 3, 4):
            cc.ext_wires[f"wb{k}"] = RQExtWire(f"wb{k}", EXT_I1_FX, ext_deg=0)
            cc.gates[f"B{k}"] = RQGate(f"B{k}", "XOR", f"M{k}", f"wb{k}", ext_deg=2)
            cc.gate_order.append(f"B{k}")
        ok_n, _ = cc.is_normalized(enforce_n6=True)
        if ok_n:
            cases_explicit[f"EXP_cycle4_{c1_op}_{c2_op}_{w1_k}_{w2_k}"] = cc

    qd2_explicit = run_suite(
        "QD-2-EXPLICIT: ZERO-SHORTCUT (use_n6_savings=False, ALL C1,C2 explicit, aI<=2)", cases_explicit,
        True, True, False, True, False, True, False, True, enable_RQ=True, max_alpha_I=2.0,
    )
    p1_results.append(qd2_explicit)

    # Massive 3,200+ Attacker Co-Evolution starting from QD-2-TIGHT (aI<=2, 1-var!)
    qd2_tight_res = p1_results[4]
    active_cases = dict(cases_full)
    active_moves = dict(qd2_tight_res["_case_moves"])
    atk_1step_cache: Dict[str, List[RQDelta]] = {}
    atk_2step_cache: Dict[str, List[RQDelta]] = {}

    t_pre = time.time()
    for gname, gcirc in atk_pool:
        atk_1step_cache[gname] = rq_enum_all(gcirc, True, True, True, True, False, True)
    print(f"Precomputed 1-var+rewire+quad moves for all {len(atk_pool)} Attacker DAGs in {time.time()-t_pre:.2f}s.", flush=True)

    coev_log = []
    for rnd in range(1, 10):
        glp, plp, sel, duals = solve_rq_milp(active_moves, equal_gate_weights=True, use_n6_savings=True, max_alpha_I=2.0)
        gex, pex, ok, errs = rq_rationalize_and_verify(sel, plp, equal_gate_weights=True, use_n6_savings=True)
        Gex = pex["Gamma"]

        viols_1v = []
        viols_2v = []
        for gname, gcirc in atk_pool:
            mvs = atk_1step_cache[gname]
            best_r = max(dv.eval_exact(pex, True, True) / Fraction(dv.delta_S) for dv in mvs)
            if best_r < Gex:
                viols_1v.append((best_r, gname))
                if gname not in atk_2step_cache:
                    atk_2step_cache[gname] = rq_enum_all(gcirc, True, True, True, True, True, True)
                best_r2 = max(dv.eval_exact(pex, True, True) / Fraction(dv.delta_S) for dv in atk_2step_cache[gname])
                if best_r2 < Gex:
                    viols_2v.append((best_r2, gname))

        viols_1v.sort(key=lambda t: t[0])
        viols_2v.sort(key=lambda t: t[0])
        print(
            f"  [QD Co-Ev Round {rnd}] active={len(active_cases)} | gamma={gex} ({float(gex):.6f}) | "
            f"1-var viols={len(viols_1v)} / {len(atk_pool)} | 2-var viols={len(viols_2v)} / {len(atk_pool)}",
            flush=True,
        )
        coev_log.append({
            "round": rnd, "active": len(active_cases), "gamma_exact": str(gex), "gamma_float": float(gex),
            "viols_1v": len(viols_1v), "viols_2v": len(viols_2v),
            "worst_1v": f"{viols_1v[0][1]} ({viols_1v[0][0]})" if viols_1v else "NONE",
            "worst_2v": f"{viols_2v[0][1]} ({viols_2v[0][0]})" if viols_2v else "NONE",
        })
        if not viols_2v:
            if not viols_1v:
                print(f"  >>> 100% CONVERGED ON 1-VAR MOVES ALONE! 0 / {len(atk_pool)} VIOLATIONS! <<<", flush=True)
            else:
                print(f"  >>> 100% CONVERGED WITH 2-VAR LINKED MOVES! 0 / {len(atk_pool)} VIOLATIONS! <<<", flush=True)
                for _, gn in viols_1v[:20]:
                    if gn not in active_cases:
                        active_cases[gn] = dict(atk_pool)[gn]
                        active_moves[gn] = atk_2step_cache[gn]
            break
        added = 0
        for _, gn in viols_2v[:15]:
            if gn not in active_cases:
                active_cases[gn] = dict(atk_pool)[gn]
                active_moves[gn] = atk_2step_cache[gn]
                added += 1
                print(f"    + Added true 2-var Attacker violation: {gn}", flush=True)
        if added == 0:
            break

    glp_f, plp_f, sel_f, duals_f = solve_rq_milp(active_moves, equal_gate_weights=True, use_n6_savings=True, max_alpha_I=2.0)
    gex_f, pex_f, ok_f, errs_f = rq_rationalize_and_verify(sel_f, plp_f, equal_gate_weights=True, use_n6_savings=True)

    # Extract Exact Rational Dual Upper-Bound Certificates for QD-1 (19/6) and QD-2 (16/5) and QD-2-EXPLICIT (16/5)!
    dual_certs = [
        extract_minimal_dual_certificate(
            "QD-1 (NO N6 -> 19/6)", p1_results[2]["_selected"],
            [(l, v) for l, v in p1_results[2]["top_duals"]], equal_gate_weights=True, use_n6_savings=False
        ),
        extract_minimal_dual_certificate(
            "QD-2-TIGHT (WITH N6 -> 16/5)", sel_f, duals_f, equal_gate_weights=True, use_n6_savings=True
        ),
        extract_minimal_dual_certificate(
            "QD-2-EXPLICIT (ZERO SHORTCUT -> 16/5)", qd2_explicit["_selected"],
            [(l, v) for l, v in qd2_explicit["top_duals"]], equal_gate_weights=True, use_n6_savings=False
        ),
    ]

    # INDEPENDENT EXHAUSTIVE RE-CHECK over ALL 3,200+ atk_pool in PURE FRACTION (BOTH use_n6_savings=True and False!)
    G_cert = pex_f["Gamma"]
    n_pass_1v = 0; n_pass_2v = 0; n_fail = 0
    n_pass_1v_nosave = 0
    nosave_only_examples = []
    fail_examples = []
    for gname, gcirc in atk_pool:
        m1 = atk_1step_cache[gname]
        b1 = max(dv.eval_exact(pex_f, True, True) / Fraction(dv.delta_S) for dv in m1)
        b1_ns = max(dv.eval_exact(pex_f, True, False) / Fraction(dv.delta_S) for dv in m1)
        if b1_ns >= G_cert:
            n_pass_1v_nosave += 1
        else:
            nosave_only_examples.append((gname, str(b1_ns), has_unexpanded_n6_b(gcirc)))
        if b1 >= G_cert:
            n_pass_1v += 1
        else:
            m2 = atk_2step_cache.get(gname) or rq_enum_all(gcirc, True, True, True, True, True, True)
            b2 = max(dv.eval_exact(pex_f, True, True) / Fraction(dv.delta_S) for dv in m2)
            if b2 >= G_cert:
                n_pass_2v += 1
            else:
                n_fail += 1
                fail_examples.append((gname, str(b2), str(G_cert)))

    print(
        f"\n  [INDEPENDENT FRACTION AUDIT] gamma = {gex_f} ({float(gex_f):.6f}) | "
        f"aI={pex_f['alpha_I']}, aR={pex_f['alpha_R']}, b_fx={pex_f['beta_fx']}, b_fa={pex_f['beta_fa']}, b_r1={pex_f['beta_r1']}, lCT={pex_f['lam_CT']} | "
        f"active_cases={len(active_cases)} verified={ok_f} | "
        f"Attacker pool ({len(atk_pool)} DAGs): pass_1v={n_pass_1v} (nosave={n_pass_1v_nosave}), pass_2v={n_pass_2v}, FAIL={n_fail}",
        flush=True,
    )
    if nosave_only_examples:
        print("  nosave_only (all should have has_unexpanded_n6_b=True):", nosave_only_examples[:10], flush=True)
    if fail_examples:
        print("  FAIL examples:", fail_examples[:5], flush=True)

    # -------------------------------------------------------------------------
    # PART II: STRICT READ-ONCE (rdq) AFFINE DISPERSERS — HONEST OBSTRUCTION AUDIT!
    # -------------------------------------------------------------------------
    print("\n>>> PART II: STRICT READ-ONCE (rdq) AFFINE DISPERSERS AUDIT <<<", flush=True)
    # Exclude ONLY abstract no-local-input P2a_r1_1 / P1c_g1rq1 (replaced by concrete P2a_ALL_RQ_arity2/3/4!)
    def is_abstract_no_input_all_rq(k: str) -> bool:
        return ("_r1_1_" in k) or ("g1rq1" in k)

    # For AFF-1 (arity <= 2 all-Q only), also exclude P2b_*_r11_* (abstract all-Q linear gate G1) and arity3/4
    cases_aff_no_a3 = {
        k: v for k, v in cases_full.items()
        if (not is_abstract_no_input_all_rq(k))
        and ("arity3" not in k) and ("arity4" not in k) and ("_r11_" not in k)
    }
    cases_aff_with_a3 = {
        k: v for k, v in cases_full.items()
        if not is_abstract_no_input_all_rq(k)
    }

    p2_results = []
    # II-0: Affine-Only (no Quad)
    p2_results.append(run_suite(
        "AFF-0: Affine-Only + Rewire + N6 (no Quad)", cases_no_rq,
        allow_all_rq_aff=True, allow_rq_rhs_quad=False, enable_rewire=True,
        enable_quad=False, enable_2var=True, allow_n6=True, use_n6_savings=True, enable_RQ=False,
    ))
    # II-1: Strict rdq + Delta-Q-Graph (arity-2 all-Q aff allowed, arity>=3 excluded)
    p2_results.append(run_suite(
        "AFF-1: Strict rdq + Delta-Q-Graph (arity<=2 all-Q aff allowed, no arity>=3)", cases_aff_no_a3,
        allow_all_rq_aff=False, allow_rq_rhs_quad=False, enable_rewire=True,
        enable_quad=True, enable_2var=True, allow_n6=True, use_n6_savings=True,
        allow_arity2_all_rq_aff=True,
    ))
    # II-2: Strict rdq + Delta-Q-Graph INCLUDING concrete ALL-Q arity 3 & 4!
    p2_results.append(run_suite(
        "AFF-2: Strict rdq + Delta-Q-Graph (INCL. concrete ALL-Q arity 3,4!)", cases_aff_with_a3,
        allow_all_rq_aff=False, allow_rq_rhs_quad=False, enable_rewire=True,
        enable_quad=True, enable_2var=True, allow_n6=True, use_n6_savings=True,
        allow_arity2_all_rq_aff=True,
    ))
    # II-3: Strict matching-Q (NO all-Q aff even at arity 2!) INCLUDING concrete ALL-Q arity 2,3,4!
    p2_results.append(run_suite(
        "AFF-3: Strict rdq NO all-Q aff (INCL. concrete ALL-Q arity 2,3,4!)", cases_aff_with_a3,
        allow_all_rq_aff=False, allow_rq_rhs_quad=False, enable_rewire=True,
        enable_quad=True, enable_2var=True, allow_n6=True, use_n6_savings=True,
        allow_arity2_all_rq_aff=False,
    ))

    # Print final summary JSON
    summary = {
        "part1_qd_ablation": [
            {k: v for k, v in r.items() if not k.startswith("_")} for r in p1_results
        ],
        "part1_qd_coevolution": coev_log,
        "part1_qd_dual_certificates": dual_certs,
        "part1_qd_final_certified": {
            "gamma_exact": str(gex_f),
            "gamma_float": float(gex_f),
            "verified": ok_f,
            "errors": errs_f,
            "params_exact": {k: str(v) for k, v in pex_f.items()},
            "num_active_cases": len(active_cases),
            "attacker_pool_size": len(atk_pool),
            "attacker_pass_1v": n_pass_1v,
            "attacker_pass_1v_nosave": n_pass_1v_nosave,
            "attacker_pass_2v": n_pass_2v,
            "attacker_fail": n_fail,
            "top_duals": [(l, round(v, 6)) for l, v in duals_f[:15]],
        },
        "part2_affine_rdq_audit": [
            {k: v for k, v in r.items() if not k.startswith("_")} for r in p2_results
        ],
        "elapsed_sec": round(time.time() - t0, 2),
    }
    print("\nJSON_SUMMARY_START", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
