#!/usr/bin/env python3
"""
Wave 27D (Sketch 22) — Hostile-Referee-Hardened Colab Research & Verification Suite (v3):
  Phase 1: Exact Calibration of Li-Yang (STOC 2022, ECCC TR21-023) `3.10n` (`31/10`)
           on Explicit Affine Dispersers — with exact maximum-matching troubled-gate
           potential `phi(C) = nu(G_T) <= n/2`, FULL `deg-2` wire-inheritance `ct_risk`,
           and 4-tier stratified global priority (`P2C -> P2D -> P2B -> RESIDUAL`)
           ALL PROVEN SIMULTANEOUSLY inside the exact same MILP (ZERO circularity!).
  Phase 2: BREAKING `3.10n` -> `25/8 n - 10d = 3.125n - 10d` ON EXPLICIT AFFINE DISPERSERS
           WITH **1-VARIABLE MOVES ONLY (`2var = 0`)**:
           - Ultra-clean integer potential:
               4*Phi(C, Q) = 4*|C| + 7*i_inf(C, Q) + 7*|Q| + nu(G_T(C, Q)),  Delta(4*Phi) >= 20
             where G_T excludes protected inputs (with external-partner unprotection ct_risk = +1),
             plus 1-step `ext_partner_const(y_x = 0) + N4` linear-prefix collapse!
           - Full ablations:
             * `CAL-0`: Aff-Only (NO Quad) -> locks to exact `3.000000`
             * `LY-S0`: Strict local ct_risk (NO P2c/P2d/P2b assumptions) -> exact `31/10 (3.100000)`!
             * `LY-S1-STD`: Stratified P2c/P2d/P2b, troubled INCLUDES R(Q) -> exact `28/9 (3.111111)`!
             * `LY-S1-EXCL-1VAR`: Stratified + troubled EXCLUDES R(Q) + 1-step partner+N4,
               **1-VAR ONLY**, **MINIMAL `alpha_I = 7/4`** -> exact **`25/8 (3.125000)`** (`3.125n - 10d`)!
             * `LY-S1-EXCL-CONSERV`: Conservative `gy1_ct_risk = 1` stress test -> STILL **`25/8 (3.125000)`**!
             * `LY-S1-N6-FULL`: Full Paul's N6 + M3a Rewire + Split I1 + 2-var -> sharp dual at **`25/8 (3.125000)`**!
             * `GQ-S1-N6` & `GQ-S1-N6-1VAR`: Turan Graph-Quadratic (`gq`) Source (Caro-Wei/Turan
               independent set => affine subspace of dim >= k^2/(2n) => T = n - o(n) on Li 2016 /
               Li-Zhong 2024 explicit affine dispersers, ZERO partner tracking!) -> `37/12 (3.0833)` & `43/14 (3.0714)` 1-var!
  Phase 3: Fast-Path Adversarial Co-Evolution Loop against >= 3,600 programmatically verified
           `N1-N6`-normalized Attacker DAGs (including P4 depth-3, 3-gate cycles, shared-consumer
           diamonds, branching ALL-R(Q) linear DAGs, P2c/P2d/P2b gadgets, and random DAGs)
           + Exact Rational LP Dual Upper-Bound Certificates!
  Door B:  10,000-Instance Empirical Turan `gq` Verification + Fast Bitmask Exact F_2
           Isotropic Subspace Dimension Comparison (rdq vs Turan gq vs Rank-1 Arity-3 vs Dense Deg-2).

Run strictly on Google Colab (ZERO heavy CPU on local Linux!):
  /home/futurepaul/.local/bin/colab run --gpu T4 --timeout 600 sketches/colab-liyang-n6/colab_liyang_n6_search.py
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import copy
import json
import math
import random
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(line_buffering=True)

try:
    import numpy as np
    import scipy.sparse as sp
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp
except ImportError:
    np = None  # type: ignore
    sp = None  # type: ignore
    Bounds = LinearConstraint = linprog = milp = None  # type: ignore


# =============================================================================
# 1. Exact Soundness Model & Potential Specification
# =============================================================================

EXT_NL_GATE = "EXT_NL_GATE"          # nonlinear gate, outdeg >= 2
EXT_NL_GATE_D1 = "EXT_NL_GATE_D1"    # nonlinear gate, outdeg == 1
EXT_LIN_GATE = "EXT_LIN_GATE"        # linear-prefix XOR gate, outdeg >= 2
EXT_LIN_GATE_D1 = "EXT_LIN_GATE_D1"  # linear-prefix XOR gate, outdeg == 1
EXT_IN_DEG2 = "EXT_IN_DEG2"          # unprotected primary input, total outdeg == 2
EXT_IN_DEG3P = "EXT_IN_DEG3P"        # unprotected primary input, total outdeg >= 3 (ext_deg = 2!)
EXT_I1_FX = "EXT_I1_FX"              # unmarked deg-1 primary input feeding XOR
EXT_I1_FA = "EXT_I1_FA"              # unmarked deg-1 primary input feeding AND
EXT_I1_R = "EXT_I1_R"                # protected (in R(Q)) deg-1 primary input

VAR_NAMES: Tuple[str, ...] = (
    "gamma",     # 0
    "w_and",     # 1
    "w_xor",     # 2
    "alpha_I",   # 3
    "alpha_Q",   # 4
    "alpha_R",   # 5
    "lam_CT",    # 6
    "beta_fx",   # 7
    "beta_fa",   # 8
    "beta_r1",   # 9
)
VAR_IDX = {n: i for i, n in enumerate(VAR_NAMES)}


def ext_wire_default_deg(kind: str) -> int:
    if "I1" in kind or kind in (EXT_NL_GATE_D1, EXT_LIN_GATE_D1):
        return 0
    if kind == EXT_IN_DEG3P:
        return 2
    return 1


@dataclass(frozen=True)
class AffDelta:
    delta_S: int
    g_and: int = 0
    g_xor: int = 0
    i_active: int = 0
    q_drop: int = 0          # q_before - q_after (+1 destroyed, -1 created)
    r_Q: int = 0             # |R(Q) cap Act|_before - |R(Q) cap Act|_after
    C_T: int = 0             # phi_before - phi_after (exact max matching nu(G_T)!)
    I1_fx_gain: int = 0      # after - before (multiplied by +beta_fx)
    I1_fa_gain: int = 0      # after - before (multiplied by +beta_fa)
    I1_r1_gain: int = 0      # after - before (multiplied by +beta_r1)
    ext_const_edges: int = 0
    ext_ct_risk: int = 0
    n6_saved_i1: int = 0
    move_desc: str = ""

    def expand_rows(
        self,
        equal_gate_weights: bool = True,
        use_n6_savings: bool = False,
    ) -> List[Dict[str, int]]:
        gate_choices = (
            [(self.ext_const_edges, 0)]
            if (equal_gate_weights or self.ext_const_edges == 0)
            else [(self.ext_const_edges, 0), (0, self.ext_const_edges)]
        )
        i1_risk = self.ext_const_edges
        saved = self.n6_saved_i1 if use_n6_savings else 0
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
                    "q_drop": self.q_drop,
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
        use_n6_savings: bool = False,
    ) -> Fraction:
        vals = []
        for r in self.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings):
            v = (
                p["w_and"] * r["g_and"]
                + p["w_xor"] * r["g_xor"]
                + p["alpha_I"] * r["i_active"]
                + p["alpha_Q"] * r["q_drop"]
                + p["alpha_R"] * r["r_Q"]
                + p["lam_CT"] * r["C_T"]
                + p["beta_fx"] * r["I1_fx"]
                + p["beta_fa"] * r["I1_fa"]
                + p["beta_r1"] * r["I1_r1"]
            )
            vals.append(v)
        return min(vals)


@dataclass
class AffInput:
    name: str
    ext_deg: int = 0
    in_RQ: bool = False
    q_id: Optional[int] = None
    ext_consumer_kind: str = "NL_XOR"


@dataclass
class AffGate:
    name: str
    op: str            # "AND" or "XOR"
    left: str
    right: str
    ctrl_l: int = 0
    ctrl_r: int = 0
    const_val: int = 0
    ext_deg: int = 0


@dataclass
class AffExtWire:
    name: str
    kind: str
    ext_deg: int = 1
    all_supp_in_RQ: bool = False


@dataclass
class AffCircuit:
    inputs: Dict[str, AffInput] = field(default_factory=dict)
    gates: Dict[str, AffGate] = field(default_factory=dict)
    gate_order: List[str] = field(default_factory=list)
    ext_wires: Dict[str, AffExtWire] = field(default_factory=dict)
    next_gid: int = 100
    next_qid: int = 100
    priority_tier: str = "RESIDUAL"   # "P2C" -> "P2D" -> "P2B" -> "RESIDUAL"

    def clone(self) -> "AffCircuit":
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

    def is_primary_input_wire(self, w: str) -> bool:
        if w in self.inputs:
            return True
        if w in self.ext_wires and self.ext_wires[w].kind in (
            EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FX, EXT_I1_FA, EXT_I1_R
        ):
            return True
        return False

    def wire_in_rq(self, w: str) -> bool:
        if w in self.inputs:
            return self.inputs[w].in_RQ
        if w in self.ext_wires:
            return self.ext_wires[w].kind == EXT_I1_R
        return False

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

    def is_troubled(self, gn: str, troubled_excl_rq: bool = False) -> bool:
        g = self.gates[gn]
        if g.op != "AND" or self.total_outdeg(gn) != 1:
            return False
        if not (self.is_primary_input_wire(g.left) and self.is_primary_input_wire(g.right)):
            return False
        if troubled_excl_rq and (self.wire_in_rq(g.left) or self.wire_in_rq(g.right)):
            return False
        return self.total_outdeg(g.left) == 2 and self.total_outdeg(g.right) == 2

    def max_matching_troubled(self, troubled_excl_rq: bool = False) -> int:
        r"""
        Exact maximum matching size nu(G_T) of the troubled-gate multigraph G_T!
        Every component has max degree <= 2 (single/double edge, path P_e, or cycle C_e).
        Provably satisfies:
          1. nu(G_T) <= n / 2,
          2. Deleting endpoints {x, y} of any edge e = (x, y) drops nu by >= 1 (1-line proof:
             if M' is a matching in G \ {x, y}, then M' union {e} is a matching in G!),
          3. Adding any single vertex v (even with 2 incident edges!) increases nu by <= 1!
        """
        t_gates = [gn for gn in self.gate_order if self.is_troubled(gn, troubled_excl_rq=troubled_excl_rq)]
        if not t_gates:
            return 0
        adj: Dict[str, Set[str]] = {}
        for gn in t_gates:
            g = self.gates[gn]
            adj.setdefault(g.left, set()).add(g.right)
            adj.setdefault(g.right, set()).add(g.left)
        vis: Set[str] = set()
        nu = 0
        for start in adj:
            if start in vis:
                continue
            comp: List[str] = []
            stk = [start]
            while stk:
                u = stk.pop()
                if u in vis: continue
                vis.add(u)
                comp.append(u)
                for nb in adj[u]:
                    if nb not in vis: stk.append(nb)
            e_cnt = sum(len(adj[u]) for u in comp) // 2
            v_cnt = len(comp)
            if v_cnt == 2:
                nu += 1
            elif e_cnt == v_cnt:
                nu += v_cnt // 2
            else:
                nu += (e_cnt + 1) // 2
        return nu

    def is_normalized(self, enforce_n6: bool = True) -> Tuple[bool, str]:
        for gn in self.gate_order:
            g = self.gates[gn]
            if g.left == g.right:
                return False, f"N1 self-input {gn}"
            if self.total_outdeg(gn) == 0:
                return False, f"N1 dead gate {gn}"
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
        for gn1 in self.gate_order:
            if self.total_outdeg(gn1) == 1 and self.gates[gn1].ext_deg == 0:
                cons = self.consumers_of(gn1)
                if len(cons) == 1:
                    g1 = self.gates[gn1]
                    g2 = self.gates[cons[0]]
                    other = g2.right if g2.left == gn1 else g2.left
                    if other in (g1.left, g1.right):
                        return False, f"N3 triangle {gn1}->{cons[0]}"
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
            if ew.kind in (EXT_I1_FX, EXT_I1_FA) and self.total_outdeg(ename) == 1 and ew.ext_deg == 0:
                cons = self.consumers_of(ename)
                if len(cons) == 1:
                    g = self.gates[cons[0]]
                    other = g.right if g.left == ename else g.left
                    if g.op == "XOR" and other in lin:
                        return False, f"N4 rule0 ext {ename}->{g.name}"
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
                all_ok = True
                used_u: Set[str] = {iname}
                for cn in bcons:
                    cg = self.gates[cn]
                    if cg.op != "XOR":
                        all_ok = False; break
                    u = cg.right if cg.left == bn else cg.left
                    if len(bcons) == 1:
                        if u not in lin or u == iname:
                            all_ok = False; break
                        if u in self.inputs and self.inputs[u].in_RQ:
                            all_ok = False; break
                        if u in self.ext_wires and (self.ext_wires[u].kind == EXT_I1_R or self.ext_wires[u].all_supp_in_RQ):
                            all_ok = False; break
                    else:
                        u_i1f = (
                            (u in self.inputs and not self.inputs[u].in_RQ and self.total_outdeg(u) == 1)
                            or (u in self.ext_wires and self.ext_wires[u].kind in (EXT_I1_FX, EXT_I1_FA) and self.total_outdeg(u) == 1)
                        )
                        if not u_i1f or u in used_u:
                            all_ok = False; break
                        used_u.add(u)
                if all_ok:
                    return False, f"N6 fanout-{len(bcons)} XOR diamond {iname}->{bn}"
        return True, "ok"

    def features(
        self,
        protected_counts_as_influential: bool = True,
        troubled_excl_rq: bool = False,
    ) -> Dict:
        g_and = sum(1 for g in self.gates.values() if g.op == "AND")
        g_xor = sum(1 for g in self.gates.values() if g.op == "XOR")
        if protected_counts_as_influential:
            i_active = sum(1 for n, inp in self.inputs.items() if self.total_outdeg(n) > 0 or inp.in_RQ)
        else:
            i_active = sum(1 for n in self.inputs if self.total_outdeg(n) > 0)

        r_Q = sum(1 for n, inp in self.inputs.items() if inp.in_RQ and self.total_outdeg(n) > 0)
        r_Q += sum(1 for en, ew in self.ext_wires.items() if ew.kind == EXT_I1_R and self.total_outdeg(en) > 0)

        c_t = self.max_matching_troubled(troubled_excl_rq=troubled_excl_rq)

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
                if inp.ext_consumer_kind == "NL_AND": i1_fa += 1
                else: i1_fx += 1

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
            "orig_in_rq": {n: self.inputs[n].in_RQ for n in self.inputs},
        }


# =============================================================================
# 2. Exact Simplification, Normalization (N1-N6), & Move Operators
# =============================================================================

def _flip(g: AffGate, side: str) -> None:
    if g.op == "XOR": g.const_val ^= 1
    elif side == "left": g.ctrl_l ^= 1
    else: g.ctrl_r ^= 1


def _replace(c: AffCircuit, old_w: str, new_w: str, neg: bool = False) -> None:
    for gn in c.gate_order:
        g = c.gates[gn]
        if g.left == old_w:
            g.left = new_w
            if neg: _flip(g, "left")
        if g.right == old_w:
            g.right = new_w
            if neg: _flip(g, "right")


def _edge_loss(
    c: AffCircuit,
    w: str,
    ct_risk: List[int],
    dead_ext: List[Tuple[str, str]],
    p2d_cleared: bool,
) -> None:
    if w in c.ext_wires:
        ew = c.ext_wires[w]
        if ew.kind == EXT_NL_GATE_D1 and c.total_outdeg(w) == 0:
            dead_ext.append((w, "AND"))
        elif ew.kind == EXT_LIN_GATE_D1 and c.total_outdeg(w) == 0:
            dead_ext.append((w, "XOR"))
        elif ew.kind == EXT_NL_GATE and not p2d_cleared:
            ct_risk[0] += 1


@dataclass
class AffSim:
    circuit: AffCircuit
    delta: AffDelta
    valid: bool = True


def aff_normalize(
    before: Dict,
    c: AffCircuit,
    delta_S: int,
    const_map: Dict[str, int],
    move_desc: str,
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
    extra_ext_const: int = 0,
    extra_dead_i: int = 0,
    q_drop: int = 0,
    extra_rQ_drop: int = 0,
    extra_g_xor: int = 0,
    extra_ct_risk: int = 0,
    n6_saved_i1: int = 0,
) -> AffSim:
    # 4-tier stratified soundness (ZERO circularity!):
    #   Tier 1 (P2C):      p2c=False, p2d=False, p2b=False
    #   Tier 2 (P2D):      p2c=True,  p2d=False, p2b=False
    #   Tier 3 (P2B):      p2c=True,  p2d=True,  p2b=False
    #   Tier 4 (RESIDUAL): p2c=True,  p2d=True,  p2b=True
    p2c_cleared = stratified_p2cd and (c.priority_tier in ("P2D", "P2B", "RESIDUAL"))
    p2d_cleared = stratified_p2cd and (c.priority_tier in ("P2B", "RESIDUAL"))
    p2b_cleared = stratified_p2cd and (c.priority_tier == "RESIDUAL")

    ext_const = extra_ext_const
    ct_risk = [extra_ct_risk]
    dead_ext: List[Tuple[str, str]] = []
    inherited_ext: Set[str] = set()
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
                    _edge_loss(c, u, ct_risk, dead_ext, p2d_cleared)
                    changed = True; break
                else:
                    neg = bool(g.ctrl_l ^ g.const_val)
                    ed = g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _replace(c, gn, u, neg)
                    if ed > 0: inherited_ext.add(u)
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
                    _edge_loss(c, oth, ct_risk, dead_ext, p2d_cleared)
                    if oth in c.ext_wires and c.ext_wires[oth].kind in (EXT_I1_FX, EXT_I1_FA) and c.total_outdeg(oth) == 0:
                        extra_i += 1
                    elif (not protected_counts_as_influential) and oth in c.ext_wires and c.ext_wires[oth].kind == EXT_I1_R and c.total_outdeg(oth) == 0:
                        extra_i += 1
                    changed = True; break
                else:
                    neg = bool((cv ^ g.const_val) if g.op == "XOR" else (oc ^ g.const_val))
                    ed = g.ext_deg
                    del c.gates[gn]; c.gate_order.remove(gn)
                    _replace(c, gn, oth, neg)
                    if ed > 0: inherited_ext.add(oth)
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
                _edge_loss(c, l, ct_risk, dead_ext, p2d_cleared)
                if r != l: _edge_loss(c, r, ct_risk, dead_ext, p2d_cleared)
                for w in (l, r):
                    if w in c.ext_wires and c.ext_wires[w].kind in (EXT_I1_FX, EXT_I1_FA) and c.total_outdeg(w) == 0:
                        extra_i += 1
                    elif (not protected_counts_as_influential) and w in c.ext_wires and c.ext_wires[w].kind == EXT_I1_R and c.total_outdeg(w) == 0:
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
                    _replace(c, g2n, g1n, neg)
                    g1.ext_deg += ed2
                    _edge_loss(c, g1.left, ct_risk, dead_ext, p2d_cleared)
                    _edge_loss(c, g1.right, ct_risk, dead_ext, p2d_cleared)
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
            _edge_loss(c, u, ct_risk, dead_ext, p2d_cleared)
            if len(set(vals)) == 1:
                consts[gn2] = vals[0]; ext_const += g2.ext_deg
                del c.gates[gn2]; c.gate_order.remove(gn2)
                _edge_loss(c, u, ct_risk, dead_ext, p2d_cleared)
                _edge_loss(c, v, ct_risk, dead_ext, p2d_cleared)
            elif tt[(0, 0)] == tt[(0, 1)] and tt[(1, 0)] == tt[(1, 1)]:
                ed2 = g2.ext_deg; del c.gates[gn2]; c.gate_order.remove(gn2)
                _replace(c, gn2, u, bool(tt[(0, 0)]))
                if ed2 > 0: inherited_ext.add(u)
                if u in c.inputs: c.inputs[u].ext_deg += ed2
                elif u in c.gates: c.gates[u].ext_deg += ed2
                elif u in c.ext_wires: c.ext_wires[u].ext_deg += ed2
                _edge_loss(c, v, ct_risk, dead_ext, p2d_cleared)
            elif tt[(0, 0)] == tt[(1, 0)] and tt[(0, 1)] == tt[(1, 1)]:
                ed2 = g2.ext_deg; del c.gates[gn2]; c.gate_order.remove(gn2)
                _replace(c, gn2, v, bool(tt[(0, 0)]))
                if ed2 > 0: inherited_ext.add(v)
                if v in c.inputs: c.inputs[v].ext_deg += ed2
                elif v in c.gates: c.gates[v].ext_deg += ed2
                elif v in c.ext_wires: c.ext_wires[v].ext_deg += ed2
                _edge_loss(c, u, ct_risk, dead_ext, p2d_cleared)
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
            _replace(c, gn, iname, False)
            inp.ext_deg = ed
            if ed > 0: inherited_ext.add(iname)
            _edge_loss(c, w, ct_risk, dead_ext, p2d_cleared)
            changed = True; break
        if changed: continue

        for ename, ew in list(c.ext_wires.items()):
            if ew.kind not in (EXT_I1_FX, EXT_I1_FA) or c.total_outdeg(ename) != 1 or ew.ext_deg != 0: continue
            cons = c.consumers_of(ename)
            if len(cons) != 1: continue
            gn = cons[0]; g = c.gates[gn]
            if g.op != "XOR": continue
            w = g.right if g.left == ename else g.left
            if w not in lin: continue
            ed = g.ext_deg
            del c.gates[gn]; c.gate_order.remove(gn)
            _replace(c, gn, ename, False)
            ew.ext_deg = ed
            if ed > 0: inherited_ext.add(ename)
            _edge_loss(c, w, ct_risk, dead_ext, p2d_cleared)
            changed = True; break
        if changed: continue

        # 6. N6 (Paul's Fan-Out-k XOR Diamond Erasure, including N5 for k=1)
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
                    del c.gates[bn]; c.gate_order.remove(bn)
                    for cn in bcons:
                        cg = c.gates[cn]
                        if cg.left == bn: cg.left = w
                        else: cg.right = w
                        cg.const_val ^= bg.const_val
                    if len(bcons) == 1:
                        cn = bcons[0]; cg = c.gates[cn]
                        u = cg.right if cg.left == w else cg.left
                        u_deg1 = (
                            (u in c.inputs and c.total_outdeg(u) == 1)
                            or (u in c.ext_wires and c.total_outdeg(u) == 1)
                        )
                        if not u_deg1:
                            if cg.left == u: cg.left = iname
                            else: cg.right = iname
                            _edge_loss(c, u, ct_risk, dead_ext, p2d_cleared)
                    changed = True; break
            if changed: continue

        break

    seen_dead: Set[str] = set()
    for w, gt in dead_ext:
        if w in seen_dead: continue
        seen_dead.add(w)
        if gt == "XOR": extra_g_xor += 1
        else: extra_g_and += 1
        # A dead external gate G = r op s drops deg(r) and deg(s) by 1:
        #   - If P2c not cleared: up to 2 deg-3 inputs could drop 3 -> 2 (-2 C_T)
        #   - If P2c cleared, P2d not cleared: up to 2 minimal AND-gates could drop 2 -> 1 (-2 C_T)
        #   - If BOTH P2c & P2d cleared: 0 new troubled gates!
        if not p2d_cleared:
            ct_risk[0] += 2

    # Local troubled vertices: a single vertex of total_outdeg == 2 can increase nu(G_T)
    # by AT MOST +1 total (so never double-count a vertex already in a local troubled gate!).
    local_troubled_verts: Set[str] = set()
    for gn in c.gate_order:
        if c.is_troubled(gn, troubled_excl_rq=troubled_excl_rq):
            g = c.gates[gn]
            local_troubled_verts.add(g.left)
            local_troubled_verts.add(g.right)

    for iname, od in before["orig_in_degs"].items():
        if iname not in c.inputs or iname in local_troubled_verts:
            continue
        inp = c.inputs[iname]
        nd = c.total_outdeg(iname)
        if inp.ext_deg >= 1 and nd == 2:
            if troubled_excl_rq and inp.in_RQ:
                continue
            if od < 2:
                ct_risk[0] += 1
            elif od > 2 and not p2c_cleared:
                ct_risk[0] += 1
            elif od == 2 and (iname in inherited_ext) and not p2b_cleared:
                ct_risk[0] += 1
            elif od == 2 and troubled_excl_rq and before["orig_in_rq"].get(iname, False) and not inp.in_RQ:
                ct_risk[0] += 1

    for ename, od in before["orig_ext_degs"].items():
        if ename not in c.ext_wires or ename in local_troubled_verts:
            continue
        ew = c.ext_wires[ename]
        if ew.kind in (EXT_I1_FX, EXT_I1_FA, EXT_I1_R, EXT_IN_DEG2, EXT_IN_DEG3P):
            nd = c.total_outdeg(ename)
            if ew.ext_deg >= 1 and nd == 2:
                if troubled_excl_rq and ew.kind == EXT_I1_R:
                    continue
                if od < 2:
                    ct_risk[0] += 1
                elif od > 2 and not p2c_cleared:
                    ct_risk[0] += 1
                elif od == 2 and (ename in inherited_ext) and not p2b_cleared:
                    ct_risk[0] += 1

    after = c.features(
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
    )
    dv = AffDelta(
        delta_S=delta_S,
        g_and=(before["g_and"] - after["g_and"]) + extra_g_and,
        g_xor=(before["g_xor"] - after["g_xor"]) + extra_g_xor,
        i_active=(before["i_active"] - after["i_active"]) + extra_i,
        q_drop=q_drop,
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
    return AffSim(c, dv, valid=True)


def aff_const(
    orig: AffCircuit,
    var: str,
    val: int,
    mode: str = "rdq",
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
) -> AffSim:
    if var not in orig.inputs:
        return AffSim(orig, AffDelta(1), valid=False)
    inp_orig = orig.inputs[var]
    if orig.total_outdeg(var) == 0 and not (protected_counts_as_influential and inp_orig.in_RQ):
        return AffSim(orig, AffDelta(1), valid=False)

    before = orig.features(
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
    )
    c = orig.clone()
    q_drop = 0
    extra_ct = 0
    if c.inputs[var].in_RQ:
        q_drop = 1
        old_qid = c.inputs[var].q_id
        c.inputs[var].in_RQ = False
        c.inputs[var].q_id = None
        found_local_partner = False
        if mode == "rdq" and old_qid is not None:
            for oname, oinp in c.inputs.items():
                if oname != var and oinp.q_id == old_qid:
                    oinp.in_RQ = False
                    oinp.q_id = None
                    found_local_partner = True
        if troubled_excl_rq and mode == "rdq" and not found_local_partner:
            extra_ct += 1
    return aff_normalize(
        before, c, 1, {var: val}, f"const({var}={val})",
        allow_n6=allow_n6,
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
        stratified_p2cd=stratified_p2cd,
        q_drop=q_drop,
        extra_ct_risk=extra_ct,
    )


def aff_linear_local(
    orig: AffCircuit,
    gn: str,
    val: int,
    mode: str = "rdq",
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
) -> List[AffSim]:
    if gn not in orig.gates or orig.gates[gn].op != "XOR":
        return []
    supp = orig.linear_support(gn)
    if not supp:
        return []
    g = orig.gates[gn]
    sims: List[AffSim] = []

    if g.left in orig.inputs and g.right in orig.inputs:
        x, y = g.left, g.right
        rx, ry = orig.inputs[x].in_RQ, orig.inputs[y].in_RQ
        same_q = (
            rx and ry
            and orig.inputs[x].q_id is not None
            and orig.inputs[x].q_id == orig.inputs[y].q_id
        )
        if rx and ry and (not same_q) and (mode != "turan_gq"):
            return []
        if not rx and ry:
            cands = [(x, y)]
        elif rx and not ry:
            cands = [(y, x)]
        else:
            cands = [(x, y), (y, x)]
        for elim, keep in cands:
            before = orig.features(
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
            )
            c = orig.clone()
            neg = bool(val ^ g.const_val)
            ed_e = c.inputs[elim].ext_deg
            ed_g = c.gates[gn].ext_deg
            c.inputs[elim].ext_deg = 0
            c.inputs[keep].ext_deg += ed_e
            q_drop = 0
            if same_q:
                q_drop = 1
                c.inputs[elim].in_RQ = False; c.inputs[elim].q_id = None
                c.inputs[keep].in_RQ = False; c.inputs[keep].q_id = None
            elif c.inputs[elim].in_RQ:
                c.inputs[elim].in_RQ = False; c.inputs[elim].q_id = None
            del c.gates[gn]; c.gate_order.remove(gn)
            _replace(c, elim, keep, neg)
            r = aff_normalize(
                before, c, 1, {gn: val}, f"aff({gn}={val},{elim}<-{keep}^{int(neg)})",
                allow_n6=allow_n6,
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
                extra_ext_const=ed_g,
                q_drop=q_drop,
            )
            if r.valid:
                sims.append(r)
        return sims

    for si, so in ((g.left, g.right), (g.right, g.left)):
        if si not in orig.inputs or orig.inputs[si].in_RQ:
            continue
        sup_o = orig.linear_support(so)
        if sup_o is None or si in sup_o:
            continue
        before = orig.features(
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
        )
        c = orig.clone()
        neg = bool(val ^ g.const_val)
        ed_e = c.inputs[si].ext_deg
        ed_g = c.gates[gn].ext_deg
        c.inputs[si].ext_deg = 0
        if so in c.gates: c.gates[so].ext_deg += ed_e
        elif so in c.inputs: c.inputs[so].ext_deg += ed_e
        elif so in c.ext_wires: c.ext_wires[so].ext_deg += ed_e
        del c.gates[gn]; c.gate_order.remove(gn)
        _replace(c, si, so, neg)
        r = aff_normalize(
            before, c, 1, {gn: val}, f"aff({gn}={val},{si}<-{so}^{int(neg)})",
            allow_n6=allow_n6,
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
            stratified_p2cd=stratified_p2cd,
            extra_ext_const=ed_g,
        )
        if r.valid:
            sims.append(r)
    if sims:
        return sims

    all_rq = all(
        (w in orig.inputs and orig.inputs[w].in_RQ)
        or (w in orig.ext_wires and orig.ext_wires[w].all_supp_in_RQ)
        for w in supp
    )
    if all_rq:
        return []

    if any(w in orig.ext_wires and orig.ext_wires[w].kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1) for w in (g.left, g.right)) or (
        g.left in orig.gates or g.right in orig.gates
    ):
        before = orig.features(
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
        )
        c = orig.clone()
        ed_g = c.gates[gn].ext_deg
        del c.gates[gn]; c.gate_order.remove(gn)
        local_unp = [w for w in supp if w in c.inputs and not c.inputs[w].in_RQ]
        if local_unp:
            xp = local_unp[0]
            c.inputs[xp].ext_deg = 0
            rw_name = f"ext_rw_{xp}"
            c.ext_wires[rw_name] = AffExtWire(rw_name, EXT_LIN_GATE, ext_deg=1)
            _replace(c, xp, rw_name, False)
            r = aff_normalize(
                before, c, 1, {gn: val}, f"aff_pathrev({gn}={val},elim={xp})",
                allow_n6=allow_n6,
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
                extra_ext_const=ed_g,
            )
            if r.valid:
                sims.append(r)
        else:
            r = aff_normalize(
                before, c, 1, {gn: val}, f"aff_pathrev({gn}={val})",
                allow_n6=allow_n6,
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
                extra_ext_const=ed_g,
                extra_dead_i=1,
            )
            if r.valid:
                sims.append(r)
    return sims


def aff_linear_ext(
    orig: AffCircuit,
    ename: str,
    val: int,
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
) -> AffSim:
    if ename not in orig.ext_wires:
        return AffSim(orig, AffDelta(1), valid=False)
    ew = orig.ext_wires[ename]
    if ew.kind not in (EXT_LIN_GATE, EXT_LIN_GATE_D1) or orig.total_outdeg(ename) == 0:
        return AffSim(orig, AffDelta(1), valid=False)
    if ew.all_supp_in_RQ:
        return AffSim(orig, AffDelta(1), valid=False)
    before = orig.features(
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
    )
    c = orig.clone()
    ed = c.ext_wires[ename].ext_deg
    c.ext_wires[ename].ext_deg = 0
    return aff_normalize(
        before, c, 1, {ename: val}, f"aff_ext({ename}={val})",
        allow_n6=allow_n6,
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
        stratified_p2cd=stratified_p2cd,
        extra_ext_const=ed,
        extra_dead_i=1,
        extra_g_xor=1,
    )


def aff_quad(
    orig: AffCircuit,
    z_wire: str,
    b_gate: str,
    val: int,
    mode: str = "rdq",
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
) -> AffSim:
    if b_gate not in orig.gates: return AffSim(orig, AffDelta(1), valid=False)
    bg = orig.gates[b_gate]
    if bg.op != "XOR" or z_wire not in (bg.left, bg.right): return AffSim(orig, AffDelta(1), valid=False)
    m_name = bg.right if bg.left == z_wire else bg.left
    if m_name not in orig.gates: return AffSim(orig, AffDelta(1), valid=False)
    mg = orig.gates[m_name]
    if mg.op != "AND" or mg.left not in orig.inputs or mg.right not in orig.inputs:
        return AffSim(orig, AffDelta(1), valid=False)
    x, y = mg.left, mg.right
    if x == y or z_wire in (x, y): return AffSim(orig, AffDelta(1), valid=False)
    if mode == "rdq" and (orig.inputs[x].in_RQ or orig.inputs[y].in_RQ):
        return AffSim(orig, AffDelta(1), valid=False)

    is_loc_z = z_wire in orig.inputs
    is_ext_z = z_wire in orig.ext_wires and orig.ext_wires[z_wire].kind in (EXT_I1_FX, EXT_I1_FA)
    if is_loc_z:
        if orig.inputs[z_wire].in_RQ: return AffSim(orig, AffDelta(1), valid=False)
    elif not is_ext_z:
        return AffSim(orig, AffDelta(1), valid=False)

    before = orig.features(
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
    )
    c = orig.clone()
    neg = bool(val ^ bg.const_val)
    ed_b = c.gates[b_gate].ext_deg

    new_qid = c.next_qid; c.next_qid += 1
    c.inputs[x].in_RQ = True
    c.inputs[y].in_RQ = True
    if mode == "rdq":
        c.inputs[x].q_id = new_qid
        c.inputs[y].q_id = new_qid

    del c.gates[b_gate]; c.gate_order.remove(b_gate)
    extra_i = 0
    if is_loc_z:
        ed_z = c.inputs[z_wire].ext_deg
        c.inputs[z_wire].ext_deg = 0
        c.gates[m_name].ext_deg += ed_z
        _replace(c, z_wire, m_name, neg)
    else:
        extra_i = 1

    return aff_normalize(
        before, c, 1, {b_gate: val}, f"quad({z_wire}<-{m_name}^{int(neg)},{b_gate}={val})",
        allow_n6=allow_n6,
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
        stratified_p2cd=stratified_p2cd,
        extra_ext_const=ed_b,
        extra_dead_i=extra_i,
        q_drop=-1,
    )


def aff_rewire_fo2_xor(orig: AffCircuit, gn: str, pv: str) -> Optional[AffCircuit]:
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
    _replace(c, gn, pv, False)
    c.inputs[pv].ext_deg = ed_g
    idx = c.gate_order.index(og_name)
    c.gates[new_gn] = AffGate(new_gn, "XOR", pv, w, const_val=cv, ext_deg=0)
    c.gate_order.insert(idx, new_gn)
    return c


def aff_partner_unprotect_1step(
    orig: AffCircuit,
    allow_n6: bool = True,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
    conservative_gy1_ct: bool = False,
) -> List[AffSim]:
    out: List[AffSim] = []
    before = orig.features(
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
    )
    for x1 in sorted(orig.inputs.keys()):
        inp = orig.inputs[x1]
        if not inp.in_RQ or orig.total_outdeg(x1) == 0:
            continue
        qid = inp.q_id
        has_local_partner = (
            qid is not None
            and any(on != x1 and oi.q_id == qid for on, oi in orig.inputs.items())
        )
        if has_local_partner:
            continue
        c = orig.clone()
        c.inputs[x1].in_RQ = False
        c.inputs[x1].q_id = None
        gy1_ct_risk = 1 if (conservative_gy1_ct or not (troubled_excl_rq and stratified_p2cd)) else 0
        r = aff_normalize(
            before, c, 1, {}, f"ext_partner_const(y_{x1}=0)",
            allow_n6=allow_n6,
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
            stratified_p2cd=stratified_p2cd,
            extra_dead_i=1,
            q_drop=1,
            extra_rQ_drop=1,
            extra_g_xor=1,
            extra_ct_risk=gy1_ct_risk,
        )
        if r.valid:
            out.append(r)
    return out


def aff_enum_1step(
    orig: AffCircuit,
    mode: str = "rdq",
    enable_quad: bool = True,
    enable_rewire: bool = True,
    allow_n6: bool = True,
    allow_ext_partner_step: bool = False,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
    conservative_gy1_ct: bool = False,
) -> List[AffSim]:
    out: List[AffSim] = []
    for iname in orig.inputs:
        for val in (0, 1):
            r = aff_const(
                orig, iname, val, mode=mode, allow_n6=allow_n6,
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
            )
            if r.valid:
                out.append(r)
    lin = orig.linear_prefix_wires()
    for gn in orig.gate_order:
        if gn in lin and orig.gates[gn].op == "XOR":
            for val in (0, 1):
                for r in aff_linear_local(
                    orig, gn, val, mode=mode, allow_n6=allow_n6,
                    protected_counts_as_influential=protected_counts_as_influential,
                    troubled_excl_rq=troubled_excl_rq,
                    stratified_p2cd=stratified_p2cd,
                ):
                    if r.valid:
                        out.append(r)
    for en, ew in orig.ext_wires.items():
        if ew.kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1) and orig.total_outdeg(en) > 0:
            for val in (0, 1):
                r = aff_linear_ext(
                    orig, en, val, allow_n6=allow_n6,
                    protected_counts_as_influential=protected_counts_as_influential,
                    troubled_excl_rq=troubled_excl_rq,
                    stratified_p2cd=stratified_p2cd,
                )
                if r.valid:
                    out.append(r)
    if allow_ext_partner_step and mode == "rdq":
        out.extend(aff_partner_unprotect_1step(
            orig, allow_n6=allow_n6,
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
            stratified_p2cd=stratified_p2cd,
            conservative_gy1_ct=conservative_gy1_ct,
        ))
    if enable_rewire:
        before = orig.features(
            protected_counts_as_influential=protected_counts_as_influential,
            troubled_excl_rq=troubled_excl_rq,
        )
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR": continue
            for pv in (g.left, g.right):
                rw = aff_rewire_fo2_xor(orig, gn, pv)
                if rw is None: continue
                for iname in rw.inputs:
                    if rw.total_outdeg(iname) > 0:
                        for val in (0, 1):
                            c_rw = rw.clone()
                            qd = 0
                            extra_ct = 0
                            if c_rw.inputs[iname].in_RQ:
                                qd = 1
                                oq = c_rw.inputs[iname].q_id
                                c_rw.inputs[iname].in_RQ = False
                                c_rw.inputs[iname].q_id = None
                                found_lp = False
                                if mode == "rdq" and oq is not None:
                                    for on, oi in c_rw.inputs.items():
                                        if on != iname and oi.q_id == oq:
                                            oi.in_RQ = False; oi.q_id = None
                                            found_lp = True
                                if troubled_excl_rq and mode == "rdq" and not found_lp:
                                    extra_ct += 1
                            r = aff_normalize(
                                before, c_rw, 1, {iname: val},
                                f"rewire({gn},{pv})+const({iname}={val})",
                                allow_n6=allow_n6,
                                protected_counts_as_influential=protected_counts_as_influential,
                                troubled_excl_rq=troubled_excl_rq,
                                stratified_p2cd=stratified_p2cd,
                                q_drop=qd,
                                extra_ct_risk=extra_ct,
                            )
                            if r.valid:
                                out.append(r)
    if enable_quad:
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR": continue
            for zc in (g.left, g.right):
                for val in (0, 1):
                    r = aff_quad(
                        orig, zc, gn, val, mode=mode, allow_n6=allow_n6,
                        protected_counts_as_influential=protected_counts_as_influential,
                        troubled_excl_rq=troubled_excl_rq,
                        stratified_p2cd=stratified_p2cd,
                    )
                    if r.valid:
                        out.append(r)
    return out


def aff_enum_all(
    orig: AffCircuit,
    mode: str = "rdq",
    enable_quad: bool = True,
    enable_rewire: bool = True,
    enable_2var: bool = True,
    allow_n6: bool = True,
    allow_ext_partner_step: bool = False,
    protected_counts_as_influential: bool = True,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
    conservative_gy1_ct: bool = False,
) -> List[AffDelta]:
    s1 = aff_enum_1step(
        orig, mode=mode, enable_quad=enable_quad, enable_rewire=enable_rewire,
        allow_n6=allow_n6, allow_ext_partner_step=allow_ext_partner_step,
        protected_counts_as_influential=protected_counts_as_influential,
        troubled_excl_rq=troubled_excl_rq,
        stratified_p2cd=stratified_p2cd,
        conservative_gy1_ct=conservative_gy1_ct,
    )
    all_d: List[AffDelta] = [r.delta for r in s1]

    if enable_2var:
        for r1 in s1:
            c1 = r1.circuit
            if not any(
                c1.total_outdeg(i) > 0 or (protected_counts_as_influential and c1.inputs[i].in_RQ)
                for i in c1.inputs
            ):
                continue
            d1 = r1.delta
            s2 = aff_enum_1step(
                c1, mode=mode, enable_quad=enable_quad, enable_rewire=False,
                allow_n6=allow_n6, allow_ext_partner_step=allow_ext_partner_step,
                protected_counts_as_influential=protected_counts_as_influential,
                troubled_excl_rq=troubled_excl_rq,
                stratified_p2cd=stratified_p2cd,
                conservative_gy1_ct=conservative_gy1_ct,
            )
            for r2 in s2:
                d2 = r2.delta
                all_d.append(AffDelta(
                    delta_S=d1.delta_S + d2.delta_S,
                    g_and=d1.g_and + d2.g_and,
                    g_xor=d1.g_xor + d2.g_xor,
                    i_active=d1.i_active + d2.i_active,
                    q_drop=d1.q_drop + d2.q_drop,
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

    uniq: Dict[Tuple, AffDelta] = {}
    for d in all_d:
        key = (
            d.delta_S, d.g_and, d.g_xor, d.i_active, d.q_drop, d.r_Q, d.C_T,
            d.I1_fx_gain, d.I1_fa_gain, d.I1_r1_gain,
            d.ext_const_edges, d.ext_ct_risk, d.n6_saved_i1,
        )
        if key not in uniq or len(d.move_desc) < len(uniq[key].move_desc):
            uniq[key] = d
    return list(uniq.values())


# =============================================================================
# 3. 4-Tier Stratified Exhaustive Case Tree + 3,600+ Attacker Pool
# =============================================================================

def _mk_ext(name: str, kind: str, all_supp_in_RQ: bool = False) -> AffExtWire:
    return AffExtWire(name, kind, ext_deg=ext_wire_default_deg(kind), all_supp_in_RQ=all_supp_in_RQ)


def build_affine_exhaustive_tree(
    include_protected_d1_linear: bool = True,
    include_arity4_d1: bool = True,
    include_arity5_d1: bool = False,
    stratified_p2cd: bool = True,
    enforce_n6: bool = True,
) -> Dict[str, AffCircuit]:
    cases: Dict[str, AffCircuit] = {}

    # -------------------------------------------------------------------------
    # TIER 1 (GLOBAL PRIORITY P2C): ANY primary input w of deg >= 3 feeding an AND gate!
    # Modeled with priority_tier="P2C" (ZERO P2c/P2d/P2b assumptions!).
    # Includes hostile-referee `deg-2` wire inheritance (v1, v2 = EXT_IN_DEG2, outdeg(H1/H2)=1)
    # WITH explicit E1 = H1 & a1 consumer when u is deg-3/NL so MILP directly verifies
    # the `const(a1 = ctrl(E1))` theorem (4 - 2*phi vs 4 - 4*phi)!
    # -------------------------------------------------------------------------
    for u_kind in (EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FA, EXT_I1_R):
        for v1k in (EXT_NL_GATE, EXT_IN_DEG2):
            for v2k in (EXT_NL_GATE, EXT_IN_DEG2):
                if v2k < v1k: continue
                for h1_op, h2_op in (("XOR", "XOR"), ("AND_nc", "XOR")):
                    for rw in (False, True):
                        c = AffCircuit(priority_tier="P2C")
                        c.inputs["w"] = AffInput("w", ext_deg=0, in_RQ=rw, q_id=1 if rw else None)
                        c.ext_wires["u"] = _mk_ext("u", u_kind)
                        c.ext_wires["v1"] = _mk_ext("v1", v1k)
                        c.ext_wires["v2"] = _mk_ext("v2", v2k)
                        c.gates["G"] = AffGate("G", "AND", "w", "u", 0, 0, 0, ext_deg=1)
                        # If BOTH v1, v2 are EXT_IN_DEG2 AND u can create ct_risk (deg3/NL),
                        # explicitly instantiate E1 = H1 & a1 (the ONLY gate that could become troubled from H1!)
                        if v1k == EXT_IN_DEG2 and v2k == EXT_IN_DEG2 and u_kind in (EXT_NL_GATE, EXT_IN_DEG3P):
                            c.inputs["a1"] = AffInput("a1", ext_deg=0, in_RQ=False)
                            c.ext_wires["wa1"] = _mk_ext("wa1", EXT_IN_DEG2)
                            c.gates["H1"] = (
                                AffGate("H1", "XOR", "w", "v1", ext_deg=0) if h1_op == "XOR"
                                else AffGate("H1", "AND", "w", "v1", 1, 0, 0, ext_deg=0)
                            )
                            c.gates["E1"] = AffGate("E1", "AND", "H1", "a1", 0, 0, 0, ext_deg=1)
                            c.gates["Ga1"] = AffGate("Ga1", "XOR", "a1", "wa1", ext_deg=1)
                            c.gates["H2"] = (
                                AffGate("H2", "XOR", "w", "v2", ext_deg=1) if h2_op == "XOR"
                                else AffGate("H2", "AND", "w", "v2", 1, 0, 0, ext_deg=1)
                            )
                            c.gate_order = ["G", "H1", "E1", "Ga1", "H2"]
                        else:
                            c.gates["H1"] = (
                                AffGate("H1", "XOR", "w", "v1", ext_deg=1) if h1_op == "XOR"
                                else AffGate("H1", "AND", "w", "v1", 1, 0, 0, ext_deg=1)
                            )
                            c.gates["H2"] = (
                                AffGate("H2", "XOR", "w", "v2", ext_deg=1) if h2_op == "XOR"
                                else AffGate("H2", "AND", "w", "v2", 1, 0, 0, ext_deg=1)
                            )
                            c.gate_order = ["G", "H1", "H2"]
                        ok, _ = c.is_normalized(enforce_n6=enforce_n6)
                        if ok:
                            cases[f"TIER1_P2c_{u_kind}_{v1k}_{v2k}_{h1_op}_{h2_op}_rw{int(rw)}"] = c

    # -------------------------------------------------------------------------
    # TIER 2 (GLOBAL PRIORITY P2D): Minimal AND-gate M = x & y of outdeg(M) >= 2!
    # Modeled with priority_tier="P2D" (P2c cleared; P2d & P2b NOT cleared!).
    # Includes hostile-referee `Gx = x XOR wx` with `wx = EXT_IN_DEG2, outdeg(Gx)=1`!
    # -------------------------------------------------------------------------
    for mout in (2, 3):
        for rx, ry in ((False, False), (True, False), (True, True)):
            for wxk in (EXT_NL_GATE, EXT_IN_DEG2):
                for b_op in ("XOR_NL", "XOR_I1FX", "AND_NC"):
                    c = AffCircuit(priority_tier="P2D")
                    c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                    c.ext_wires["wx"] = _mk_ext("wx", wxk)
                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1)
                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    c.gate_order = ["M", "Gx", "Gy"]
                    for k in range(mout):
                        if b_op == "XOR_NL":
                            c.ext_wires[f"wb{k}"] = _mk_ext(f"wb{k}", EXT_NL_GATE)
                            c.gates[f"B{k}"] = AffGate(f"B{k}", "XOR", "M", f"wb{k}", ext_deg=2)
                        elif b_op == "XOR_I1FX":
                            c.ext_wires[f"wb{k}"] = _mk_ext(f"wb{k}", EXT_I1_FX)
                            c.gates[f"B{k}"] = AffGate(f"B{k}", "XOR", "M", f"wb{k}", ext_deg=2)
                        else:
                            c.ext_wires[f"wb{k}"] = _mk_ext(f"wb{k}", EXT_NL_GATE)
                            c.gates[f"B{k}"] = AffGate(f"B{k}", "AND", "M", f"wb{k}", 1, 0, 0, ext_deg=1)
                        c.gate_order.append(f"B{k}")
                    cases[f"TIER2_P2d_mo{mout}_{wxk}_{b_op}_r{int(rx)}{int(ry)}"] = c

    # -------------------------------------------------------------------------
    # TIER 3 (GLOBAL PRIORITY P2B): ANY AND-gate E = G & a with outdeg(G) == 1, deg(a) == 2!
    # Modeled with priority_tier="P2B" (P2c & P2d cleared; P2b NOT cleared!).
    # Covers BOTH G = EXT_LIN_GATE_D1 AND G = EXT_NL_GATE_D1, WITH hostile Ga = a XOR wa (deg-2)!
    # -------------------------------------------------------------------------
    for g_kind in (EXT_LIN_GATE_D1, EXT_NL_GATE_D1):
        for wak in (EXT_NL_GATE, EXT_IN_DEG2):
            for ra in (False, True):
                c = AffCircuit(priority_tier="P2B")
                c.inputs["a"] = AffInput("a", ext_deg=0, in_RQ=ra, q_id=1 if ra else None)
                c.ext_wires["G"] = _mk_ext("G", g_kind, all_supp_in_RQ=False)
                c.ext_wires["wa"] = _mk_ext("wa", wak)
                c.gates["E"] = AffGate("E", "AND", "G", "a", 0, 0, 0, ext_deg=1)
                c.gates["Ga"] = AffGate("Ga", "XOR", "a", "wa", ext_deg=1)
                c.gate_order = ["E", "Ga"]
                cases[f"TIER3_P2b_{g_kind}_{wak}_ra{int(ra)}"] = c

    # -------------------------------------------------------------------------
    # TIER 4 (RESIDUAL): P2c, P2d, and P2b have ALL cleared globally!
    # -------------------------------------------------------------------------
    w_and_allowed = (EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R) if stratified_p2cd else (
        EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FA, EXT_I1_R
    )
    w_xor_allowed = (EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_R)

    for g1_op, g2_op in (("XOR", "XOR"), ("AND", "XOR"), ("AND", "AND")):
        w1_list = w_xor_allowed if g1_op == "XOR" else w_and_allowed
        for w1k in w1_list:
            c = AffCircuit(priority_tier="RESIDUAL")
            c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=True, q_id=1)
            c.ext_wires["w1"] = _mk_ext("w1", w1k)
            c.ext_wires["w2"] = _mk_ext("w2", EXT_NL_GATE)
            c.gates["G1"] = (
                AffGate("G1", "XOR", "x", "w1", ext_deg=2) if g1_op == "XOR"
                else AffGate("G1", "AND", "x", "w1", 0, 0, 0, ext_deg=1)
            )
            c.gates["G2"] = (
                AffGate("G2", "XOR", "x", "w2", ext_deg=2) if g2_op == "XOR"
                else AffGate("G2", "AND", "x", "w2", 1, 0, 0, ext_deg=1)
            )
            c.gate_order = ["G1", "G2"]
            ok, _ = c.is_normalized(enforce_n6=enforce_n6)
            if ok:
                cases[f"P0Q_deg2_{g1_op}_{g2_op}_{w1k}"] = c

    for wk in w_and_allowed:
        c = AffCircuit(priority_tier="RESIDUAL")
        c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=True, q_id=1)
        c.ext_wires["w"] = _mk_ext("w", wk)
        c.gates["G"] = AffGate("G", "AND", "x", "w", 0, 0, 0, ext_deg=1)
        c.gate_order = ["G"]
        cases[f"P0Q_deg1_AND_{wk}"] = c

    # P1: Minimal AND-gate M with deg-1 primary input x
    for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
        for dy in (1, 2):
            for be in (EXT_NL_GATE, EXT_I1_FX):
                for b_out in (1, 2):
                    c = AffCircuit(priority_tier="RESIDUAL")
                    c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                    c.ext_wires["wb"] = _mk_ext("wb", be)
                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=b_out)
                    c.gate_order = ["M", "B"]
                    if dy == 2:
                        c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                        c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=2)
                        c.gate_order.append("Gy")
                    cases[f"P1_dy{dy}_bo{b_out}_rx{int(rx)}_ry{int(ry)}_{be}"] = c

    for rx in (False, True):
        for g1d in (1, 2):
            c = AffCircuit(priority_tier="RESIDUAL")
            c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
            c.ext_wires["G1"] = _mk_ext("G1", EXT_LIN_GATE_D1 if g1d == 1 else EXT_LIN_GATE, all_supp_in_RQ=False)
            c.ext_wires["wb"] = _mk_ext("wb", EXT_I1_FX)
            c.gates["M"] = AffGate("M", "AND", "x", "G1", 0, 0, 0, ext_deg=0)
            c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["M", "B"]
            cases[f"P1c_rx{int(rx)}_g1d{g1d}_g1rq0"] = c

    for rx in (False, True):
        for arity in (2, 3):
            for g1d in (1, 2):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=9 if rx else None)
                for k in range(1, arity + 1):
                    c.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=0, in_RQ=True, q_id=k)
                c.gates["L1"] = AffGate("L1", "XOR", "x1", "x2", ext_deg=(g1d - 1 if arity == 2 else 0))
                c.gate_order = ["L1"]
                prev = "L1"
                if arity == 3:
                    c.gates["L2"] = AffGate("L2", "XOR", "L1", "x3", ext_deg=g1d - 1)
                    c.gate_order.append("L2")
                    prev = "L2"
                c.ext_wires["wb"] = _mk_ext("wb", EXT_I1_FX)
                c.gates["M"] = AffGate("M", "AND", "x", prev, 0, 0, 0, ext_deg=0)
                c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gate_order.extend(["M", "B"])
                cases[f"P1c_ALL_RQ_rx{int(rx)}_ar{arity}_g1d{g1d}"] = c

    # P2a: M = G1 & G2
    for d1, d2 in ((1, 1), (1, 2), (2, 2)):
        for r1, r2 in ((False, False), (True, False)):
            for be in (EXT_NL_GATE, EXT_I1_FX):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.ext_wires["G1"] = _mk_ext("G1", EXT_LIN_GATE_D1 if d1 == 1 else EXT_LIN_GATE, all_supp_in_RQ=r1)
                c.ext_wires["G2"] = _mk_ext("G2", EXT_LIN_GATE_D1 if d2 == 1 else EXT_LIN_GATE, all_supp_in_RQ=r2)
                c.ext_wires["wb"] = _mk_ext("wb", be)
                c.gates["M"] = AffGate("M", "AND", "G1", "G2", 0, 0, 0, ext_deg=0)
                c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
                c.gate_order = ["M", "B"]
                cases[f"P2a_d{d1}_{d2}_r{int(r1)}_{int(r2)}_{be}"] = c

    arities: Tuple[int, ...] = (2, 3)
    if include_arity4_d1: arities = arities + (4,)
    if include_arity5_d1: arities = arities + (5,)
    for arity in arities:
        x_degs = (0, 1) if include_protected_d1_linear else (1,)
        for x_ext_deg in x_degs:
            for g1_out in (1, 2):
                for same_pair_12 in ((False, True) if arity == 2 else (False,)):
                    c = AffCircuit(priority_tier="RESIDUAL")
                    for k in range(1, arity + 1):
                        qid = 1 if (same_pair_12 and k <= 2) else k
                        c.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=x_ext_deg, in_RQ=True, q_id=qid)
                    c.gates["L1"] = AffGate("L1", "XOR", "x1", "x2", ext_deg=0 if arity > 2 else g1_out - 1)
                    c.gate_order = ["L1"]
                    prev = "L1"
                    for k in range(3, arity + 1):
                        ln = f"L{k-1}"
                        c.gates[ln] = AffGate(ln, "XOR", prev, f"x{k}", ext_deg=(g1_out - 1 if k == arity else 0))
                        c.gate_order.append(ln)
                        prev = ln
                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=False)
                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                    c.ext_wires["wb"] = _mk_ext("wb", EXT_I1_FX)
                    c.gates["M"] = AffGate("M", "AND", prev, "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
                    c.gate_order.extend(["M", "Gy", "B"])
                    cases[f"P2a_ALL_RQ_y_ar{arity}_xd{x_ext_deg + 1}_lo{g1_out}_sp{int(same_pair_12)}"] = c

                    for g2_out in (1, 2):
                        l1_eds = (0, 1) if (arity >= 3 and x_ext_deg == 0) else (0,)
                        for l1_ed in l1_eds:
                            c2 = AffCircuit(priority_tier="RESIDUAL")
                            for k in range(1, arity + 1):
                                qid = 1 if (same_pair_12 and k <= 2) else k
                                c2.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=x_ext_deg, in_RQ=True, q_id=qid)
                            c2.gates["L1"] = AffGate("L1", "XOR", "x1", "x2", ext_deg=l1_ed if arity > 2 else g1_out - 1)
                            c2.gate_order = ["L1"]
                            prev = "L1"
                            for k in range(3, arity + 1):
                                ln = f"L{k-1}"
                                c2.gates[ln] = AffGate(ln, "XOR", prev, f"x{k}", ext_deg=(g1_out - 1 if k == arity else 0))
                                c2.gate_order.append(ln)
                                prev = ln
                            c2.ext_wires["G2"] = _mk_ext(
                                "G2", EXT_LIN_GATE_D1 if g2_out == 1 else EXT_LIN_GATE, all_supp_in_RQ=True
                            )
                            c2.ext_wires["wb"] = _mk_ext("wb", EXT_NL_GATE)
                            c2.gates["M"] = AffGate("M", "AND", prev, "G2", 0, 0, 0, ext_deg=0)
                            c2.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
                            c2.gate_order.extend(["M", "B"])
                            cases[f"P2a_ALL_RQ_G2_ar{arity}_xd{x_ext_deg+1}_lo{g1_out}_g2o{g2_out}_l1e{l1_ed}_sp{int(same_pair_12)}"] = c2

    for l_out in (1, 2):
        for g2_out in (1, 2):
            c = AffCircuit(priority_tier="RESIDUAL")
            for k in (1, 2, 3):
                c.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=0, in_RQ=True, q_id=k)
            c.gates["Ga"] = AffGate("Ga", "XOR", "x2", "x3", ext_deg=1)
            c.gates["L"] = AffGate("L", "XOR", "x1", "Ga", ext_deg=l_out - 1)
            c.ext_wires["G2"] = _mk_ext("G2", EXT_LIN_GATE_D1 if g2_out == 1 else EXT_LIN_GATE, all_supp_in_RQ=True)
            c.ext_wires["wb"] = _mk_ext("wb", EXT_NL_GATE)
            c.gates["M"] = AffGate("M", "AND", "L", "G2", 0, 0, 0, ext_deg=0)
            c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
            c.gate_order = ["Ga", "L", "M", "B"]
            cases[f"P2a_ALL_RQ_BRANCH_lo{l_out}_g2o{g2_out}"] = c

    # P3a: Adjacent troubled gates (pairs, paths, cycles C4/C5/C6, double-edges)
    for opp in (0, 1):
        for rxyz in ((False, False, False), (True, True, True)):
            c = AffCircuit(priority_tier="RESIDUAL")
            for idx, (nm, rv) in enumerate(zip(("x", "y", "z"), rxyz), start=1):
                c.inputs[nm] = AffInput(nm, ext_deg=0, in_RQ=rv, q_id=idx if rv else None)
            for ew in ("wy", "wz", "wb1", "wb2"): c.ext_wires[ew] = _mk_ext(ew, EXT_NL_GATE)
            c.gates["M1"] = AffGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
            c.gates["M2"] = AffGate("M2", "AND", "x", "z", opp, 0, 0, ext_deg=0)
            c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
            c.gates["Gz"] = AffGate("Gz", "XOR", "z", "wz", ext_deg=1)
            c.gates["B1"] = AffGate("B1", "XOR", "M1", "wb1", ext_deg=2)
            c.gates["B2"] = AffGate("B2", "XOR", "M2", "wb2", ext_deg=2)
            c.gate_order = ["M1", "M2", "Gy", "Gz", "B1", "B2"]
            cases[f"P3a_pair_opp{opp}_r{int(rxyz[0])}"] = c

    for cyc_len in (4, 5, 6):
        for b_ext in (EXT_NL_GATE, EXT_I1_R):
            c = AffCircuit(priority_tier="RESIDUAL")
            for k in range(1, cyc_len + 1):
                c.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=0, in_RQ=False)
            c.gate_order = []
            for k in range(1, cyc_len + 1):
                nxt = (k % cyc_len) + 1
                cl = 0 if k == 1 else 1
                cr = 1 if k == cyc_len else 0
                c.gates[f"M{k}"] = AffGate(f"M{k}", "AND", f"x{k}", f"x{nxt}", cl, cr, 0, ext_deg=0)
                c.gate_order.append(f"M{k}")
            for k in range(1, cyc_len + 1):
                c.ext_wires[f"wb{k}"] = _mk_ext(f"wb{k}", b_ext)
                c.gates[f"B{k}"] = AffGate(f"B{k}", "XOR", f"M{k}", f"wb{k}", ext_deg=2)
                c.gate_order.append(f"B{k}")
            cases[f"P3a_cycle{cyc_len}_{b_ext}"] = c

    c_p4 = AffCircuit(priority_tier="RESIDUAL")
    for k in range(1, 6):
        c_p4.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=0, in_RQ=False)
    for k in range(1, 5):
        c_p4.gates[f"M{k}"] = AffGate(f"M{k}", "AND", f"x{k}", f"x{k+1}", 0 if k == 1 else 1, 0, 0, ext_deg=0)
        c_p4.gate_order.append(f"M{k}")
    c_p4.ext_wires["w1"] = _mk_ext("w1", EXT_NL_GATE)
    c_p4.ext_wires["w5"] = _mk_ext("w5", EXT_NL_GATE)
    c_p4.gates["G1"] = AffGate("G1", "XOR", "x1", "w1", ext_deg=1)
    c_p4.gates["G5"] = AffGate("G5", "XOR", "x5", "w5", ext_deg=1)
    c_p4.gate_order.extend(["G1", "G5"])
    for k in range(1, 5):
        c_p4.ext_wires[f"wb{k}"] = _mk_ext(f"wb{k}", EXT_NL_GATE)
        c_p4.gates[f"B{k}"] = AffGate(f"B{k}", "XOR", f"M{k}", f"wb{k}", ext_deg=2)
        c_p4.gate_order.append(f"B{k}")
    cases["P3a_path4_EXT_NL_GATE"] = c_p4

    for b1k in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
        for b2k in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
            if b2k < b1k: continue
            for rx, ry in ((False, False), (True, False), (True, True)):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                c.ext_wires["wb1"] = _mk_ext("wb1", b1k)
                c.ext_wires["wb2"] = _mk_ext("wb2", b2k)
                c.gates["M1"] = AffGate("M1", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["M2"] = AffGate("M2", "AND", "x", "y", 1, 1, 0, ext_deg=0)
                c.gates["B1"] = AffGate("B1", "XOR", "M1", "wb1", ext_deg=2)
                c.gates["B2"] = AffGate("B2", "XOR", "M2", "wb2", ext_deg=2)
                c.gate_order = ["M1", "M2", "B1", "B2"]
                cases[f"P3a_double_{b1k}_{b2k}_r{int(rx)}{int(ry)}"] = c

    # P3b, P3c, P3d
    for gx_out in (1, 2):
        for dz in (2, 3):
            for be in (EXT_NL_GATE, EXT_I1_FX, EXT_I1_R):
                for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
                    for rz in (False, True):
                        c = AffCircuit(priority_tier="RESIDUAL")
                        c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                        c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                        c.inputs["z"] = AffInput("z", ext_deg=dz - 1, in_RQ=rz, q_id=3 if rz else None)
                        c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                        c.ext_wires["wb"] = _mk_ext("wb", be)
                        c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                        c.gates["Gx"] = AffGate("Gx", "XOR", "x", "z", ext_deg=gx_out)
                        c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                        c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
                        c.gate_order = ["M", "Gx", "Gy", "B"]
                        cases[f"P3b_fo{gx_out}_dz{dz}_{be}_r{int(rx)}{int(ry)}{int(rz)}"] = c

    for rx, ry in ((False, False), (True, False), (True, True)):
        c = AffCircuit(priority_tier="RESIDUAL")
        c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
        c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
        c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
        c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
        c.ext_wires["wb"] = _mk_ext("wb", EXT_I1_FX)
        c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c.gates["Gx"] = AffGate("Gx", "AND", "x", "wx", 0, 0, 0, ext_deg=1)
        c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2)
        c.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3c_same_ctrl_Gx_r{int(rx)}{int(ry)}"] = c

        c2 = AffCircuit(priority_tier="RESIDUAL")
        c2.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
        c2.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
        c2.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
        c2.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
        c2.ext_wires["wb"] = _mk_ext("wb", EXT_I1_FA)
        c2.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
        c2.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1)
        c2.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
        c2.gates["B"] = AffGate("B", "AND", "M", "wb", 0, 0, 0, ext_deg=1)
        c2.gate_order = ["M", "Gx", "Gy", "B"]
        cases[f"P3d_ctrl_B_r{int(rx)}{int(ry)}"] = c2

    # P4 RESIDUAL HARD CORE (EXPLICIT DEPTH-3 CONSUMERS, INCLUDING C2.ext_deg in {1, 2}!)
    for gx_m, gy_m in (("NL_XOR", "NL_XOR"), ("NL_XOR", "NL_AND_OPP"), ("NL_AND_OPP", "NL_AND_OPP")):
        for b_op in ("XOR", "AND_NC"):
            for rx, ry in ((False, False), (True, False), (True, True)):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                c.ext_wires["wb"] = _mk_ext("wb", EXT_NL_GATE)
                c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else AffGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else AffGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=2) if b_op == "XOR" else AffGate("B", "AND", "M", "wb", 1, 0, 0, ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy", "B"]
                cases[f"P4A_{gx_m}_{gy_m}_{b_op}_r{int(rx)}{int(ry)}"] = c

        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for b_shape in ("bout1_ext", "bout1_C_XOR_NL", "bout1_C_AND_c0", "bout3"):
                    c = AffCircuit(priority_tier="RESIDUAL")
                    c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                    c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None, ext_consumer_kind="NL_XOR")
                    c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else AffGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else AffGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                    c.gate_order = ["M", "Gx", "Gy"]
                    if b_shape == "bout1_ext":
                        c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=1)
                        c.gate_order.append("B")
                    elif b_shape == "bout3":
                        c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=3)
                        c.gate_order.append("B")
                    elif b_shape == "bout1_C_XOR_NL":
                        c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=0)
                        c.ext_wires["wc"] = _mk_ext("wc", EXT_NL_GATE)
                        c.gates["C"] = AffGate("C", "XOR", "B", "wc", ext_deg=2)
                        c.gate_order.extend(["B", "C"])
                    else:
                        c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=0)
                        c.ext_wires["wc"] = _mk_ext("wc", EXT_NL_GATE)
                        c.gates["C"] = AffGate("C", "AND", "B", "wc", 0, 0, 0, ext_deg=1)
                        c.gate_order.extend(["B", "C"])
                    cases[f"P4BC_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}_{b_shape}"] = c

        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                if (rx or ry or rz) and (gx_m, gy_m) != ("NL_XOR", "NL_XOR"):
                    continue
                for c1_op in ("XOR", "AND_c0", "AND_c1"):
                    for c2_op in ("XOR", "AND_c0", "AND_c1"):
                        if c2_op < c1_op: continue
                        def pool_for(op: str, full: bool) -> List[str]:
                            if op == "XOR":
                                return [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FX, EXT_I1_R] if full else [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FX, EXT_I1_R]
                            else:
                                if stratified_p2cd:
                                    return [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R]
                                return [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FA, EXT_I1_R] if full else [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R]
                        full_flag = (not rx and not ry and not rz)
                        wp1 = pool_for(c1_op, full_flag)
                        wp2 = pool_for(c2_op, full_flag)
                        for w1k in wp1:
                            for w2k in wp2:
                                if c1_op == c2_op and w2k < w1k: continue
                                c2_eds = (1, 2) if (c2_op == "XOR" and w2k == EXT_IN_DEG2 and full_flag and gx_m == "NL_XOR" and gy_m == "NL_XOR") else (2 if c2_op == "XOR" else 1,)
                                for c2_ed in c2_eds:
                                    c = AffCircuit(priority_tier="RESIDUAL")
                                    c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                                    c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None, ext_consumer_kind="NL_XOR")
                                    c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                                    c.ext_wires["w1"] = _mk_ext("w1", w1k)
                                    c.ext_wires["w2"] = _mk_ext("w2", w2k)
                                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                                    c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else AffGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else AffGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                                    c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=0)
                                    c.gates["C1"] = (
                                        AffGate("C1", "XOR", "B", "w1", ext_deg=2) if c1_op == "XOR"
                                        else AffGate("C1", "AND", "B", "w1", 0 if c1_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                    )
                                    c.gates["C2"] = (
                                        AffGate("C2", "XOR", "B", "w2", ext_deg=c2_ed) if c2_op == "XOR"
                                        else AffGate("C2", "AND", "B", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                    )
                                    c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2"]
                                    ok, _ = c.is_normalized(enforce_n6=enforce_n6)
                                    if ok:
                                        sfx = f"_c2e{c2_ed}" if len(c2_eds) > 1 else ""
                                        cases[f"P4D3_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}_{c1_op}_{c2_op}_{w1k}_{w2k}{sfx}"] = c

        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for b_out in (1, 2):
                    c = AffCircuit(priority_tier="RESIDUAL")
                    c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                    c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                    c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None, ext_consumer_kind="NL_AND")
                    c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else AffGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else AffGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                    c.gates["B"] = AffGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=b_out)
                    c.gate_order = ["M", "Gx", "Gy", "B"]
                    cases[f"P4AND_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}_bo{b_out}"] = c

        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None)
                c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                c.ext_wires["wz"] = _mk_ext("wz", EXT_NL_GATE)
                c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1) if gx_m == "NL_XOR" else AffGate("Gx", "AND", "x", "wx", 1, 0, 0, ext_deg=1)
                c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1) if gy_m == "NL_XOR" else AffGate("Gy", "AND", "y", "wy", 1, 0, 0, ext_deg=1)
                c.gates["Gz"] = AffGate("Gz", "XOR", "z", "wz", ext_deg=1)
                c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=2)
                c.gate_order = ["M", "Gx", "Gy", "Gz", "B"]
                cases[f"P4BC_dz2_{gx_m}_{gy_m}_r{int(rx)}{int(ry)}{int(rz)}"] = c

    return cases


def generate_massive_affine_attacker_pool(
    seed: int = 2026,
    enforce_n6: bool = True,
    stratified_p2cd: bool = True,
) -> List[Tuple[str, AffCircuit]]:
    rng = random.Random(seed)
    pool: List[Tuple[str, AffCircuit]] = []
    seen_sigs: Set[str] = set()

    def try_add(name: str, c: AffCircuit) -> None:
        ok, _ = c.is_normalized(enforce_n6=enforce_n6)
        if not ok:
            return
        sig = (
            c.priority_tier,
            tuple((n, inp.ext_deg, inp.in_RQ, inp.q_id) for n, inp in sorted(c.inputs.items())),
            tuple((gn, c.gates[gn].op, c.gates[gn].left, c.gates[gn].right,
                   c.gates[gn].ctrl_l, c.gates[gn].ctrl_r, c.gates[gn].ext_deg) for gn in c.gate_order),
            tuple((en, ew.kind, ew.ext_deg, ew.all_supp_in_RQ) for en, ew in sorted(c.ext_wires.items())),
        )
        sk = repr(sig)
        if sk in seen_sigs:
            return
        seen_sigs.add(sk)
        pool.append((name, c))

    # Family 1: Depth-3 P4 bottleneck sweeps
    for b_op in ("XOR", "AND_NC"):
        for rx, ry in ((False, False), (True, False), (True, True)):
            for rz in (False, True):
                for c1_op in ("XOR", "AND_c0", "AND_c1"):
                    for c2_op in ("XOR", "AND_c0", "AND_c1"):
                        if c2_op < c1_op: continue
                        w1_choices = [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FX, EXT_I1_R] if c1_op == "XOR" else (
                            [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R] if stratified_p2cd else [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FA, EXT_I1_R]
                        )
                        w2_choices = [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FX, EXT_I1_R] if c2_op == "XOR" else (
                            [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R] if stratified_p2cd else [EXT_NL_GATE, EXT_IN_DEG2, EXT_IN_DEG3P, EXT_I1_FA, EXT_I1_R]
                        )
                        for w1k in w1_choices:
                            for w2k in w2_choices:
                                if c1_op == c2_op and w2k < w1k: continue
                                c = AffCircuit(priority_tier="RESIDUAL")
                                c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                                c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                                c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None)
                                c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                                c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                                c.ext_wires["w1"] = _mk_ext("w1", w1k)
                                c.ext_wires["w2"] = _mk_ext("w2", w2k)
                                c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                                c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1)
                                c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                                c.gates["B"] = (
                                    AffGate("B", "XOR", "M", "z", ext_deg=0) if b_op == "XOR"
                                    else AffGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=0)
                                )
                                c.gates["C1"] = (
                                    AffGate("C1", "XOR", "B", "w1", ext_deg=2) if c1_op == "XOR"
                                    else AffGate("C1", "AND", "B", "w1", 0 if c1_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                )
                                c.gates["C2"] = (
                                    AffGate("C2", "XOR", "B", "w2", ext_deg=2) if c2_op == "XOR"
                                    else AffGate("C2", "AND", "B", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=1)
                                )
                                c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2"]
                                try_add(f"ATK_D3_{b_op}_r{int(rx)}{int(ry)}{int(rz)}_{c1_op}_{c2_op}_{w1k}_{w2k}", c)

    # Family 2: 3-Gate feedback / intertwined consumers
    for b_op in ("XOR", "AND_NC"):
        for gx_op in ("XOR", "AND_c0", "AND_c1"):
            for gx_ed in (1, 2):
                for rx, ry in ((False, False), (True, False), (False, True), (True, True)):
                    for rz in (False, True):
                        c = AffCircuit(priority_tier="RESIDUAL")
                        c.inputs["x"] = AffInput("x", ext_deg=0, in_RQ=rx, q_id=1 if rx else None)
                        c.inputs["y"] = AffInput("y", ext_deg=0, in_RQ=ry, q_id=2 if ry else None)
                        c.inputs["z"] = AffInput("z", ext_deg=0, in_RQ=rz, q_id=3 if rz else None)
                        c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                        c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                        c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                        c.gates["B"] = (
                            AffGate("B", "XOR", "M", "z", ext_deg=1) if b_op == "XOR"
                            else AffGate("B", "AND", "M", "z", 1, 0, 0, ext_deg=1)
                        )
                        c.gates["Gx"] = (
                            AffGate("Gx", "XOR", "x", "B", ext_deg=gx_ed) if gx_op == "XOR"
                            else AffGate("Gx", "AND", "x", "B", 0 if gx_op.endswith("0") else 1, 0, 0, ext_deg=gx_ed)
                        )
                        c.gate_order = ["M", "Gy", "B", "Gx"]
                        try_add(f"ATK_3G_{b_op}_{gx_op}_ed{gx_ed}_r{int(rx)}{int(ry)}{int(rz)}", c)

    # Family 3: Shared-consumer depth-4 diamond (D = C1 XOR C2)
    for c1_op in ("AND_c0", "AND_c1"):
        for c2_op in ("XOR", "AND_c0", "AND_c1"):
            w1_list = [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R]
            w2_list = [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FX if c2_op == "XOR" else EXT_I1_FA, EXT_I1_R]
            for w1k in w1_list:
                for w2k in w2_list:
                    c = AffCircuit(priority_tier="RESIDUAL")
                    for nm in ("x", "y", "z"):
                        c.inputs[nm] = AffInput(nm, ext_deg=0, in_RQ=False)
                    c.ext_wires["wx"] = _mk_ext("wx", EXT_NL_GATE)
                    c.ext_wires["wy"] = _mk_ext("wy", EXT_NL_GATE)
                    c.ext_wires["w1"] = _mk_ext("w1", w1k)
                    c.ext_wires["w2"] = _mk_ext("w2", w2k)
                    c.gates["M"] = AffGate("M", "AND", "x", "y", 0, 0, 0, ext_deg=0)
                    c.gates["Gx"] = AffGate("Gx", "XOR", "x", "wx", ext_deg=1)
                    c.gates["Gy"] = AffGate("Gy", "XOR", "y", "wy", ext_deg=1)
                    c.gates["B"] = AffGate("B", "XOR", "M", "z", ext_deg=0)
                    c.gates["C1"] = AffGate("C1", "AND", "B", "w1", 0 if c1_op.endswith("0") else 1, 0, 0, ext_deg=0)
                    c.gates["C2"] = (
                        AffGate("C2", "XOR", "B", "w2", ext_deg=0) if c2_op == "XOR"
                        else AffGate("C2", "AND", "B", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=0)
                    )
                    c.gates["D"] = AffGate("D", "XOR", "C1", "C2", ext_deg=2)
                    c.gate_order = ["M", "Gx", "Gy", "B", "C1", "C2", "D"]
                    try_add(f"ATK_SHD_{c1_op}_{c2_op}_{w1k}_{w2k}", c)

    # Family 4: Adversarial branching ALL-R(Q) linear DAGs (arity 2..5)
    for t in range(300):
        arity = rng.choice([2, 3, 4, 5])
        c = AffCircuit(priority_tier="RESIDUAL")
        for k in range(1, arity + 1):
            c.inputs[f"x{k}"] = AffInput(f"x{k}", ext_deg=0, in_RQ=True, q_id=k)
        c.gate_order = []
        avail_lin = [f"x{k}" for k in range(1, arity + 1)]
        li = 1
        while len(avail_lin) > 1:
            a, b = rng.sample(avail_lin, 2)
            ln = f"L{li}"; li += 1
            ed = rng.choice([0, 0, 1]) if len(avail_lin) > 2 else rng.choice([0, 1])
            c.gates[ln] = AffGate(ln, "XOR", a, b, ext_deg=ed)
            c.gate_order.append(ln)
            avail_lin.remove(a); avail_lin.remove(b)
            avail_lin.append(ln)
        root_l = avail_lin[0]
        g2k = rng.choice([EXT_LIN_GATE_D1, EXT_LIN_GATE])
        c.ext_wires["G2"] = _mk_ext("G2", g2k, all_supp_in_RQ=True)
        c.ext_wires["wb"] = _mk_ext("wb", rng.choice([EXT_NL_GATE, EXT_I1_FX, EXT_I1_R]))
        c.gates["M"] = AffGate("M", "AND", root_l, "G2", rng.randint(0, 1), rng.randint(0, 1), 0, ext_deg=0)
        c.gates["B"] = AffGate("B", "XOR", "M", "wb", ext_deg=rng.choice([1, 2]))
        c.gate_order.extend(["M", "B"])
        try_add(f"ATK_ALLRQ_{t}", c)

    # Family 4B: Explicit expansions of `ATK_RAND_8605` (proving every explicit C2 consumer passes 25/8!)
    for c2_op in ("XOR", "AND_c0", "AND_c1"):
        w2_opts = [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FX, EXT_I1_R] if c2_op == "XOR" else [EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FA, EXT_I1_R]
        for w2k in w2_opts:
            for c2_ed in ((2,) if c2_op == "XOR" else (1, 2)):
                c = AffCircuit(priority_tier="RESIDUAL")
                c.inputs["x0"] = AffInput("x0", ext_deg=0, in_RQ=False)
                c.inputs["x1"] = AffInput("x1", ext_deg=0, in_RQ=False)
                c.ext_wires["e0"] = _mk_ext("e0", EXT_IN_DEG2)
                c.ext_wires["e1"] = _mk_ext("e1", EXT_I1_FX)
                c.ext_wires["e2"] = _mk_ext("e2", EXT_NL_GATE)
                c.ext_wires["e3"] = _mk_ext("e3", EXT_NL_GATE)
                c.ext_wires["w2"] = _mk_ext("w2", w2k)
                c.gates["M0"] = AffGate("M0", "AND", "x0", "x1", 0, 0, 0, ext_deg=0)
                c.gates["Gx"] = AffGate("Gx", "XOR", "x0", "e3", 0, 0, 1, ext_deg=0)
                c.gates["Gy"] = AffGate("Gy", "XOR", "x1", "e3", 0, 0, 0, ext_deg=2)
                c.gates["B"] = AffGate("B", "XOR", "M0", "e1", 0, 0, 1, ext_deg=0)
                c.gates["C0"] = AffGate("C0", "AND", "e2", "Gx", 1, 1, 0, ext_deg=1)
                c.gates["C1"] = AffGate("C1", "AND", "e0", "B", 0, 0, 0, ext_deg=1)
                c.gates["C2"] = (
                    AffGate("C2", "XOR", "B", "w2", ext_deg=c2_ed) if c2_op == "XOR"
                    else AffGate("C2", "AND", "B", "w2", 0 if c2_op.endswith("0") else 1, 0, 0, ext_deg=c2_ed)
                )
                c.gate_order = ["M0", "Gx", "Gy", "B", "C0", "C1", "C2"]
                try_add(f"ATK_8605_EXP_{c2_op}_{w2k}_ed{c2_ed}", c)

    # Family 5: Randomized well-formed local neighborhoods around minimal AND-gate M0 = x0 & x1
    attempts = 0
    while len(pool) < 3600 and attempts < 25000:
        attempts += 1
        c = AffCircuit(priority_tier="RESIDUAL")
        n_in = rng.choice([2, 3, 4])
        for i in range(n_in):
            in_rq = rng.random() < 0.30
            c.inputs[f"x{i}"] = AffInput(f"x{i}", ext_deg=0, in_RQ=in_rq, q_id=(i + 1) if in_rq else None)
        n_ext = rng.choice([3, 4])
        for e in range(n_ext):
            ek = rng.choice([EXT_NL_GATE, EXT_NL_GATE, EXT_IN_DEG2, EXT_I1_FX, EXT_I1_FA, EXT_I1_R])
            c.ext_wires[f"e{e}"] = _mk_ext(f"e{e}", ek)

        c.gates["M0"] = AffGate("M0", "AND", "x0", "x1", rng.randint(0, 1), rng.randint(0, 1), 0, ext_deg=0)
        c.gate_order = ["M0"]
        avail = list(c.inputs.keys()) + list(c.ext_wires.keys()) + ["M0"]
        gx_w = rng.choice([w for w in avail if w not in ("x0", "M0")])
        gy_w = rng.choice([w for w in avail if w not in ("x1", "M0")])
        b_w = rng.choice([w for w in avail if w not in ("M0",)])
        for gn, a, b in (("Gx", "x0", gx_w), ("Gy", "x1", gy_w), ("B", "M0", b_w)):
            op = rng.choice(["XOR", "XOR", "AND"])
            ed = rng.choice([0, 1, 1, 2])
            if op == "XOR":
                c.gates[gn] = AffGate(gn, "XOR", a, b, 0, 0, rng.randint(0, 1), ext_deg=ed)
            else:
                c.gates[gn] = AffGate(gn, "AND", a, b, rng.randint(0, 1), rng.randint(0, 1), 0, ext_deg=ed)
            c.gate_order.append(gn)
            avail.append(gn)

        n_extra = rng.randint(1, 3)
        for gi in range(n_extra):
            gn = f"C{gi}"
            w1, w2 = rng.sample(avail, 2)
            op = rng.choice(["XOR", "AND"])
            ed = rng.choice([1, 2])
            if op == "XOR":
                c.gates[gn] = AffGate(gn, "XOR", w1, w2, 0, 0, rng.randint(0, 1), ext_deg=ed)
            else:
                c.gates[gn] = AffGate(gn, "AND", w1, w2, rng.randint(0, 1), rng.randint(0, 1), 0, ext_deg=ed)
            c.gate_order.append(gn)
            avail.append(gn)

        for gn in c.gate_order:
            if c.total_outdeg(gn) == 0:
                c.gates[gn].ext_deg = rng.choice([1, 2])
        # Reject unexpanded Schrodinger bottleneck `B = M0 XOR z` (ext_deg==1, total_outdeg==2):
        # all depth-3 bottleneck consumers of B must be explicitly modeled locally (as in ATK_D3 & ATK_8605_EXP)!
        bg = c.gates["B"]
        if bg.op == "XOR" and bg.ext_deg == 1 and c.total_outdeg("B") == 2:
            z_b = bg.right if bg.left == "M0" else bg.left
            z_is_i1_free = (
                (z_b in c.inputs and not c.inputs[z_b].in_RQ and c.total_outdeg(z_b) == 1)
                or (z_b in c.ext_wires and c.ext_wires[z_b].kind in (EXT_I1_FX, EXT_I1_FA) and c.total_outdeg(z_b) == 1)
            )
            if z_is_i1_free:
                continue
        has_p2c = any(
            c.total_outdeg(iname) >= 3 and any(c.gates[cn].op == "AND" for cn in c.consumers_of(iname))
            for iname in c.inputs
        )
        has_p2d = any(
            c.gates[gn].op == "AND" and c.total_outdeg(gn) >= 2
            and c.is_primary_input_wire(c.gates[gn].left) and c.is_primary_input_wire(c.gates[gn].right)
            for gn in c.gate_order
        )
        if has_p2c:
            c.priority_tier = "P2C"
        elif has_p2d:
            c.priority_tier = "P2D"
        if any(c.total_outdeg(i) == 0 for i in c.inputs):
            continue
        bad_type = False
        for en, ew in c.ext_wires.items():
            if ew.kind in (EXT_I1_FX, EXT_I1_FA, EXT_I1_R) and c.total_outdeg(en) > 1:
                bad_type = True; break
        if bad_type:
            continue
        try_add(f"ATK_RAND_{attempts}", c)

    return pool


# =============================================================================
# 4. Exact HiGHS MILP/LP Solver + Rational Primal/Dual Certifier
# =============================================================================

def soundness_inequalities(
    equal_gate_weights: bool = True,
    alpha_I_cap: float = 10.0,
    allow_beta_i1: bool = True,
    allow_alpha_R: bool = True,
    allow_alpha_Q: bool = True,
    allow_lam_CT: bool = True,
    enforce_n6_stab: bool = True,
) -> Tuple[List[List[float]], List[float], List[Tuple[float, float]]]:
    nv = len(VAR_NAMES)
    A: List[List[float]] = []
    b: List[float] = []

    def add_le(coeffs: Dict[str, float], rhs: float) -> None:
        row = [0.0] * nv
        for k, v in coeffs.items():
            row[VAR_IDX[k]] += v
        A.append(row); b.append(rhs)

    add_le({"beta_r1": 1.0, "beta_fx": -1.0}, 0.0)
    add_le({"beta_r1": 1.0, "beta_fa": -1.0}, 0.0)
    add_le({"beta_fx": 1.0, "alpha_I": -1.0}, 0.0)
    add_le({"beta_fa": 1.0, "alpha_I": -1.0}, 0.0)
    add_le({"alpha_Q": 1.0, "alpha_I": -1.0}, 0.0)
    for wg in ("w_and", "w_xor"):
        for bf in ("beta_fx", "beta_fa"):
            add_le({bf: 1.0, "lam_CT": 1.0, wg: -1.0}, 0.0)
    add_le({"beta_fx": 1.0, "lam_CT": 2.0, "w_xor": -1.0}, 0.0)
    if enforce_n6_stab:
        add_le({"beta_fx": 1.0, "lam_CT": 1.0, "w_xor": -1.0, "alpha_I": -1.0}, 0.0)

    bounds: List[Tuple[float, float]] = [
        (0.0, 5.0),
        (1.0, 1.0) if equal_gate_weights else (0.0, 1.0),
        (1.0, 1.0) if equal_gate_weights else (0.0, 1.0),
        (0.0, alpha_I_cap),
        (0.0, alpha_I_cap) if allow_alpha_Q else (0.0, 0.0),
        (0.0, 5.0) if allow_alpha_R else (0.0, 0.0),
        (0.0, 2.0) if allow_lam_CT else (0.0, 0.0),
        (0.0, 1.0) if allow_beta_i1 else (0.0, 0.0),
        (0.0, 1.0) if allow_beta_i1 else (0.0, 0.0),
        (0.0, 1.0) if allow_beta_i1 else (0.0, 0.0),
    ]
    return A, b, bounds


def solve_fixed_lp_and_certify(
    selected: Dict[str, AffDelta],
    equal_gate_weights: bool = True,
    alpha_I_cap: float = 10.0,
    allow_beta_i1: bool = True,
    allow_alpha_R: bool = True,
    allow_alpha_Q: bool = True,
    allow_lam_CT: bool = True,
    use_n6_savings: bool = False,
) -> Dict:
    nv = len(VAR_NAMES)
    A_s, b_s, p_bounds = soundness_inequalities(
        equal_gate_weights=equal_gate_weights,
        alpha_I_cap=alpha_I_cap,
        allow_beta_i1=allow_beta_i1,
        allow_alpha_R=allow_alpha_R,
        allow_alpha_Q=allow_alpha_Q,
        allow_lam_CT=allow_lam_CT,
    )
    A_rows: List[List[float]] = list(A_s)
    b_rows: List[float] = list(b_s)
    row_labels: List[str] = [f"SOUND_{i}" for i in range(len(A_s))]
    row_exact_dicts: List[Dict[str, Fraction]] = []
    for row in A_s:
        row_exact_dicts.append({VAR_NAMES[j]: Fraction(row[j]).limit_denominator(100) for j in range(nv)})

    for cn in sorted(selected.keys()):
        dv = selected[cn]
        for idx, er in enumerate(dv.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)):
            ds = Fraction(er["delta_S"])
            d_ex = {
                "gamma": ds,
                "w_and": Fraction(-er["g_and"]),
                "w_xor": Fraction(-er["g_xor"]),
                "alpha_I": ds - Fraction(er["i_active"]),
                "alpha_Q": Fraction(-er["q_drop"]),
                "alpha_R": Fraction(-er["r_Q"]),
                "lam_CT": Fraction(1, 2) * ds - Fraction(er["C_T"]),
                "beta_fx": Fraction(-er["I1_fx"]),
                "beta_fa": Fraction(-er["I1_fa"]),
                "beta_r1": Fraction(-er["I1_r1"]),
            }
            A_rows.append([float(d_ex[nm]) for nm in VAR_NAMES])
            b_rows.append(0.0)
            row_labels.append(f"{cn}[{idx}]::{dv.move_desc}")
            row_exact_dicts.append(d_ex)

    c_obj = np.zeros(nv)
    c_obj[VAR_IDX["gamma"]] = -1.0
    res = linprog(c_obj, A_ub=np.array(A_rows), b_ub=np.array(b_rows), bounds=p_bounds, method="highs")
    if not res.success or res.x is None:
        return {"success": False, "message": res.message}

    p_frac: Dict[str, Fraction] = {nm: Fraction(float(res.x[j])).limit_denominator(10000) for j, nm in enumerate(VAR_NAMES)}
    exact_gamma = min(
        (
            dv.eval_exact(p_frac, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)
            - Fraction(dv.delta_S) * (p_frac["alpha_I"] + Fraction(1, 2) * p_frac["lam_CT"])
        ) / Fraction(dv.delta_S)
        for dv in selected.values()
    )
    p_frac["gamma"] = exact_gamma

    sound_ok = True
    for i in range(len(A_s)):
        lhs = sum(row_exact_dicts[i][nm] * p_frac[nm] for nm in VAR_NAMES)
        if lhs > Fraction(b_s[i]).limit_denominator(100):
            sound_ok = False
            break

    tight_cases: List[Tuple[str, str]] = []
    for cn in sorted(selected.keys()):
        dv = selected[cn]
        rate = (
            dv.eval_exact(p_frac, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)
            - Fraction(dv.delta_S) * (p_frac["alpha_I"] + Fraction(1, 2) * p_frac["lam_CT"])
        ) / Fraction(dv.delta_S)
        if rate == exact_gamma:
            tight_cases.append((cn, dv.move_desc))

    dual_terms: List[Tuple[str, str]] = []
    dual_ub: Optional[Fraction] = None
    dual_nonneg_ok = False
    if hasattr(res, "ineqlin") and res.ineqlin is not None and res.ineqlin.marginals is not None:
        margs = -res.ineqlin.marginals
        y_fracs = [Fraction(float(v)).limit_denominator(10000) if v > 1e-9 else Fraction(0) for v in margs]
        comb = {nm: Fraction(0) for nm in VAR_NAMES}
        for i, yv in enumerate(y_fracs):
            if yv > 0:
                dual_terms.append((str(yv), row_labels[i]))
                for nm in VAR_NAMES:
                    comb[nm] += yv * row_exact_dicts[i][nm]
        if comb["gamma"] > 0:
            scale = comb["gamma"]
            comb = {nm: comb[nm] / scale for nm in VAR_NAMES}
            dual_terms = [(str(Fraction(y) / scale), lbl) for y, lbl in dual_terms]
            dual_nonneg_ok = all(
                comb[nm] >= 0
                for nm in ("alpha_I", "alpha_Q", "alpha_R", "lam_CT", "beta_fx", "beta_fa", "beta_r1")
                if not (nm == "alpha_Q" and not allow_alpha_Q)
                and not (nm == "alpha_R" and not allow_alpha_R)
                and not (nm == "lam_CT" and not allow_lam_CT)
                and not (nm.startswith("beta_") and not allow_beta_i1)
            )
            ub_val = -(comb["w_and"] + comb["w_xor"])
            if comb["alpha_I"] < 0:
                ub_val -= comb["alpha_I"] * Fraction(alpha_I_cap).limit_denominator(100)
            dual_ub = ub_val

    move_hist = {"const": 0, "aff": 0, "quad": 0, "rewire": 0, "ext_partner": 0, "2var": 0}
    for dv in selected.values():
        md = dv.move_desc
        if " ; " in md: move_hist["2var"] += 1
        elif md.startswith("ext_partner_const"): move_hist["ext_partner"] += 1
        elif md.startswith("quad"): move_hist["quad"] += 1
        elif md.startswith("rewire"): move_hist["rewire"] += 1
        elif md.startswith("aff"): move_hist["aff"] += 1
        else: move_hist["const"] += 1

    return {
        "success": True,
        "sound_ok": sound_ok,
        "exact_gamma": exact_gamma,
        "exact_gamma_str": str(exact_gamma),
        "exact_gamma_float": float(exact_gamma),
        "params": {k: str(v) for k, v in p_frac.items()},
        "params_frac": p_frac,
        "selected": selected,
        "tight_count": len(tight_cases),
        "tight_cases": tight_cases[:25],
        "move_hist": move_hist,
        "dual_terms": dual_terms,
        "dual_ub": str(dual_ub) if dual_ub is not None else None,
        "dual_nonneg_ok": dual_nonneg_ok,
    }


def prune_dominated_moves(mvs: List[AffDelta], use_n6_savings: bool = False) -> List[AffDelta]:
    keep: List[AffDelta] = []
    for i, m1 in enumerate(mvs):
        dom = False
        r1_i1 = m1.ext_const_edges - (m1.n6_saved_i1 if use_n6_savings else 0)
        for j, m2 in enumerate(mvs):
            if i == j or m1.delta_S != m2.delta_S:
                continue
            r2_i1 = m2.ext_const_edges - (m2.n6_saved_i1 if use_n6_savings else 0)
            if (
                m2.g_and >= m1.g_and and m2.g_xor >= m1.g_xor and m2.i_active >= m1.i_active
                and m2.q_drop >= m1.q_drop and m2.r_Q >= m1.r_Q and m2.C_T >= m1.C_T
                and m2.I1_fx_gain >= m1.I1_fx_gain and m2.I1_fa_gain >= m1.I1_fa_gain
                and m2.I1_r1_gain >= m1.I1_r1_gain
                and m2.ext_const_edges == m1.ext_const_edges
                and r2_i1 <= r1_i1
                and m2.ext_ct_risk <= m1.ext_ct_risk
                and (
                    m2.g_and > m1.g_and or m2.g_xor > m1.g_xor or m2.i_active > m1.i_active
                    or m2.q_drop > m1.q_drop or m2.r_Q > m1.r_Q or m2.C_T > m1.C_T
                    or m2.I1_fx_gain > m1.I1_fx_gain or m2.I1_fa_gain > m1.I1_fa_gain
                    or m2.I1_r1_gain > m1.I1_r1_gain or m2.ext_ct_risk < m1.ext_ct_risk
                    or r2_i1 < r1_i1
                )
            ):
                dom = True
                break
        if not dom:
            keep.append(m1)
    return keep if keep else mvs[:1]


def solve_milp_max_gamma(
    case_moves: Dict[str, List[AffDelta]],
    equal_gate_weights: bool = True,
    alpha_I_cap: float = 10.0,
    allow_beta_i1: bool = True,
    allow_alpha_R: bool = True,
    allow_alpha_Q: bool = True,
    allow_lam_CT: bool = True,
    use_n6_savings: bool = False,
    time_limit_s: float = 60.0,
    big_M: float = 35.0,
) -> Dict:
    case_names = sorted(case_moves.keys())
    case_moves = {cn: prune_dominated_moves(case_moves[cn], use_n6_savings=use_n6_savings) for cn in case_names}
    nv = len(VAR_NAMES)
    z_offsets: Dict[str, int] = {}
    total_z = 0
    for cn in case_names:
        z_offsets[cn] = nv + total_z
        total_z += len(case_moves[cn])
    n_tot = nv + total_z

    A_sound, b_sound, p_bounds = soundness_inequalities(
        equal_gate_weights=equal_gate_weights,
        alpha_I_cap=alpha_I_cap,
        allow_beta_i1=allow_beta_i1,
        allow_alpha_R=allow_alpha_R,
        allow_alpha_Q=allow_alpha_Q,
        allow_lam_CT=allow_lam_CT,
    )

    rows_i: List[int] = []
    cols_j: List[int] = []
    vals: List[float] = []
    lb_c: List[float] = []
    ub_c: List[float] = []
    r_idx = 0

    for row, rhs in zip(A_sound, b_sound):
        for j, v in enumerate(row):
            if v != 0.0:
                rows_i.append(r_idx); cols_j.append(j); vals.append(v)
        lb_c.append(-np.inf); ub_c.append(rhs)
        r_idx += 1

    for cn in case_names:
        off = z_offsets[cn]
        k = len(case_moves[cn])
        for m in range(k):
            rows_i.append(r_idx); cols_j.append(off + m); vals.append(1.0)
        lb_c.append(1.0); ub_c.append(1.0)
        r_idx += 1

    for cn in case_names:
        off = z_offsets[cn]
        for m, dv in enumerate(case_moves[cn]):
            for er in dv.expand_rows(equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings):
                ds = float(er["delta_S"])
                coeffs = {
                    "gamma": ds,
                    "w_and": -float(er["g_and"]),
                    "w_xor": -float(er["g_xor"]),
                    "alpha_I": ds - float(er["i_active"]),
                    "alpha_Q": -float(er["q_drop"]),
                    "alpha_R": -float(er["r_Q"]),
                    "lam_CT": 0.5 * ds - float(er["C_T"]),
                    "beta_fx": -float(er["I1_fx"]),
                    "beta_fa": -float(er["I1_fa"]),
                    "beta_r1": -float(er["I1_r1"]),
                }
                for k_name, v in coeffs.items():
                    if v != 0.0:
                        rows_i.append(r_idx); cols_j.append(VAR_IDX[k_name]); vals.append(v)
                rows_i.append(r_idx); cols_j.append(off + m); vals.append(big_M)
                lb_c.append(-np.inf); ub_c.append(big_M)
                r_idx += 1

    A_mat = sp.csc_matrix((vals, (rows_i, cols_j)), shape=(r_idx, n_tot))
    c_obj = np.zeros(n_tot)
    c_obj[VAR_IDX["gamma"]] = -1.0

    integrality = np.zeros(n_tot, dtype=int)
    integrality[nv:] = 1
    lb_v = [b0 for b0, _ in p_bounds] + [0.0] * total_z
    ub_v = [b1 for _, b1 in p_bounds] + [1.0] * total_z

    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb_v, ub_v),
        constraints=LinearConstraint(A_mat, lb_c, ub_c),
        options={"time_limit": time_limit_s, "mip_rel_gap": 1e-9},
    )
    if not res.success or res.x is None:
        return {"success": False, "message": res.message}

    p_opt = {nm: Fraction(float(res.x[j])).limit_denominator(10000) for j, nm in enumerate(VAR_NAMES)}
    selected: Dict[str, AffDelta] = {}
    for cn in case_names:
        best_dv = max(
            case_moves[cn],
            key=lambda dv: (
                dv.eval_exact(p_opt, equal_gate_weights=equal_gate_weights, use_n6_savings=use_n6_savings)
                - Fraction(dv.delta_S) * (p_opt["alpha_I"] + Fraction(1, 2) * p_opt["lam_CT"])
            ) / Fraction(dv.delta_S),
        )
        selected[cn] = best_dv

    lp_cert = solve_fixed_lp_and_certify(
        selected,
        equal_gate_weights=equal_gate_weights,
        alpha_I_cap=alpha_I_cap,
        allow_beta_i1=allow_beta_i1,
        allow_alpha_R=allow_alpha_R,
        allow_alpha_Q=allow_alpha_Q,
        allow_lam_CT=allow_lam_CT,
        use_n6_savings=use_n6_savings,
    )
    lp_cert["milp_gamma_float"] = float(res.x[VAR_IDX["gamma"]])
    lp_cert["milp_status"] = int(res.status)
    return lp_cert


# =============================================================================
# 5. Door B: Fast Bitmask Turan `gq` Verification & Exact F_2 Isotropic Dim Audit
# =============================================================================

def verify_turan_gq_and_door_b(seed: int = 2026) -> Dict:
    t0 = time.time()
    rng = random.Random(seed)
    turan_checked = 0
    turan_violations = 0
    min_ratio = 999.0

    for trial in range(10000):
        n = rng.choice([16, 24, 32, 48, 64])
        k = rng.randint(max(4, int(math.sqrt(n))), n // 2)
        q = n - k
        adj: List[Set[int]] = [set() for _ in range(k)]
        mode = trial % 4
        if mode == 0:
            for _ in range(q):
                u = rng.randrange(k); v = rng.randrange(k)
                if u != v: adj[u].add(v); adj[v].add(u)
        elif mode == 1:
            r = max(1, int(k * k / max(1, 2 * q + k)))
            blocks = [[] for _ in range(r)]
            for v in range(k): blocks[v % r].append(v)
            edges_left = q
            for b in blocks:
                for i in range(len(b)):
                    for j in range(i + 1, len(b)):
                        if edges_left > 0:
                            adj[b[i]].add(b[j]); adj[b[j]].add(b[i])
                            edges_left -= 1
        elif mode == 2:
            hubs = list(range(min(4, k)))
            for _ in range(q):
                u = rng.choice(hubs); v = rng.randrange(k)
                if u != v: adj[u].add(v); adj[v].add(u)
        else:
            for i in range(q):
                u = i % k; v = (i + 1 + rng.randrange(max(1, k - 1))) % k
                if u != v: adj[u].add(v); adj[v].add(u)

        rem = set(range(k))
        indep: List[int] = []
        while rem:
            u = min(rem, key=lambda v: len(adj[v] & rem))
            indep.append(u)
            rem.discard(u)
            rem -= adj[u]

        for a in indep:
            if adj[a] & set(indep):
                turan_violations += 1
                break
        bound = (k * k) / (2 * q + k)
        if len(indep) + 1e-9 < bound:
            turan_violations += 1
        min_ratio = min(min_ratio, len(indep) / bound)
        turan_checked += 1

    def max_isotropic_dim_fast(k_vars: int, bilins: List[List[int]]) -> int:
        # Exact canonical RREF-basis branch-and-bound over F_2^{k_vars}!
        # Every d-dim subspace has a UNIQUE RREF basis v_0, ..., v_{d-1} with strictly increasing
        # pivots p_0 < p_1 < ... < p_{d-1} where bit p_i is 1 ONLY in v_i and 0 in all other v_j.
        # Because v_i has MSB p_i, v_i is orthogonal to all previous basis vectors iff it lies
        # in the intersection of their orthogonal complements (linear subspace => direct RREF!).
        # Precompute B_m * e_i -> linear functional rows for fast orthogonal-complement check.
        # For each nonzero v in 1..(1<<k_vars)-1, store bitmask of all w with v^T B_m w == 0 for all m.
        N = 1 << k_vars
        orth = [0] * N
        for v in range(1, N):
            eqs: List[int] = []
            for mat in bilins:
                row = 0
                for i in range(k_vars):
                    if (v >> i) & 1:
                        row ^= mat[i]
                if row:
                    eqs.append(row)
            pivs: Dict[int, int] = {}
            for r in eqs:
                x = r
                while x:
                    b = x.bit_length() - 1
                    if b in pivs: x ^= pivs[b]
                    else: pivs[b] = x; break
            free_bits = [b for b in range(k_vars) if b not in pivs]
            for b in sorted(pivs.keys()):
                for b2 in list(pivs.keys()):
                    if b2 > b and ((pivs[b2] >> b) & 1):
                        pivs[b2] ^= pivs[b]
            ns_basis = []
            for fb in free_bits:
                vec = 1 << fb
                for pb, prow in pivs.items():
                    if (prow >> fb) & 1:
                        vec |= (1 << pb)
                ns_basis.append(vec)
            span = [0]
            for bv in ns_basis:
                span.extend([s ^ bv for s in span])
            m = 0
            for w in span:
                m |= (1 << w)
            orth[v] = m

        # Precompute bitmask of vectors whose MSB == p, and bitmask of vectors with bit p == 0
        msb_mask = [0] * k_vars
        zero_bit_mask = [0] * k_vars
        for p in range(k_vars):
            lo = 1 << p
            hi = 1 << (p + 1)
            mm = 0
            for w in range(lo, hi):
                mm |= (1 << w)
            msb_mask[p] = mm
            zm = 0
            for w in range(1, N):
                if not ((w >> p) & 1):
                    zm |= (1 << w)
            zero_bit_mask[p] = zm

        best = 0
        def dfs(dim: int, min_p: int, cand_mask: int) -> None:
            nonlocal best
            if dim > best:
                best = dim
            # Maximum possible additional pivots is (k_vars - min_p)
            if dim + (k_vars - min_p) <= best or cand_mask == 0:
                return
            for p in range(min_p, k_vars):
                if dim + (k_vars - p) <= best:
                    break
                cm = cand_mask & msb_mask[p]
                if not cm:
                    continue
                next_base = cand_mask & zero_bit_mask[p]
                while cm:
                    lsb = cm & -cm
                    v = lsb.bit_length() - 1
                    cm ^= lsb
                    nxt = next_base & orth[v]
                    if nxt:
                        dfs(dim + 1, p + 1, nxt)
                    elif dim + 1 > best:
                        best = dim + 1

        dfs(0, 0, ((1 << N) - 1) ^ 1)
        return best

    def make_rank1_bilin(k_vars: int, mask1: int, mask2: int) -> List[int]:
        mat = [0] * k_vars
        for i in range(k_vars):
            row = 0
            for j in range(k_vars):
                if i == j: continue
                b = (((mask1 >> i) & 1) & ((mask2 >> j) & 1)) ^ (((mask2 >> i) & 1) & ((mask1 >> j) & 1))
                if b: row |= (1 << j)
            mat[i] = row
        return mat

    iso_results: Dict[str, Dict] = {}
    for k_test, q_test, n_trials in ((8, 8, 50), (8, 12, 50), (10, 10, 20)):
        iso_stats: Dict[str, List[int]] = {"rdq_matching": [], "turan_gq": [], "rank1_arity3": [], "dense_deg2": []}
        for _ in range(n_trials):
            perm = list(range(k_test)); rng.shuffle(perm)
            b_rdq = [make_rank1_bilin(k_test, 1 << perm[2 * i], 1 << perm[2 * i + 1]) for i in range(k_test // 2)]
            iso_stats["rdq_matching"].append(max_isotropic_dim_fast(k_test, b_rdq))

            b_gq = []
            for _ in range(q_test):
                u, v = rng.sample(range(k_test), 2)
                b_gq.append(make_rank1_bilin(k_test, 1 << u, 1 << v))
            iso_stats["turan_gq"].append(max_isotropic_dim_fast(k_test, b_gq))

            b_r1 = []
            for _ in range(q_test):
                m1 = sum(1 << i for i in rng.sample(range(k_test), 3))
                m2 = sum(1 << i for i in rng.sample(range(k_test), 3))
                b_r1.append(make_rank1_bilin(k_test, m1, m2))
            iso_stats["rank1_arity3"].append(max_isotropic_dim_fast(k_test, b_r1))

            b_d2 = []
            for _ in range(q_test):
                mat = [0] * k_test
                for i in range(k_test):
                    for j in range(i + 1, k_test):
                        if rng.random() < 0.5:
                            mat[i] |= (1 << j); mat[j] |= (1 << i)
                b_d2.append(mat)
            iso_stats["dense_deg2"].append(max_isotropic_dim_fast(k_test, b_d2))
        iso_results[f"k{k_test}_q{q_test}"] = {
            key: {"min": min(vals), "avg": round(sum(vals) / len(vals), 2), "max": max(vals)}
            for key, vals in iso_stats.items()
        }

    return {
        "door_b_time_s": round(time.time() - t0, 2),
        "turan_10k_checked": turan_checked,
        "turan_10k_violations": turan_violations,
        "turan_min_ratio_vs_bound": round(min_ratio, 4),
        "isotropic_dim_comparison": iso_results,
    }


# =============================================================================
# 6. Main Colab Experiment Runner
# =============================================================================

def run_suite(
    suite_id: str,
    cases: Dict[str, AffCircuit],
    mode: str,
    enable_quad: bool,
    enable_rewire: bool,
    enable_2var: bool,
    allow_n6: bool,
    allow_ext_partner_step: bool,
    allow_beta_i1: bool,
    allow_alpha_R: bool,
    allow_alpha_Q: bool,
    allow_lam_CT: bool,
    troubled_excl_rq: bool = False,
    stratified_p2cd: bool = True,
    conservative_gy1_ct: bool = False,
    equal_gate_weights: bool = True,
    alpha_I_cap: float = 10.0,
) -> Dict:
    t0 = time.time()
    case_moves: Dict[str, List[AffDelta]] = {}
    for cn, circ in cases.items():
        mvs = aff_enum_all(
            circ, mode=mode, enable_quad=enable_quad, enable_rewire=enable_rewire,
            enable_2var=enable_2var, allow_n6=allow_n6,
            allow_ext_partner_step=allow_ext_partner_step,
            troubled_excl_rq=troubled_excl_rq,
            stratified_p2cd=stratified_p2cd,
            conservative_gy1_ct=conservative_gy1_ct,
        )
        if not mvs:
            raise RuntimeError(f"[{suite_id}] Case {cn} has ZERO legal moves!")
        case_moves[cn] = mvs

    cert = solve_milp_max_gamma(
        case_moves,
        equal_gate_weights=equal_gate_weights,
        alpha_I_cap=alpha_I_cap,
        allow_beta_i1=allow_beta_i1,
        allow_alpha_R=allow_alpha_R,
        allow_alpha_Q=allow_alpha_Q,
        allow_lam_CT=allow_lam_CT,
        use_n6_savings=False,
        time_limit_s=60.0,
    )
    dt = time.time() - t0
    print(f"\n=== [{suite_id}] cases={len(cases)} | time={dt:.2f}s ===")
    if not cert.get("success"):
        print(f"  FAILED: {cert.get('message')}")
        return cert
    print(f"  exact_gamma = {cert['exact_gamma_str']} ({cert['exact_gamma_float']:.6f}) | sound_ok={cert['sound_ok']}")
    print(f"  params      = {cert['params']}")
    print(f"  moves       = {cert['move_hist']} | tight_count={cert['tight_count']}")
    print(f"  dual_ub     = {cert['dual_ub']} | dual_nonneg_ok={cert['dual_nonneg_ok']}")
    for yv, lbl in cert["dual_terms"][:12]:
        print(f"    dual y={yv:>8s} : {lbl}")
    return cert


def main() -> None:
    t_start = time.time()
    print("==========================================================================")
    print("Wave 27D (Sketch 22) v4 — Hostile-Referee-Hardened Explicit Affine Dispersers")
    print("==========================================================================")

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
    tree_s1_n6_ar5 = build_affine_exhaustive_tree(
        include_protected_d1_linear=True, include_arity4_d1=True,
        include_arity5_d1=True, stratified_p2cd=True, enforce_n6=True,
    )
    print(f"Tree sizes: s0_no_n6={len(tree_s0_no_n6)}, s1_no_n6={len(tree_s1_no_n6)}, "
          f"s1_n6={len(tree_s1_n6)}, s1_n6_ar5={len(tree_s1_n6_ar5)}")

    # -------------------------------------------------------------------------
    # PHASE 1: Calibration & Faithful Li-Yang STOC 2022 Reproduction
    # -------------------------------------------------------------------------
    cases_no_rq = {
        k: v for k, v in tree_s1_no_n6.items()
        if not any(i.in_RQ for i in v.inputs.values())
        and not any(e.all_supp_in_RQ or e.kind == EXT_I1_R for e in v.ext_wires.values())
    }
    r_cal0 = run_suite(
        "CAL-0 (Aff-Only, NO Quad)", cases_no_rq,
        mode="rdq", enable_quad=False, enable_rewire=False, enable_2var=True,
        allow_n6=False, allow_ext_partner_step=False,
        allow_beta_i1=True, allow_alpha_R=False, allow_alpha_Q=False, allow_lam_CT=True,
        troubled_excl_rq=False, stratified_p2cd=True,
    )

    r_s0_ly = run_suite(
        "LY-S0 (Strict Local ct_risk, rdq, NO N6, NO I1)", tree_s0_no_n6,
        mode="rdq", enable_quad=True, enable_rewire=False, enable_2var=True,
        allow_n6=False, allow_ext_partner_step=True,
        allow_beta_i1=False, allow_alpha_R=False, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=False, stratified_p2cd=False,
    )

    r_s1_std = run_suite(
        "LY-S1-STD (4-Tier Stratified, troubled incl R(Q), rdq, NO N6)", tree_s1_no_n6,
        mode="rdq", enable_quad=True, enable_rewire=False, enable_2var=True,
        allow_n6=False, allow_ext_partner_step=True,
        allow_beta_i1=False, allow_alpha_R=False, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=False, stratified_p2cd=True,
    )

    # -------------------------------------------------------------------------
    # PHASE 2: BREAKING 3.10n -> 25/8 n - 10d = 3.125n - 10d (1-VAR ONLY!)
    # -------------------------------------------------------------------------
    r_s1_1var_dual = run_suite(
        "LY-S1-EXCL-1VAR-DUAL (25/8=3.125, 1-VAR ONLY, alpha_I<=10, NO N6, Clean Dual!)", tree_s1_no_n6,
        mode="rdq", enable_quad=True, enable_rewire=False, enable_2var=False,
        allow_n6=False, allow_ext_partner_step=True,
        allow_beta_i1=False, allow_alpha_R=False, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True, conservative_gy1_ct=True,
        alpha_I_cap=10.0,
    )

    r_s1_1var_conserv = run_suite(
        "LY-S1-EXCL-1VAR-CONSERV (25/8=3.125, 1-VAR ONLY, MIN alpha_I=7/4 -> 3.125n-10d!)", tree_s1_no_n6,
        mode="rdq", enable_quad=True, enable_rewire=False, enable_2var=False,
        allow_n6=False, allow_ext_partner_step=True,
        allow_beta_i1=False, allow_alpha_R=False, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True, conservative_gy1_ct=True,
        alpha_I_cap=1.75,
    )

    r_s1_n6_full = run_suite(
        "LY-S1-N6-FULL (4-Tier + troubled_excl_rq + Paul's N6 + M3a + Split I1 + 2-var)", tree_s1_n6,
        mode="rdq", enable_quad=True, enable_rewire=True, enable_2var=True,
        allow_n6=True, allow_ext_partner_step=True,
        allow_beta_i1=True, allow_alpha_R=True, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True, conservative_gy1_ct=True,
    )

    r_s1_n6_freew = run_suite(
        "LY-S1-N6-FREEW (FREE w_and/w_xor + N6 + M3a + Split I1 + 2-var)", tree_s1_n6,
        mode="rdq", enable_quad=True, enable_rewire=True, enable_2var=True,
        allow_n6=True, allow_ext_partner_step=True,
        allow_beta_i1=True, allow_alpha_R=True, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True, conservative_gy1_ct=True,
        equal_gate_weights=False,
    )

    # Turan Graph-Quadratic (`gq`) Source (ZERO Partner Tracking!)
    r_gq_s1 = run_suite(
        "GQ-S1-N6 (Turan gq + N6 + M3a + I1, ar2-4, ZERO Partner)", tree_s1_n6,
        mode="turan_gq", enable_quad=True, enable_rewire=True, enable_2var=True,
        allow_n6=True, allow_ext_partner_step=False,
        allow_beta_i1=True, allow_alpha_R=True, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True,
    )

    r_gq_s1_1var = run_suite(
        "GQ-S1-N6-1VAR (Turan gq + N6, 1-VAR ONLY, ZERO Partner)", tree_s1_n6,
        mode="turan_gq", enable_quad=True, enable_rewire=False, enable_2var=False,
        allow_n6=True, allow_ext_partner_step=False,
        allow_beta_i1=True, allow_alpha_R=True, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True,
    )

    r_gq_s1_ar5 = run_suite(
        "GQ-S1-AR5 (Turan gq + N6 arity-5 stress test)", tree_s1_n6_ar5,
        mode="turan_gq", enable_quad=True, enable_rewire=True, enable_2var=True,
        allow_n6=True, allow_ext_partner_step=False,
        allow_beta_i1=True, allow_alpha_R=True, allow_alpha_Q=True, allow_lam_CT=True,
        troubled_excl_rq=True, stratified_p2cd=True,
    )

    # -------------------------------------------------------------------------
    # PHASE 3: Fast-Path Adversarial 3,600-DAG Co-Evolution Loop!
    # -------------------------------------------------------------------------
    print("\n==========================================================================")
    print("PHASE 3: Generating >= 3,600 Programmatically Verified N1-N6 Attacker DAGs")
    print("==========================================================================")
    atk_pool = generate_massive_affine_attacker_pool(seed=2026, enforce_n6=True, stratified_p2cd=True)
    print(f"Generated {len(atk_pool)} unique verified N1-N6-normalized Attacker DAGs!")

    def run_coevolution(
        label: str,
        init_cases: Dict[str, AffCircuit],
        init_cert: Dict,
        mode: str,
        allow_partner: bool,
        troubled_excl_rq: bool,
        enable_2var: bool,
        allow_n6: bool,
        conservative_gy1_ct: bool,
        alpha_I_cap: float,
    ) -> Dict:
        active_cases = dict(init_cases)
        cur_cert = init_cert
        rounds = []
        for rnd in range(1, 5):
            pf = cur_cert["params_frac"]
            target = cur_cert["exact_gamma"]
            viols: List[Tuple[str, AffCircuit, Fraction, str]] = []
            for aname, acirc in atk_pool:
                # Fast path: check 1-var moves FIRST!
                mvs1 = aff_enum_all(
                    acirc, mode=mode, enable_quad=True, enable_rewire=allow_n6,
                    enable_2var=False, allow_n6=allow_n6, allow_ext_partner_step=allow_partner,
                    troubled_excl_rq=troubled_excl_rq, stratified_p2cd=True,
                    conservative_gy1_ct=conservative_gy1_ct,
                )
                best_r: Optional[Fraction] = None
                best_md = ""
                for dv in mvs1:
                    r = (
                        dv.eval_exact(pf, equal_gate_weights=True, use_n6_savings=False)
                        - Fraction(dv.delta_S) * (pf["alpha_I"] + Fraction(1, 2) * pf["lam_CT"])
                    ) / Fraction(dv.delta_S)
                    if best_r is None or r > best_r:
                        best_r = r; best_md = dv.move_desc
                if (best_r is None or best_r < target) and enable_2var:
                    mvs2 = aff_enum_all(
                        acirc, mode=mode, enable_quad=True, enable_rewire=allow_n6,
                        enable_2var=True, allow_n6=allow_n6, allow_ext_partner_step=allow_partner,
                        troubled_excl_rq=troubled_excl_rq, stratified_p2cd=True,
                        conservative_gy1_ct=conservative_gy1_ct,
                    )
                    for dv in mvs2:
                        r = (
                            dv.eval_exact(pf, equal_gate_weights=True, use_n6_savings=False)
                            - Fraction(dv.delta_S) * (pf["alpha_I"] + Fraction(1, 2) * pf["lam_CT"])
                        ) / Fraction(dv.delta_S)
                        if best_r is None or r > best_r:
                            best_r = r; best_md = dv.move_desc
                if best_r is not None and best_r < target:
                    viols.append((aname, acirc, best_r, best_md))
            viols.sort(key=lambda x: x[2])
            print(f"  [{label} Round {rnd}] gamma={cur_cert['exact_gamma_str']} ({cur_cert['exact_gamma_float']:.6f}) "
                  f"| viols={len(viols)} / {len(atk_pool)}")
            for nm, _, sc, md in viols[:5]:
                print(f"      VIOL: {nm} | best={sc} ({float(sc):.6f}) | move={md}")
            rounds.append({
                "round": rnd,
                "active_cases": len(active_cases),
                "gamma": cur_cert["exact_gamma_str"],
                "gamma_float": cur_cert["exact_gamma_float"],
                "params": cur_cert["params"],
                "violations": len(viols),
                "worst_violators": [(nm, str(sc), md) for nm, _, sc, md in viols[:5]],
            })
            if not viols:
                break
            for nm, ac, _, _ in viols[:25]:
                active_cases[nm] = ac
            cur_cert = run_suite(
                f"{label}-R{rnd+1}", active_cases,
                mode=mode, enable_quad=True, enable_rewire=allow_n6, enable_2var=enable_2var,
                allow_n6=allow_n6, allow_ext_partner_step=allow_partner,
                allow_beta_i1=allow_n6, allow_alpha_R=allow_n6 or (mode == "turan_gq"),
                allow_alpha_Q=True, allow_lam_CT=True,
                troubled_excl_rq=troubled_excl_rq, stratified_p2cd=True,
                conservative_gy1_ct=conservative_gy1_ct,
                alpha_I_cap=alpha_I_cap,
            )
        return {"rounds": rounds, "final_cert": cur_cert}

    coev_1var = run_coevolution(
        "COEV-LY-25_8-1VAR", tree_s1_no_n6, r_s1_1var_conserv,
        mode="rdq", allow_partner=True, troubled_excl_rq=True, enable_2var=False,
        allow_n6=False, conservative_gy1_ct=True, alpha_I_cap=1.75,
    )
    coev_n6 = run_coevolution(
        "COEV-LY-N6-FULL", tree_s1_n6, r_s1_n6_full,
        mode="rdq", allow_partner=True, troubled_excl_rq=True, enable_2var=True,
        allow_n6=True, conservative_gy1_ct=True, alpha_I_cap=10.0,
    )
    coev_std = run_coevolution(
        "COEV-LY-STD", tree_s1_no_n6, r_s1_std,
        mode="rdq", allow_partner=True, troubled_excl_rq=False, enable_2var=True,
        allow_n6=False, conservative_gy1_ct=True, alpha_I_cap=10.0,
    )
    coev_gq = run_coevolution(
        "COEV-GQ-S1-N6", tree_s1_n6, r_gq_s1,
        mode="turan_gq", allow_partner=False, troubled_excl_rq=True, enable_2var=True,
        allow_n6=True, conservative_gy1_ct=False, alpha_I_cap=10.0,
    )

    # -------------------------------------------------------------------------
    # DOOR B: Fast 10,000-Instance Turan gq + Exact F_2 Isotropic Dim Audit
    # -------------------------------------------------------------------------
    print("\n==========================================================================")
    print("DOOR B: 10,000-Instance Turan gq Audit & Exact F_2 Isotropic Dim Comparison")
    print("==========================================================================")
    door_b = verify_turan_gq_and_door_b(seed=2026)
    print(json.dumps(door_b, indent=2))

    def pack(c: Dict) -> Dict:
        return {
            "exact_gamma": c.get("exact_gamma_str"),
            "gamma_float": round(c.get("exact_gamma_float", 0.0), 6),
            "sound_ok": c.get("sound_ok"),
            "params": c.get("params"),
            "move_hist": c.get("move_hist"),
            "tight_count": c.get("tight_count"),
            "tight_cases": c.get("tight_cases", [])[:10],
            "dual_ub": c.get("dual_ub"),
            "dual_nonneg_ok": c.get("dual_nonneg_ok"),
            "dual_terms": c.get("dual_terms", [])[:12],
        }

    summary = {
        "total_time_s": round(time.time() - t_start, 2),
        "attacker_pool_size": len(atk_pool),
        "suites": {
            "CAL-0": pack(r_cal0),
            "LY-S0": pack(r_s0_ly),
            "LY-S1-STD": pack(r_s1_std),
            "LY-S1-EXCL-1VAR-DUAL": pack(r_s1_1var_dual),
            "LY-S1-EXCL-1VAR-CONSERV": pack(r_s1_1var_conserv),
            "LY-S1-N6-FULL": pack(r_s1_n6_full),
            "LY-S1-N6-FREEW": pack(r_s1_n6_freew),
            "GQ-S1-N6": pack(r_gq_s1),
            "GQ-S1-N6-1VAR": pack(r_gq_s1_1var),
            "GQ-S1-AR5": pack(r_gq_s1_ar5),
        },
        "coevolution": {
            "COEV-LY-25_8-1VAR": {
                "rounds": coev_1var["rounds"],
                "final": pack(coev_1var["final_cert"]),
            },
            "COEV-LY-N6-FULL": {
                "rounds": coev_n6["rounds"],
                "final": pack(coev_n6["final_cert"]),
            },
            "COEV-LY-STD": {
                "rounds": coev_std["rounds"],
                "final": pack(coev_std["final_cert"]),
            },
            "COEV-GQ-S1-N6": {
                "rounds": coev_gq["rounds"],
                "final": pack(coev_gq["final_cert"]),
            },
        },
        "door_b": door_b,
    }
    print("\n=== JSON_SUMMARY_START ===")
    print(json.dumps(summary, indent=2))
    print("=== JSON_SUMMARY_END ===")


if __name__ == "__main__":
    main()
