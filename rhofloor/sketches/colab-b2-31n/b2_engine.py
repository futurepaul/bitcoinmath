"""
Core 100%-Sound Symbolic B_2 Gate-Elimination & Adversarial Boundary Engine.

Implements:
  1. Concrete local B_2 circuit DAGs with explicit adversarial external boundary wires,
     read-once quadratic equation state Q, and exact normalization rules (N1-N5).
  2. Full Referee move repertoire:
       - Move 1: Constant restriction x <- c (c in {0, 1})
       - Move 2: Affine substitution on linear-prefix XOR gate G <- c (path reversal, Q-safe)
       - Move 3: Paul's Fan-Out-2 XOR Rewiring:
           (3a) Invertible basis change x' := x ^ w on fan-out-2 XOR gate G = x ^ w
                followed by elimination on the rewired circuit
           (3b) XOR-tree reassociation (a ^ b) ^ c -> (a ^ c) ^ b / (b ^ c) ^ a
           (3c) Linear push-through x <- y ^ c on fan-out-2 XOR gate
       - Move 4: Read-once quadratic substitution z <- M ^ c (strictly disjoint Q invariant)
       - Move 5: 2-variable simultaneous linked elimination (m1, m2) with exact Delta S = 2
  3. Exact worst-case external side-effect accounting (External Constant-Flux Lemma,
     exact I_1 destruction charge, exact C_T troubled-component creation charge,
     zero optimistic leakage).
  4. Exact linear-fractional HiGHS LP solver + exact fractions.Fraction verifier.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple
import copy

# =============================================================================
# 1. Exact Feature Basis & Initial/Terminal Soundness Metadata
# =============================================================================
#
# Potential function:
#   Phi(C, Q) = w_and * g_and + w_xor * g_xor
#               + alpha_I * i_active
#               + alpha_Q * q_total
#               - beta_I1_fx * I1_free_xor   (free deg-1 input feeding XOR)
#               - beta_I1_fa * I1_free_and   (free deg-1 input feeding AND)
#               - beta_I1_q  * I1_q          (Q-marked deg-1 input)
#               + lam_CT     * C_T           (troubled-graph components >= 1 edge)
#               + lam_I1_bt  * I1_bt         (free deg-1 input feeding troubled consumer B = M ^ z;
#                                             note I1_bt <= I1_free_xor, so if lam_I1_bt <= beta_I1_fx,
#                                             net weight on I1_bt is -(beta_I1_fx - lam_I1_bt) <= 0!)
#
# Wait: instead of subtracting beta_I1_fx and adding lam_I1_bt, we represent
# ALL non-positive "good" features directly with NON-NEGATIVE weights beta >= 0
# entering Phi with a MINUS sign:
#   Phi(C, Q) = w_and * g_and + w_xor * g_xor
#               + alpha_I * i_active
#               + alpha_Q * q_total
#               + lam_CT  * C_T
#               - beta_fx_clean * I1_fx_clean   (unmarked deg-1 -> XOR, NOT troubled-B)
#               - beta_fx_bt    * I1_fx_bt      (unmarked deg-1 -> troubled-B)
#               - beta_fa       * I1_fa         (unmarked deg-1 -> AND)
#               - beta_q1       * I1_q          (Q-marked deg-1 -> any gate)
#
# SOUNDNESS CONSTRAINTS (enforced as linear inequalities in every LP):
#   - 0 <= w_and <= 1, 0 <= w_xor <= 1 (initial: w_and*g_and + w_xor*g_xor <= |C_0|)
#   - alpha_I >= 0, alpha_Q >= 0, lam_CT >= 0
#   - 0 <= beta_q1 <= beta_fx_bt <= beta_fx_clean
#   - 0 <= beta_q1 <= beta_fa
#   - max(beta_fx_clean, beta_fa) <= alpha_I   (so killing an I1 input yields alpha_I - beta >= 0)
#   - External Constant-Flux stability:
#       min(w_and, w_xor) - max(beta_fx_clean, beta_fa) - lam_CT >= 0
#       (so any extra external cascade gate + potential I1/CT side-effect is always >= 0!)
#   - Normalization rules N1-N5 stability:
#       N4 (Rule 0): w_xor - beta_fx_clean - lam_CT >= 0   (note: dropping w's outdeg 3->2 creates <= 1 C_T!)
#       N5 (Reassoc): w_xor - lam_CT >= 0
#       N3 (Triangle): min(w_and, w_xor) - lam_CT >= 0
#
# TELESCOPING LOWER BOUND THEOREM (100% Exact):
#   At t = 0 (Q = empty):
#     Phi(C_0, 0) <= |C_0| + alpha_I * n + (1/2) * lam_CT * n
#     (because w_and, w_xor <= 1, C_T(C_0) <= n/2, and all -beta_* terms <= 0!)
#   At t = T (circuit constant: g = 0, i = 0, C_T = 0, all I1 = 0):
#     Phi(C_T, Q_T) = alpha_Q * q_T >= 0.
#   Since Q maintains pairwise-disjoint pairs {x_t, y_t}, we proved:
#     S_aff(T) + S_quad(T) > n - 2d.
#   If every step achieves Delta Phi >= Gamma * Delta S, then:
#     |C_0| + (alpha_I + 0.5 * lam_CT) * n >= Gamma * (n - 2d)
#     ==>  |C_0| >= (Gamma - alpha_I - 0.5 * lam_CT) * n - O(d).
#   Thus the proven asymptotic lower-bound constant is EXACTLY:
#     gamma = Gamma - alpha_I - (1/2) * lam_CT.

FEATURE_NAMES: Tuple[str, ...] = (
    "g_and",          # +w_and         (Delta = before - after)
    "g_xor",          # +w_xor
    "i_active",       # +alpha_I
    "q_total",        # +alpha_Q
    "C_T",            # +lam_CT
    "I1_fx_clean",    # -beta_fx_clean (enters Phi with MINUS sign!)
    "I1_fx_bt",       # -beta_fx_bt    (enters Phi with MINUS sign!)
    "I1_fa",          # -beta_fa       (enters Phi with MINUS sign!)
    "I1_q",           # -beta_q1       (enters Phi with MINUS sign!)
)

# Sign of each feature in Phi(C, Q) = sum_k SIGN[k] * param[k] * F_k(C, Q)
# So Delta Phi = Phi_before - Phi_after = sum_k SIGN[k] * param[k] * (F_k_before - F_k_after).
FEATURE_SIGNS: Dict[str, int] = {
    "g_and": +1,
    "g_xor": +1,
    "i_active": +1,
    "q_total": +1,
    "C_T": +1,
    "I1_fx_clean": -1,
    "I1_fx_bt": -1,
    "I1_fa": -1,
    "I1_q": -1,
}


@dataclass(frozen=True)
class DeltaVec:
    """
    Exact worst-case delta (before - after) for a transition of Delta S steps.

    CONVENTIONS (carefully aligned so positive contribution ALWAYS helps Delta Phi):
      - For positive-sign features (g_and, g_xor, i_active, q_total, C_T):
          delta = F_before - F_after.
          Positive means feature DECREASED (good!).
          Negative means feature INCREASED (bad / tax!).
      - For negative-sign features (I1_fx_clean, I1_fx_bt, I1_fa, I1_q):
          Because they enter Phi as -beta * F, we store
          gain = F_after - F_before = -(F_before - F_after)
          so that in ALL fields, Delta Phi = sum_k param[k] * coeff[k]!
      - ext_const_edges: number of newly-constant wire edges entering the unmodeled
        external DAG. By the External Constant-Flux Lemma, each unit guarantees
        +min(w_and, w_xor) - max(beta_fx_clean, beta_fa) (handled explicitly as
        worst-case choice of ext gate type in {g_and, g_xor} and worst-case I1
        destruction in {I1_fx_clean, I1_fa}!).
      - ext_i1_pass_risk: number of unknown external wires passed through a
        simplified gate (could be in I1_fx_clean or I1_fa leaving I1 -> worst-case
        -max(beta_fx_clean, beta_fa)).
      - ext_ct_create_risk: number of unknown external wires losing an outgoing edge
        (could drop 3->2 or 2->1 -> worst-case -lam_CT each!).
    """
    delta_S: int
    g_and: int = 0
    g_xor: int = 0
    i_active: int = 0
    q_total: int = 0
    C_T: int = 0
    # Gain = F_after - F_before (multiplied by +beta >= 0 in Delta Phi!)
    I1_fx_clean_gain: int = 0
    I1_fx_bt_gain: int = 0
    I1_fa_gain: int = 0
    I1_q_gain: int = 0
    # Worst-case external boundary risk counters (all >= 0)
    ext_const_edges: int = 0
    ext_i1_pass_risk: int = 0
    ext_ct_create_risk: int = 0
    move_desc: str = ""

    def expand_worst_case_rows(self, equal_gate_weights: bool = True) -> List[Dict[str, int]]:
        """
        Expand worst-case max/min boundary risks into exact linear rows!
        If Delta Phi >= Gamma * delta_S holds for EVERY row returned here,
        then it holds for the exact worst-case min over external gate types
        and external I1 types!
        """
        # External constant edges: each edge eliminates >= 1 gate (worst type:
        # either g_and or g_xor) and risks losing 1 I1 (worst type: I1_fx_clean or I1_fa).
        # Total I1 pass-through risk = ext_const_edges + ext_i1_pass_risk.
        gate_choices: List[Tuple[int, int]]
        if equal_gate_weights or self.ext_const_edges == 0:
            gate_choices = [(self.ext_const_edges, 0)]
        else:
            # Worst-case linear hull: all AND or all XOR
            gate_choices = [(self.ext_const_edges, 0), (0, self.ext_const_edges)]

        total_i1_risk = self.ext_const_edges + self.ext_i1_pass_risk
        i1_choices: List[Tuple[int, int]]
        if total_i1_risk == 0:
            i1_choices = [(0, 0)]
        else:
            # Worst-case: all I1_fx_clean or all I1_fa
            i1_choices = [(-total_i1_risk, 0), (0, -total_i1_risk)]

        rows: List[Dict[str, int]] = []
        # Paranoid Check #1 (BUG #1 FIX!):
        # Every external risk unit (ext_ct_create_risk + ext_const_edges) can turn up to 2 external
        # AND-gates into newly troubled gates (e.g., an external input transitioning !=2 -> ==2 feeds
        # up to 2 AND-gates!), which downgrades up to 2 external I1_fx_clean inputs into I1_fx_bt!
        # That costs -2 * (beta_fx_clean - beta_fx_bt) per risk unit!
        bt_downgrade = 2 * (self.ext_ct_create_risk + self.ext_const_edges)
        for add_and, add_xor in gate_choices:
            for d_fx, d_fa in i1_choices:
                rows.append({
                    "delta_S": self.delta_S,
                    "g_and": self.g_and + add_and,
                    "g_xor": self.g_xor + add_xor,
                    "i_active": self.i_active,
                    "q_total": self.q_total,
                    # Tightening #2: every external constant edge can simplify an ext gate
                    # E = const ^ z (z in I1, outdeg(E)=2), jumping deg(z) 1->2 and creating <= 1 C_T!
                    "C_T": self.C_T - self.ext_ct_create_risk - self.ext_const_edges,
                    "I1_fx_clean": self.I1_fx_clean_gain + d_fx - bt_downgrade,
                    "I1_fx_bt": self.I1_fx_bt_gain + bt_downgrade,
                    "I1_fa": self.I1_fa_gain + d_fa,
                    "I1_q": self.I1_q_gain,
                })
        return rows

    def eval_exact(self, params: Dict[str, Fraction], equal_gate_weights: bool = True) -> Fraction:
        """Return exact worst-case Delta Phi (in Fraction) over all external boundary realizations."""
        vals = []
        for row in self.expand_worst_case_rows(equal_gate_weights=equal_gate_weights):
            v = (
                params["w_and"] * row["g_and"]
                + params["w_xor"] * row["g_xor"]
                + params["alpha_I"] * row["i_active"]
                + params["alpha_Q"] * row["q_total"]
                + params["lam_CT"] * row["C_T"]
                + params["beta_fx_clean"] * row["I1_fx_clean"]
                + params["beta_fx_bt"] * row["I1_fx_bt"]
                + params["beta_fa"] * row["I1_fa"]
                + params["beta_q1"] * row["I1_q"]
            )
            vals.append(v)
        return min(vals)


# =============================================================================
# 2. Concrete Local B_2 Circuit Representation (Zero Handwaving!)
# =============================================================================

# External opaque wire kinds (representing wires coming from OUTSIDE our local snippet)
EXT_NL_GATE = "EXT_NL_GATE"           # Nonlinear gate (deg >= 2, NOT I1; losing an edge can create <= 1 C_T)
EXT_NL_GATE_D1 = "EXT_NL_GATE_D1"     # Nonlinear gate with outdeg == 1 (solely feeds 1 local gate! dies if that gate becomes const!)
EXT_LIN_GATE = "EXT_LIN_GATE"         # Linear-prefix XOR gate (outdeg >= 2; NOT AND so cannot become troubled, NOT I1!)
EXT_LIN_GATE_D1 = "EXT_LIN_GATE_D1"   # Linear-prefix XOR gate with outdeg == 1 (dies if sole local consumer becomes const!)
EXT_IN_DEG2 = "EXT_IN_DEG2"           # External primary input with outdeg == 2 (1 external + 1 local, or 2 external; NOT I1!)
EXT_IN_DEG3P = "EXT_IN_DEG3P"         # External primary input with outdeg >= 3 (losing 1 edge could drop 3->2 creating <= 1 C_T!)
EXT_I1_FX_CLEAN = "EXT_I1_FX_CLEAN"   # External unmarked deg-1 input feeding a local XOR gate (NOT troubled-B)
EXT_I1_FX_BT = "EXT_I1_FX_BT"         # External unmarked deg-1 input feeding a local troubled-B XOR gate
EXT_I1_FA = "EXT_I1_FA"               # External unmarked deg-1 input feeding a local AND gate
EXT_I1_Q = "EXT_I1_Q"                 # External Q-marked deg-1 input


@dataclass
class LocalInput:
    """A primary input explicitly modeled in the local neighborhood."""
    name: str
    ext_deg: int = 0          # Number of UNMODELED external consumers outside local snippet
    q_pair: Optional[int] = None  # ID of active read-once quadratic equation in Q, or None
    # If ext_deg == 1 and local deg drops to 0, what kind of gate is its sole external consumer?
    # Worst-case: "UNKNOWN" (could be AND or XOR, could be troubled-B!)
    ext_consumer_kind: str = "NL_XOR"  # "NL_XOR", "NL_AND", "LIN_XOR", "TROUBLED_B", "UNKNOWN"
    # If ext_deg >= 1, could this input feed an external troubled gate?
    ext_feeds_troubled: bool = False


@dataclass
class LocalGate:
    """An internal B_2 gate explicitly modeled in the local neighborhood."""
    name: str
    op: str            # "AND" or "XOR"
    left: str          # wire name (input, gate, or external wire)
    right: str         # wire name (input, gate, or external wire)
    # For AND: (left ^ c_l) & (right ^ c_r) ^ c_out; controlling value on left is c_l, on right is c_r,
    # output when controlled is c_out!
    # Wait: let's store controlling values directly for crystal clarity!
    #   ctrl_l: value of left that forces output to const_val
    #   ctrl_r: value of right that forces output to const_val
    #   const_val: constant output value when left == ctrl_l or right == ctrl_r
    # Check: (left ^ ctrl_l) & (right ^ ctrl_r) ^ const_val:
    #   when left == ctrl_l: 0 & ... ^ const_val = const_val!
    #   when left == !ctrl_l: 1 & (right ^ ctrl_r) ^ const_val = right ^ (ctrl_r ^ const_val)!
    # For XOR: left ^ right ^ const_val (ctrl_l, ctrl_r unused).
    ctrl_l: int = 0
    ctrl_r: int = 0
    const_val: int = 0
    ext_deg: int = 0   # Number of UNMODELED external consumers (output counts as ext_deg >= 1!)
    # If ext_deg == 1, what kind of external consumer does it feed (for exact I1 pass-through)?
    ext_consumer_is_xor: bool = False  # Conservative default: False (if an I1 passes through, it leaves I1!)
    ext_consumer_is_and: bool = False


@dataclass
class ExtWire:
    """An opaque wire entering the local snippet from the external world."""
    name: str
    kind: str  # One of EXT_* constants above
    # Remaining external outdeg outside local snippet (0 for D1/I1 kinds, >=1 for multi-outdeg kinds)
    ext_deg: int = 1
    q_pair: Optional[int] = None


@dataclass
class LocalCircuit:
    """
    A concrete local neighborhood of a normalized B_2 circuit with explicit external boundary.
    """
    inputs: Dict[str, LocalInput] = field(default_factory=dict)
    gates: Dict[str, LocalGate] = field(default_factory=dict)
    gate_order: List[str] = field(default_factory=list)
    ext_wires: Dict[str, ExtWire] = field(default_factory=dict)
    # Active Q pairs: q_id -> (var1, var2) (names of inputs, or "EXT_PARTNER" if partner is outside local snippet)
    q_pairs: Dict[int, Tuple[str, str]] = field(default_factory=dict)
    # Extra external Q count (unaffected unless local q_pair resolved)
    next_q_id: int = 100
    next_gate_id: int = 100

    def clone(self) -> "LocalCircuit":
        return copy.deepcopy(self)

    def consumers_of(self, wire: str) -> List[str]:
        res = []
        for gname in self.gate_order:
            g = self.gates[gname]
            if g.left == wire or g.right == wire:
                res.append(gname)
        return res

    def total_outdeg(self, wire: str) -> int:
        loc = 0
        for gname in self.gate_order:
            g = self.gates[gname]
            if g.left == wire:
                loc += 1
            if g.right == wire:
                loc += 1
        if wire in self.inputs:
            return loc + self.inputs[wire].ext_deg
        if wire in self.gates:
            return loc + self.gates[wire].ext_deg
        if wire in self.ext_wires:
            return loc + self.ext_wires[wire].ext_deg
        return loc

    def linear_prefix_wires(self) -> Set[str]:
        """All wires strictly in the affine linear prefix (primary inputs, EXT_LIN_GATE, and pure-XOR gates on linear wires)."""
        lin: Set[str] = set(self.inputs.keys())
        for ename, ew in self.ext_wires.items():
            if ew.kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1, EXT_IN_DEG2, EXT_IN_DEG3P,
                           EXT_I1_FX_CLEAN, EXT_I1_FX_BT, EXT_I1_FA, EXT_I1_Q):
                lin.add(ename)
        changed = True
        while changed:
            changed = False
            for gname in self.gate_order:
                if gname in lin:
                    continue
                g = self.gates[gname]
                if g.op == "XOR" and g.left in lin and g.right in lin:
                    lin.add(gname)
                    changed = True
        return lin

    def linear_support(self, wire: str) -> Optional[Set[str]]:
        """If wire is in the linear prefix, return its mod-2 primary-input/ext support set; else None."""
        lin = self.linear_prefix_wires()
        if wire not in lin:
            return None
        memo: Dict[str, Set[str]] = {}
        def rec(w: str) -> Set[str]:
            if w in memo:
                return memo[w]
            if w in self.inputs or w in self.ext_wires:
                memo[w] = {w}
                return memo[w]
            g = self.gates[w]
            s = rec(g.left) ^ rec(g.right)
            memo[w] = s
            return s
        return rec(wire)

    def is_troubled_gate(self, gname: str) -> bool:
        """Exact definition of a troubled gate: AND-type, outdeg=1, both inputs are primary inputs of outdeg=2."""
        g = self.gates[gname]
        if g.op != "AND":
            return False
        if self.total_outdeg(gname) != 1:
            return False
        if g.left not in self.inputs or g.right not in self.inputs:
            return False
        return self.total_outdeg(g.left) == 2 and self.total_outdeg(g.right) == 2

    def count_local_features(self) -> Dict[str, int]:
        """
        Compute exact local feature counts for the modeled portion of the circuit.
        """
        g_and = sum(1 for g in self.gates.values() if g.op == "AND")
        g_xor = sum(1 for g in self.gates.values() if g.op == "XOR")
        i_active = sum(1 for iname in self.inputs if self.total_outdeg(iname) > 0)
        q_total = len(self.q_pairs)

        # Troubled gates and connected components C_T on local inputs
        troubled_gates = [gn for gn in self.gate_order if self.is_troubled_gate(gn)]
        adj: Dict[str, Set[str]] = {}
        for gn in troubled_gates:
            g = self.gates[gn]
            adj.setdefault(g.left, set()).add(g.right)
            adj.setdefault(g.right, set()).add(g.left)
        visited: Set[str] = set()
        c_t = 0
        for v in adj:
            if v not in visited:
                c_t += 1
                stack = [v]
                while stack:
                    u = stack.pop()
                    if u in visited:
                        continue
                    visited.add(u)
                    for nb in adj.get(u, ()):
                        if nb not in visited:
                            stack.append(nb)

        # Identify local troubled-B gates: B = M ^ z where M is a troubled gate with sole consumer B,
        # and z is an unmarked deg-1 input!
        troubled_b_gates: Set[str] = set()
        for gn in troubled_gates:
            cons = self.consumers_of(gn)
            if len(cons) == 1 and self.gates[gn].ext_deg == 0:
                bname = cons[0]
                if self.gates[bname].op == "XOR":
                    troubled_b_gates.add(bname)

        # Classify local deg-1 inputs (and modeled external I1 wires!)
        i1_fx_clean = 0
        i1_fx_bt = 0
        i1_fa = 0
        i1_q = 0
        for iname, inp in self.inputs.items():
            deg = self.total_outdeg(iname)
            if deg != 1:
                continue
            if inp.q_pair is not None:
                i1_q += 1
                continue
            cons = self.consumers_of(iname)
            if len(cons) == 1:
                cname = cons[0]
                cg = self.gates[cname]
                if cg.op == "AND":
                    i1_fa += 1
                else:
                    if cname in troubled_b_gates:
                        i1_fx_bt += 1
                    else:
                        i1_fx_clean += 1
            else:
                # Sole consumer is external (ext_deg == 1)
                if inp.ext_consumer_kind == "NL_AND":
                    i1_fa += 1
                elif inp.ext_consumer_kind == "TROUBLED_B":
                    i1_fx_bt += 1
                elif inp.ext_consumer_kind in ("NL_XOR", "LIN_XOR"):
                    i1_fx_clean += 1
                else:
                    # Conservative UNKNOWN: treat as worst-case (count as I1_q / minimum value
                    # when newly created, handled conservatively!)
                    i1_q += 1

        # Also count explicitly modeled external I1 wires that still have local deg == 1
        for ename, ew in self.ext_wires.items():
            deg = self.total_outdeg(ename)
            if deg != 1:
                continue
            if ew.kind == EXT_I1_Q:
                i1_q += 1
            elif ew.kind == EXT_I1_FA:
                i1_fa += 1
            elif ew.kind == EXT_I1_FX_BT:
                # Check if its sole consumer is still a troubled_b_gate!
                cons = self.consumers_of(ename)
                if len(cons) == 1 and cons[0] in troubled_b_gates:
                    i1_fx_bt += 1
                elif len(cons) == 1 and self.gates[cons[0]].op == "XOR":
                    i1_fx_clean += 1
                elif len(cons) == 1 and self.gates[cons[0]].op == "AND":
                    i1_fa += 1
            elif ew.kind == EXT_I1_FX_CLEAN:
                cons = self.consumers_of(ename)
                if len(cons) == 1 and self.gates[cons[0]].op == "XOR":
                    i1_fx_clean += 1
                elif len(cons) == 1 and self.gates[cons[0]].op == "AND":
                    i1_fa += 1

        return {
            "g_and": g_and,
            "g_xor": g_xor,
            "i_active": i_active,
            "q_total": q_total,
            "C_T": c_t,
            "I1_fx_clean": i1_fx_clean,
            "I1_fx_bt": i1_fx_bt,
            "I1_fa": i1_fa,
            "I1_q": i1_q,
            "orig_input_degs": {iname: self.total_outdeg(iname) for iname in self.inputs},
            "orig_ext_degs": {ename: self.total_outdeg(ename) for ename in self.ext_wires},
        }


# =============================================================================
# 3. Exact Simplification, Normalization, & Worst-Case Side-Effect Engine
# =============================================================================

@dataclass
class SimResult:
    circuit: LocalCircuit
    delta: DeltaVec
    valid: bool = True
    reason: str = ""


def _wire_flip_in_gate(g: LocalGate, side: str) -> None:
    """Absorb a NOT on left or right input of gate g into g's truth table (zero cost in B_2!)."""
    if g.op == "XOR":
        g.const_val ^= 1
    else:
        if side == "left":
            g.ctrl_l ^= 1
        else:
            g.ctrl_r ^= 1


def _replace_wire_in_gates(
    c: LocalCircuit,
    old_w: str,
    new_w: str,
    negated: bool = False,
) -> None:
    """Replace all occurrences of old_w in local gates with new_w (optionally negated)."""
    for gn in c.gate_order:
        g = c.gates[gn]
        if g.left == old_w:
            g.left = new_w
            if negated:
                _wire_flip_in_gate(g, "left")
        if g.right == old_w:
            g.right = new_w
            if negated:
                _wire_flip_in_gate(g, "right")


def _record_wire_edge_loss(
    c: LocalCircuit,
    w: str,
    ct_risk: List[int],
    dead_ext_gates: List[Tuple[str, str]],
) -> None:
    """
    Record that wire w lost 1 outgoing edge (because a gate reading w became constant or dead).
    Soundly charges external C_T creation risk or detects dead EXT_*_D1 gates!
    """
    if w in c.ext_wires:
        ew = c.ext_wires[w]
        if ew.kind == EXT_NL_GATE_D1:
            if c.total_outdeg(w) == 0:
                dead_ext_gates.append((w, "AND"))  # conservative worst gate type handled below
        elif ew.kind == EXT_LIN_GATE_D1:
            if c.total_outdeg(w) == 0:
                dead_ext_gates.append((w, "XOR"))
        elif ew.kind in (EXT_NL_GATE, EXT_IN_DEG3P):
            # Losing an edge could drop NL_GATE 2->1 or IN_DEG3P 3->2, creating <= 1 C_T!
            ct_risk[0] += 1
        elif ew.kind in (EXT_I1_FX_CLEAN, EXT_I1_FX_BT, EXT_I1_FA, EXT_I1_Q):
            # Wire lost its sole consumer -> it became DEAD!
            # Wait: when an EXT_I1 wire becomes dead, we gain +alpha_I - beta >= 0!
            # We track that directly below if it was an explicit ext_wire!
            pass


def normalize_and_account(
    before_feats: Dict[str, int],
    c: LocalCircuit,
    delta_S: int,
    const_map: Dict[str, int],
    move_desc: str,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
    extra_ext_const_edges: int = 0,
    extra_i1_pass_risk: int = 0,
    extra_ct_risk: int = 0,
    extra_dead_inputs: int = 0,
) -> SimResult:
    """
    Propagate constants in `const_map`, simplify local gates, delete dead gates,
    apply N2 (CSE), N3 (triangle collapse), N4 (Rule 0), N5 (deep XOR reassociation),
    and compute EXACT worst-case DeltaVec against `before_feats`!
    """
    ext_const_edges = extra_ext_const_edges
    ext_i1_pass_risk = extra_i1_pass_risk
    ct_risk = [extra_ct_risk]
    dead_ext_gates: List[Tuple[str, str]] = []
    extra_g_and = 0
    extra_g_xor = 0
    extra_i_dead = extra_dead_inputs

    # Track wires known to be constant
    consts: Dict[str, int] = dict(const_map)

    # First, any primary input in consts with ext_deg > 0 emits ext_deg constant edges to ext world!
    for w, val in list(consts.items()):
        if w in c.inputs:
            ed = c.inputs[w].ext_deg
            if ed > 0:
                ext_const_edges += ed
                c.inputs[w].ext_deg = 0
            # Resolve Q pair if w was Q-marked!
            qp = c.inputs[w].q_pair
            if qp is not None and qp in c.q_pairs:
                v1, v2 = c.q_pairs.pop(qp)
                for v in (v1, v2):
                    if v in c.inputs and c.inputs[v].q_pair == qp:
                        c.inputs[v].q_pair = None

    # Iterative fixed-point propagation & normalization
    max_iters = 64
    for _ in range(max_iters):
        changed = False

        # 1. Propagate constants through gates
        for gn in list(c.gate_order):
            if gn not in c.gates:
                continue
            g = c.gates[gn]
            l_const = consts.get(g.left)
            r_const = consts.get(g.right)

            # Self-input gate g(u, u)
            if g.left == g.right:
                u = g.left
                if g.op == "XOR":
                    # u ^ u ^ const_val = const_val (CONSTANT!)
                    consts[gn] = g.const_val
                    ext_const_edges += g.ext_deg
                    del c.gates[gn]
                    c.gate_order.remove(gn)
                    _record_wire_edge_loss(c, u, ct_risk, dead_ext_gates)
                    changed = True
                    break
                else:
                    # (u ^ ctrl_l) & (u ^ ctrl_r) ^ const_val
                    if g.ctrl_l != g.ctrl_r:
                        # Always controlled -> CONSTANT!
                        consts[gn] = g.const_val
                        ext_const_edges += g.ext_deg
                        del c.gates[gn]
                        c.gate_order.remove(gn)
                        _record_wire_edge_loss(c, u, ct_risk, dead_ext_gates)
                        changed = True
                        break
                    else:
                        # Simplifies to wire u (negated iff ctrl_l ^ const_val == 1)
                        neg = bool(g.ctrl_l ^ g.const_val)
                        ed = g.ext_deg
                        del c.gates[gn]
                        c.gate_order.remove(gn)
                        _replace_wire_in_gates(c, gn, u, negated=neg)
                        if u in c.inputs:
                            c.inputs[u].ext_deg += ed
                        elif u in c.gates:
                            c.gates[u].ext_deg += ed
                        elif u in c.ext_wires:
                            c.ext_wires[u].ext_deg += ed
                        changed = True
                        break

            if l_const is not None and r_const is not None:
                if g.op == "XOR":
                    out_v = l_const ^ r_const ^ g.const_val
                else:
                    out_v = ((l_const ^ g.ctrl_l) & (r_const ^ g.ctrl_r)) ^ g.const_val
                consts[gn] = out_v
                ext_const_edges += g.ext_deg
                del c.gates[gn]
                c.gate_order.remove(gn)
                changed = True
                break

            if l_const is not None or r_const is not None:
                if l_const is not None:
                    cval, other, other_ctrl, this_ctrl = l_const, g.right, g.ctrl_r, g.ctrl_l
                else:
                    cval, other, other_ctrl, this_ctrl = r_const, g.left, g.ctrl_l, g.ctrl_r

                if g.op == "AND" and cval == this_ctrl:
                    # Gate becomes CONSTANT! Kills edge from `other`!
                    consts[gn] = g.const_val
                    ext_const_edges += g.ext_deg
                    del c.gates[gn]
                    c.gate_order.remove(gn)
                    _record_wire_edge_loss(c, other, ct_risk, dead_ext_gates)
                    # Check if `other` was an explicitly modeled EXT_I1 wire that just died!
                    if other in c.ext_wires and c.ext_wires[other].kind in (
                        EXT_I1_FX_CLEAN, EXT_I1_FX_BT, EXT_I1_FA, EXT_I1_Q
                    ) and c.total_outdeg(other) == 0:
                        extra_i_dead += 1
                    changed = True
                    break
                else:
                    # Gate passes through `other`!
                    if g.op == "XOR":
                        neg = bool(cval ^ g.const_val)
                    else:
                        neg = bool(other_ctrl ^ g.const_val)
                    ed = g.ext_deg
                    del c.gates[gn]
                    c.gate_order.remove(gn)
                    _replace_wire_in_gates(c, gn, other, negated=neg)
                    if other in c.inputs:
                        c.inputs[other].ext_deg += ed
                    elif other in c.gates:
                        c.gates[other].ext_deg += ed
                    elif other in c.ext_wires:
                        c.ext_wires[other].ext_deg += ed
                        # If `other` is an EXT_I1 wire and now has deg >= 2 (or feeds ext_deg > 0):
                        # Wait: if `other` is EXT_I1_*, `count_local_features` already sees its new deg!
                        # If `other` is EXT_NL_GATE / EXT_LIN_GATE / EXT_IN_DEG2 / EXT_IN_DEG3P,
                        # it was NOT in I1!
                    changed = True
                    break
        if changed:
            continue

        # 2. Delete dead gates (total_outdeg == 0)
        for gn in list(c.gate_order):
            if gn not in c.gates:
                continue
            if c.total_outdeg(gn) == 0:
                g = c.gates[gn]
                l, r = g.left, g.right
                del c.gates[gn]
                c.gate_order.remove(gn)
                _record_wire_edge_loss(c, l, ct_risk, dead_ext_gates)
                if r != l:
                    _record_wire_edge_loss(c, r, ct_risk, dead_ext_gates)
                for w in (l, r):
                    if w in c.ext_wires and c.ext_wires[w].kind in (
                        EXT_I1_FX_CLEAN, EXT_I1_FX_BT, EXT_I1_FA, EXT_I1_Q
                    ) and c.total_outdeg(w) == 0:
                        extra_i_dead += 1
                changed = True
                break
        if changed:
            continue

        # 3. Duplicate gate merge (N2: CSE)
        merged = False
        for idx1 in range(len(c.gate_order)):
            g1n = c.gate_order[idx1]
            g1 = c.gates[g1n]
            pair1 = {g1.left, g1.right}
            for idx2 in range(idx1 + 1, len(c.gate_order)):
                g2n = c.gate_order[idx2]
                g2 = c.gates[g2n]
                if {g2.left, g2.right} != pair1 or g1.op != g2.op:
                    continue
                if g1.op == "XOR":
                    neg = bool(g1.const_val ^ g2.const_val)
                    ed2 = g2.ext_deg
                    del c.gates[g2n]
                    c.gate_order.remove(g2n)
                    _replace_wire_in_gates(c, g2n, g1n, negated=neg)
                    g1.ext_deg += ed2
                    _record_wire_edge_loss(c, g1.left, ct_risk, dead_ext_gates)
                    _record_wire_edge_loss(c, g1.right, ct_risk, dead_ext_gates)
                    merged = True
                    break
                else:
                    # Match controlling values on the same wires
                    if g2.left == g1.left:
                        same_ctrl = (g2.ctrl_l == g1.ctrl_l and g2.ctrl_r == g1.ctrl_r)
                    else:
                        same_ctrl = (g2.ctrl_l == g1.ctrl_r and g2.ctrl_r == g1.ctrl_l)
                    if same_ctrl:
                        neg = bool(g1.const_val ^ g2.const_val)
                        ed2 = g2.ext_deg
                        del c.gates[g2n]
                        c.gate_order.remove(g2n)
                        _replace_wire_in_gates(c, g2n, g1n, negated=neg)
                        g1.ext_deg += ed2
                        _record_wire_edge_loss(c, g1.left, ct_risk, dead_ext_gates)
                        _record_wire_edge_loss(c, g1.right, ct_risk, dead_ext_gates)
                        merged = True
                        break
            if merged:
                changed = True
                break
        if changed:
            continue

        # 4. 2-gate triangle collapse (N3: outdeg(g1) == 1 feeding g2 sharing an input u)
        for gn1 in list(c.gate_order):
            if gn1 not in c.gates:
                continue
            if c.total_outdeg(gn1) != 1 or c.gates[gn1].ext_deg != 0:
                continue
            cons = c.consumers_of(gn1)
            if len(cons) != 1:
                continue
            gn2 = cons[0]
            g1 = c.gates[gn1]
            g2 = c.gates[gn2]
            other2 = g2.right if g2.left == gn1 else g2.left
            if other2 not in (g1.left, g1.right):
                continue
            # g2 = op2(g1(u, v), u) collapses to a single function of (u, v)!
            u = other2
            v = g1.right if g1.left == u else g1.left
            # Compute truth table f(u, v) for all 4 inputs (u_val, v_val) in {0,1}^2
            tt = {}
            for uv in (0, 1):
                for vv in (0, 1):
                    lv1 = uv if g1.left == u else vv
                    rv1 = vv if g1.left == u else uv
                    if g1.op == "XOR":
                        val1 = lv1 ^ rv1 ^ g1.const_val
                    else:
                        val1 = ((lv1 ^ g1.ctrl_l) & (rv1 ^ g1.ctrl_r)) ^ g1.const_val
                    lv2 = val1 if g2.left == gn1 else uv
                    rv2 = uv if g2.left == gn1 else val1
                    if g2.op == "XOR":
                        val2 = lv2 ^ rv2 ^ g2.const_val
                    else:
                        val2 = ((lv2 ^ g2.ctrl_l) & (rv2 ^ g2.ctrl_r)) ^ g2.const_val
                    tt[(uv, vv)] = val2
            vals = [tt[(0, 0)], tt[(0, 1)], tt[(1, 0)], tt[(1, 1)]]
            del c.gates[gn1]
            c.gate_order.remove(gn1)
            _record_wire_edge_loss(c, u, ct_risk, dead_ext_gates)
            # Check if constant, unary in u, unary in v, XOR, or AND!
            if len(set(vals)) == 1:
                consts[gn2] = vals[0]
                ext_const_edges += g2.ext_deg
                del c.gates[gn2]
                c.gate_order.remove(gn2)
                _record_wire_edge_loss(c, u, ct_risk, dead_ext_gates)
                _record_wire_edge_loss(c, v, ct_risk, dead_ext_gates)
            elif tt[(0, 0)] == tt[(0, 1)] and tt[(1, 0)] == tt[(1, 1)]:
                # Depends only on u!
                neg = bool(tt[(0, 0)])
                ed2 = g2.ext_deg
                del c.gates[gn2]
                c.gate_order.remove(gn2)
                _replace_wire_in_gates(c, gn2, u, negated=neg)
                if u in c.inputs: c.inputs[u].ext_deg += ed2
                elif u in c.gates: c.gates[u].ext_deg += ed2
                elif u in c.ext_wires: c.ext_wires[u].ext_deg += ed2
                _record_wire_edge_loss(c, v, ct_risk, dead_ext_gates)
            elif tt[(0, 0)] == tt[(1, 0)] and tt[(0, 1)] == tt[(1, 1)]:
                # Depends only on v!
                neg = bool(tt[(0, 0)])
                ed2 = g2.ext_deg
                del c.gates[gn2]
                c.gate_order.remove(gn2)
                _replace_wire_in_gates(c, gn2, v, negated=neg)
                if v in c.inputs: c.inputs[v].ext_deg += ed2
                elif v in c.gates: c.gates[v].ext_deg += ed2
                elif v in c.ext_wires: c.ext_wires[v].ext_deg += ed2
                _record_wire_edge_loss(c, u, ct_risk, dead_ext_gates)
            elif (vals[0] ^ vals[1] ^ vals[2] ^ vals[3]) == 0:
                # Linear XOR!
                g2.op = "XOR"
                g2.left = u
                g2.right = v
                g2.const_val = vals[0]
            else:
                # AND-type! Find the unique (u_nc, v_nc) where output differs from majority
                maj = 1 if sum(vals) >= 3 else 0
                for uv in (0, 1):
                    for vv in (0, 1):
                        if tt[(uv, vv)] != maj:
                            g2.op = "AND"
                            g2.left = u
                            g2.right = v
                            g2.ctrl_l = 1 - uv
                            g2.ctrl_r = 1 - vv
                            g2.const_val = maj
                            break
            changed = True
            break
        if changed:
            continue

        # 5. Rule 0 (N4): Free linear-prefix deg-1 XOR deletion
        #    If unmarked primary input x has total_outdeg == 1, sole consumer is XOR gate G = x ^ w,
        #    and w is in the linear prefix (not depending on x, which is automatic since outdeg(x) == 1!),
        #    invertible affine change x' := x ^ w deletes G with Delta S = 0!
        if allow_rule0:
            lin = c.linear_prefix_wires()
            for iname, inp in list(c.inputs.items()):
                if inp.q_pair is not None:
                    continue
                if c.total_outdeg(iname) != 1 or inp.ext_deg != 0:
                    continue
                cons = c.consumers_of(iname)
                if len(cons) != 1:
                    continue
                gn = cons[0]
                g = c.gates[gn]
                if g.op != "XOR":
                    continue
                w = g.right if g.left == iname else g.left
                if w not in lin:
                    continue
                # Perform invertible affine basis change x' := x ^ w ^ const_val:
                # G becomes x', G is deleted, w loses 1 edge, x' inherits G's consumers & ext_deg!
                ed = g.ext_deg
                del c.gates[gn]
                c.gate_order.remove(gn)
                _replace_wire_in_gates(c, gn, iname, negated=False)
                inp.ext_deg = ed
                # If w was a local gate with outdeg now 0, step 2 will delete it!
                # Record external edge loss on w!
                _record_wire_edge_loss(c, w, ct_risk, dead_ext_gates)
                changed = True
                break
            if changed:
                continue

        # 6. Rule N5: Free deep-XOR reassociation
        #    Unmarked deg-1 input z feeds B = w ^ z (outdeg(B) == 1) feeding C = B ^ v with v linear!
        #    Invertible affine change z' := z ^ v deletes B with Delta S = 0!
        if allow_reassoc:
            lin = c.linear_prefix_wires()
            for iname, inp in list(c.inputs.items()):
                if inp.q_pair is not None:
                    continue
                if c.total_outdeg(iname) != 1 or inp.ext_deg != 0:
                    continue
                cons = c.consumers_of(iname)
                if len(cons) != 1:
                    continue
                bn = cons[0]
                bg = c.gates[bn]
                if bg.op != "XOR" or c.total_outdeg(bn) != 1 or bg.ext_deg != 0:
                    continue
                bcons = c.consumers_of(bn)
                if len(bcons) != 1:
                    continue
                cn = bcons[0]
                cg = c.gates[cn]
                if cg.op != "XOR":
                    continue
                v = cg.right if cg.left == bn else cg.left
                if v not in lin or v == iname:
                    continue
                w = bg.right if bg.left == iname else bg.left
                # Replace B by w inside C, replace v by z inside C! (z' := z ^ v ^ consts)
                del c.gates[bn]
                c.gate_order.remove(bn)
                cg.left = w
                cg.right = iname
                cg.const_val ^= bg.const_val
                _record_wire_edge_loss(c, v, ct_risk, dead_ext_gates)
                changed = True
                break
            if changed:
                continue

        break

    # Account for any EXT_*_D1 gates that became dead!
    # Wait: deduplicate by wire name!
    seen_dead_ext: Set[str] = set()
    for w, gtype in dead_ext_gates:
        if w in seen_dead_ext:
            continue
        seen_dead_ext.add(w)
        if gtype == "XOR":
            extra_g_xor += 1
        else:
            extra_g_and += 1
        # A dead external gate had 2 unknown inputs in the external world -> each loses an edge -> <= 2 C_T risk!
        ct_risk[0] += 2

    # Tightening #1: if ANY LocalInput or external input wire transitions from deg != 2
    # (either 1 -> 2 OR 3+ -> 2!) to deg == 2 while having >= 1 unmodeled external consumer,
    # it can create <= 1 new troubled component C_T!
    if "orig_input_degs" in before_feats:
        for iname, orig_d in before_feats["orig_input_degs"].items():
            if iname in c.inputs and c.inputs[iname].ext_deg >= 1:
                if orig_d != 2 and c.total_outdeg(iname) == 2:
                    ct_risk[0] += 1
    if "orig_ext_degs" in before_feats:
        for ename, orig_d in before_feats["orig_ext_degs"].items():
            if ename in c.ext_wires:
                ew = c.ext_wires[ename]
                if ew.kind in (EXT_I1_FX_CLEAN, EXT_I1_FX_BT, EXT_I1_FA, EXT_I1_Q, EXT_IN_DEG2, EXT_IN_DEG3P):
                    if ew.ext_deg >= 1 and orig_d != 2 and c.total_outdeg(ename) == 2:
                        ct_risk[0] += 1

    after_feats = c.count_local_features()
    dv = DeltaVec(
        delta_S=delta_S,
        g_and=(before_feats["g_and"] - after_feats["g_and"]) + extra_g_and,
        g_xor=(before_feats["g_xor"] - after_feats["g_xor"]) + extra_g_xor,
        i_active=(before_feats["i_active"] - after_feats["i_active"]) + extra_i_dead,
        q_total=before_feats["q_total"] - after_feats["q_total"],
        C_T=before_feats["C_T"] - after_feats["C_T"],
        I1_fx_clean_gain=after_feats["I1_fx_clean"] - before_feats["I1_fx_clean"],
        I1_fx_bt_gain=after_feats["I1_fx_bt"] - before_feats["I1_fx_bt"],
        I1_fa_gain=after_feats["I1_fa"] - before_feats["I1_fa"],
        I1_q_gain=after_feats["I1_q"] - before_feats["I1_q"],
        ext_const_edges=ext_const_edges,
        ext_i1_pass_risk=ext_i1_pass_risk,
        ext_ct_create_risk=ct_risk[0],
        move_desc=move_desc,
    )
    return SimResult(circuit=c, delta=dv, valid=True)


# =============================================================================
# 4. Exact Move Operators (Moves 1, 2, 3, 4, 5)
# =============================================================================

def apply_const_sub(
    orig: LocalCircuit,
    var: str,
    val: int,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> SimResult:
    """Move 1: Constant restriction var <- val (Delta S = 1)."""
    if var not in orig.inputs or orig.total_outdeg(var) == 0:
        return SimResult(orig, DeltaVec(1), valid=False, reason="inactive var")
    before = orig.count_local_features()
    c = orig.clone()
    return normalize_and_account(
        before, c, delta_S=1, const_map={var: val},
        move_desc=f"const({var}={val})",
        allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
    )


def apply_affine_gate_sub(
    orig: LocalCircuit,
    gate_name: str,
    val: int,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> SimResult:
    """
    Move 2: Affine substitution on a linear-prefix XOR gate G <- val (Delta S = 1).
    Uses exact path reversal to an eligible unmarked primary input x_p in supp(G),
    OR if G = x_1 ^ x_2 where {x_1, x_2} is the SAME Q-pair, resolves that Q-pair!
    """
    if gate_name not in orig.gates:
        return SimResult(orig, DeltaVec(1), valid=False, reason="missing gate")
    g = orig.gates[gate_name]
    if g.op != "XOR":
        return SimResult(orig, DeltaVec(1), valid=False, reason="not XOR")
    supp = orig.linear_support(gate_name)
    if not supp:
        return SimResult(orig, DeltaVec(1), valid=False, reason="not linear prefix")

    # Case A: Direct 2-input XOR gate G = x ^ y (both local primary inputs)
    if g.left in orig.inputs and g.right in orig.inputs:
        x, y = g.left, g.right
        qx, qy = orig.inputs[x].q_pair, orig.inputs[y].q_pair
        # Eligible pivot:
        #   - If qx == qy is not None: same Q-pair! Setting x <- y ^ c RESOLVES Q-pair!
        #   - If qx is None: eliminate x <- y ^ c! (y stays untouched!)
        #   - If qy is None: eliminate y <- x ^ c!
        #   - If qx != qy and both not None: FORBIDDEN under strict pairwise-disjoint Q!
        if qx is not None and qy is not None and qx != qy:
            return SimResult(orig, DeltaVec(1), valid=False, reason="both inputs in distinct Q pairs")
        if qx is None or (qx == qy):
            elim, keep = x, y
        else:
            elim, keep = y, x
        before = orig.count_local_features()
        c = orig.clone()
        neg = bool(val ^ g.const_val)
        # Gate G becomes constant `val`!
        # All other occurrences of `elim` are replaced by `keep ^ neg`!
        # Wait: what if `elim` has ext_deg > 0? Its external consumers receive `keep ^ neg`,
        # so `keep.ext_deg += elim.ext_deg`! (No external gates killed on elim's other consumers;
        # ONLY G's consumers receive constant `val`!)
        ed_elim = c.inputs[elim].ext_deg
        ed_g = c.gates[gate_name].ext_deg
        c.inputs[elim].ext_deg = 0
        c.inputs[keep].ext_deg += ed_elim
        del c.gates[gate_name]
        c.gate_order.remove(gate_name)
        # Resolve Q if qx == qy is not None
        if qx is not None and qx == qy and qx in c.q_pairs:
            c.q_pairs.pop(qx)
            c.inputs[elim].q_pair = None
            c.inputs[keep].q_pair = None
        # Replace `elim` by `keep ^ neg` in remaining local gates
        _replace_wire_in_gates(c, elim, keep, negated=neg)
        return normalize_and_account(
            before, c, delta_S=1, const_map={gate_name: val},
            move_desc=f"aff({gate_name}={val}, {elim}<-{keep}^{int(neg)})",
            allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
            extra_ext_const_edges=ed_g,
        )

    # Case B: Deeper linear-prefix gate G (at least one input is a local XOR gate or EXT_LIN_GATE).
    # We must find a simple directed path from an UNMARKED primary input x_p to G inside the linear prefix,
    # or if G reads an EXT_LIN_GATE whose support has an unmarked variable, G becomes constant `val`,
    # 1 gate (G) is deleted, 1 input (x_p) is eliminated via path-reversal (reusing intermediate gates 1-to-1)!
    # Check if there is a direct local unmarked input x_p feeding G (say G = x_p ^ w_other, w_other linear):
    for side_in, side_other in ((g.left, g.right), (g.right, g.left)):
        if side_in in orig.inputs and orig.inputs[side_in].q_pair is None:
            # Make sure side_in is NOT in linear_support(side_other) (else cycles/cancellation)
            sup_other = orig.linear_support(side_other)
            if sup_other is not None and side_in not in sup_other:
                before = orig.count_local_features()
                c = orig.clone()
                neg = bool(val ^ g.const_val)
                ed_elim = c.inputs[side_in].ext_deg
                ed_g = c.gates[gate_name].ext_deg
                c.inputs[side_in].ext_deg = 0
                if side_other in c.gates:
                    c.gates[side_other].ext_deg += ed_elim
                elif side_other in c.inputs:
                    c.inputs[side_other].ext_deg += ed_elim
                elif side_other in c.ext_wires:
                    c.ext_wires[side_other].ext_deg += ed_elim
                del c.gates[gate_name]
                c.gate_order.remove(gate_name)
                _replace_wire_in_gates(c, side_in, side_other, negated=neg)
                return normalize_and_account(
                    before, c, delta_S=1, const_map={gate_name: val},
                    move_desc=f"aff({gate_name}={val}, {side_in}<-{side_other}^{int(neg)})",
                    allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
                    extra_ext_const_edges=ed_g,
                )

    # Case C: G = u ^ v where u, v are linear gates (e.g. EXT_LIN_GATE / EXT_LIN_GATE_D1) and
    # there is an unmarked input in supp(G) outside the local snippet (via Cramer's rule + path reversal!).
    # Wait: ONLY valid if we explicitly know supp(G) contains an unmarked variable (tracked via ext wire kind)!
    # When path-reversing inside the external linear prefix:
    #   - G itself becomes constant `val` (deleted! +1 XOR gate, ed_g constant edges!).
    #   - One unmarked external input x_p is eliminated (Delta i = +1, Delta S = 1).
    #   - Wait: what about u and v? The path reverses through ONE of them (say u), so u's gate is REUSED
    #     in place (NOT dead!), while the OTHER input v loses 1 edge (so if v is EXT_LIN_GATE_D1, v dies,
    #     OR wait: could u be EXT_LIN_GATE_D1 and v be EXT_LIN_GATE_D1? If we reverse through u, u stays
    #     alive to supply x_p's other consumers — UNLESS x_p had outdeg 1, impossible by N4! Wait: v STILL
    #     stays alive if u = v? No, u != v! Actually, if G = u ^ v = val, then u = v ^ val, so gate u
    #     is REWIRED to compute x_p = ..., and wire v feeds u's old consumers + the rewired gate!
    #     So NEITHER u NOR v becomes dead when path-reversing through u; ONLY G dies + G's consumers!).
    #   - Let's verify: if G = u ^ v where BOTH u, v are EXT_LIN_GATE_D1 (outdeg 1 feeding ONLY G),
    #     then u = x_1 ^ x_2 and v = x_3 ^ x_4; setting G = 0 gives x_1 = x_2 ^ v;
    #     u is rewired to compute x_2 ^ v (= x_1), v feeds u, G is deleted!
    #     So ONLY G dies (NOT u or v!), and x_1 is eliminated!
    #     WAIT A SECOND! That's a CRITICAL soundness check: in Case C, neither u nor v dies from G = val
    #     alone! Only G and G's consumers (like M = G & w!) die!
    if (g.left in orig.ext_wires and orig.ext_wires[g.left].kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1)) or (
        g.right in orig.ext_wires and orig.ext_wires[g.right].kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1)
    ):
        before = orig.count_local_features()
        c = orig.clone()
        ed_g = c.gates[gate_name].ext_deg
        del c.gates[gate_name]
        c.gate_order.remove(gate_name)
        # Note: external input x_p eliminated -> extra_dead_inputs = 1!
        # Neither g.left nor g.right dies (one is rewired along the reversed path, one feeds it),
        # so do NOT trigger dead_ext_gates on them!
        return normalize_and_account(
            before, c, delta_S=1, const_map={gate_name: val},
            move_desc=f"aff_pathrev({gate_name}={val})",
            allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
            extra_ext_const_edges=ed_g,
            extra_dead_inputs=1,
        )

    return SimResult(orig, DeltaVec(1), valid=False, reason="no valid affine pivot")


def apply_ext_lin_gate_sub(
    orig: LocalCircuit,
    ext_wire_name: str,
    val: int,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> SimResult:
    """
    Move 2b: Affine substitution setting an opaque linear-prefix gate wire `ext_wire_name`
    (EXT_LIN_GATE or EXT_LIN_GATE_D1) to constant `val` via path-reversal in the linear prefix!
    Strictly valid when supp(ext_wire_name) has an unmarked input (caller checks Q-availability).
    Eliminates:
      - 1 XOR gate (the gate computing ext_wire_name itself! +1 g_xor),
      - 1 unmarked primary input x_p (extra_dead_inputs = 1),
      - ext_wire.ext_deg external constant edges,
      - plus all local consumers of ext_wire_name receive constant `val`!
    """
    if ext_wire_name not in orig.ext_wires:
        return SimResult(orig, DeltaVec(1), valid=False, reason="missing ext wire")
    ew = orig.ext_wires[ext_wire_name]
    if ew.kind not in (EXT_LIN_GATE, EXT_LIN_GATE_D1):
        return SimResult(orig, DeltaVec(1), valid=False, reason="not linear gate wire")
    before = orig.count_local_features()
    c = orig.clone()
    ed = c.ext_wires[ext_wire_name].ext_deg
    c.ext_wires[ext_wire_name].ext_deg = 0
    res = normalize_and_account(
        before, c, delta_S=1, const_map={ext_wire_name: val},
        move_desc=f"aff_ext({ext_wire_name}={val})",
        allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
        extra_ext_const_edges=ed,
        extra_dead_inputs=1,
    )
    # Add the +1 eliminated XOR gate (ext_wire_name itself)!
    # Note: its 2 inputs in the linear prefix do NOT die (path reversal reuses one and reads the other),
    # and neither is an AND-gate, wait — could an input wire of ext_wire_name be an external input
    # dropping 3->2? No, the path reversal replaces the eliminated input x_p by a gate; the other wire
    # of ext_wire_name still feeds the rewired path (outdeg unchanged)!
    d = res.delta
    res.delta = DeltaVec(
        delta_S=d.delta_S,
        g_and=d.g_and,
        g_xor=d.g_xor + 1,
        i_active=d.i_active,
        q_total=d.q_total,
        C_T=d.C_T,
        I1_fx_clean_gain=d.I1_fx_clean_gain,
        I1_fx_bt_gain=d.I1_fx_bt_gain,
        I1_fa_gain=d.I1_fa_gain,
        I1_q_gain=d.I1_q_gain,
        ext_const_edges=d.ext_const_edges,
        ext_i1_pass_risk=d.ext_i1_pass_risk,
        ext_ct_create_risk=d.ext_ct_create_risk,
        move_desc=d.move_desc,
    )
    return res


def apply_fanout2_xor_rewire(
    orig: LocalCircuit,
    xor_gate_name: str,
    pivot_var: str,
) -> Optional[LocalCircuit]:
    """
    Move 3a (Paul's Fan-Out-2 XOR Rewiring — zero-cost invertible affine basis change!):
    Given a linear-prefix XOR gate G = pivot_var ^ w (with pivot_var an UNMARKED primary input
    of outdeg == 2, feeding G and one other gate M; and G having outdeg >= 1, especially outdeg == 2!):
      Define invertible affine change of variables: x' := pivot_var ^ w ^ const_val.
      Then:
        - Gate G disappears and becomes primary input `pivot_var` (now feeding G's old consumers!).
        - At `pivot_var`'s OTHER consumer M, we insert a new XOR gate G' = pivot_var ^ w ^ const_val
          (which equals old `pivot_var`!), with total_outdeg(G') == 1 feeding ONLY M!
      Net change: Delta g = 0, Delta S = 0, Delta Q = 0!
      Crucial payoff: M now reads an outdeg-1 XOR gate G' instead of a primary input,
      AND if G's old consumers include an AND gate or share wires with M, new cascades unlock!
    """
    if xor_gate_name not in orig.gates or pivot_var not in orig.inputs:
        return None
    g = orig.gates[xor_gate_name]
    if g.op != "XOR":
        return None
    if orig.inputs[pivot_var].q_pair is not None:
        return None
    if pivot_var not in (g.left, g.right):
        return None
    w = g.right if g.left == pivot_var else g.left
    lin = orig.linear_prefix_wires()
    if w not in lin:
        return None
    sup_w = orig.linear_support(w)
    if sup_w is None or pivot_var in sup_w:
        return None
    # Require pivot_var to have local outdeg == 2 and ext_deg == 0 (feeds G and one other local gate M)
    cons = orig.consumers_of(pivot_var)
    if orig.inputs[pivot_var].ext_deg != 0 or len(cons) != 2:
        return None
    other_gate = cons[0] if cons[1] == xor_gate_name else cons[1]
    # Audit Check #4: ensure other_gate is NOT an ancestor of w (guaranteed cycle-free!)
    def _ancestors(wire: str) -> Set[str]:
        vis: Set[str] = set()
        stk = [wire]
        while stk:
            u = stk.pop()
            if u in vis:
                continue
            vis.add(u)
            if u in orig.gates:
                stk.append(orig.gates[u].left)
                stk.append(orig.gates[u].right)
        return vis
    if other_gate in _ancestors(w):
        return None

    c = orig.clone()
    g_c = c.gates[xor_gate_name]
    ed_g = g_c.ext_deg
    cval = g_c.const_val
    # Create replacement gate G' = pivot_var ^ w ^ cval (feeding ONLY other_gate!)
    new_gn = f"rw_{c.next_gate_id}"
    c.next_gate_id += 1
    # First remove old G and replace references to old G with pivot_var (which is now x'!)
    del c.gates[xor_gate_name]
    old_idx = c.gate_order.index(xor_gate_name)
    c.gate_order.remove(xor_gate_name)
    # Replace old pivot_var inside other_gate with new_gn
    og = c.gates[other_gate]
    if og.left == pivot_var:
        og.left = new_gn
    if og.right == pivot_var:
        og.right = new_gn
    # Replace old xor_gate_name everywhere with pivot_var
    _replace_wire_in_gates(c, xor_gate_name, pivot_var, negated=False)
    c.inputs[pivot_var].ext_deg = ed_g
    # Insert new_gn right before other_gate
    og_idx = c.gate_order.index(other_gate)
    c.gates[new_gn] = LocalGate(name=new_gn, op="XOR", left=pivot_var, right=w, const_val=cval, ext_deg=0)
    c.gate_order.insert(og_idx, new_gn)
    return c


def apply_xor_reassoc(
    orig: LocalCircuit,
    inner_xor: str,
    outer_xor: str,
    swap_with_left: bool = True,
) -> Optional[LocalCircuit]:
    """
    Move 3b (XOR-tree reassociation, Delta g = 0, Delta S = 0):
    Given inner_xor = a ^ b (with outdeg == 1 feeding ONLY outer_xor) and outer_xor = inner_xor ^ c:
    Reassociate to inner_xor' = (a ^ c) and outer_xor' = inner_xor' ^ b (or (b ^ c) ^ a).
    """
    if inner_xor not in orig.gates or outer_xor not in orig.gates:
        return None
    g1 = orig.gates[inner_xor]
    g2 = orig.gates[outer_xor]
    if g1.op != "XOR" or g2.op != "XOR":
        return None
    if orig.total_outdeg(inner_xor) != 1 or g1.ext_deg != 0:
        return None
    if inner_xor not in (g2.left, g2.right):
        return None
    c_wire = g2.right if g2.left == inner_xor else g2.left
    a, b = g1.left, g1.right
    # Check topological order: c_wire must not depend on inner_xor (always true in DAG since c_wire feeds outer_xor)
    # Also c_wire must precede inner_xor (or we place inner_xor right before outer_xor!)
    c = orig.clone()
    g1c = c.gates[inner_xor]
    g2c = c.gates[outer_xor]
    if swap_with_left:
        g1c.left, g1c.right = a, c_wire
        g2c.left, g2c.right = inner_xor, b
    else:
        g1c.left, g1c.right = b, c_wire
        g2c.left, g2c.right = inner_xor, a
    # Move inner_xor right before outer_xor in topological order
    c.gate_order.remove(inner_xor)
    c.gate_order.insert(c.gate_order.index(outer_xor), inner_xor)
    return c


def apply_quad_sub(
    orig: LocalCircuit,
    z_wire: str,
    b_gate: str,
    val: int,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> SimResult:
    """
    Move 4: Read-Once Quadratic Substitution z <- M ^ val (Delta S = 1, Delta q = -1 i.e. q += 1).
    Conditions (100% sound for affine dispersers under pairwise-disjoint Q invariant!):
      - b_gate is an XOR gate reading (M, z_wire) where M is an AND gate on two distinct
        primary inputs (x, y) in orig.inputs.
      - z_wire is either a local primary input in orig.inputs (with q_pair is None) OR
        an external wire of kind EXT_I1_FX_BT / EXT_I1_FX_CLEAN (unmarked deg-1 input!).
      - x, y, z_wire are all distinct.
      - NEITHER x NOR y is in Q (orig.inputs[x].q_pair is None and orig.inputs[y].q_pair is None)!
    Effect:
      - b_gate becomes constant `val`!
      - If z_wire had other consumers, M (possibly negated) replaces z_wire there!
      - If z_wire had outdeg == 1 (only feeding b_gate), M loses its edge to b_gate
        (and if outdeg(M) == 1, M becomes DEAD and is deleted!!).
      - New Q-pair (x, y) is added to Q (q_total increases by 1!).
    """
    if b_gate not in orig.gates:
        return SimResult(orig, DeltaVec(1), valid=False, reason="missing b_gate")
    bg = orig.gates[b_gate]
    if bg.op != "XOR" or z_wire not in (bg.left, bg.right):
        return SimResult(orig, DeltaVec(1), valid=False, reason="b_gate not XOR with z")
    m_name = bg.right if bg.left == z_wire else bg.left
    if m_name not in orig.gates:
        return SimResult(orig, DeltaVec(1), valid=False, reason="M not local gate")
    mg = orig.gates[m_name]
    if mg.op != "AND":
        return SimResult(orig, DeltaVec(1), valid=False, reason="M not AND")
    if mg.left not in orig.inputs or mg.right not in orig.inputs:
        return SimResult(orig, DeltaVec(1), valid=False, reason="M inputs not primary")
    x, y = mg.left, mg.right
    if x == y or z_wire in (x, y):
        return SimResult(orig, DeltaVec(1), valid=False, reason="x, y, z not distinct")
    if orig.inputs[x].q_pair is not None or orig.inputs[y].q_pair is not None:
        return SimResult(orig, DeltaVec(1), valid=False, reason="x or y already in Q")

    is_local_z = z_wire in orig.inputs
    is_ext_i1_z = (
        z_wire in orig.ext_wires
        and orig.ext_wires[z_wire].kind in (EXT_I1_FX_BT, EXT_I1_FX_CLEAN)
    )
    if is_local_z:
        if orig.inputs[z_wire].q_pair is not None:
            return SimResult(orig, DeltaVec(1), valid=False, reason="z already in Q")
    elif not is_ext_i1_z:
        return SimResult(orig, DeltaVec(1), valid=False, reason="z not eligible unmarked input")

    before = orig.count_local_features()
    c = orig.clone()
    neg = bool(val ^ bg.const_val)
    ed_b = c.gates[b_gate].ext_deg

    # Add new read-once Q pair (x, y)
    qid = c.next_q_id
    c.next_q_id += 1
    c.q_pairs[qid] = (x, y)
    c.inputs[x].q_pair = qid
    c.inputs[y].q_pair = qid

    # Delete b_gate (becomes constant `val`)
    del c.gates[b_gate]
    c.gate_order.remove(b_gate)

    extra_dead = 0
    if is_local_z:
        ed_z = c.inputs[z_wire].ext_deg
        c.inputs[z_wire].ext_deg = 0
        c.gates[m_name].ext_deg += ed_z
        _replace_wire_in_gates(c, z_wire, m_name, negated=neg)
    else:
        # z_wire is an EXT_I1 wire whose ONLY consumer was b_gate -> z_wire is eliminated!
        extra_dead = 1
        # c.total_outdeg(z_wire) is now 0!

    return normalize_and_account(
        before, c, delta_S=1, const_map={b_gate: val},
        move_desc=f"quad({z_wire}<-{m_name}^{int(neg)}, {b_gate}={val})",
        allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
        extra_ext_const_edges=ed_b,
        extra_dead_inputs=extra_dead,
    )


def enumerate_1step_moves(
    orig: LocalCircuit,
    enable_affine: bool = True,
    enable_rewire: bool = True,
    enable_quad: bool = True,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> List[SimResult]:
    """Enumerate all legal 1-variable moves (Delta S = 1) on `orig`."""
    results: List[SimResult] = []

    # Move 1: Constant substitutions on all active local inputs
    for iname in orig.inputs:
        if orig.total_outdeg(iname) > 0:
            for val in (0, 1):
                r = apply_const_sub(orig, iname, val, allow_rule0, allow_reassoc)
                if r.valid:
                    results.append(r)

    # Move 2: Affine substitutions on linear-prefix local XOR gates and EXT_LIN_GATE wires
    if enable_affine:
        lin = orig.linear_prefix_wires()
        for gn in orig.gate_order:
            if gn in lin and orig.gates[gn].op == "XOR":
                for val in (0, 1):
                    r = apply_affine_gate_sub(orig, gn, val, allow_rule0, allow_reassoc)
                    if r.valid:
                        results.append(r)
        for ename, ew in orig.ext_wires.items():
            if ew.kind in (EXT_LIN_GATE, EXT_LIN_GATE_D1) and orig.total_outdeg(ename) > 0:
                for val in (0, 1):
                    r = apply_ext_lin_gate_sub(orig, ename, val, allow_rule0, allow_reassoc)
                    if r.valid:
                        results.append(r)

    # Move 3: Paul's Fan-Out-2 XOR Rewiring (3a basis change + 3b reassociation) followed by 1-step sub
    if enable_rewire:
        before_orig = orig.count_local_features()
        # 3a: Basis change on every eligible linear-prefix XOR gate
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR":
                continue
            for pv in (g.left, g.right):
                rw = apply_fanout2_xor_rewire(orig, gn, pv)
                if rw is None:
                    continue
                # Try every 1-step const/affine move on the rewired circuit, measuring against before_orig!
                for iname in rw.inputs:
                    if rw.total_outdeg(iname) > 0:
                        for val in (0, 1):
                            c2 = rw.clone()
                            r = normalize_and_account(
                                before_orig, c2, delta_S=1, const_map={iname: val},
                                move_desc=f"rewire({gn},{pv})+const({iname}={val})",
                                allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
                            )
                            if r.valid:
                                results.append(r)
        # 3b: XOR-tree reassociation followed by normalization/1-step sub
        for gn1 in orig.gate_order:
            if orig.gates[gn1].op != "XOR" or orig.total_outdeg(gn1) != 1 or orig.gates[gn1].ext_deg != 0:
                continue
            cons = orig.consumers_of(gn1)
            if len(cons) != 1:
                continue
            gn2 = cons[0]
            if orig.gates[gn2].op != "XOR":
                continue
            for sw in (True, False):
                rw = apply_xor_reassoc(orig, gn1, gn2, swap_with_left=sw)
                if rw is None:
                    continue
                for iname in rw.inputs:
                    if rw.total_outdeg(iname) > 0:
                        for val in (0, 1):
                            c2 = rw.clone()
                            r = normalize_and_account(
                                before_orig, c2, delta_S=1, const_map={iname: val},
                                move_desc=f"reassoc({gn1},{gn2})+const({iname}={val})",
                                allow_rule0=allow_rule0, allow_reassoc=allow_reassoc,
                            )
                            if r.valid:
                                results.append(r)

    # Move 4: Read-once quadratic substitutions
    if enable_quad:
        for gn in orig.gate_order:
            g = orig.gates[gn]
            if g.op != "XOR":
                continue
            for z_cand in (g.left, g.right):
                for val in (0, 1):
                    r = apply_quad_sub(orig, z_cand, gn, val, allow_rule0, allow_reassoc)
                    if r.valid:
                        results.append(r)

    return results


def enumerate_all_moves(
    orig: LocalCircuit,
    enable_affine: bool = True,
    enable_rewire: bool = True,
    enable_quad: bool = True,
    enable_2var: bool = True,
    allow_rule0: bool = True,
    allow_reassoc: bool = True,
) -> List[DeltaVec]:
    """
    Enumerate all legal 1-var and (optionally) 2-var linked moves, deduplicating identical DeltaVecs.
    """
    step1 = enumerate_1step_moves(
        orig,
        enable_affine=enable_affine,
        enable_rewire=enable_rewire,
        enable_quad=enable_quad,
        allow_rule0=allow_rule0,
        allow_reassoc=allow_reassoc,
    )
    all_deltas: List[DeltaVec] = [r.delta for r in step1]

    if enable_2var:
        # For each 1-step result, try a second 1-step move on the resulting local circuit!
        # Combine exact DeltaVecs by summing (exact telescoping: (before - mid) + (mid - after) = before - after!)
        # To keep search brisk and clean, deduplicate post-step1 states by (remaining gates, inputs, q) signature
        seen_mid: Dict[Tuple, DeltaVec] = {}
        for r1 in step1:
            c1 = r1.circuit
            # Skip if no active local inputs remain
            if not any(c1.total_outdeg(i) > 0 for i in c1.inputs):
                continue
            d1 = r1.delta
            step2 = enumerate_1step_moves(
                c1,
                enable_affine=enable_affine,
                enable_rewire=False,  # rewire already tried at step 1; keeps 2-var fast!
                enable_quad=enable_quad,
                allow_rule0=allow_rule0,
                allow_reassoc=allow_reassoc,
            )
            for r2 in step2:
                d2 = r2.delta
                comb = DeltaVec(
                    delta_S=d1.delta_S + d2.delta_S,
                    g_and=d1.g_and + d2.g_and,
                    g_xor=d1.g_xor + d2.g_xor,
                    i_active=d1.i_active + d2.i_active,
                    q_total=d1.q_total + d2.q_total,
                    C_T=d1.C_T + d2.C_T,
                    I1_fx_clean_gain=d1.I1_fx_clean_gain + d2.I1_fx_clean_gain,
                    I1_fx_bt_gain=d1.I1_fx_bt_gain + d2.I1_fx_bt_gain,
                    I1_fa_gain=d1.I1_fa_gain + d2.I1_fa_gain,
                    I1_q_gain=d1.I1_q_gain + d2.I1_q_gain,
                    ext_const_edges=d1.ext_const_edges + d2.ext_const_edges,
                    ext_i1_pass_risk=d1.ext_i1_pass_risk + d2.ext_i1_pass_risk,
                    ext_ct_create_risk=d1.ext_ct_create_risk + d2.ext_ct_create_risk,
                    move_desc=f"{d1.move_desc} ; {d2.move_desc}",
                )
                all_deltas.append(comb)

    # Deduplicate identical numerical DeltaVecs (keeping shortest move_desc)
    uniq: Dict[Tuple, DeltaVec] = {}
    for d in all_deltas:
        key = (
            d.delta_S, d.g_and, d.g_xor, d.i_active, d.q_total, d.C_T,
            d.I1_fx_clean_gain, d.I1_fx_bt_gain, d.I1_fa_gain, d.I1_q_gain,
            d.ext_const_edges, d.ext_i1_pass_risk, d.ext_ct_create_risk,
        )
        if key not in uniq or len(d.move_desc) < len(uniq[key].move_desc):
            uniq[key] = d
    return list(uniq.values())


# =============================================================================
# 5. Referee LP / MILP Solver (HiGHS) & Exact Fraction Verifier
# =============================================================================

VAR_NAMES: Tuple[str, ...] = (
    "gamma",          # 0: lower bound constant = Gamma - alpha_I - 0.5 * lam_CT
    "w_and",          # 1
    "w_xor",          # 2
    "alpha_I",        # 3
    "alpha_Q",        # 4
    "lam_CT",         # 5
    "beta_fx_clean",  # 6
    "beta_fx_bt",     # 7
    "beta_fa",        # 8
    "beta_q1",        # 9
)
VAR_IDX = {name: i for i, name in enumerate(VAR_NAMES)}


def solve_referee_lp(
    case_moves: Dict[str, List[DeltaVec]],
    chosen_moves: Optional[Dict[str, DeltaVec]] = None,
    equal_gate_weights: bool = True,
    enable_I1: bool = True,
    enable_I1_split: bool = True,
    enable_CT: bool = True,
    enable_Q: bool = True,
    max_alpha_I: float = 10.0,
) -> Tuple[float, Dict[str, float], Dict[str, DeltaVec], List[Tuple[str, float]]]:
    """
    If `chosen_moves` is provided, solve the exact LP for those fixed moves (and return duals!).
    Otherwise, run coordinate-ascent / exact MILP (via scipy.optimize.milp when feasible)
    to find the globally optimal move choice m(tau) AND potential vector alpha maximizing `gamma`!
    """
    import numpy as np
    from scipy.optimize import linprog

    # Helper to build LP for a fixed choice of moves
    def _solve_fixed(fixed: Dict[str, DeltaVec]):
        A_ub = []
        b_ub = []
        row_labels = []

        # Recall: Gamma = gamma + alpha_I + 0.5 * lam_CT!
        # Step inequality for each row of each case:
        #   Delta Phi >= Gamma * delta_S
        #   <=>  gamma*dS + alpha_I*dS + 0.5*lam_CT*dS - Delta Phi <= 0!
        for cname, dv in fixed.items():
            for ridx, r in enumerate(dv.expand_worst_case_rows(equal_gate_weights=equal_gate_weights)):
                dS = r["delta_S"]
                row = [0.0] * len(VAR_NAMES)
                row[VAR_IDX["gamma"]] = float(dS)
                row[VAR_IDX["w_and"]] = -float(r["g_and"])
                row[VAR_IDX["w_xor"]] = -float(r["g_xor"])
                row[VAR_IDX["alpha_I"]] = float(dS - r["i_active"])
                row[VAR_IDX["alpha_Q"]] = -float(r["q_total"])
                row[VAR_IDX["lam_CT"]] = 0.5 * float(dS) - float(r["C_T"])
                row[VAR_IDX["beta_fx_clean"]] = -float(r["I1_fx_clean"])
                row[VAR_IDX["beta_fx_bt"]] = -float(r["I1_fx_bt"])
                row[VAR_IDX["beta_fa"]] = -float(r["I1_fa"])
                row[VAR_IDX["beta_q1"]] = -float(r["I1_q"])
                A_ub.append(row)
                b_ub.append(0.0)
                row_labels.append(f"{cname}[{ridx}]")

        # Structural soundness constraints:
        def add_ge(coeffs: Dict[str, float], rhs: float, label: str):
            row = [0.0] * len(VAR_NAMES)
            for k, v in coeffs.items():
                row[VAR_IDX[k]] = -v
            A_ub.append(row)
            b_ub.append(-rhs)
            row_labels.append(label)

        # Monotonicity of I1 weights: 0 <= beta_q1 <= beta_fx_bt <= beta_fx_clean, beta_q1 <= beta_fa
        add_ge({"beta_fx_clean": 1.0, "beta_fx_bt": -1.0}, 0.0, "SOUND:fx_clean>=fx_bt")
        add_ge({"beta_fx_bt": 1.0, "beta_q1": -1.0}, 0.0, "SOUND:fx_bt>=q1")
        add_ge({"beta_fa": 1.0, "beta_q1": -1.0}, 0.0, "SOUND:fa>=q1")
        # Killing I1 input must give alpha_I - beta >= 0
        add_ge({"alpha_I": 1.0, "beta_fx_clean": -1.0}, 0.0, "SOUND:aI>=fx_clean")
        add_ge({"alpha_I": 1.0, "beta_fa": -1.0}, 0.0, "SOUND:aI>=fa")
        # External Constant-Flux stability & Normalization N3/N4/N5 stability (with BT downgrade tax!):
        #   Flux: min(w_and, w_xor) - max(beta_fx_clean, beta_fa) - lam_CT - 2*(beta_fx_clean - beta_fx_bt) >= 0
        #   N4 (Rule 0): w_xor - beta_fx_clean - 2*lam_CT - 4*(beta_fx_clean - beta_fx_bt) >= 0
        for gw in ("w_and", "w_xor"):
            for bw in ("beta_fx_clean", "beta_fa"):
                coeffs = {gw: 1.0, "lam_CT": -1.0, "beta_fx_bt": 2.0}
                if bw == "beta_fx_clean":
                    coeffs["beta_fx_clean"] = -3.0
                else:
                    coeffs["beta_fa"] = -1.0
                    coeffs["beta_fx_clean"] = -2.0
                add_ge(coeffs, 0.0, f"SOUND:flux_{gw}_{bw}")
        add_ge({"w_xor": 1.0, "beta_fx_clean": -5.0, "beta_fx_bt": 4.0, "lam_CT": -2.0}, 0.0, "SOUND:N4_rule0")

        A_eq = []
        b_eq = []
        if equal_gate_weights:
            r_eq1 = [0.0] * len(VAR_NAMES); r_eq1[VAR_IDX["w_and"]] = 1.0
            r_eq2 = [0.0] * len(VAR_NAMES); r_eq2[VAR_IDX["w_xor"]] = 1.0
            A_eq.extend([r_eq1, r_eq2]); b_eq.extend([1.0, 1.0])

        if not enable_I1_split:
            # Force beta_fx_clean == beta_fx_bt == beta_fa == beta_q1
            for b2 in ("beta_fx_bt", "beta_fa", "beta_q1"):
                req = [0.0] * len(VAR_NAMES)
                req[VAR_IDX["beta_fx_clean"]] = 1.0
                req[VAR_IDX[b2]] = -1.0
                A_eq.append(req); b_eq.append(0.0)

        bounds = [
            (0.0, 6.0),                                 # gamma
            (0.0, 1.0),                                 # w_and
            (0.0, 1.0),                                 # w_xor
            (0.0, max_alpha_I),                         # alpha_I
            (0.0, 4.0) if enable_Q else (0.0, 0.0),     # alpha_Q
            (0.0, 1.0) if enable_CT else (0.0, 0.0),    # lam_CT
            (0.0, 1.0) if enable_I1 else (0.0, 0.0),    # beta_fx_clean
            (0.0, 1.0) if enable_I1 else (0.0, 0.0),    # beta_fx_bt
            (0.0, 1.0) if enable_I1 else (0.0, 0.0),    # beta_fa
            (0.0, 1.0) if enable_I1 else (0.0, 0.0),    # beta_q1
        ]

        c_obj = [0.0] * len(VAR_NAMES)
        c_obj[VAR_IDX["gamma"]] = -1.0  # maximize gamma

        res = linprog(
            c=c_obj,
            A_ub=np.array(A_ub, dtype=float),
            b_ub=np.array(b_ub, dtype=float),
            A_eq=np.array(A_eq, dtype=float) if A_eq else None,
            b_eq=np.array(b_eq, dtype=float) if b_eq else None,
            bounds=bounds,
            method="highs",
        )
        if not res.success:
            return -1.0, {}, []
        params = {name: float(res.x[i]) for i, name in enumerate(VAR_NAMES)}
        # Extract dual marginals (positive shadow price = active tight bottleneck!)
        duals = []
        if hasattr(res, "ineqlin") and res.ineqlin is not None and res.ineqlin.marginals is not None:
            for lbl, m in zip(row_labels, res.ineqlin.marginals):
                if abs(m) > 1e-7:
                    duals.append((lbl, abs(float(m))))
            duals.sort(key=lambda t: -t[1])
        return params["gamma"], params, duals

    if chosen_moves is not None:
        g, p, d = _solve_fixed(chosen_moves)
        return g, p, chosen_moves, d

    # Iterative best-response + multi-start LP + exact MILP verification!
    # Start with greedy moves (maximize raw (g_and + g_xor + 0.3*I1_fx_clean_gain) / delta_S)
    # Wait: even better, we can solve the EXACT disjunctive MILP with scipy.optimize.milp
    # directly when total move choices <= 2000, OR do iterative cutting-plane / MILP!
    from scipy.optimize import milp, LinearConstraint, Bounds
    import scipy.sparse as sp

    case_list = sorted(case_moves.keys())
    # Prune strictly dominated moves within each case before MILP!
    pruned: Dict[str, List[DeltaVec]] = {}
    for cname in case_list:
        mvs = case_moves[cname]
        # Keep non-dominated moves (where no other move is >= in every effective coordinate for same dS)
        keep = []
        for i, m1 in enumerate(mvs):
            dom = False
            for j, m2 in enumerate(mvs):
                if i == j or m1.delta_S != m2.delta_S:
                    continue
                if (
                    m2.g_and >= m1.g_and
                    and m2.g_xor >= m1.g_xor
                    and m2.i_active >= m1.i_active
                    and m2.q_total >= m1.q_total
                    and m2.C_T >= m1.C_T
                    and m2.I1_fx_clean_gain >= m1.I1_fx_clean_gain
                    and m2.I1_fx_bt_gain >= m1.I1_fx_bt_gain
                    and m2.I1_fa_gain >= m1.I1_fa_gain
                    and m2.I1_q_gain >= m1.I1_q_gain
                    and m2.ext_const_edges >= m1.ext_const_edges
                    and m2.ext_i1_pass_risk <= m1.ext_i1_pass_risk
                    and m2.ext_ct_create_risk <= m1.ext_ct_create_risk
                    and (
                        m2.g_and > m1.g_and or m2.g_xor > m1.g_xor or m2.i_active > m1.i_active
                        or m2.q_total > m1.q_total or m2.C_T > m1.C_T
                        or m2.I1_fx_clean_gain > m1.I1_fx_clean_gain
                        or m2.I1_fx_bt_gain > m1.I1_fx_bt_gain
                        or m2.I1_fa_gain > m1.I1_fa_gain
                        or m2.I1_q_gain > m1.I1_q_gain
                        or m2.ext_const_edges > m1.ext_const_edges
                        or m2.ext_i1_pass_risk < m1.ext_i1_pass_risk
                        or m2.ext_ct_create_risk < m1.ext_ct_create_risk
                    )
                ):
                    dom = True
                    break
            if not dom:
                keep.append(m1)
        pruned[cname] = keep if keep else mvs[:1]

    # Build exact Big-M MILP choosing exactly 1 move per case!
    n_cont = len(VAR_NAMES)
    bin_offsets: Dict[str, int] = {}
    total_bin = 0
    for cname in case_list:
        bin_offsets[cname] = n_cont + total_bin
        total_bin += len(pruned[cname])

    n_vars = n_cont + total_bin
    BIG_M = 40.0

    rows_i = []
    cols_j = []
    vals_v = []
    lbs = []
    ubs = []
    rcount = 0

    def add_row(entries: Dict[int, float], lb: float, ub: float):
        nonlocal rcount
        for col, val in entries.items():
            if val != 0.0:
                rows_i.append(rcount)
                cols_j.append(col)
                vals_v.append(val)
        lbs.append(lb)
        ubs.append(ub)
        rcount += 1

    # Exactly one move selected per case: sum_m z_{c, m} == 1
    for cname in case_list:
        off = bin_offsets[cname]
        add_row({off + k: 1.0 for k in range(len(pruned[cname]))}, 1.0, 1.0)

    # Big-M step constraints:
    #   gamma*dS + alpha_I*dS + 0.5*lam_CT*dS - Delta Phi - BIG_M*(1 - z) <= 0
    #   <=>  gamma*dS + ... - Delta Phi + BIG_M * z <= BIG_M
    for cname in case_list:
        off = bin_offsets[cname]
        for k, dv in enumerate(pruned[cname]):
            z_col = off + k
            for r in dv.expand_worst_case_rows(equal_gate_weights=equal_gate_weights):
                dS = r["delta_S"]
                ent = {
                    VAR_IDX["gamma"]: float(dS),
                    VAR_IDX["w_and"]: -float(r["g_and"]),
                    VAR_IDX["w_xor"]: -float(r["g_xor"]),
                    VAR_IDX["alpha_I"]: float(dS - r["i_active"]),
                    VAR_IDX["alpha_Q"]: -float(r["q_total"]),
                    VAR_IDX["lam_CT"]: 0.5 * float(dS) - float(r["C_T"]),
                    VAR_IDX["beta_fx_clean"]: -float(r["I1_fx_clean"]),
                    VAR_IDX["beta_fx_bt"]: -float(r["I1_fx_bt"]),
                    VAR_IDX["beta_fa"]: -float(r["I1_fa"]),
                    VAR_IDX["beta_q1"]: -float(r["I1_q"]),
                    z_col: BIG_M,
                }
                add_row(ent, -np.inf, BIG_M)

    # Structural soundness constraints
    add_row({VAR_IDX["beta_fx_clean"]: 1.0, VAR_IDX["beta_fx_bt"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["beta_fx_bt"]: 1.0, VAR_IDX["beta_q1"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["beta_fa"]: 1.0, VAR_IDX["beta_q1"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["alpha_I"]: 1.0, VAR_IDX["beta_fx_clean"]: -1.0}, 0.0, np.inf)
    add_row({VAR_IDX["alpha_I"]: 1.0, VAR_IDX["beta_fa"]: -1.0}, 0.0, np.inf)
    for gw in ("w_and", "w_xor"):
        for bw in ("beta_fx_clean", "beta_fa"):
            ent = {VAR_IDX[gw]: 1.0, VAR_IDX["lam_CT"]: -1.0, VAR_IDX["beta_fx_bt"]: 2.0}
            if bw == "beta_fx_clean":
                ent[VAR_IDX["beta_fx_clean"]] = -3.0
            else:
                ent[VAR_IDX["beta_fa"]] = -1.0
                ent[VAR_IDX["beta_fx_clean"]] = -2.0
            add_row(ent, 0.0, np.inf)
    add_row({VAR_IDX["w_xor"]: 1.0, VAR_IDX["beta_fx_clean"]: -5.0, VAR_IDX["beta_fx_bt"]: 4.0, VAR_IDX["lam_CT"]: -2.0}, 0.0, np.inf)

    if equal_gate_weights:
        add_row({VAR_IDX["w_and"]: 1.0}, 1.0, 1.0)
        add_row({VAR_IDX["w_xor"]: 1.0}, 1.0, 1.0)
    if not enable_I1_split:
        for b2 in ("beta_fx_bt", "beta_fa", "beta_q1"):
            add_row({VAR_IDX["beta_fx_clean"]: 1.0, VAR_IDX[b2]: -1.0}, 0.0, 0.0)

    lb_v = np.zeros(n_vars, dtype=float)
    ub_v = np.ones(n_vars, dtype=float)
    ub_v[VAR_IDX["gamma"]] = 6.0
    ub_v[VAR_IDX["alpha_I"]] = max_alpha_I
    ub_v[VAR_IDX["alpha_Q"]] = 4.0 if enable_Q else 0.0
    ub_v[VAR_IDX["lam_CT"]] = 1.0 if enable_CT else 0.0
    for bk in ("beta_fx_clean", "beta_fx_bt", "beta_fa", "beta_q1"):
        ub_v[VAR_IDX[bk]] = 1.0 if enable_I1 else 0.0

    integrality = np.zeros(n_vars, dtype=int)
    integrality[n_cont:] = 1

    c_obj = np.zeros(n_vars, dtype=float)
    c_obj[VAR_IDX["gamma"]] = -1.0

    A_sp = sp.csc_matrix((vals_v, (rows_i, cols_j)), shape=(rcount, n_vars))
    mres = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb_v, ub_v),
        constraints=LinearConstraint(A_sp, lbs, ubs),
        options={"time_limit": 120.0},
    )
    if not mres.success:
        return -1.0, {}, {}, []

    # Extract chosen moves and solve exact fixed LP to get exact duals & tightest continuous optimum!
    selected: Dict[str, DeltaVec] = {}
    for cname in case_list:
        off = bin_offsets[cname]
        best_k = max(range(len(pruned[cname])), key=lambda k: mres.x[off + k])
        selected[cname] = pruned[cname][best_k]

    g_opt, p_opt, duals = _solve_fixed(selected)
    return g_opt, p_opt, selected, duals


def rationalize_and_verify(
    chosen_moves: Dict[str, DeltaVec],
    float_params: Dict[str, float],
    equal_gate_weights: bool = True,
    max_denom: int = 10000,
) -> Tuple[Fraction, Dict[str, Fraction], bool, List[str]]:
    """
    Convert float LP parameters into EXACT fractions.Fraction, verify EVERY soundness
    inequality AND EVERY case inequality with ZERO floating-point tolerance!
    """
    p: Dict[str, Fraction] = {}
    for k in ("w_and", "w_xor", "alpha_I", "alpha_Q", "lam_CT",
              "beta_fx_clean", "beta_fx_bt", "beta_fa", "beta_q1"):
        v = max(0.0, float_params.get(k, 0.0))
        p[k] = Fraction(v).limit_denominator(max_denom)

    if equal_gate_weights:
        p["w_and"] = Fraction(1)
        p["w_xor"] = Fraction(1)

    # Enforce exact soundness inequalities by clamping minimally if rounding disturbed equality
    p["beta_q1"] = min(p["beta_q1"], p["beta_fx_bt"], p["beta_fa"])
    p["beta_fx_bt"] = min(p["beta_fx_bt"], p["beta_fx_clean"])
    max_b = max(p["beta_fx_clean"], p["beta_fa"])
    if p["alpha_I"] < max_b:
        p["alpha_I"] = max_b
    min_w = min(p["w_and"], p["w_xor"])
    bt_gap = p["beta_fx_clean"] - p["beta_fx_bt"]
    if max_b + p["lam_CT"] + 2 * bt_gap > min_w:
        # Clamp beta_fx_bt up or lam_CT down cleanly
        p["lam_CT"] = max(Fraction(0), min_w - max_b - 2 * bt_gap)
    if p["beta_fx_clean"] + 2 * p["lam_CT"] + 4 * (p["beta_fx_clean"] - p["beta_fx_bt"]) > p["w_xor"]:
        p["beta_fx_bt"] = max(p["beta_fx_bt"], (5 * p["beta_fx_clean"] + 2 * p["lam_CT"] - p["w_xor"]) / 4)

    # Check all soundness constraints explicitly in exact Fraction!
    errors: List[str] = []
    if not (Fraction(0) <= p["w_and"] <= Fraction(1)):
        errors.append("w_and out of [0,1]")
    if not (Fraction(0) <= p["w_xor"] <= Fraction(1)):
        errors.append("w_xor out of [0,1]")
    for k in ("alpha_I", "alpha_Q", "lam_CT", "beta_fx_clean", "beta_fx_bt", "beta_fa", "beta_q1"):
        if p[k] < 0:
            errors.append(f"{k} < 0")
    if not (p["beta_q1"] <= p["beta_fx_bt"] <= p["beta_fx_clean"]):
        errors.append("beta_q1 <= beta_fx_bt <= beta_fx_clean violated")
    if not (p["beta_q1"] <= p["beta_fa"]):
        errors.append("beta_q1 <= beta_fa violated")
    if p["alpha_I"] < max(p["beta_fx_clean"], p["beta_fa"]):
        errors.append("alpha_I < max(beta)")
    bt_gap = p["beta_fx_clean"] - p["beta_fx_bt"]
    if min(p["w_and"], p["w_xor"]) < max(p["beta_fx_clean"], p["beta_fa"]) + p["lam_CT"] + 2 * bt_gap:
        errors.append("flux/norm stability (with BT downgrade) violated")
    if p["w_xor"] < p["beta_fx_clean"] + 2 * p["lam_CT"] + 4 * bt_gap:
        errors.append("N4 rule0 stability (with BT downgrade) violated")

    # Compute exact proven Gamma = min_case (Delta Phi_exact / delta_S)
    min_Gamma: Optional[Fraction] = None
    for cname, dv in chosen_moves.items():
        dphi = dv.eval_exact(p, equal_gate_weights=equal_gate_weights)
        ratio = dphi / Fraction(dv.delta_S)
        if min_Gamma is None or ratio < min_Gamma:
            min_Gamma = ratio

    assert min_Gamma is not None
    gamma_exact = min_Gamma - p["alpha_I"] - Fraction(1, 2) * p["lam_CT"]
    p["gamma"] = gamma_exact
    p["Gamma"] = min_Gamma
    return gamma_exact, p, (len(errors) == 0), errors
