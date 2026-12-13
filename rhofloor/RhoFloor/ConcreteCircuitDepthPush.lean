module

public import RhoFloor.ConcreteCircuitPush
public import RhoFloor.MAJ3SpectralPush

/-!
# Unconditional `Cslib` Boolean Circuit Breakthroughs on Concrete Bitcoin `secp256k1`: Breaking the `400`-Gate Barrier (`401 ≤ C.size`), Curve-Membership Depth `≥ 9`, Markov Inversion Complexity `≥ 8`, and `265 ≤ C.size`

This module proves three unconditional, non-generic lower-bound breakthroughs directly on
unrestricted `Cslib.Circuits.Circuit Boolean.signature` (`BoolCircuit`, arbitrary-depth De Morgan
fan-in-2 `{AND, OR, NOT, const}` circuits) for Bitcoin's concrete `secp256k1` elliptic curve:

1. **Part 1 — Breaking the `400`-Gate Barrier on Exact `secp256k1` ECDLP (`401 ≤ C.size`):**
   * Partitions `internalDepthGeTwoGates C` (`D₂`) into pure depth-`≥ 2` gates `D₂P` (`p` gates,
     reading `0` coordinate input wires) and mixed depth-`≥ 2` gates `D₂M := D₂ \ D₂P` (`m` gates,
     reading `1` gate wire and `1` coordinate input wire `a ≥ 1`, hence binary `.and` or `.or`).
   * Extracts exact `(T, F, F)` and `(F, T, T)` affine triple-coverage witnesses directly from
     `ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const` via a zero-table
     bit-`0`-masked circuit extension trick (zero duplicated doubling chains).
   * Proves the **Pure-Child Prohibition & Mixed-Op Forcing Theorems**
     (`secp256k1_exact_output_unary_or_id_child_pure`, `secp256k1_exact_output_mixed_op_forced`,
     `secp256k1_exact_output_no_double_mixed`): every `.not`/identity output child must lie in `D₂P`,
     every binary output has at least one child in `D₂P`, and any mixed child of an `.and` (resp.
     `.or`) output must have op `.or` (resp. `.and`).
   * Proves both the pure/mixed pigeonhole **`256 ≤ p * (p + m + 1)`**
     (`secp256k1_exact_pure_mixed_pigeonhole`) and its sharpened unary-output-isolated refinement
     **`∃ s₁ p', s₁ + p' = p ∧ 256 ≤ s₁ + (p' * p' - p') + p' * m`**
     (`secp256k1_exact_pure_mixed_pigeonhole_sharp`), forcing **`33 ≤ 2 * p + m`**
     (`secp256k1_exact_two_pure_add_mixed_ge_33`, strengthening `32 ≤ 2 * p + m`).
   * Combines with `ConcreteCircuitPush.secp256k1_exact_layer_input_capacity` to prove
     **`801 + (internalDepthOneUnaryGates C).card ≤ 2 * C.size`** and **`401 ≤ C.size`** (and
     `400 ≤ C.size`), strictly beating `ConcreteCircuitPush`'s `392` by `+9` gates unconditionally.

2. **Part 2 — Unconditional Depth `≥ 9` on Concrete `secp256k1` Curve Membership (`isValidSecpXBool`)
   & Depth `≥ k + 1` on `2^k`-Point `secp256k1` Summation:**
   * Proves the general **Zero-`.not` Full-Binary-Tree Depth Theorem**
     (`cslib_depth_ge_log_add_one_of_full_support_nonmonotone`): any `BoolCircuit (2 ^ k) 1`
     computing a non-monotone Boolean function depending on all `2 ^ k` inputs requires
     `k + 1 ≤ C.outputDepths 0` and `k + 1 ≤ C.depth`.
   * Instantiates on `MAJ3SpectralPush.isValidSecpXBool` (`k = 8`, `2^8 = 256`) using the bitwise
     monotone pair `1 ≤ 5` (`valid 1`, `invalid 5`) and all-256-bit essential support to prove
     **`9 ≤ C.outputDepths 0`** and **`9 ≤ C.depth`** (`secp256k1_isValidSecpX_circuit_depth_ge_9`).
   * Instantiates on `2^k`-point `secp256k1` summation (`{0, G}` and compressed `257`-bit tuples via
     `simplifyProgram_wireDepths_le`) to prove **`k + 1 ≤ C.depth`**
     (`secp256k1_iterAdd_pow2_depth_ge_k_add_one`).

3. **Part 3 — Unconditional `257 ≤ binaryGateCount C`, Markov Inversion Complexity
   `8 ≤ notGateCount C`, and `265 ≤ C.size` on `isValidSecpXBool` (`BoolCircuit 256 1`):**
   * Proves the connected fan-in-2 spanning bound `(C.program.wireSupport (C.outputs 0)).card ≤ 1 +
     binaryGateCount C` (`circuit_binary_gates_ge_support_sub_one`).
   * Proves a general bipolar-frontier potential (`Φ₂`) lower bound `nonunate_all_binaryGateCount_ge`:
     every `BoolCircuit m 1` (`m ≥ 2`) computing a function that is non-unate in ALL `m` coordinates
     satisfies **`m + 1 ≤ binaryGateCount C`**.
   * Proves **Markov's 1957 Inversion Complexity Theorem** directly on `Cslib` `BoolCircuit`
     (`markov_drops_le_two_pow_notGateCount`): along any monotone chain `xs`,
     `countDrops f xs + 1 ≤ 2 ^ (notGateCount C)`.
   * Kernel-verifies (using fast `p ≡ 3 (mod 4)` quadratic non-residue certificates `w² ≡ -(x³ + 7)`
     with zero `powModFuel` calls) BOTH that `isValidSecpXBool` is non-unate in all `256` bits AND
     a `256`-vertex monotone chain with **`128`** `true → false` drops (the universal maximum for
     any 256-bit Boolean function!), proving **`257 ≤ binaryGateCount C`**, **`8 ≤ notGateCount C`**,
     and **`265 ≤ C.size`** unconditionally!
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.ConcreteCircuitDepthPush

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge
open RhoFloor.CircuitFloor2
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitPush
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush

/-! ## Part 1: Breaking the `400`-Gate Barrier on Exact `secp256k1` ECDLP (`401 ≤ C.size`) -/

/-- Mixed internal depth-`≥ 2` gates: non-output gates of depth `≥ 2` that read at least one
X/Y coordinate input bit (`1 ≤ a.val`). -/
def internalDepthGeTwoMixedGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  internalDepthGeTwoGates C \ internalDepthGeTwoPureGates C

/-- Predicate stating that internal gate `v` agrees (positively or negatively) with output bit `j`
on all uniquely-recovered scalars `k ∈ [2^256 - n, n)`. -/
def isUnaryOrIdOutput (C : BoolCircuit 513 256) (v : Fin C.size) (j : Fin 256) : Prop :=
  (∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
    C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v =
      k.testBit j.val) ∨
  (∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
    C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v =
      !(k.testBit j.val))

/-! ### 1a. Program Helpers & Zero-Duplication Affine Triple-Coverage Extraction -/

private theorem exists_gate_wire_of_depth_ge_two_cdp {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (v : Fin s) (hd : 2 ≤ P.depths v) :
    ∃ (idx : Fin (σ.Arity (P.lines v).op)) (w : Fin s),
      (P.lines v).wires idx = Wire.gate w := by
  induction P with
  | empty => exact Fin.elim0 v
  | @gate g P line ih =>
      cases v using Fin.lastCases with
      | last =>
          rw [Program.depths_gate_last] at hd
          have hex : ∃ (idx : Fin (σ.Arity line.op)) (w : Fin g), line.wires idx = Wire.gate w := by
            by_contra hnone
            have hall0 : ∀ idx : Fin (σ.Arity line.op), P.wireDepths (line.wires idx) ≤ 0 := by
              intro idx
              cases hw : line.wires idx with
              | input a => simp [Program.wireDepths]
              | gate w => exact absurd ⟨idx, w, hw⟩ hnone
            have hle1 : line.depth P.wireDepths ≤ 0 + 1 :=
              (Line.depth_le_add_one_iff line P.wireDepths (d := 0)).mpr hall0
            omega
          rcases hex with ⟨idx, w, hw⟩
          have hcur : ∃ idx' : Fin (σ.Arity ((P.gate line).lines (Fin.last g)).op),
              ((P.gate line).lines (Fin.last g)).wires idx' = Wire.gate w.castSucc := by
            rw [Program.lines_gate_last]
            exact ⟨idx, by simp [hw, Wire.Renaming.castSucc]⟩
          rcases hcur with ⟨idx', h'⟩
          exact ⟨idx', w.castSucc, h'⟩
      | cast v' =>
          rw [Program.depths_gate_castSucc] at hd
          obtain ⟨idx, w, hw⟩ := ih v' hd
          have hcur : ∃ idx' : Fin (σ.Arity ((P.gate line).lines v'.castSucc).op),
              ((P.gate line).lines v'.castSucc).wires idx' = Wire.gate w.castSucc := by
            rw [Program.lines_gate_castSucc]
            exact ⟨idx, by simp [hw, Wire.Renaming.castSucc]⟩
          rcases hcur with ⟨idx', h'⟩
          exact ⟨idx', w.castSucc, h'⟩

private def liftWire {m g g' : ℕ} (h : g ≤ g') : Wire m g → Wire m g'
  | .input a => .input a
  | .gate u => .gate ⟨u.val, lt_of_lt_of_le u.isLt h⟩

private theorem liftWire_rfl {m g : ℕ} (w : Wire m g) :
    liftWire (le_refl g) w = w := by
  cases w <;> rfl

private theorem liftWire_castSucc {m g g' : ℕ} (h : g ≤ g') (w : Wire m g) :
    (liftWire h w).castSucc = liftWire (Nat.le_succ_of_le h) w := by
  cases w <;> rfl

private def maskBit0Program (C : BoolCircuit 513 256) :
    ∀ (k : ℕ), k ≤ 256 → Program Boolean.signature 513 (C.size + k)
  | 0, _ => C.program
  | k + 1, hk =>
      let prev := maskBit0Program C k (by omega)
      let w : Wire 513 (C.size + k) := liftWire (Nat.le_add_right C.size k) (C.outputs ⟨k, hk⟩)
      prev.gate ⟨.and, fun idx => if idx.val = 0 then w else .input ⟨0, by decide⟩⟩

private theorem maskBit0Program_trace_lift (C : BoolCircuit 513 256) :
    ∀ (k : ℕ) (hk : k ≤ 256) (inp : Fin 513 → Bool) (w : Wire 513 C.size),
      (maskBit0Program C k hk).trace Boolean.interpretation inp
          (liftWire (Nat.le_add_right C.size k) w) =
        C.program.trace Boolean.interpretation inp w
  | 0, _, inp, w => by
      simp only [maskBit0Program, liftWire_rfl]
  | k + 1, hk, inp, w => by
      rw [← liftWire_castSucc (Nat.le_add_right C.size k) w]
      simp only [maskBit0Program, Program.trace_gate_castSucc]
      exact maskBit0Program_trace_lift C k (by omega) inp w

private theorem maskBit0Program_eval_masked (C : BoolCircuit 513 256) :
    ∀ (k : ℕ) (hk : k ≤ 256) (inp : Fin 513 → Bool) (j : ℕ) (hj : j < k),
      (maskBit0Program C k hk).eval Boolean.interpretation inp ⟨C.size + j, by omega⟩ =
        (evalBool C inp ⟨j, by omega⟩ && inp ⟨0, by decide⟩)
  | 0, _, _, _, hj => by omega
  | k + 1, hk, inp, j, hj => by
      by_cases hjk : j = k
      · subst hjk
        have hlast : (⟨C.size + j, by omega⟩ : Fin (C.size + j + 1)) = Fin.last (C.size + j) :=
          Fin.ext rfl
        rw [hlast]
        simp only [maskBit0Program, Program.eval_gate_last, Line.eval, Boolean.interpretation,
          Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Wire.elim_input]
        have htr := maskBit0Program_trace_lift C j (by omega) inp (C.outputs ⟨j, hk⟩)
        unfold Program.trace at htr
        rw [htr]
        rfl
      · have hjlt : j < k := by omega
        have hcast : (⟨C.size + j, by omega⟩ : Fin (C.size + k + 1)) =
            (⟨C.size + j, by omega⟩ : Fin (C.size + k)).castSucc := Fin.ext rfl
        rw [hcast]
        simp only [maskBit0Program, Program.eval_gate_castSucc]
        exact maskBit0Program_eval_masked C k (by omega) inp j hjlt

private def maskBit0Circuit (C : BoolCircuit 513 256) : BoolCircuit 513 256 where
  size := C.size + 256
  program := maskBit0Program C 256 le_rfl
  outputs := fun j => Wire.gate ⟨C.size + j.val, by omega⟩

private theorem maskBit0Circuit_eval (C : BoolCircuit 513 256) (inp : Fin 513 → Bool)
    (j : Fin 256) :
    evalBool (maskBit0Circuit C) inp j = (evalBool C inp j && inp ⟨0, by decide⟩) := by
  unfold evalBool Circuit.eval maskBit0Circuit
  simp only [Function.comp_apply, Program.trace_gateWire, Program.gateFunction_apply]
  exact maskBit0Program_eval_masked C 256 le_rfl inp j.val j.isLt

private theorem encodeSecpPoint_bit0_true_cdp {x : ZMod n} (hx : x ≠ 0) :
    encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true := by
  have hne : x • gen ≠ 0 := by
    intro h0
    have h0' : x • gen = (0 : ZMod n) • gen := by simpa using h0
    exact hx (smul_gen_bijective.1 h0')
  have hval_ne : (x • gen).1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  unfold encodeSecpPoint encodeAffinePoint
  cases hpt : (x • gen).1 with
  | zero => exact absurd hpt hval_ne
  | some ax ay hns => rfl

private theorem encodeSecpPoint_zero_eq_false (a : Fin 513) :
    encodeSecpPoint ((0 : ZMod n) • gen) a = false := by
  have h0 : ((0 : ZMod n) • gen).1 = 0 := by
    change (0 : Secp256k1.Subgroup).1 = 0
    rfl
  unfold encodeSecpPoint encodeAffinePoint
  rw [h0]

private theorem maskBit0Circuit_exact {C : BoolCircuit 513 256} (hC : SolvesSecpExact C) :
    SolvesSecpExact (maskBit0Circuit C) := by
  intro x
  unfold solvesSecpAt
  by_cases hx : x = 0
  · subst hx
    have hall : evalBool (maskBit0Circuit C) (encodeSecpPoint ((0 : ZMod n) • gen)) =
        fun _ => false := by
      funext j
      rw [maskBit0Circuit_eval, encodeSecpPoint_zero_eq_false, Bool.and_false]
    rw [hall]
    have hdec0 : decodeNat (fun _ : Fin 256 => false) = 0 := by
      unfold decodeNat; simp
    rw [hdec0]; simp
  · have haff : encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true :=
      encodeSecpPoint_bit0_true_cdp hx
    have heq : evalBool (maskBit0Circuit C) (encodeSecpPoint (x • gen)) =
        evalBool C (encodeSecpPoint (x • gen)) := by
      funext j
      rw [maskBit0Circuit_eval, haff, Bool.and_true]
    rw [heq]
    exact hC x

private theorem exists_exact_bit_true_single_false_aff {C : BoolCircuit 513 256}
    (hC : SolvesSecpExact C) (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = true ∧
      encodeSecpPoint (x • gen) a = false := by
  obtain ⟨x, hout, hin⟩ :=
    exact_output_coord_all_four_patterns (maskBit0Circuit_exact hC) j a ha true false
  rw [maskBit0Circuit_eval, Bool.and_eq_true] at hout
  exact ⟨x, hout.2, hout.1, hin⟩

private theorem exists_exact_bit_false_single_true_aff {C : BoolCircuit 513 256}
    (hC : SolvesSecpExact C) (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = false ∧
      encodeSecpPoint (x • gen) a = true := by
  obtain ⟨x, hout, hin⟩ := exact_output_coord_all_four_patterns hC j a ha false true
  have hxne : x ≠ 0 := by
    intro hx0; subst hx0
    rw [encodeSecpPoint_zero_eq_false] at hin
    exact Bool.noConfusion hin
  exact ⟨x, encodeSecpPoint_bit0_true_cdp hxne, hout, hin⟩

private theorem depth_binary_inputs_eq_one {m s : ℕ} (P : Program Boolean.signature m s)
    (op : Boolean.Op) (a b : Fin m) :
    let line : Line Boolean.signature m s :=
      ⟨op, fun idx => if idx.val = 0 then .input a else .input b⟩
    line.depth P.wireDepths = 1 := by
  intro line
  have hpos : 0 < line.depth P.wireDepths := Line.depth_pos line P.wireDepths
  have hle1 : line.depth P.wireDepths ≤ 0 + 1 := by
    rw [Line.depth_le_add_one_iff]
    intro idx
    change P.wireDepths (if idx.val = 0 then .input a else .input b) ≤ 0
    split_ifs <;> simp [Program.wireDepths]
  omega

/-- Extract `(bit j = false, bit a = true, bit b = true)` directly from
`ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const` without duplicating any
concrete witness tables. -/
private theorem exists_exact_bit_false_pair_true_aff {C : BoolCircuit 513 256}
    (hC : SolvesSecpExact C) (j : Fin 256) (a b : Fin 513) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = false ∧
      encodeSecpPoint (x • gen) a = true ∧
      encodeSecpPoint (x • gen) b = true := by
  by_contra hnone
  push Not at hnone
  let C₀ := maskBit0Circuit C
  have hC₀ : SolvesSecpExact C₀ := maskBit0Circuit_exact hC
  let l₁ : Line Boolean.signature 513 C₀.size :=
    ⟨.and, fun idx => if idx.val = 0 then .input a else .input b⟩
  let P₁ : Program Boolean.signature 513 (C₀.size + 1) := C₀.program.gate l₁
  let l₂ : Line Boolean.signature 513 (C₀.size + 1) :=
    ⟨.or, fun idx => if idx.val = 0 then (C₀.outputs j).castSucc else .gate (Fin.last C₀.size)⟩
  let P₂ : Program Boolean.signature 513 (C₀.size + 2) := P₁.gate l₂
  let C' : BoolCircuit 513 256 :=
    { size := C₀.size + 2
      program := P₂
      outputs := fun j' =>
        if j' = j then Wire.gate (Fin.last (C₀.size + 1))
        else ((C₀.outputs j').castSucc).castSucc }
  have hC' : SolvesSecpExact C' := by
    intro x
    have hev : evalBool C' (encodeSecpPoint (x • gen)) =
        evalBool C₀ (encodeSecpPoint (x • gen)) := by
      funext j'
      by_cases hj' : j' = j
      · subst hj'
        unfold evalBool Circuit.eval
        simp only [C', Function.comp_apply, ↓reduceIte, P₂, Program.trace_gateWire,
          Program.gateFunction_gate_last, l₂, Line.eval, Boolean.interpretation]
        change (P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (C₀.outputs j').castSucc ||
            P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (.gate (Fin.last C₀.size))) =
          C₀.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (C₀.outputs j')
        rw [Program.trace_gate_castSucc]
        have hl₁_ev : P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen))
            (.gate (Fin.last C₀.size)) =
            (encodeSecpPoint (x • gen) a && encodeSecpPoint (x • gen) b) := by
          simp [P₁, l₁, Program.trace_gateWire, Line.eval, Boolean.interpretation]
        rw [hl₁_ev]
        cases ha_val : encodeSecpPoint (x • gen) a
        · simp
        · cases hb_val : encodeSecpPoint (x • gen) b
          · simp
          · have hxne : x ≠ 0 := by
              intro hx0; subst hx0
              rw [encodeSecpPoint_zero_eq_false] at ha_val
              exact Bool.noConfusion ha_val
            have haff := encodeSecpPoint_bit0_true_cdp hxne
            have hct : evalBool C (encodeSecpPoint (x • gen)) j' = true := by
              cases hjv : evalBool C (encodeSecpPoint (x • gen)) j'
              · exact absurd hb_val (hnone x haff hjv ha_val)
              · rfl
            have hc0t : C₀.program.trace Boolean.interpretation (encodeSecpPoint (x • gen))
                (C₀.outputs j') = true := by
              change evalBool (maskBit0Circuit C) (encodeSecpPoint (x • gen)) j' = true
              rw [maskBit0Circuit_eval, hct, haff]; rfl
            rw [hc0t]; rfl
      · unfold evalBool Circuit.eval
        simp only [C', Function.comp_apply, hj', ↓reduceIte, P₂, P₁, Program.trace_gate_castSucc]
    unfold solvesSecpAt
    rw [hev]
    exact hC₀ x
  have hu : C'.outputs j = Wire.gate (Fin.last (C₀.size + 1)) := by simp [C']
  have hcls := secp256k1_exact_output_child_depth_ge_two_or_const C' hC' j
    (Fin.last (C₀.size + 1)) hu
  have hlines_last : C'.program.lines (Fin.last (C₀.size + 1)) = l₂.mapWires Wire.Renaming.castSucc :=
    Program.lines_gate_last P₁ l₂
  have hop_or : (C'.program.lines (Fin.last (C₀.size + 1))).op = Boolean.Op.or := by
    rw [hlines_last]; rfl
  have hex_idx : ∃ idx : Fin (Boolean.signature.Arity (C'.program.lines (Fin.last (C₀.size + 1))).op),
      (C'.program.lines (Fin.last (C₀.size + 1))).wires idx =
        Wire.gate (Fin.last C₀.size).castSucc := by
    rw [hlines_last]
    exact ⟨⟨1, by simp [l₂]⟩, by simp [l₂, Line.mapWires, Wire.Renaming.castSucc]⟩
  rcases hex_idx with ⟨idx, hidx⟩
  rcases hcls idx with hd2 | ⟨hand, _⟩ | ⟨_, hconst_f⟩
  · rw [hidx, Program.wireDepths_gateWire] at hd2
    have hd1 : C'.program.depths (Fin.last C₀.size).castSucc = 1 := by
      change P₂.depths (Fin.last C₀.size).castSucc = 1
      rw [Program.depths_gate_castSucc, Program.depths_gate_last]
      exact depth_binary_inputs_eq_one C₀.program .and a b
    omega
  · rw [hop_or] at hand; cases hand
  · have htr := hconst_f (fun _ => true) rfl
    rw [hidx] at htr
    change P₂.trace Boolean.interpretation (fun _ => true)
      (Wire.gate (Fin.last C₀.size)).castSucc = false at htr
    rw [Program.trace_gate_castSucc] at htr
    simp [P₁, l₁, Program.trace_gateWire, Line.eval, Boolean.interpretation] at htr

/-- Extract `(bit j = true, bit a = false, bit b = false)` directly from
`ConcreteCircuitPush.secp256k1_exact_output_child_depth_ge_two_or_const` without duplicating any
concrete witness tables. -/
private theorem exists_exact_bit_true_pair_false_aff {C : BoolCircuit 513 256}
    (hC : SolvesSecpExact C) (j : Fin 256) (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = true ∧
      encodeSecpPoint (x • gen) a = false ∧
      encodeSecpPoint (x • gen) b = false := by
  by_contra hnone
  push Not at hnone
  let C₀ := maskBit0Circuit C
  have hC₀ : SolvesSecpExact C₀ := maskBit0Circuit_exact hC
  let l₁ : Line Boolean.signature 513 C₀.size :=
    ⟨.or, fun idx => if idx.val = 0 then .input a else .input b⟩
  let P₁ : Program Boolean.signature 513 (C₀.size + 1) := C₀.program.gate l₁
  let l₂ : Line Boolean.signature 513 (C₀.size + 1) :=
    ⟨.and, fun idx => if idx.val = 0 then (C₀.outputs j).castSucc else .gate (Fin.last C₀.size)⟩
  let P₂ : Program Boolean.signature 513 (C₀.size + 2) := P₁.gate l₂
  let C' : BoolCircuit 513 256 :=
    { size := C₀.size + 2
      program := P₂
      outputs := fun j' =>
        if j' = j then Wire.gate (Fin.last (C₀.size + 1))
        else ((C₀.outputs j').castSucc).castSucc }
  have hC' : SolvesSecpExact C' := by
    intro x
    have hev : evalBool C' (encodeSecpPoint (x • gen)) =
        evalBool C₀ (encodeSecpPoint (x • gen)) := by
      funext j'
      by_cases hj' : j' = j
      · subst hj'
        unfold evalBool Circuit.eval
        simp only [C', Function.comp_apply, ↓reduceIte, P₂, Program.trace_gateWire,
          Program.gateFunction_gate_last, l₂, Line.eval, Boolean.interpretation]
        change (P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (C₀.outputs j').castSucc &&
            P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (.gate (Fin.last C₀.size))) =
          C₀.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (C₀.outputs j')
        rw [Program.trace_gate_castSucc]
        have hl₁_ev : P₁.trace Boolean.interpretation (encodeSecpPoint (x • gen))
            (.gate (Fin.last C₀.size)) =
            (encodeSecpPoint (x • gen) a || encodeSecpPoint (x • gen) b) := by
          simp [P₁, l₁, Program.trace_gateWire, Line.eval, Boolean.interpretation]
        rw [hl₁_ev]
        cases ha_val : encodeSecpPoint (x • gen) a
        · cases hb_val : encodeSecpPoint (x • gen) b
          · simp only [Bool.false_or, Bool.and_false]
            by_cases hx : x = 0
            · subst hx
              change false = evalBool (maskBit0Circuit C) (encodeSecpPoint ((0 : ZMod n) • gen)) j'
              rw [maskBit0Circuit_eval, encodeSecpPoint_zero_eq_false, Bool.and_false]
            · have haff := encodeSecpPoint_bit0_true_cdp hx
              have hcf : evalBool C (encodeSecpPoint (x • gen)) j' = false := by
                cases hjv : evalBool C (encodeSecpPoint (x • gen)) j'
                · rfl
                · exact absurd hb_val (hnone x haff hjv ha_val)
              change false = evalBool (maskBit0Circuit C) (encodeSecpPoint (x • gen)) j'
              rw [maskBit0Circuit_eval, hcf, Bool.false_and]
          · simp
        · simp
      · unfold evalBool Circuit.eval
        simp only [C', Function.comp_apply, hj', ↓reduceIte, P₂, P₁, Program.trace_gate_castSucc]
    unfold solvesSecpAt
    rw [hev]
    exact hC₀ x
  have hu : C'.outputs j = Wire.gate (Fin.last (C₀.size + 1)) := by simp [C']
  have hcls := secp256k1_exact_output_child_depth_ge_two_or_const C' hC' j
    (Fin.last (C₀.size + 1)) hu
  have hlines_last : C'.program.lines (Fin.last (C₀.size + 1)) = l₂.mapWires Wire.Renaming.castSucc :=
    Program.lines_gate_last P₁ l₂
  have hop_and : (C'.program.lines (Fin.last (C₀.size + 1))).op = Boolean.Op.and := by
    rw [hlines_last]; rfl
  have hex_idx : ∃ idx : Fin (Boolean.signature.Arity (C'.program.lines (Fin.last (C₀.size + 1))).op),
      (C'.program.lines (Fin.last (C₀.size + 1))).wires idx =
        Wire.gate (Fin.last C₀.size).castSucc := by
    rw [hlines_last]
    exact ⟨⟨1, by simp [l₂]⟩, by simp [l₂, Line.mapWires, Wire.Renaming.castSucc]⟩
  rcases hex_idx with ⟨idx, hidx⟩
  rcases hcls idx with hd2 | ⟨_, hconst_t⟩ | ⟨hor, _⟩
  · rw [hidx, Program.wireDepths_gateWire] at hd2
    have hd1 : C'.program.depths (Fin.last C₀.size).castSucc = 1 := by
      change P₂.depths (Fin.last C₀.size).castSucc = 1
      rw [Program.depths_gate_castSucc, Program.depths_gate_last]
      exact depth_binary_inputs_eq_one C₀.program .or a b
    omega
  · let inp0 : Fin 513 → Bool := fun i => decide (i.val = 0)
    have htr := hconst_t inp0 rfl
    rw [hidx] at htr
    change P₂.trace Boolean.interpretation inp0 (Wire.gate (Fin.last C₀.size)).castSucc = true at htr
    rw [Program.trace_gate_castSucc] at htr
    have h1 : (inp0 a || inp0 b) = true := by
      simpa [P₁, l₁, Program.trace_gateWire, Line.eval, Boolean.interpretation] using htr
    have hia : inp0 a = false := by simp [inp0]; omega
    have hib : inp0 b = false := by simp [inp0]; omega
    rw [hia, hib] at h1
    exact Bool.noConfusion h1
  · rw [hop_and] at hor; cases hor

/-! ### 1b. Mixed Depth-`≥ 2` Gate Classification & Pure-Child Prohibitions -/

/-- Every mixed internal depth-`≥ 2` gate (`v ∈ D₂M`) is binary (`.and` or `.or`) and directly
reads some coordinate input wire `a` (`1 ≤ a.val`), so `.and` forces `inp a = false → eval v = false`
and `.or` forces `inp a = true → eval v = true`. -/
theorem mixed_depth_ge_two_gate_spec (C : BoolCircuit 513 256) (v : Fin C.size)
    (hv : v ∈ internalDepthGeTwoMixedGates C) :
    ∃ a : Fin 513, 1 ≤ a.val ∧
      (((C.program.lines v).op = Boolean.Op.and ∧
          ∀ inp : Fin 513 → Bool, inp a = false →
            C.program.eval Boolean.interpretation inp v = false) ∨
       ((C.program.lines v).op = Boolean.Op.or ∧
          ∀ inp : Fin 513 → Bool, inp a = true →
            C.program.eval Boolean.interpretation inp v = true)) := by
  have hv_mem := Finset.mem_sdiff.mp hv
  have hvD2 : v ∈ internalDepthGeTwoGates C := hv_mem.1
  have hvNotP : v ∉ internalDepthGeTwoPureGates C := hv_mem.2
  have hd2 : 2 ≤ C.program.depths v := (Finset.mem_filter.mp hvD2).2.2
  obtain ⟨idx₀, w, hw₀⟩ := exists_gate_wire_of_depth_ge_two_cdp C.program v hd2
  have hex_in : ∃ (idx₁ : Fin (Boolean.signature.Arity (C.program.lines v).op)) (a : Fin 513),
      1 ≤ a.val ∧ (C.program.lines v).wires idx₁ = Wire.input a := by
    by_contra hnone
    push Not at hnone
    exact hvNotP (Finset.mem_filter.mpr ⟨hvD2, hnone⟩)
  rcases hex_in with ⟨idx₁, a, ha, hw₁⟩
  refine ⟨a, ha, ?_⟩
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines v →
      (∃ idx₀ : Fin (Boolean.signature.Arity line.op), line.wires idx₀ = Wire.gate w) →
      (∃ idx₁ : Fin (Boolean.signature.Arity line.op), line.wires idx₁ = Wire.input a) →
      (line.op = Boolean.Op.and ∧
        ∀ inp : Fin 513 → Bool, inp a = false →
          C.program.eval Boolean.interpretation inp v = false) ∨
      (line.op = Boolean.Op.or ∧
        ∀ inp : Fin 513 → Bool, inp a = true →
          C.program.eval Boolean.interpretation inp v = true) by
    exact h (C.program.lines v) rfl ⟨idx₀, hw₀⟩ ⟨idx₁, hw₁⟩
  rintro ⟨opv, wiresv⟩ hlv ⟨i0, hi0⟩ ⟨i1, hi1⟩
  dsimp only at hi0 hi1
  have hev_v : ∀ inp : Fin 513 → Bool,
      C.program.eval Boolean.interpretation inp v =
        Line.eval ⟨opv, wiresv⟩ Boolean.interpretation inp (C.program.eval Boolean.interpretation inp) := by
    intro inp
    rw [← Program.lines_eval, ← hlv]
  cases opv with
  | const _ => exact Fin.elim0 i0
  | not =>
      have h01 : i0 = i1 := Subsingleton.elim i0 i1
      rw [h01, hi1] at hi0
      cases hi0
  | and =>
      left
      refine ⟨rfl, fun inp haf => ?_⟩
      rw [hev_v inp]
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
      have hi1_cases : i1 = 0 ∨ i1 = 1 := by
        rcases i1 with ⟨k, hk⟩; change k < 2 at hk
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hi1_cases with rfl | rfl
      · rw [hi1, Wire.elim_input, haf, Bool.false_and]
      · rw [hi1, Wire.elim_input, haf, Bool.and_false]
  | or =>
      right
      refine ⟨rfl, fun inp hat => ?_⟩
      rw [hev_v inp]
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
      have hi1_cases : i1 = 0 ∨ i1 = 1 := by
        rcases i1 with ⟨k, hk⟩; change k < 2 at hk
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hi1_cases with rfl | rfl
      · rw [hi1, Wire.elim_input, hat, Bool.true_or]
      · rw [hi1, Wire.elim_input, hat, Bool.or_true]

/-- **Pure-Child Prohibition for `.not` and Identity-Equivalent Outputs:**
If an internal depth-`≥ 2` gate `v` computes `evalBool C inp j` on all affine points (`inp 0 = true`),
or `!(evalBool C inp j)` on all points, then `v` MUST be pure (`v ∈ internalDepthGeTwoPureGates C`). -/
theorem secp256k1_exact_output_unary_or_id_child_pure (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) (v : Fin C.size)
    (hvD2 : v ∈ internalDepthGeTwoGates C)
    (hrep :
      (∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
        C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v =
          evalBool C (encodeSecpPoint (x • gen)) j) ∨
      (∀ x : ZMod n,
        C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v =
          !(evalBool C (encodeSecpPoint (x • gen)) j))) :
    v ∈ internalDepthGeTwoPureGates C := by
  by_contra hnotP
  have hvM : v ∈ internalDepthGeTwoMixedGates C := Finset.mem_sdiff.mpr ⟨hvD2, hnotP⟩
  obtain ⟨a, ha, ⟨_, hv_and⟩ | ⟨_, hv_or⟩⟩ := mixed_depth_ge_two_gate_spec C v hvM
  · rcases hrep with hpos | hneg
    · obtain ⟨x, haff, hout, haf⟩ := exists_exact_bit_true_single_false_aff hC j a ha
      have h1 := hpos x haff
      rw [hv_and _ haf, hout] at h1
      exact Bool.noConfusion h1
    · obtain ⟨x, hout, haf⟩ := exact_output_coord_all_four_patterns hC j a ha false false
      have h1 := hneg x
      rw [hv_and _ haf, hout] at h1
      exact Bool.noConfusion h1
  · rcases hrep with hpos | hneg
    · obtain ⟨x, haff, hout, hat⟩ := exists_exact_bit_false_single_true_aff hC j a ha
      have h1 := hpos x haff
      rw [hv_or _ hat, hout] at h1
      exact Bool.noConfusion h1
    · obtain ⟨x, hout, hat⟩ := exact_output_coord_all_four_patterns hC j a ha true true
      have h1 := hneg x
      rw [hv_or _ hat, hout] at h1
      exact Bool.noConfusion h1

/-- **Mixed-Child Operator Forcing (`secp256k1_exact_output_mixed_op_forced`):**
Whenever an output gate `u` (`C.outputs j = .gate u`) reads a mixed depth-`≥ 2` internal gate
`v ∈ internalDepthGeTwoMixedGates C` as an argument wire:
* `u` CANNOT be `.not`,
* if `u` is `.and`, then `v` MUST be `.or`,
* if `u` is `.or`, then `v` MUST be `.and`. -/
theorem secp256k1_exact_output_mixed_op_forced (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) (u v : Fin C.size)
    (hu : C.outputs j = Wire.gate u)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u).op))
    (huv : (C.program.lines u).wires idx = Wire.gate v)
    (hvM : v ∈ internalDepthGeTwoMixedGates C) :
    ((C.program.lines u).op = Boolean.Op.and ∧ (C.program.lines v).op = Boolean.Op.or) ∨
    ((C.program.lines u).op = Boolean.Op.or ∧ (C.program.lines v).op = Boolean.Op.and) := by
  obtain ⟨a, ha, hspec⟩ := mixed_depth_ge_two_gate_spec C v hvM
  have hu_eval : ∀ x : ZMod n,
      (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x
    rw [Program.lines_eval]
    unfold evalBool Circuit.eval
    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines u →
      ∀ (idx' : Fin (Boolean.signature.Arity line.op)),
        line.wires idx' = Wire.gate v →
        (line.op = Boolean.Op.and ∧ (C.program.lines v).op = Boolean.Op.or) ∨
        (line.op = Boolean.Op.or ∧ (C.program.lines v).op = Boolean.Op.and) by
    exact h (C.program.lines u) rfl idx huv
  rintro ⟨opu, wiresu⟩ hlu idx' hwire
  dsimp only at hwire
  have hu_eval' : ∀ x : ZMod n,
      Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x; rw [hlu]; exact hu_eval x
  rcases hspec with ⟨hv_and_op, hv_and⟩ | ⟨hv_or_op, hv_or⟩
  · cases opu with
    | const _ => exact Fin.elim0 idx'
    | not =>
        have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
        subst hidx0
        obtain ⟨x, hout, haf⟩ := exact_output_coord_all_four_patterns hC j a ha false false
        have h1 := hu_eval' x
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwire, Wire.elim_gate,
          hv_and _ haf, Bool.not_false, hout] at h1
        exact Bool.noConfusion h1
    | and =>
        exfalso
        obtain ⟨x, hout, haf⟩ := exact_output_coord_all_four_patterns hC j a ha true false
        have h1 := hu_eval' x
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at h1
        have hidx_cases : idx' = 0 ∨ idx' = 1 := by
          rcases idx' with ⟨k, hk⟩; change k < 2 at hk
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> rfl
        rcases hidx_cases with rfl | rfl
        · rw [hwire, Wire.elim_gate, hv_and _ haf, Bool.false_and] at h1
          exact Bool.noConfusion h1
        · rw [hwire, Wire.elim_gate, hv_and _ haf, Bool.and_false] at h1
          exact Bool.noConfusion h1
    | or => exact Or.inr ⟨rfl, hv_and_op⟩
  · cases opu with
    | const _ => exact Fin.elim0 idx'
    | not =>
        have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
        subst hidx0
        obtain ⟨x, hout, hat⟩ := exact_output_coord_all_four_patterns hC j a ha true true
        have h1 := hu_eval' x
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwire, Wire.elim_gate,
          hv_or _ hat, Bool.not_true, hout] at h1
        exact Bool.noConfusion h1
    | and => exact Or.inl ⟨rfl, hv_or_op⟩
    | or =>
        exfalso
        obtain ⟨x, hout, hat⟩ := exact_output_coord_all_four_patterns hC j a ha false true
        have h1 := hu_eval' x
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at h1
        have hidx_cases : idx' = 0 ∨ idx' = 1 := by
          rcases idx' with ⟨k, hk⟩; change k < 2 at hk
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> rfl
        rcases hidx_cases with rfl | rfl
        · rw [hwire, Wire.elim_gate, hv_or _ hat, Bool.true_or] at h1
          exact Bool.noConfusion h1
        · rw [hwire, Wire.elim_gate, hv_or _ hat, Bool.or_true] at h1
          exact Bool.noConfusion h1

/-- **Double-Mixed Output Prohibition (`secp256k1_exact_output_no_double_mixed`):**
NO output gate `u` (`C.outputs j = .gate u`) of an exact `secp256k1` circuit can take TWO mixed
depth-`≥ 2` internal gates (`v₁, v₂ ∈ D₂M`) as its two arguments: at least one argument wire MUST
be a pure depth-`≥ 2` internal gate (`v₁ ∈ D₂P ∨ v₂ ∈ D₂P`). -/
theorem secp256k1_exact_output_no_double_mixed (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) (u v₁ v₂ : Fin C.size)
    (hu : C.outputs j = Wire.gate u)
    (hv₁D2 : v₁ ∈ internalDepthGeTwoGates C) (hv₂D2 : v₂ ∈ internalDepthGeTwoGates C)
    (hbin : ∃ (op : Boolean.Op) (wires : Fin (Boolean.signature.Arity op) → Wire 513 C.size),
      (op = Boolean.Op.and ∨ op = Boolean.Op.or) ∧
      C.program.lines u = ⟨op, wires⟩ ∧
      ∃ (i0 i1 : Fin (Boolean.signature.Arity op)),
        i0 ≠ i1 ∧ wires i0 = Wire.gate v₁ ∧ wires i1 = Wire.gate v₂) :
    v₁ ∈ internalDepthGeTwoPureGates C ∨ v₂ ∈ internalDepthGeTwoPureGates C := by
  by_contra hboth
  push Not at hboth
  have hv₁M : v₁ ∈ internalDepthGeTwoMixedGates C := Finset.mem_sdiff.mpr ⟨hv₁D2, hboth.1⟩
  have hv₂M : v₂ ∈ internalDepthGeTwoMixedGates C := Finset.mem_sdiff.mpr ⟨hv₂D2, hboth.2⟩
  obtain ⟨a, ha, hspec₁⟩ := mixed_depth_ge_two_gate_spec C v₁ hv₁M
  obtain ⟨b, hb, hspec₂⟩ := mixed_depth_ge_two_gate_spec C v₂ hv₂M
  rcases hbin with ⟨op, wires, hop, hlu, i0, i1, hne, hw0, hw1⟩
  have hu_eval : ∀ x : ZMod n,
      Line.eval ⟨op, wires⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x
    rw [← hlu, Program.lines_eval]
    unfold evalBool Circuit.eval
    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
  have hf1 : ∀ x : ZMod n,
      ((op = Boolean.Op.and →
        evalBool C (encodeSecpPoint (x • gen)) j =
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ &&
           C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₂)) ∧
       (op = Boolean.Op.or →
        evalBool C (encodeSecpPoint (x • gen)) j =
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ ||
           C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₂))) := by
    intro x
    have h1 := hu_eval x
    cases op with
    | const _ => exact Fin.elim0 i0
    | not =>
        exfalso
        exact hne (Subsingleton.elim i0 i1)
    | and =>
        refine ⟨fun _ => ?_, fun h => by cases h⟩
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply] at h1
        have hpair : (i0 = 0 ∧ i1 = 1) ∨ (i0 = 1 ∧ i1 = 0) := by
          rcases i0 with ⟨a0, ha0⟩; rcases i1 with ⟨a1, ha1⟩
          change a0 < 2 at ha0; change a1 < 2 at ha1
          have hne' : a0 ≠ a1 := fun h => hne (Fin.ext h)
          have : (a0 = 0 ∧ a1 = 1) ∨ (a0 = 1 ∧ a1 = 0) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hw0, hw1] at h1; exact h1.symm
        · rw [hw0, hw1, Bool.and_comm] at h1; exact h1.symm
    | or =>
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        simp only [Line.eval, Boolean.interpretation, Function.comp_apply] at h1
        have hpair : (i0 = 0 ∧ i1 = 1) ∨ (i0 = 1 ∧ i1 = 0) := by
          rcases i0 with ⟨a0, ha0⟩; rcases i1 with ⟨a1, ha1⟩
          change a0 < 2 at ha0; change a1 < 2 at ha1
          have hne' : a0 ≠ a1 := fun h => hne (Fin.ext h)
          have : (a0 = 0 ∧ a1 = 1) ∨ (a0 = 1 ∧ a1 = 0) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hw0, hw1] at h1; exact h1.symm
        · rw [hw0, hw1, Bool.or_comm] at h1; exact h1.symm
  rcases hop with rfl | rfl
  · rcases hspec₁ with ⟨_, hv₁_and⟩ | ⟨_, hv₁_or⟩
    · obtain ⟨x, hout, haf⟩ := exact_output_coord_all_four_patterns hC j a ha true false
      have h1 := (hf1 x).1 rfl
      rw [hout, hv₁_and _ haf, Bool.false_and] at h1
      exact Bool.noConfusion h1
    · rcases hspec₂ with ⟨_, hv₂_and⟩ | ⟨_, hv₂_or⟩
      · obtain ⟨x, hout, hbf⟩ := exact_output_coord_all_four_patterns hC j b hb true false
        have h1 := (hf1 x).1 rfl
        rw [hout, hv₂_and _ hbf, Bool.and_false] at h1
        exact Bool.noConfusion h1
      · obtain ⟨x, _, hout, hat, hbt⟩ := exists_exact_bit_false_pair_true_aff hC j a b
        have h1 := (hf1 x).1 rfl
        rw [hout, hv₁_or _ hat, hv₂_or _ hbt, Bool.true_and] at h1
        exact Bool.noConfusion h1
  · rcases hspec₁ with ⟨_, hv₁_and⟩ | ⟨_, hv₁_or⟩
    · rcases hspec₂ with ⟨_, hv₂_and⟩ | ⟨_, hv₂_or⟩
      · obtain ⟨x, _, hout, haf, hbf⟩ := exists_exact_bit_true_pair_false_aff hC j a b ha hb
        have h1 := (hf1 x).2 rfl
        rw [hout, hv₁_and _ haf, hv₂_and _ hbf, Bool.false_or] at h1
        exact Bool.noConfusion h1
      · obtain ⟨x, hout, hbt⟩ := exact_output_coord_all_four_patterns hC j b hb false true
        have h1 := (hf1 x).2 rfl
        rw [hout, hv₂_or _ hbt, Bool.or_true] at h1
        exact Bool.noConfusion h1
    · obtain ⟨x, hout, hat⟩ := exact_output_coord_all_four_patterns hC j a ha false true
      have h1 := (hf1 x).2 rfl
      rw [hout, hv₁_or _ hat, Bool.true_or] at h1
      exact Bool.noConfusion h1

/-! ### 1c. Sharp Pure/Mixed Output Pigeonhole & Breaking the `400`-Gate Barrier (`401 ≤ C.size`) -/

private theorem testBit_add_two_pow_of_false_cdp (d : ℕ) :
    ∀ (x k : ℕ), x.testBit d = false →
      (x + 2 ^ d).testBit k = if k = d then true else x.testBit k := by
  induction d with
  | zero =>
      intro x k hx
      have hmod : x % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, decide_eq_false_iff_not] at hx
        omega
      cases k with
      | zero =>
          simp only [↓reduceIte, pow_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.div_one,
            decide_eq_true_eq]
          omega
      | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero,
            Nat.testBit_succ]
          have hdiv : (x + 1) / 2 = x / 2 := by omega
          rw [hdiv]
  | succ d' ih =>
      intro x k hx
      have hx' : (x / 2).testBit d' = false := by rwa [Nat.testBit_succ] at hx
      cases k with
      | zero =>
          simp only [Nat.zero_ne_add_one, ↓reduceIte, pow_succ', Nat.testBit_eq_decide_div_mod_eq,
            pow_zero, Nat.div_one]
          have hmod : (x + 2 * 2 ^ d') % 2 = x % 2 := by omega
          rw [hmod]
      | succ k' =>
          rw [pow_succ', Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (x + 2 * 2 ^ d') / 2 = x / 2 + 2 ^ d' := by omega
          rw [hdiv, ih (x / 2) k' hx']
          by_cases hkd : k' = d'
          · subst hkd; simp
          · simp [hkd]

private theorem exists_scalar_pair_bits_cdp (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ k : ℕ, 2 ^ 256 - n ≤ k ∧ k < n ∧ k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ := by
  have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  have hc_ex : ∃ c : ℕ, 129 ≤ c ∧ c ≤ 131 ∧ j₁.val ≠ c ∧ j₂.val ≠ c := by
    by_cases h129 : j₁.val ≠ 129 ∧ j₂.val ≠ 129
    · exact ⟨129, by omega, by omega, h129.1, h129.2⟩
    · by_cases h130 : j₁.val ≠ 130 ∧ j₂.val ≠ 130
      · exact ⟨130, by omega, by omega, h130.1, h130.2⟩
      · refine ⟨131, by omega, by omega, ?_, ?_⟩ <;> omega
  rcases hc_ex with ⟨c, hc_lo, hc_hi, hj1c, hj2c⟩
  let k := (if b₁ then 2 ^ j₁.val else 0) + (if b₂ then 2 ^ j₂.val else 0) + 2 ^ c
  refine ⟨k, ?_, ?_, ?_⟩
  · have hlow1 : 2 ^ 256 - n ≤ 2 ^ 129 := by decide
    have hlow2 : 2 ^ 129 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc_lo
    omega
  · have hpair_le : 2 ^ j₁.val + 2 ^ j₂.val ≤ 2 ^ 255 + 2 ^ 254 := by
      have hj1_lt := j₁.isLt
      have hj2_lt := j₂.isLt
      by_cases h1 : j₁.val = 255
      · have hp2 : 2 ^ j₂.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [h1]; omega
      · by_cases h2 : j₂.val = 255
        · have hp1 : 2 ^ j₁.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
          rw [h2]; omega
        · have hp1 : 2 ^ j₁.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
          have hp2 : 2 ^ j₂.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
          have h254 : 2 ^ 254 ≤ 2 ^ 255 := by decide
          omega
    have h1_le : (if b₁ then 2 ^ j₁.val else 0) ≤ 2 ^ j₁.val := by cases b₁ <;> simp
    have h2_le : (if b₂ then 2 ^ j₂.val else 0) ≤ 2 ^ j₂.val := by cases b₂ <;> simp
    have hc_le : 2 ^ c ≤ 2 ^ 131 := Nat.pow_le_pow_right (by decide) hc_hi
    have hn_gt : 2 ^ 255 + 2 ^ 254 + 2 ^ 131 < n := by decide
    dsimp only [k]; omega
  · have ht1 : ∀ t, (if b₁ then 2 ^ j₁.val else 0).testBit t = (b₁ && decide (t = j₁.val)) := by
      intro t
      cases b₁
      · simp
      · simp only [↓reduceIte, Bool.true_and, Nat.testBit_two_pow]
        by_cases h : t = j₁.val
        · subst h; simp
        · have h' : j₁.val ≠ t := Ne.symm h; simp [h, h']
    have ht12 : ∀ t, ((if b₁ then 2 ^ j₁.val else 0) + (if b₂ then 2 ^ j₂.val else 0)).testBit t =
        if t = j₂.val then b₂ else (if b₁ then 2 ^ j₁.val else 0).testBit t := by
      intro t
      cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hjt : t = j₂.val
        · rw [hjt]; simp [ht1 j₂.val, Ne.symm hne_val]
        · simp [hjt]
      · simp only [↓reduceIte]
        have hbf : (if b₁ then 2 ^ j₁.val else 0).testBit j₂.val = false := by
          rw [ht1 j₂.val]; simp [Ne.symm hne_val]
        exact testBit_add_two_pow_of_false_cdp j₂.val _ t hbf
    have hcf : ((if b₁ then 2 ^ j₁.val else 0) + (if b₂ then 2 ^ j₂.val else 0)).testBit c = false := by
      rw [ht12 c]; simp [Ne.symm hj2c, ht1 c, Ne.symm hj1c]
    constructor
    · dsimp only [k]
      rw [testBit_add_two_pow_of_false_cdp c _ j₁.val hcf]
      simp [hj1c, ht12 j₁.val, hne_val, ht1 j₁.val]
    · dsimp only [k]
      rw [testBit_add_two_pow_of_false_cdp c _ j₂.val hcf]
      simp [hj2c, ht12 j₂.val]

private theorem isUnaryOrIdOutput_unique {C : BoolCircuit 513 256} {v : Fin C.size}
    {j₁ j₂ : Fin 256} (h₁ : isUnaryOrIdOutput C v j₁) (h₂ : isUnaryOrIdOutput C v j₂) :
    j₁ = j₂ := by
  by_contra hne
  rcases h₁ with hp1 | hn1 <;> rcases h₂ with hp2 | hn2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true false
    have e1 := hp1 k hlo hhi; have e2 := hp2 k hlo hhi
    rw [hb1] at e1; rw [hb2] at e2; rw [e1] at e2; exact Bool.noConfusion e2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true true
    have e1 := hp1 k hlo hhi; have e2 := hn2 k hlo hhi
    rw [hb1] at e1; rw [hb2] at e2; rw [e1] at e2; exact Bool.noConfusion e2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true true
    have e1 := hn1 k hlo hhi; have e2 := hp2 k hlo hhi
    rw [hb1] at e1; rw [hb2] at e2; rw [e1] at e2; exact Bool.noConfusion e2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true false
    have e1 := hn1 k hlo hhi; have e2 := hn2 k hlo hhi
    rw [hb1] at e1; rw [hb2] at e2; rw [e1] at e2; exact Bool.noConfusion e2

private theorem not_and_output_of_isUnaryOrIdOutput {C : BoolCircuit 513 256}
    {v w : Fin C.size} {j₁ j₂ : Fin 256} (hne : j₁ ≠ j₂)
    (h₁ : isUnaryOrIdOutput C v j₁)
    (h₂ : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v &&
       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) w) =
      k.testBit j₂.val) : False := by
  rcases h₁ with hp | hn
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne false true
    have e1 := hp k hlo hhi; have e2 := h₂ k hlo hhi
    rw [hb1] at e1; rw [e1, Bool.false_and, hb2] at e2; exact Bool.noConfusion e2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true true
    have e1 := hn k hlo hhi; have e2 := h₂ k hlo hhi
    rw [hb1, Bool.not_true] at e1; rw [e1, Bool.false_and, hb2] at e2; exact Bool.noConfusion e2

private theorem not_or_output_of_isUnaryOrIdOutput {C : BoolCircuit 513 256}
    {v w : Fin C.size} {j₁ j₂ : Fin 256} (hne : j₁ ≠ j₂)
    (h₁ : isUnaryOrIdOutput C v j₁)
    (h₂ : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v ||
       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) w) =
      k.testBit j₂.val) : False := by
  rcases h₁ with hp | hn
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true false
    have e1 := hp k hlo hhi; have e2 := h₂ k hlo hhi
    rw [hb1] at e1; rw [e1, Bool.true_or, hb2] at e2; exact Bool.noConfusion e2
  · obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne false false
    have e1 := hn k hlo hhi; have e2 := h₂ k hlo hhi
    rw [hb1, Bool.not_false] at e1; rw [e1, Bool.true_or, hb2] at e2; exact Bool.noConfusion e2

private def evalBinaryPureMixedTag (C : BoolCircuit 513 256)
    (t : Fin C.size × Fin C.size) (k : ℕ) : Bool :=
  let ev (v : Fin C.size) : Bool :=
    C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v
  if t.2 ∈ internalDepthGeTwoPureGates C then
    if t.1 < t.2 then ev t.1 && ev t.2 else ev t.1 || ev t.2
  else
    if (C.program.lines t.2).op = Boolean.Op.or then ev t.1 && ev t.2 else ev t.1 || ev t.2

/-- **Sharpened Pure/Mixed Output Pigeonhole (`secp256k1_exact_pure_mixed_pigeonhole_sharp`):**
Splitting `D₂P` into `s₁` gates that represent some output bit directly (positively or negatively)
and `p'` remaining pure gates (`s₁ + p' = |D₂P|`), the `s₁` unary/identity gates are isolated from
all binary outputs (by pairwise output independence), yielding
`256 ≤ s₁ + (p' * p' - p') + p' * |D₂M|`. -/
theorem secp256k1_exact_pure_mixed_pigeonhole_sharp (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    ∃ s₁ p' : ℕ,
      s₁ + p' = (internalDepthGeTwoPureGates C).card ∧
      256 ≤ s₁ + (p' * p' - p') + p' * (internalDepthGeTwoMixedGates C).card := by
  classical
  let D₂ := internalDepthGeTwoGates C
  let D₂P := internalDepthGeTwoPureGates C
  let D₂M := internalDepthGeTwoMixedGates C
  let J₁ : Finset (Fin 256) := Finset.univ.filter fun j => ∃ v ∈ D₂P, isUnaryOrIdOutput C v j
  let J₂ : Finset (Fin 256) := Finset.univ \ J₁
  let S₁ : Finset (Fin C.size) := D₂P.filter fun v => ∃ j : Fin 256, isUnaryOrIdOutput C v j
  let P' : Finset (Fin C.size) := D₂P \ S₁
  have hS₁_sub : S₁ ⊆ D₂P := Finset.filter_subset _ D₂P
  have hsum_P : S₁.card + P'.card = D₂P.card := by
    rw [Finset.card_sdiff_of_subset hS₁_sub]
    have hle := Finset.card_le_card hS₁_sub
    omega
  refine ⟨S₁.card, P'.card, hsum_P, ?_⟩
  have hvalid_aff : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
      encodeSecpPoint ((k : ZMod n) • gen) ⟨0, by decide⟩ = true := by
    intro k hlo hhi
    apply encodeSecpPoint_bit0_true_cdp
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hval
    have hpos : 0 < 2 ^ 256 - n := by decide
    omega
  -- Bound `J₁.card ≤ S₁.card`
  have hJ₁_le : J₁.card ≤ S₁.card := by
    have hex : ∀ j : Fin 256, j ∈ J₁ → ∃ v ∈ S₁, isUnaryOrIdOutput C v j := by
      intro j hj
      obtain ⟨v, hvP, hrep⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨v, Finset.mem_filter.mpr ⟨hvP, j, hrep⟩, hrep⟩
    let f : Fin 256 → Fin C.size := fun j =>
      if hj : j ∈ J₁ then Classical.choose (hex j hj) else ⟨0, by
        have := secp256k1_exact_size_ge_392 C hC; omega⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe] at hj ⊢
      simp only [f, hj, ↓reduceDIte]
      exact (Classical.choose_spec (hex j hj)).1
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe] at hj₁ hj₂
      simp only [f, hj₁, hj₂, ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hex j₁ hj₁)).2
      have h2 := (Classical.choose_spec (hex j₂ hj₂)).2
      rw [hEq] at h1
      exact isUnaryOrIdOutput_unique h1 h2
  -- Bound `J₂.card ≤ (P' * P' - P') + P' * D₂M.card`
  let T₂ : Finset (Fin C.size × Fin C.size) := P'.offDiag ∪ (P' ×ˢ D₂M)
  have hT₂_disj : Disjoint P'.offDiag (P' ×ˢ D₂M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1_2 : x.2 ∈ P' := (Finset.mem_offDiag.mp hx1).2.1
    have hx2_2 : x.2 ∈ D₂M := (Finset.mem_product.mp hx2).2
    have hxP : x.2 ∈ D₂P := (Finset.mem_sdiff.mp hx1_2).1
    exact (Finset.mem_sdiff.mp hx2_2).2 hxP
  have hT₂_card : T₂.card = (P'.card * P'.card - P'.card) + P'.card * D₂M.card := by
    rw [Finset.card_union_of_disjoint hT₂_disj, Finset.offDiag_card, Finset.card_product]
  have htag_J₂ : ∀ j ∈ J₂, ∃ t ∈ T₂,
      ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
        evalBinaryPureMixedTag C t k = k.testBit j.val := by
    intro j hj₂
    have hj_not_J₁ : j ∉ J₁ := (Finset.mem_sdiff.mp hj₂).2
    have hno_unary : ∀ v ∈ D₂P, ¬ isUnaryOrIdOutput C v j := by
      intro v hvP hrep
      exact hj_not_J₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hvP, hrep⟩)
    cases hu : C.outputs j with
    | input a => exact absurd hu (exact_output_ne_input hC j a)
    | gate u =>
        have hu_eval_all : ∀ x : ZMod n,
            (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
                (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
              evalBool C (encodeSecpPoint (x • gen)) j := by
          intro x
          rw [Program.lines_eval]
          unfold evalBool Circuit.eval
          rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
        have hu_eval_k : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
            (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))
                (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))) =
              k.testBit j.val := by
          intro k hlo hhi
          rw [hu_eval_all]
          have h := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
          simpa [encodeNat] using h
        have hwire_in_D2 : ∀ (idx : Fin (Boolean.signature.Arity (C.program.lines u).op)),
            2 ≤ C.program.wireDepths ((C.program.lines u).wires idx) →
            ∃ v ∈ D₂, (C.program.lines u).wires idx = Wire.gate v := by
          intro idx hd
          cases hw : (C.program.lines u).wires idx with
          | input a => rw [hw] at hd; simp [Program.wireDepths] at hd
          | gate v =>
              rw [hw, Program.wireDepths_gateWire] at hd
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, hd⟩, rfl⟩
              intro j' hj'
              by_cases hjeq : j' = j
              · subst hjeq
                have hlt := program_lines_gate_lt C.program u idx v hw
                rw [hu] at hj'
                cases hj'
                omega
              · exact secp256k1_exact_outputs_independent_set C hC j' j hjeq v u hj' hu idx hw
        have hcls := secp256k1_exact_output_child_depth_ge_two_or_const C hC j u hu
        suffices h : ∀ (line : Line Boolean.signature 513 C.size) (hlu : line = C.program.lines u),
            (∀ idx : Fin (Boolean.signature.Arity line.op),
              (∃ v ∈ D₂, line.wires idx = Wire.gate v) ∨
              (line.op = Boolean.Op.and ∧
                ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
                  C.program.trace Boolean.interpretation inp (line.wires idx) = true) ∨
              (line.op = Boolean.Op.or ∧
                ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
                  C.program.trace Boolean.interpretation inp (line.wires idx) = false)) →
            ∃ t ∈ T₂, ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
              evalBinaryPureMixedTag C t k = k.testBit j.val by
          refine h (C.program.lines u) rfl fun idx => ?_
          rcases hcls idx with hd | hct | hcf
          · exact Or.inl (hwire_in_D2 idx hd)
          · exact Or.inr (Or.inl hct)
          · exact Or.inr (Or.inr hcf)
        rintro ⟨opu, wiresu⟩ hlu hcls'
        dsimp only at hcls'
        have hu_all' : ∀ x : ZMod n,
            Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
                (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
              evalBool C (encodeSecpPoint (x • gen)) j := by
          intro x; rw [hlu]; exact hu_eval_all x
        have hu_k' : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
            Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))
                (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))) =
              k.testBit j.val := by
          intro k hlo hhi; rw [hlu]; exact hu_eval_k k hlo hhi
        have hnot_S1_and : ∀ v₁ v₂ : Fin C.size, v₁ ∈ D₂P →
            (∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
              (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁ &&
               C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂) =
              k.testBit j.val) → v₁ ∈ P' := by
          intro v₁ v₂ hv₁P hand_ev
          refine Finset.mem_sdiff.mpr ⟨hv₁P, ?_⟩
          intro hv₁S
          obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp hv₁S).2
          by_cases hjeq : j₁ = j
          · subst hjeq; exact hno_unary v₁ hv₁P hj₁
          · exact not_and_output_of_isUnaryOrIdOutput hjeq hj₁ hand_ev
        have hnot_S1_or : ∀ v₁ v₂ : Fin C.size, v₁ ∈ D₂P →
            (∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
              (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁ ||
               C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂) =
              k.testBit j.val) → v₁ ∈ P' := by
          intro v₁ v₂ hv₁P hor_ev
          refine Finset.mem_sdiff.mpr ⟨hv₁P, ?_⟩
          intro hv₁S
          obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp hv₁S).2
          by_cases hjeq : j₁ = j
          · subst hjeq; exact hno_unary v₁ hv₁P hj₁
          · exact not_or_output_of_isUnaryOrIdOutput hjeq hj₁ hor_ev
        cases opu with
        | const c =>
            have hne := secp256k1_exact_output_op_ne_const C hC j u hu c
            rw [← hlu] at hne; exact absurd rfl hne
        | not =>
            exfalso
            rcases hcls' 0 with ⟨v, hvD, hw0⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
            · have hv_neg : ∀ x : ZMod n,
                  C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v =
                    !(evalBool C (encodeSecpPoint (x • gen)) j) := by
                intro x
                have h1 := hu_all' x
                simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hw0,
                  Wire.elim_gate] at h1
                rw [← h1, Bool.not_not]
              have hvP : v ∈ D₂P :=
                secp256k1_exact_output_unary_or_id_child_pure C hC j v hvD (Or.inr hv_neg)
              refine hno_unary v hvP (Or.inr fun k hlo hhi => ?_)
              have h1 := hu_k' k hlo hhi
              simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hw0,
                Wire.elim_gate] at h1
              rw [← h1, Bool.not_not]
            · cases hbad
            · cases hbad
        | and =>
            rcases hcls' 0 with ⟨v₁, hv₁D, hw0⟩ | ⟨_, ht0⟩ | ⟨hbad, _⟩
            · rcases hcls' 1 with ⟨v₂, hv₂D, hw1⟩ | ⟨_, ht1⟩ | ⟨hbad, _⟩
              · by_cases heq : v₁ = v₂
                · subst heq
                  exfalso
                  have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                      C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ =
                        evalBool C (encodeSecpPoint (x • gen)) j := by
                    intro x _
                    have h1 := hu_all' x
                    simpa [Line.eval, Boolean.interpretation, hw0, hw1, Bool.and_self] using h1
                  have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₁ hv₁D (Or.inl hv_pos)
                  refine hno_unary v₁ hvP (Or.inl fun k hlo hhi => ?_)
                  have h1 := hu_k' k hlo hhi
                  simpa [Line.eval, Boolean.interpretation, hw0, hw1, Bool.and_self] using h1
                · have hand_k : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
                      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁ &&
                       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂) =
                      k.testBit j.val := by
                    intro k hlo hhi
                    have h1 := hu_k' k hlo hhi
                    simpa [Line.eval, Boolean.interpretation, hw0, hw1] using h1
                  have hand_k_comm : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
                      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂ &&
                       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁) =
                      k.testBit j.val := fun k hlo hhi => by rw [Bool.and_comm]; exact hand_k k hlo hhi
                  have h_one_pure := secp256k1_exact_output_no_double_mixed C hC j u v₁ v₂ hu
                    hv₁D hv₂D ⟨.and, wiresu, Or.inl rfl, hlu.symm, 0, 1, by decide, hw0, hw1⟩
                  by_cases hv₁P : v₁ ∈ D₂P
                  · have hv₁P' : v₁ ∈ P' := hnot_S1_and v₁ v₂ hv₁P hand_k
                    by_cases hv₂P : v₂ ∈ D₂P
                    · have hv₂P' : v₂ ∈ P' := hnot_S1_and v₂ v₁ hv₂P hand_k_comm
                      by_cases hlt : v₁ < v₂
                      · refine ⟨(v₁, v₂), Finset.mem_union_left _
                            (Finset.mem_offDiag.mpr ⟨hv₁P', hv₂P', heq⟩), fun k hlo hhi => ?_⟩
                        simp only [evalBinaryPureMixedTag, D₂P] at hv₂P ⊢
                        simp only [hv₂P, ↓reduceIte, hlt]
                        exact hand_k k hlo hhi
                      · have hlt' : v₂ < v₁ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
                        refine ⟨(v₂, v₁), Finset.mem_union_left _
                            (Finset.mem_offDiag.mpr ⟨hv₂P', hv₁P', Ne.symm heq⟩), fun k hlo hhi => ?_⟩
                        simp only [evalBinaryPureMixedTag, D₂P] at hv₁P ⊢
                        simp only [hv₁P, ↓reduceIte, hlt']
                        exact hand_k_comm k hlo hhi
                    · have hv₂M : v₂ ∈ D₂M := Finset.mem_sdiff.mpr ⟨hv₂D, hv₂P⟩
                      have hidx1 : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                          (C.program.lines u).wires idx = Wire.gate v₂ := by
                        rw [← hlu]; exact ⟨1, hw1⟩
                      rcases hidx1 with ⟨idx1, hidx1⟩
                      have hop2 : (C.program.lines v₂).op = Boolean.Op.or := by
                        rcases secp256k1_exact_output_mixed_op_forced C hC j u v₂ hu idx1 hidx1 hv₂M with
                          ⟨_, hor⟩ | ⟨hbad, _⟩
                        · exact hor
                        · rw [← hlu] at hbad; cases hbad
                      refine ⟨(v₁, v₂), Finset.mem_union_right _
                          (Finset.mem_product.mpr ⟨hv₁P', hv₂M⟩), fun k hlo hhi => ?_⟩
                      simp only [evalBinaryPureMixedTag, D₂P] at hv₂P ⊢
                      simp only [hv₂P, ↓reduceIte, hop2]
                      exact hand_k k hlo hhi
                  · have hv₂P : v₂ ∈ D₂P := h_one_pure.resolve_left hv₁P
                    have hv₂P' : v₂ ∈ P' := hnot_S1_and v₂ v₁ hv₂P hand_k_comm
                    have hv₁M : v₁ ∈ D₂M := Finset.mem_sdiff.mpr ⟨hv₁D, hv₁P⟩
                    have hidx0 : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idx = Wire.gate v₁ := by
                      rw [← hlu]; exact ⟨0, hw0⟩
                    rcases hidx0 with ⟨idx0, hidx0⟩
                    have hop1 : (C.program.lines v₁).op = Boolean.Op.or := by
                      rcases secp256k1_exact_output_mixed_op_forced C hC j u v₁ hu idx0 hidx0 hv₁M with
                        ⟨_, hor⟩ | ⟨hbad, _⟩
                      · exact hor
                      · rw [← hlu] at hbad; cases hbad
                    refine ⟨(v₂, v₁), Finset.mem_union_right _
                        (Finset.mem_product.mpr ⟨hv₂P', hv₁M⟩), fun k hlo hhi => ?_⟩
                    simp only [evalBinaryPureMixedTag, D₂P] at hv₁P ⊢
                    simp only [hv₁P, ↓reduceIte, hop1]
                    exact hand_k_comm k hlo hhi
              · exfalso
                have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                    C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                  intro x haff
                  have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
                      C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                      evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                  rw [ht1 _ haff, Bool.and_true, hw0] at h1
                  exact h1
                have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₁ hv₁D (Or.inl hv_pos)
                refine hno_unary v₁ hvP (Or.inl fun k hlo hhi => ?_)
                have h1 := hv_pos (k : ZMod n) (hvalid_aff k hlo hhi)
                rw [h1]
                have hk := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
                simpa [encodeNat] using hk
              · cases hbad
            · rcases hcls' 1 with ⟨v₂, hv₂D, hw1⟩ | ⟨_, ht1⟩ | ⟨hbad, _⟩
              · exfalso
                have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                    C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₂ =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                  intro x haff
                  have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
                      C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                      evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                  rw [ht0 _ haff, Bool.true_and, hw1] at h1
                  exact h1
                have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₂ hv₂D (Or.inl hv_pos)
                refine hno_unary v₂ hvP (Or.inl fun k hlo hhi => ?_)
                have h1 := hv_pos (k : ZMod n) (hvalid_aff k hlo hhi)
                rw [h1]
                have hk := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
                simpa [encodeNat] using hk
              · exfalso
                obtain ⟨x, haff, hout, _⟩ :=
                  exists_exact_bit_false_single_true_aff hC j ⟨1, by decide⟩ (by decide)
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
                    C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                    evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                rw [ht0 _ haff, ht1 _ haff, Bool.true_and, hout] at h1
                exact Bool.noConfusion h1
              · cases hbad
            · cases hbad
        | or =>
            rcases hcls' 0 with ⟨v₁, hv₁D, hw0⟩ | ⟨hbad, _⟩ | ⟨_, hf0⟩
            · rcases hcls' 1 with ⟨v₂, hv₂D, hw1⟩ | ⟨hbad, _⟩ | ⟨_, hf1⟩
              · by_cases heq : v₁ = v₂
                · subst heq
                  exfalso
                  have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                      C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ =
                        evalBool C (encodeSecpPoint (x • gen)) j := by
                    intro x _
                    have h1 := hu_all' x
                    simpa [Line.eval, Boolean.interpretation, hw0, hw1, Bool.or_self] using h1
                  have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₁ hv₁D (Or.inl hv_pos)
                  refine hno_unary v₁ hvP (Or.inl fun k hlo hhi => ?_)
                  have h1 := hu_k' k hlo hhi
                  simpa [Line.eval, Boolean.interpretation, hw0, hw1, Bool.or_self] using h1
                · have hor_k : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
                      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁ ||
                       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂) =
                      k.testBit j.val := by
                    intro k hlo hhi
                    have h1 := hu_k' k hlo hhi
                    simpa [Line.eval, Boolean.interpretation, hw0, hw1] using h1
                  have hor_k_comm : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
                      (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₂ ||
                       C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v₁) =
                      k.testBit j.val := fun k hlo hhi => by rw [Bool.or_comm]; exact hor_k k hlo hhi
                  have h_one_pure := secp256k1_exact_output_no_double_mixed C hC j u v₁ v₂ hu
                    hv₁D hv₂D ⟨.or, wiresu, Or.inr rfl, hlu.symm, 0, 1, by decide, hw0, hw1⟩
                  by_cases hv₁P : v₁ ∈ D₂P
                  · have hv₁P' : v₁ ∈ P' := hnot_S1_or v₁ v₂ hv₁P hor_k
                    by_cases hv₂P : v₂ ∈ D₂P
                    · have hv₂P' : v₂ ∈ P' := hnot_S1_or v₂ v₁ hv₂P hor_k_comm
                      by_cases hlt : v₁ < v₂
                      · have hnlt' : ¬(v₂ < v₁) := not_lt.mpr (le_of_lt hlt)
                        refine ⟨(v₂, v₁), Finset.mem_union_left _
                            (Finset.mem_offDiag.mpr ⟨hv₂P', hv₁P', Ne.symm heq⟩), fun k hlo hhi => ?_⟩
                        simp only [evalBinaryPureMixedTag, D₂P] at hv₁P ⊢
                        simp only [hv₁P, ↓reduceIte, hnlt']
                        exact hor_k_comm k hlo hhi
                      · refine ⟨(v₁, v₂), Finset.mem_union_left _
                            (Finset.mem_offDiag.mpr ⟨hv₁P', hv₂P', heq⟩), fun k hlo hhi => ?_⟩
                        simp only [evalBinaryPureMixedTag, D₂P] at hv₂P ⊢
                        simp only [hv₂P, ↓reduceIte, hlt]
                        exact hor_k k hlo hhi
                    · have hv₂M : v₂ ∈ D₂M := Finset.mem_sdiff.mpr ⟨hv₂D, hv₂P⟩
                      have hidx1 : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                          (C.program.lines u).wires idx = Wire.gate v₂ := by
                        rw [← hlu]; exact ⟨1, hw1⟩
                      rcases hidx1 with ⟨idx1, hidx1⟩
                      have hop2 : (C.program.lines v₂).op = Boolean.Op.and := by
                        rcases secp256k1_exact_output_mixed_op_forced C hC j u v₂ hu idx1 hidx1 hv₂M with
                          ⟨hbad, _⟩ | ⟨_, hand⟩
                        · rw [← hlu] at hbad; cases hbad
                        · exact hand
                      have hne_or : (C.program.lines v₂).op ≠ Boolean.Op.or := by rw [hop2]; decide
                      refine ⟨(v₁, v₂), Finset.mem_union_right _
                          (Finset.mem_product.mpr ⟨hv₁P', hv₂M⟩), fun k hlo hhi => ?_⟩
                      simp only [evalBinaryPureMixedTag, D₂P] at hv₂P ⊢
                      simp only [hv₂P, ↓reduceIte, hne_or]
                      exact hor_k k hlo hhi
                  · have hv₂P : v₂ ∈ D₂P := h_one_pure.resolve_left hv₁P
                    have hv₂P' : v₂ ∈ P' := hnot_S1_or v₂ v₁ hv₂P hor_k_comm
                    have hv₁M : v₁ ∈ D₂M := Finset.mem_sdiff.mpr ⟨hv₁D, hv₁P⟩
                    have hidx0 : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idx = Wire.gate v₁ := by
                      rw [← hlu]; exact ⟨0, hw0⟩
                    rcases hidx0 with ⟨idx0, hidx0⟩
                    have hop1 : (C.program.lines v₁).op = Boolean.Op.and := by
                      rcases secp256k1_exact_output_mixed_op_forced C hC j u v₁ hu idx0 hidx0 hv₁M with
                        ⟨hbad, _⟩ | ⟨_, hand⟩
                      · rw [← hlu] at hbad; cases hbad
                      · exact hand
                    have hne_or : (C.program.lines v₁).op ≠ Boolean.Op.or := by rw [hop1]; decide
                    refine ⟨(v₂, v₁), Finset.mem_union_right _
                        (Finset.mem_product.mpr ⟨hv₂P', hv₁M⟩), fun k hlo hhi => ?_⟩
                    simp only [evalBinaryPureMixedTag, D₂P] at hv₁P ⊢
                    simp only [hv₁P, ↓reduceIte, hne_or]
                    exact hor_k_comm k hlo hhi
              · cases hbad
              · exfalso
                have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                    C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₁ =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                  intro x haff
                  have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
                      C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                      evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                  rw [hf1 _ haff, Bool.or_false, hw0] at h1
                  exact h1
                have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₁ hv₁D (Or.inl hv_pos)
                refine hno_unary v₁ hvP (Or.inl fun k hlo hhi => ?_)
                have h1 := hv_pos (k : ZMod n) (hvalid_aff k hlo hhi)
                rw [h1]
                have hk := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
                simpa [encodeNat] using hk
            · cases hbad
            · rcases hcls' 1 with ⟨v₂, hv₂D, hw1⟩ | ⟨hbad, _⟩ | ⟨_, hf1⟩
              · exfalso
                have hv_pos : ∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
                    C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v₂ =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                  intro x haff
                  have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
                      C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                      evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                  rw [hf0 _ haff, Bool.false_or, hw1] at h1
                  exact h1
                have hvP := secp256k1_exact_output_unary_or_id_child_pure C hC j v₂ hv₂D (Or.inl hv_pos)
                refine hno_unary v₂ hvP (Or.inl fun k hlo hhi => ?_)
                have h1 := hv_pos (k : ZMod n) (hvalid_aff k hlo hhi)
                rw [h1]
                have hk := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
                simpa [encodeNat] using hk
              · cases hbad
              · exfalso
                obtain ⟨x, haff, hout, _⟩ :=
                  exists_exact_bit_true_single_false_aff hC j ⟨1, by decide⟩ (by decide)
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
                    C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                    evalBool C (encodeSecpPoint (x • gen)) j := hu_all' x
                rw [hf0 _ haff, hf1 _ haff, Bool.false_or, hout] at h1
                exact Bool.noConfusion h1
  have hJ₂_le : J₂.card ≤ T₂.card := by
    let g : Fin 256 → Fin C.size × Fin C.size := fun j =>
      if hj : j ∈ J₂ then Classical.choose (htag_J₂ j hj)
      else (⟨0, by have := secp256k1_exact_size_ge_392 C hC; omega⟩,
            ⟨0, by have := secp256k1_exact_size_ge_392 C hC; omega⟩)
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe] at hj ⊢
      simp only [g, hj, ↓reduceDIte]
      exact (Classical.choose_spec (htag_J₂ j hj)).1
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe] at hj₁ hj₂
      simp only [g, hj₁, hj₂, ↓reduceDIte] at hEq
      by_contra hne
      obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits_cdp j₁ j₂ hne true false
      have h1 := (Classical.choose_spec (htag_J₂ j₁ hj₁)).2 k hlo hhi
      have h2 := (Classical.choose_spec (htag_J₂ j₂ hj₂)).2 k hlo hhi
      rw [hEq] at h1
      rw [hb1] at h1; rw [hb2] at h2; rw [h1] at h2
      exact Bool.noConfusion h2
  have hJ_sum : J₁.card + J₂.card = 256 := by
    have hsub : J₁ ⊆ Finset.univ := Finset.subset_univ J₁
    rw [Finset.card_sdiff_of_subset hsub]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
    omega
  change 256 ≤ S₁.card + (P'.card * P'.card - P'.card) + P'.card * D₂M.card
  omega

/-- **Pure/Mixed Pigeonhole (`256 ≤ p * (p + m + 1)`):**
Corollary of `secp256k1_exact_pure_mixed_pigeonhole_sharp`. -/
theorem secp256k1_exact_pure_mixed_pigeonhole (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    256 ≤ (internalDepthGeTwoPureGates C).card *
      ((internalDepthGeTwoPureGates C).card + (internalDepthGeTwoMixedGates C).card + 1) := by
  obtain ⟨s₁, p', hsp, hbound⟩ := secp256k1_exact_pure_mixed_pigeonhole_sharp C hC
  set p := (internalDepthGeTwoPureGates C).card
  set m := (internalDepthGeTwoMixedGates C).card
  have h1 : p' * p' - p' ≤ p' * p' := Nat.sub_le _ _
  have h2 : p' ≤ p := by omega
  have h3 : s₁ ≤ p := by omega
  have h4 : p' * p' ≤ p * p := Nat.mul_le_mul h2 h2
  have h5 : p' * m ≤ p * m := Nat.mul_le_mul_right m h2
  have h6 : p * (p + m + 1) = p * p + p * m + p := by ring
  omega

/-- **Sharpened Pure/Mixed Weight Bound (`33 ≤ 2 * p + m`):**
Every exact `secp256k1` circuit satisfies `33 ≤ 2 * |D₂P| + |D₂M|`. -/
theorem secp256k1_exact_two_pure_add_mixed_ge_33 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    33 ≤ 2 * (internalDepthGeTwoPureGates C).card + (internalDepthGeTwoMixedGates C).card := by
  obtain ⟨s₁, p', hsp, hbound⟩ := secp256k1_exact_pure_mixed_pigeonhole_sharp C hC
  set p := (internalDepthGeTwoPureGates C).card
  set m := (internalDepthGeTwoMixedGates C).card
  by_contra hlt
  have hle32 : 2 * s₁ + 2 * p' + m ≤ 32 := by omega
  by_cases hp0 : p' = 0
  · subst hp0
    simp only [Nat.mul_zero, Nat.zero_sub, add_zero] at hbound
    omega
  · have hp1 : 1 ≤ p' := by omega
    have hsub : p' * p' - p' + p' = p' * p' := by
      have : p' ≤ p' * p' := Nat.le_mul_self p'
      omega
    have hquad : 4 * (s₁ + (p' * p' - p') + p' * m) ≤ 961 := by
      zify [Nat.le_mul_self p'] at hbound ⊢
      have hz32 : (2 * (s₁ : ℤ) + 2 * (p' : ℤ) + (m : ℤ)) ≤ 32 := by exact_mod_cast hle32
      have hzs1 : (0 : ℤ) ≤ (s₁ : ℤ) := Int.natCast_nonneg s₁
      have hzp1 : (1 : ℤ) ≤ (p' : ℤ) := by exact_mod_cast hp1
      have hzm : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have hrem : (2 * (p' : ℤ) + (m : ℤ) - 1) ≤ 31 - 2 * (s₁ : ℤ) := by linarith
      have hnn1 : 0 ≤ 2 * (p' : ℤ) + (m : ℤ) - 1 := by linarith
      have hsq1 : (2 * (p' : ℤ) + (m : ℤ) - 1) ^ 2 ≤ (31 - 2 * (s₁ : ℤ)) ^ 2 := by nlinarith
      have hsq2 : 4 * (p' : ℤ) * ((p' : ℤ) - 1 + (m : ℤ)) ≤ (2 * (p' : ℤ) + (m : ℤ) - 1) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℤ) - 1)]
      have hs1_le15 : (s₁ : ℤ) ≤ 15 := by linarith
      nlinarith
    omega

/-- Corollary (`32 ≤ 2 * p + m`). -/
theorem secp256k1_exact_two_pure_add_mixed_ge_32 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    32 ≤ 2 * (internalDepthGeTwoPureGates C).card + (internalDepthGeTwoMixedGates C).card :=
  le_trans (by decide : 32 ≤ 33) (secp256k1_exact_two_pure_add_mixed_ge_33 C hC)

/-- **Headline Concrete `secp256k1` Gate-Count Lower Bound with Unary Accounting (`801 + |D₁U| ≤ 2 * C.size`):** -/
theorem secp256k1_exact_size_ge_401_add_unary (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    801 + (internalDepthOneUnaryGates C).card ≤ 2 * C.size := by
  have hsum := circuit_size_eq_layer_sum C
  have hO := secp256k1_exact_outputGates_card C hC
  have hcap := secp256k1_exact_layer_input_capacity C hC
  have hpm := secp256k1_exact_two_pure_add_mixed_ge_33 C hC
  have hsub : internalDepthGeTwoPureGates C ⊆ internalDepthGeTwoGates C := Finset.filter_subset _ _
  have hsdiff : (internalDepthGeTwoMixedGates C).card =
      (internalDepthGeTwoGates C).card - (internalDepthGeTwoPureGates C).card :=
    Finset.card_sdiff_of_subset hsub
  have hle : (internalDepthGeTwoPureGates C).card ≤ (internalDepthGeTwoGates C).card :=
    Finset.card_le_card hsub
  omega

/-- Corollary (`800 + (internalDepthOneUnaryGates C).card ≤ 2 * C.size`). -/
theorem secp256k1_exact_size_ge_400_add_unary (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    800 + (internalDepthOneUnaryGates C).card ≤ 2 * C.size := by
  have h := secp256k1_exact_size_ge_401_add_unary C hC
  omega

/-- **Headline Unconditional Concrete `secp256k1` Gate Floor Breaking the `400`-Gate Barrier (`401 ≤ C.size`):**
Every unrestricted `Cslib` De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 513 256` solving
Bitcoin's concrete `secp256k1` ECDLP (`SolvesSecpExact C`) MUST have at least **`401`** gates
(`401 ≤ C.size`), beating `ConcreteCircuitPush`'s `392` by `+9` gates unconditionally. -/
theorem secp256k1_exact_size_ge_401 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    401 ≤ C.size := by
  have h := secp256k1_exact_size_ge_401_add_unary C hC
  omega

/-- **Unconditional `400`-Gate Barrier Theorem (`400 ≤ C.size`):**
Every exact `secp256k1` `BoolCircuit 513 256` satisfies `400 ≤ C.size`. -/
theorem secp256k1_exact_size_ge_400 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    400 ≤ C.size :=
  le_trans (by decide : 400 ≤ 401) (secp256k1_exact_size_ge_401 C hC)

/-! ## Part 2: Unconditional Depth `≥ 9` on Concrete `secp256k1` Curve Membership & Depth `≥ k + 1` on `2^k`-Point Summation -/

/-- Returns `true` iff any gate reachable from wire `w` in `P` has op `.not` or `.const`. -/
def wireHasNotOrConst {m : ℕ} : ∀ {g : ℕ}, Program Boolean.signature m g → Wire m g → Bool
  | 0, .empty, _ => false
  | _, .gate P line, w =>
      Wire.lastCases
        (match line with
         | ⟨.const _, _⟩ => true
         | ⟨.not, _⟩ => true
         | ⟨.and, wires⟩ => wireHasNotOrConst P (wires 0) || wireHasNotOrConst P (wires 1)
         | ⟨.or, wires⟩ => wireHasNotOrConst P (wires 0) || wireHasNotOrConst P (wires 1))
        (wireHasNotOrConst P)
        w

private theorem wire_lastCases_castSucc_cdp {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α)
    (w : Wire m g) : Wire.lastCases last f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

private theorem wire_lastCases_gate_last_cdp {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α) :
    Wire.lastCases last f (.gate (Fin.last g)) = last := by
  simp [Wire.lastCases]

private theorem wireHasNotOrConst_gate_last {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) :
    wireHasNotOrConst (P.gate line) (.gate (Fin.last g)) =
      match line with
      | ⟨.const _, _⟩ => true
      | ⟨.not, _⟩ => true
      | ⟨.and, wires⟩ => wireHasNotOrConst P (wires 0) || wireHasNotOrConst P (wires 1)
      | ⟨.or, wires⟩ => wireHasNotOrConst P (wires 0) || wireHasNotOrConst P (wires 1) := by
  rw [wireHasNotOrConst.eq_def]
  simp [Wire.lastCases]

private theorem wireHasNotOrConst_gate_castSucc {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (w : Wire m g) :
    wireHasNotOrConst (P.gate line) w.castSucc = wireHasNotOrConst P w := by
  rw [wireHasNotOrConst.eq_def]
  exact wire_lastCases_castSucc_cdp _ _ w

/-- **Strict Cone-Support Deficit Under `.not`/`.const`:**
If wire `w` reaches any `.not` or `.const` gate, its input support is STRICTLY smaller than
`2 ^ (P.wireDepths w)`. -/
theorem wireSupport_card_lt_two_pow_depth_of_hasNotOrConst {m g : ℕ}
    (P : Program Boolean.signature m g) (w : Wire m g)
    (h : wireHasNotOrConst P w = true) :
    (P.wireSupport w).card < 2 ^ (P.wireDepths w) := by
  induction P with
  | empty => simp [wireHasNotOrConst] at h
  | @gate g P line ih =>
      refine Wire.lastCases ?_ (fun w' => ?_) w h
      · intro hlast
        rw [wireHasNotOrConst_gate_last] at hlast
        rw [Program.wireSupport_gate_last, Program.wireDepths_gateWire, Program.depths_gate_last]
        have hpos : 0 < line.depth P.wireDepths := Line.depth_pos line P.wireDepths
        set d := line.depth P.wireDepths - 1 with hd_def
        have hdeq : line.depth P.wireDepths = d + 1 := by omega
        have hargs_le : ∀ idx : Fin (Boolean.signature.Arity line.op),
            P.wireDepths (line.wires idx) ≤ d :=
          (Line.depth_le_add_one_iff line P.wireDepths (d := d)).mp (by omega)
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ =>
            have hempty : Line.inputSupport (⟨.const _, wires⟩ : Line Boolean.signature m g)
                P.wireSupport = ∅ := by
              ext a; simp [Line.inputSupport]
            rw [hempty, Finset.card_empty]
            exact Nat.pow_pos (by decide : 0 < 2)
        | not =>
            have hcard : (Line.inputSupport (⟨.not, wires⟩ : Line Boolean.signature m g)
                P.wireSupport).card ≤ (P.wireSupport (wires 0)).card := by
              unfold Line.inputSupport
              calc _ ≤ ∑ idx : Fin 1, (P.wireSupport (wires idx)).card := Finset.card_biUnion_le
                _ = (P.wireSupport (wires 0)).card := by simp
            have hle : (P.wireSupport (wires 0)).card ≤ 2 ^ d :=
              le_trans (program_wireSupport_card_le_pow_depth P (wires 0))
                (Nat.pow_le_pow_right (by decide) (hargs_le 0))
            have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
            rw [hdeq, pow_succ']
            omega
        | and =>
            simp only [Bool.or_eq_true] at hlast
            have hcard : (Line.inputSupport (⟨.and, wires⟩ : Line Boolean.signature m g)
                P.wireSupport).card ≤
                (P.wireSupport (wires 0)).card + (P.wireSupport (wires 1)).card := by
              unfold Line.inputSupport
              calc _ ≤ ∑ idx : Fin 2, (P.wireSupport (wires idx)).card := Finset.card_biUnion_le
                _ = (P.wireSupport (wires 0)).card + (P.wireSupport (wires 1)).card :=
                    Fin.sum_univ_two _
            rw [hdeq, pow_succ']
            rcases hlast with h0 | h1
            · have hlt0 : (P.wireSupport (wires 0)).card < 2 ^ d :=
                lt_of_lt_of_le (ih (wires 0) h0) (Nat.pow_le_pow_right (by decide) (hargs_le 0))
              have hle1 : (P.wireSupport (wires 1)).card ≤ 2 ^ d :=
                le_trans (program_wireSupport_card_le_pow_depth P (wires 1))
                  (Nat.pow_le_pow_right (by decide) (hargs_le 1))
              omega
            · have hle0 : (P.wireSupport (wires 0)).card ≤ 2 ^ d :=
                le_trans (program_wireSupport_card_le_pow_depth P (wires 0))
                  (Nat.pow_le_pow_right (by decide) (hargs_le 0))
              have hlt1 : (P.wireSupport (wires 1)).card < 2 ^ d :=
                lt_of_lt_of_le (ih (wires 1) h1) (Nat.pow_le_pow_right (by decide) (hargs_le 1))
              omega
        | or =>
            simp only [Bool.or_eq_true] at hlast
            have hcard : (Line.inputSupport (⟨.or, wires⟩ : Line Boolean.signature m g)
                P.wireSupport).card ≤
                (P.wireSupport (wires 0)).card + (P.wireSupport (wires 1)).card := by
              unfold Line.inputSupport
              calc _ ≤ ∑ idx : Fin 2, (P.wireSupport (wires idx)).card := Finset.card_biUnion_le
                _ = (P.wireSupport (wires 0)).card + (P.wireSupport (wires 1)).card :=
                    Fin.sum_univ_two _
            rw [hdeq, pow_succ']
            rcases hlast with h0 | h1
            · have hlt0 : (P.wireSupport (wires 0)).card < 2 ^ d :=
                lt_of_lt_of_le (ih (wires 0) h0) (Nat.pow_le_pow_right (by decide) (hargs_le 0))
              have hle1 : (P.wireSupport (wires 1)).card ≤ 2 ^ d :=
                le_trans (program_wireSupport_card_le_pow_depth P (wires 1))
                  (Nat.pow_le_pow_right (by decide) (hargs_le 1))
              omega
            · have hle0 : (P.wireSupport (wires 0)).card ≤ 2 ^ d :=
                le_trans (program_wireSupport_card_le_pow_depth P (wires 0))
                  (Nat.pow_le_pow_right (by decide) (hargs_le 0))
              have hlt1 : (P.wireSupport (wires 1)).card < 2 ^ d :=
                lt_of_lt_of_le (ih (wires 1) h1) (Nat.pow_le_pow_right (by decide) (hargs_le 1))
              omega
      · intro hcast
        rw [wireHasNotOrConst_gate_castSucc] at hcast
        rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
        exact ih w' hcast

/-- Any wire `w` reaching zero `.not` and `.const` gates computes a monotone Boolean function. -/
theorem eval_monotone_of_not_hasNotOrConst {m g : ℕ} (P : Program Boolean.signature m g)
    (w : Wire m g) (h : wireHasNotOrConst P w = false)
    {x y : Fin m → Bool} (hxy : ∀ i : Fin m, x i ≤ y i) :
    P.trace Boolean.interpretation x w ≤ P.trace Boolean.interpretation y w := by
  induction P with
  | empty =>
      cases w with
      | input a => exact hxy a
      | gate u => exact Fin.elim0 u
  | @gate g P line ih =>
      refine Wire.lastCases ?_ (fun w' => ?_) w h
      · intro hlast
        rw [wireHasNotOrConst_gate_last] at hlast
        simp only [Program.trace_gateWire, Program.gateFunction_gate_last]
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ => cases hlast
        | not => cases hlast
        | and =>
            simp only [Bool.or_eq_false_iff] at hlast
            have h0 := ih (wires 0) hlast.1
            have h1 := ih (wires 1) hlast.2
            change (P.trace Boolean.interpretation x (wires 0) &&
                    P.trace Boolean.interpretation x (wires 1)) ≤
                   (P.trace Boolean.interpretation y (wires 0) &&
                    P.trace Boolean.interpretation y (wires 1))
            revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
        | or =>
            simp only [Bool.or_eq_false_iff] at hlast
            have h0 := ih (wires 0) hlast.1
            have h1 := ih (wires 1) hlast.2
            change (P.trace Boolean.interpretation x (wires 0) ||
                    P.trace Boolean.interpretation x (wires 1)) ≤
                   (P.trace Boolean.interpretation y (wires 0) ||
                    P.trace Boolean.interpretation y (wires 1))
            revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
      · intro hcast
        rw [wireHasNotOrConst_gate_castSucc] at hcast
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact ih w' hcast

/-- Every essential coordinate of a single-output circuit belongs to the output wire's support. -/
theorem mem_wireSupport_of_sensitive {m : ℕ} (C : BoolCircuit m 1)
    (f : (Fin m → Bool) → Bool) (hcomp : ∀ x, evalBool C x 0 = f x)
    (i : Fin m) (hsens : ∃ x : Fin m → Bool, f (flip i x) ≠ f x) :
    i ∈ C.program.wireSupport (C.outputs 0) := by
  by_contra hnot
  rcases hsens with ⟨x, hne⟩
  have hagree : ∀ j ∈ (C.inputSupport : Set (Fin m)), flip i x j = x j := by
    intro j hj
    have hj0 : j ∈ C.program.wireSupport (C.outputs 0) := by
      obtain ⟨k, hk⟩ := Circuit.mem_inputSupport.mp hj
      have hk0 : k = 0 := Subsingleton.elim k 0
      rwa [hk0] at hk
    have hji : j ≠ i := fun hEq => hnot (hEq ▸ hj0)
    exact flip_apply_ne i x j hji
  have hev := congrFun (C.dependsOn_eval Boolean.interpretation hagree) 0
  change evalBool C (flip i x) 0 = evalBool C x 0 at hev
  rw [hcomp, hcomp] at hev
  exact hne hev

/-- **General Zero-`.not` Full-Binary-Tree Depth Theorem (`cslib_depth_ge_log_add_one_of_full_support_nonmonotone`):**
Every unrestricted `Cslib` `BoolCircuit (2 ^ k) 1` computing a non-monotone Boolean function `f`
that depends on ALL `2 ^ k` input coordinates satisfies **`k + 1 ≤ C.outputDepths 0`** and
**`k + 1 ≤ C.depth`**. -/
theorem cslib_depth_ge_log_add_one_of_full_support_nonmonotone {k : ℕ}
    (C : BoolCircuit (2 ^ k) 1) (f : (Fin (2 ^ k) → Bool) → Bool)
    (hcomp : ∀ x, evalBool C x 0 = f x)
    (hfull : ∀ i : Fin (2 ^ k), ∃ x : Fin (2 ^ k) → Bool, f (flip i x) ≠ f x)
    (hnonmono : ∃ x y : Fin (2 ^ k) → Bool, (∀ i, x i ≤ y i) ∧ f x = true ∧ f y = false) :
    k + 1 ≤ C.outputDepths 0 ∧ k + 1 ≤ C.depth := by
  have hhas : wireHasNotOrConst C.program (C.outputs 0) = true := by
    cases hb : wireHasNotOrConst C.program (C.outputs 0)
    · exfalso
      rcases hnonmono with ⟨x, y, hxy, hfx, hfy⟩
      have hle := eval_monotone_of_not_hasNotOrConst C.program (C.outputs 0) hb hxy
      change evalBool C x 0 ≤ evalBool C y 0 at hle
      rw [hcomp x, hcomp y, hfx, hfy] at hle
      exact Bool.noConfusion (hle rfl)
    · rfl
  have hsup_eq : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact mem_wireSupport_of_sensitive C f hcomp i (hfull i)
  have hlt := wireSupport_card_lt_two_pow_depth_of_hasNotOrConst C.program (C.outputs 0) hhas
  rw [hsup_eq, Finset.card_univ, Fintype.card_fin] at hlt
  have hk_lt : k < C.outputDepths 0 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hle_out : k + 1 ≤ C.outputDepths 0 := Nat.succ_le_of_lt hk_lt
  exact ⟨hle_out, le_trans hle_out (Circuit.outputDepths_le_depth C 0)⟩

/-! ### 2a. Instantiation on Concrete 256-Bit Bitcoin `secp256k1` Curve Membership (`9 ≤ C.depth`) -/

/-- Fast `p ≡ 3 (mod 4)` quadratic-residue certificate: `y² ≡ x³ + 7 (mod p)` proves `isValidSecpXNat x = true`. -/
theorem isValidSecpXNat_of_sqRoot_cdp {x y : ℕ}
    (hxp : x < Secp256k1.p)
    (hsq : (y * y) % Secp256k1.p = (x * x % Secp256k1.p * x + 7) % Secp256k1.p) :
    isValidSecpXNat x = true := by
  rw [isValidSecpXNat_eq_true_iff]
  refine ⟨hxp, (y : ZMod Secp256k1.p), ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  change (y : ZMod Secp256k1.p) ^ 2 + 0 * _ * _ + 0 * _ =
    (x : ZMod Secp256k1.p) ^ 3 + 0 * _ + 0 * _ + 7
  have hcast := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hsq
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast
  linear_combination hcast

/-- Fast `p ≡ 3 (mod 4)` quadratic non-residue certificate: `w² ≡ -(x³ + 7) (mod p)` with
`x³ + 7 ≢ 0 (mod p)` proves `isValidSecpXNat x = false` with ZERO `powModFuel` calls! -/
theorem isValidSecpXNat_false_of_negSqRoot {x w : ℕ}
    (_hxp : x < Secp256k1.p)
    (hrne : (x * x % Secp256k1.p * x + 7) % Secp256k1.p ≠ 0)
    (hnsq : (w * w) % Secp256k1.p = Secp256k1.p - (x * x % Secp256k1.p * x + 7) % Secp256k1.p) :
    isValidSecpXNat x = false := by
  cases hv : isValidSecpXNat x
  · rfl
  · exfalso
    obtain ⟨_, y, heq⟩ := (isValidSecpXNat_eq_true_iff x).mp hv
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    set r : ℕ := (x * x % Secp256k1.p * x + 7) % Secp256k1.p
    have hr_lt : r < Secp256k1.p := Nat.mod_lt _ Secp256k1.p_prime.pos
    have hy2 : y ^ 2 = (r : ZMod Secp256k1.p) := by
      have hr_cast : (r : ZMod Secp256k1.p) = (x : ZMod Secp256k1.p) ^ 3 + 7 := by
        dsimp only [r]
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hr_cast]
      change y ^ 2 + 0 * (x : ZMod Secp256k1.p) * y + 0 * y =
        (x : ZMod Secp256k1.p) ^ 3 + 0 * (x : ZMod Secp256k1.p) ^ 2 + 0 * (x : ZMod Secp256k1.p) + 7 at heq
      linear_combination heq
    have hw2 : (w : ZMod Secp256k1.p) ^ 2 = -(r : ZMod Secp256k1.p) := by
      have hcast := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hnsq
      rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hr_lt), ZMod.natCast_self, zero_sub] at hcast
      push_cast at hcast
      linear_combination hcast
    have hr_z_ne : (r : ZMod Secp256k1.p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_zero] at hval
      exact hrne hval
    have hy_ne : y ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy2; exact hr_z_ne hy2.symm
    have hw_ne : (w : ZMod Secp256k1.p) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hw2
      exact hr_z_ne (neg_eq_zero.mp hw2.symm)
    have hq_ne : (w : ZMod Secp256k1.p) * y⁻¹ ≠ 0 := mul_ne_zero hw_ne (inv_ne_zero hy_ne)
    have hq2 : ((w : ZMod Secp256k1.p) * y⁻¹) ^ 2 = -1 := by
      rw [mul_pow, hw2, inv_pow, hy2]
      field_simp [hr_z_ne]
    have hfermat : ((w : ZMod Secp256k1.p) * y⁻¹) ^ (Secp256k1.p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one hq_ne
    have hexp : Secp256k1.p - 1 = 2 * ((Secp256k1.p - 1) / 2) := by decide
    have hodd : Odd ((Secp256k1.p - 1) / 2) := ⟨(Secp256k1.p - 3) / 4, by decide⟩
    rw [hexp, pow_mul, hq2, hodd.neg_one_pow] at hfermat
    have h2 : (2 : ZMod Secp256k1.p) = 0 := by linear_combination -hfermat
    have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h2
    have hle : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Secp256k1.p := by decide
    omega

private def cdpSqRoot1 : ℕ := 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE
private def cdpNegSqRoot5 : ℕ := 0x350AE3B48047ADACDEEA49FB8A0B289A94F726801078408ABA79631FA7A1B6BA

private theorem isValidSecpXNat_1_true : isValidSecpXNat 1 = true :=
  isValidSecpXNat_of_sqRoot_cdp (y := cdpSqRoot1) (by decide) (by decide)

private theorem isValidSecpXNat_5_false : isValidSecpXNat 5 = false :=
  isValidSecpXNat_false_of_negSqRoot (w := cdpNegSqRoot5) (by decide) (by decide) (by decide)

/-- Bitcoin's concrete `secp256k1` curve-membership predicate `isValidSecpXBool` is NOT monotone
(witnessed by `1 ≤ 5` bitwise: `1` is a valid `x`-coordinate, `5` is invalid). -/
theorem isValidSecpXBool_not_monotone :
    ∃ x y : Cube 256, (∀ i : Fin 256, x i ≤ y i) ∧
      isValidSecpXBool x = true ∧ isValidSecpXBool y = false := by
  refine ⟨encodeNat 256 1, encodeNat 256 5, ?_, ?_, ?_⟩
  · intro i
    unfold encodeNat
    by_cases hi : i.val = 0
    · rw [hi]; decide
    · have h1 : (1 : ℕ).testBit i.val = false := by
        have hlt : 1 < 2 ^ i.val := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_lt_two_pow hlt
      rw [h1]
      exact Bool.false_le _
  · unfold isValidSecpXBool
    rw [decodeNat_encodeNat 256 1 (by decide)]
    exact isValidSecpXNat_1_true
  · unfold isValidSecpXBool
    rw [decodeNat_encodeNat 256 5 (by decide)]
    exact isValidSecpXNat_5_false

/-- **Headline Unconditional Depth `≥ 9` on Concrete Bitcoin `secp256k1` Curve Membership:**
Every unrestricted `Cslib` De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 256 1` deciding
exact `secp256k1` curve membership `isValidSecpXBool` MUST have depth at least **`9`**
(`9 ≤ C.outputDepths 0` and `9 ≤ C.depth`). -/
theorem secp256k1_isValidSecpX_circuit_depth_ge_9 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    9 ≤ C.outputDepths 0 ∧ 9 ≤ C.depth := by
  have hfull : ∀ i : Fin 256, ∃ x : Cube 256, isValidSecpXBool (flip i x) ≠ isValidSecpXBool x := by
    intro i
    obtain ⟨xb, _, _, _, _, hne⟩ := secp256k1_isValidSecpX_all_256_coords_sensitive i
    exact ⟨xb, hne.symm⟩
  exact cslib_depth_ge_log_add_one_of_full_support_nonmonotone (k := 8) C isValidSecpXBool
    hcomp hfull isValidSecpXBool_not_monotone

/-! ### 2b. Unconditional Depth `≥ k + 1` on `2^k`-Point `secp256k1` Summation -/

private theorem parityFn_eq_countP_mod_two_cdp {m : ℕ} (x : Cube m) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;> simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

private theorem parityFn_flip_ne {m : ℕ} (i : Fin m) (x : Cube m) :
    parityFn m (flip i x) ≠ parityFn m x := by
  rw [parityFn_eq_countP_mod_two_cdp, parityFn_eq_countP_mod_two_cdp]
  have hgo : ∀ (l : List (Fin m)), l.Nodup → i ∈ l →
      ((l.countP fun j => flip i x j) + (l.countP fun j => x j)) % 2 = 1 := by
    intro l hnod hmem
    induction l with
    | nil => cases hmem
    | cons a rest ih =>
        rw [List.nodup_cons] at hnod
        simp only [List.countP_cons]
        by_cases hai : a = i
        · subst hai
          have hrest : (rest.countP fun j => flip a x j) = rest.countP fun j => x j := by
            refine List.countP_congr fun j hj => ?_
            have hne : j ≠ a := fun h => hnod.1 (h ▸ hj)
            simp [flip_apply_ne a x j hne]
          rw [hrest, flip_apply_same]
          cases x a <;> simp <;> omega
        · have hmem' : i ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hai)
          have hrec := ih hnod.2 hmem'
          rw [flip_apply_ne i x a hai]
          cases x a <;> simp <;> omega
  have hodd := hgo (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)
  intro hEq
  have hmod1 := Nat.mod_two_eq_zero_or_one ((List.finRange m).countP fun j => flip i x j)
  have hmod2 := Nat.mod_two_eq_zero_or_one ((List.finRange m).countP fun j => x j)
  rcases hmod1 with h1 | h1 <;> rcases hmod2 with h2 | h2
  · omega
  · rw [h1, h2] at hEq; exact Bool.noConfusion hEq
  · rw [h1, h2] at hEq; exact Bool.noConfusion hEq
  · omega

/-- Unconditional depth `≥ k + 1` for `2^k`-point `{0, G}` `secp256k1` summation parity (`1 ≤ k`). -/
theorem secp256k1_iterAdd_bitToSecp_pow2_depth_ge_k_add_one {k : ℕ}
    (hk : 1 ≤ k) (hm : 2 ^ k < Secp256k1.n)
    (C : BoolCircuit (2 ^ k) 1)
    (hcomp : ∀ x : Cube (2 ^ k),
      evalBool C x 0 =
        decide (secpDlog (secpIterAdd (2 ^ k) (fun i => bitToSecp (x i))) % 2 = 1)) :
    k + 1 ≤ C.outputDepths 0 ∧ k + 1 ≤ C.depth := by
  have hpar : ∀ x : Cube (2 ^ k), evalBool C x 0 = parityFn (2 ^ k) x := by
    intro x
    rw [hcomp x, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange (2 ^ k)).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two_cdp]
  have h2le : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let i0 : Fin (2 ^ k) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ k) := ⟨1, by omega⟩
  let x1 : Cube (2 ^ k) := fun i => decide (i = i0)
  let x2 : Cube (2 ^ k) := flip i1 x1
  have hne01 : i0 ≠ i1 := by
    intro h; have hval := congrArg Fin.val h; dsimp only [i0, i1] at hval; omega
  have hle12 : ∀ i : Fin (2 ^ k), x1 i ≤ x2 i := by
    intro i
    by_cases hi : i = i1
    · subst hi
      simp only [x2, flip_apply_same, x1, hne01.symm, decide_false, Bool.not_false]
      exact Bool.false_le true
    · simp only [x2, flip_apply_ne i1 x1 i hi]
      exact le_refl _
  have hfx0 : parityFn (2 ^ k) (fun _ => false) = false := by
    rw [parityFn_eq_countP_mod_two_cdp]; simp
  have hx1_eq : x1 = flip i0 (fun _ => false) := by
    funext i
    by_cases hi : i = i0
    · subst hi; simp [x1, flip_apply_same]
    · simp [x1, hi, flip_apply_ne i0 _ i hi]
  have hfx1 : parityFn (2 ^ k) x1 = true := by
    rw [hx1_eq]
    have hne := parityFn_flip_ne i0 (fun _ => false)
    rw [hfx0] at hne
    cases hp : parityFn (2 ^ k) (flip i0 (fun _ => false))
    · exact absurd hp hne
    · rfl
  have hfx2 : parityFn (2 ^ k) x2 = false := by
    have hne := parityFn_flip_ne i1 x1
    rw [hfx1] at hne
    cases hp : parityFn (2 ^ k) x2
    · rfl
    · exact absurd hp hne
  exact cslib_depth_ge_log_add_one_of_full_support_nonmonotone C (parityFn (2 ^ k)) hpar
    (fun i => ⟨fun _ => false, parityFn_flip_ne i _⟩)
    ⟨x1, x2, hle12, hfx1, hfx2⟩

/-- `simplifyProgram` never increases wire depth. -/
theorem simplifyProgram_wireDepths_le {m m' : ℕ} (inMap : Fin m → Bool ⊕ Fin m') :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (w : Wire m g)
      (w' : Wire m' (simplifyProgram inMap p).size),
      (simplifyProgram inMap p).env w = .inr w' →
      (simplifyProgram inMap p).program.wireDepths w' ≤ p.wireDepths w
  | 0, .empty, w, w', henv => by
      cases w with
      | input i =>
          change Sum.map id Wire.input (inMap i) = .inr w' at henv
          cases hm : inMap i with
          | inl b => rw [hm] at henv; cases henv
          | inr j =>
              rw [hm] at henv
              simp only [Sum.map_inr, Sum.inr.injEq] at henv
              subst henv
              simp [Program.wireDepths]
      | gate u => exact Fin.elim0 u
  | g + 1, .gate p line, w, w', henv => by
      let prev := simplifyProgram inMap p
      have hih : ∀ (u : Wire m g) (u' : Wire m' prev.size),
          prev.env u = .inr u' → prev.program.wireDepths u' ≤ p.wireDepths u :=
        simplifyProgram_wireDepths_le inMap p
      have harg_lt : ∀ idx : Fin (Boolean.signature.Arity line.op),
          p.wireDepths (line.wires idx) + 1 ≤ line.depth p.wireDepths := by
        intro idx
        have hpos : 0 < line.depth p.wireDepths := Line.depth_pos line p.wireDepths
        have hle := (Line.depth_le_add_one_iff line p.wireDepths
          (d := line.depth p.wireDepths - 1)).mp (by omega) idx
        omega
      let mkS (res : SimplifyLineResult m' prev.size) : SimplifiedProgram m m' (g + 1) :=
        match res with
        | .elim val =>
            { size := prev.size
              program := prev.program
              env := Wire.lastCases val prev.env
              eliminated := insert (Fin.last g) (prev.eliminated.map Fin.castSuccEmb) }
        | .keep line' =>
            { size := prev.size + 1
              program := prev.program.gate line'
              env := Wire.lastCases (.inr (.gate (Fin.last prev.size)))
                (fun u => Sum.map id Wire.castSucc (prev.env u))
              eliminated := prev.eliminated.map Fin.castSuccEmb }
      have hstep : ∀ (res : SimplifyLineResult m' prev.size),
          simplifyLine prev.env line = res →
          ∀ (w' : Wire m' (mkS res).size),
            (mkS res).env w = Sum.inr w' →
            (mkS res).program.wireDepths w' ≤ (p.gate line).wireDepths w := by
        intro res hsimp w' henv'
        cases res with
        | elim val =>
            dsimp only [mkS] at henv' ⊢
            refine Wire.lastCases ?_ (fun u => ?_) w henv'
            · intro hlast
              rw [wire_lastCases_gate_last_cdp] at hlast
              rw [Program.wireDepths_gateWire, Program.depths_gate_last]
              rcases line with ⟨op, wires⟩
              cases op with
              | const _ => simp [simplifyLine] at hsimp; rw [← hsimp] at hlast; cases hlast
              | not =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl _ => simp [h0] at hsimp; rw [← hsimp] at hlast; cases hlast
                  | inr _ => simp [h0] at hsimp
              | and =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl b0 =>
                      cases b0
                      · simp [h0] at hsimp; rw [← hsimp] at hlast; cases hlast
                      · cases h1 : prev.env (wires 1) with
                        | inl b1 => cases b1 <;> simp [h0, h1] at hsimp <;> rw [← hsimp] at hlast <;> cases hlast
                        | inr u1 =>
                            have h1le := hih (wires 1) u1 h1
                            have hlt1 := harg_lt 1; dsimp only at hlt1
                            simp only [h0, h1, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast
                            omega
                  | inr u0 =>
                      cases h1 : prev.env (wires 1) with
                      | inl b1 =>
                          cases b1
                          · simp [h0, h1] at hsimp; rw [← hsimp] at hlast; cases hlast
                          · have h0le := hih (wires 0) u0 h0
                            have hlt0 := harg_lt 0; dsimp only at hlt0
                            simp only [h0, h1, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast
                            omega
                      | inr u1 =>
                          by_cases hu : u0 = u1
                          · have h0le := hih (wires 0) u0 h0
                            have hlt0 := harg_lt 0; dsimp only at hlt0
                            simp only [h0, h1, hu, ↓reduceIte, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast; subst hu
                            omega
                          · simp [h0, h1, hu] at hsimp
              | or =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl b0 =>
                      cases b0
                      · cases h1 : prev.env (wires 1) with
                        | inl b1 => cases b1 <;> simp [h0, h1] at hsimp <;> rw [← hsimp] at hlast <;> cases hlast
                        | inr u1 =>
                            have h1le := hih (wires 1) u1 h1
                            have hlt1 := harg_lt 1; dsimp only at hlt1
                            simp only [h0, h1, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast
                            omega
                      · simp [h0] at hsimp; rw [← hsimp] at hlast; cases hlast
                  | inr u0 =>
                      cases h1 : prev.env (wires 1) with
                      | inl b1 =>
                          cases b1
                          · have h0le := hih (wires 0) u0 h0
                            have hlt0 := harg_lt 0; dsimp only at hlt0
                            simp only [h0, h1, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast
                            omega
                          · simp [h0, h1] at hsimp; rw [← hsimp] at hlast; cases hlast
                      | inr u1 =>
                          by_cases hu : u0 = u1
                          · have h0le := hih (wires 0) u0 h0
                            have hlt0 := harg_lt 0; dsimp only at hlt0
                            simp only [h0, h1, hu, ↓reduceIte, SimplifyLineResult.elim.injEq] at hsimp
                            rw [← hsimp, Sum.inr.injEq] at hlast; subst hlast; subst hu
                            omega
                          · simp [h0, h1, hu] at hsimp
            · intro hcast
              rw [wire_lastCases_castSucc_cdp] at hcast
              rw [Program.wireDepths_gate_castSucc]
              exact hih u w' hcast
        | keep line' =>
            dsimp only [mkS] at henv' ⊢
            refine Wire.lastCases ?_ (fun u => ?_) w henv'
            · intro hlast
              rw [wire_lastCases_gate_last_cdp, Sum.inr.injEq] at hlast
              subst hlast
              rw [Program.wireDepths_gateWire, Program.depths_gate_last,
                Program.wireDepths_gateWire, Program.depths_gate_last]
              have hpos : 0 < line.depth p.wireDepths := Line.depth_pos line p.wireDepths
              rw [show line.depth p.wireDepths = (line.depth p.wireDepths - 1) + 1 by omega]
              rw [Line.depth_le_add_one_iff]
              intro idx'
              rcases line with ⟨op, wires⟩
              cases op with
              | const _ => simp [simplifyLine] at hsimp
              | not =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl _ => simp [h0] at hsimp
                  | inr u0 =>
                      simp only [h0, SimplifyLineResult.keep.injEq] at hsimp
                      subst hsimp
                      have h0le := hih (wires 0) u0 h0
                      have hlt0 := harg_lt 0; dsimp only at hlt0
                      change prev.program.wireDepths u0 ≤ _
                      omega
              | and =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl b0 =>
                      cases b0
                      · simp [h0] at hsimp
                      · cases h1 : prev.env (wires 1) with
                        | inl b1 => cases b1 <;> simp [h0, h1] at hsimp
                        | inr _ => simp [h0, h1] at hsimp
                  | inr u0 =>
                      cases h1 : prev.env (wires 1) with
                      | inl b1 => cases b1 <;> simp [h0, h1] at hsimp
                      | inr u1 =>
                          by_cases hu : u0 = u1
                          · simp [h0, h1, hu] at hsimp
                          · simp only [h0, h1, hu, ↓reduceIte, SimplifyLineResult.keep.injEq] at hsimp
                            subst hsimp
                            change prev.program.wireDepths (if idx'.val = 0 then u0 else u1) ≤ _
                            split_ifs
                            · have h0le := hih (wires 0) u0 h0
                              have hlt0 := harg_lt 0; dsimp only at hlt0
                              omega
                            · have h1le := hih (wires 1) u1 h1
                              have hlt1 := harg_lt 1; dsimp only at hlt1
                              omega
              | or =>
                  simp only [simplifyLine] at hsimp
                  cases h0 : prev.env (wires 0) with
                  | inl b0 =>
                      cases b0
                      · cases h1 : prev.env (wires 1) with
                        | inl b1 => cases b1 <;> simp [h0, h1] at hsimp
                        | inr _ => simp [h0, h1] at hsimp
                      · simp [h0] at hsimp
                  | inr u0 =>
                      cases h1 : prev.env (wires 1) with
                      | inl b1 => cases b1 <;> simp [h0, h1] at hsimp
                      | inr u1 =>
                          by_cases hu : u0 = u1
                          · simp [h0, h1, hu] at hsimp
                          · simp only [h0, h1, hu, ↓reduceIte, SimplifyLineResult.keep.injEq] at hsimp
                            subst hsimp
                            change prev.program.wireDepths (if idx'.val = 0 then u0 else u1) ≤ _
                            split_ifs
                            · have h0le := hih (wires 0) u0 h0
                              have hlt0 := harg_lt 0; dsimp only at hlt0
                              omega
                            · have h1le := hih (wires 1) u1 h1
                              have hlt1 := harg_lt 1; dsimp only at hlt1
                              omega
            · intro hcast
              rw [wire_lastCases_castSucc_cdp] at hcast
              cases he : prev.env u with
              | inl b => simp [he] at hcast
              | inr u' =>
                  simp only [he, Sum.map_inr, Sum.inr.injEq] at hcast
                  subst hcast
                  rw [Program.wireDepths_gate_castSucc, Program.wireDepths_gate_castSucc]
                  exact hih u u' he
      exact hstep (simplifyLine prev.env line) rfl w' henv

private theorem eval_compressedBitSub_cdp {m : ℕ} (x : Fin m → Bool) :
    (fun j => (compressedBitSub m j).eval x) =
      encodeCompressedSecpTuple (fun i => bitToSecp (x i)) := by
  funext j
  unfold compressedBitSub encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
  dsimp only
  by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
  · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
    by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
    · simp [hbit, InputLit.eval, hx]
    · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
        Bool.eq_false_iff.mpr hbit
      simp [hbitf, InputLit.eval]
  · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
      Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [InputLit.eval, hxf]

/-- **Unconditional Depth `≥ k + 1` on Compressed `2^k`-Point `secp256k1` Summation:**
*(Multi-point summation + `dlog % 2` readout; NOT single-point ECDLP.)*
Every unrestricted `Cslib` `BoolCircuit ((2 ^ k) * 257) 1` (`1 ≤ k`, `2 ^ k < Secp256k1.n`) taking
`2^k` compressed 257-bit `secp256k1` points and computing `dlog_G (P₁ + ... + P_{2^k}) % 2`
satisfies **`k + 1 ≤ C.outputDepths 0`** and **`k + 1 ≤ C.depth`**. -/
theorem secp256k1_iterAdd_pow2_depth_ge_k_add_one {k : ℕ}
    (hk : 1 ≤ k) (hm : 2 ^ k < Secp256k1.n)
    (C : BoolCircuit ((2 ^ k) * 257) 1)
    (hcomp : ∀ Ps : Fin (2 ^ k) → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 =
        decide (secpDlog (secpIterAdd (2 ^ k) Ps) % 2 = 1)) :
    k + 1 ≤ C.outputDepths 0 ∧ k + 1 ≤ C.depth := by
  let inMap : Fin ((2 ^ k) * 257) → Bool ⊕ Fin (2 ^ k) := fun j =>
    match compressedBitSub (2 ^ k) j with
    | .const b => .inl b
    | .pos i => .inr i
    | .neg _ => .inl false
  have hinMap_eval : ∀ x : Cube (2 ^ k),
      evalInMap inMap x = encodeCompressedSecpTuple (fun i => bitToSecp (x i)) := by
    intro x
    rw [← eval_compressedBitSub_cdp]
    funext j
    unfold evalInMap inMap compressedBitSub
    split_ifs <;> rfl
  let C' : BoolCircuit (2 ^ k) 1 := boolCircuit_substPosConst C inMap
  have hcomp' : ∀ x : Cube (2 ^ k),
      evalBool C' x 0 =
        decide (secpDlog (secpIterAdd (2 ^ k) (fun i => bitToSecp (x i))) % 2 = 1) := by
    intro x
    rw [eval_boolCircuit_substPosConst, hinMap_eval, hcomp]
  have hlb := secp256k1_iterAdd_bitToSecp_pow2_depth_ge_k_add_one hk hm C' hcomp'
  have hdepth_le : C'.outputDepths 0 ≤ C.outputDepths 0 := by
    unfold C' boolCircuit_substPosConst
    dsimp only
    cases he : (simplifyProgram inMap C.program).env (C.outputs 0) with
    | inr w' =>
        exact simplifyProgram_wireDepths_le inMap C.program (C.outputs 0) w' he
    | inl b =>
        exfalso
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        have hne := parityFn_flip_ne ⟨0, hpos⟩ (fun _ => false)
        have hpar : ∀ x : Cube (2 ^ k), evalBool C' x 0 = parityFn (2 ^ k) x := by
          intro x
          rw [hcomp' x, secpIterAdd_bitToSecp]
          have hcnt_lt : ((List.finRange (2 ^ k)).countP fun i => x i) < Secp256k1.n :=
            lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
          rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two_cdp]
        have hconst : ∀ x : Cube (2 ^ k), evalBool C' x 0 = b := by
          intro x
          have h1 := simplifyProgram_eval inMap C.program x (C.outputs 0)
          rw [he] at h1
          have h2 := eval_boolCircuit_substPosConst C inMap x
          exact h2.trans h1.symm
        apply hne
        rw [← hpar, ← hpar, hconst, hconst]
  have hout : k + 1 ≤ C.outputDepths 0 := le_trans hlb.1 hdepth_le
  exact ⟨hout, le_trans hout (Circuit.outputDepths_le_depth C 0)⟩

/-! ## Part 3: Spanning Bound, All-Non-Unate `Φ₂` Binary Floor, Markov Inversion Complexity (`≥ 8` NOT Gates), and `265 ≤ C.size` on `isValidSecpXBool` -/

/-! ### 3a. Connected Fan-In-2 Spanning Lower Bound (`circuit_binary_gates_ge_support_sub_one`) -/

private def uncastWireFinset {m g : ℕ} (S : Finset (Wire m (g + 1))) : Finset (Wire m g) :=
  S.biUnion (Wire.lastCases ∅ (fun w => {w}))

private theorem wire_castSucc_injective {m g : ℕ} :
    Function.Injective (Wire.castSucc : Wire m g → Wire m (g + 1)) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp only [Wire.castSucc] at h
  · cases h; rfl
  · cases h
  · cases h
  · simp only [Wire.gate.injEq] at h
    exact congrArg Wire.gate (Fin.castSucc_injective g h)

private theorem wire_castSucc_ne_gate_last {m g : ℕ} (w : Wire m g) :
    w.castSucc ≠ Wire.gate (Fin.last g) := by
  cases w with
  | input a => intro h; cases h
  | gate u =>
      intro h
      simp only [Wire.castSucc, Wire.gate.injEq] at h
      exact Fin.castSucc_ne_last u h

private theorem mem_uncastWireFinset {m g : ℕ} (S : Finset (Wire m (g + 1))) (w : Wire m g) :
    w ∈ uncastWireFinset S ↔ w.castSucc ∈ S := by
  unfold uncastWireFinset
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨w', hw'S, hmem⟩
    refine Wire.lastCases ?_ (fun u => ?_) w' hw'S hmem
    · intro _ hbad; simp [Wire.lastCases] at hbad
    · intro huS hmem'
      rw [wire_lastCases_castSucc_cdp, Finset.mem_singleton] at hmem'
      rwa [hmem']
  · intro hwS
    refine ⟨w.castSucc, hwS, ?_⟩
    rw [wire_lastCases_castSucc_cdp]
    exact Finset.mem_singleton_self w

private theorem uncastWireFinset_union {m g : ℕ} (A B : Finset (Wire m (g + 1))) :
    uncastWireFinset (A ∪ B) = uncastWireFinset A ∪ uncastWireFinset B := by
  ext w; simp [mem_uncastWireFinset]

private theorem uncastWireFinset_inter {m g : ℕ} (A B : Finset (Wire m (g + 1))) :
    uncastWireFinset (A ∩ B) = uncastWireFinset A ∩ uncastWireFinset B := by
  ext w; simp [mem_uncastWireFinset]

private theorem card_uncastWireFinset_of_notMem {m g : ℕ} (S : Finset (Wire m (g + 1)))
    (hnot : Wire.gate (Fin.last g) ∉ S) :
    (uncastWireFinset S).card = S.card := by
  have heq : S = (uncastWireFinset S).image Wire.castSucc := by
    ext w
    refine Wire.lastCases ?_ (fun u => ?_) w
    · simp only [hnot, Finset.mem_image, false_iff, not_exists, not_and]
      intro u _ hu; exact wire_castSucc_ne_gate_last u hu
    · simp only [Finset.mem_image, mem_uncastWireFinset]
      constructor
      · intro hu; exact ⟨u, hu, rfl⟩
      · rintro ⟨v, hv, hvu⟩; rwa [← wire_castSucc_injective hvu]
  conv_rhs => rw [heq]
  exact (Finset.card_image_of_injective _ wire_castSucc_injective).symm

private theorem card_uncastWireFinset_of_mem {m g : ℕ} (S : Finset (Wire m (g + 1)))
    (hmem : Wire.gate (Fin.last g) ∈ S) :
    (uncastWireFinset S).card + 1 = S.card := by
  have heq : S = insert (Wire.gate (Fin.last g)) ((uncastWireFinset S).image Wire.castSucc) := by
    ext w
    refine Wire.lastCases ?_ (fun u => ?_) w
    · simp [hmem]
    · simp only [Finset.mem_insert, Finset.mem_image, mem_uncastWireFinset]
      constructor
      · intro hu; exact Or.inr ⟨u, hu, rfl⟩
      · rintro (hbad | ⟨v, hv, hvu⟩)
        · exact absurd hbad (wire_castSucc_ne_gate_last u)
        · rwa [← wire_castSucc_injective hvu]
  have hnot_img : Wire.gate (Fin.last g) ∉ (uncastWireFinset S).image Wire.castSucc := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    exact wire_castSucc_ne_gate_last u hu
  conv_rhs => rw [heq]
  rw [Finset.card_insert_of_notMem hnot_img,
    Finset.card_image_of_injective _ wire_castSucc_injective]

/-- **Connected Fan-In-2 Spanning Bound (Frontier Form):**
For every `Program Boolean.signature m g` and every frontier wire set `S : Finset (Wire m g)`,
`(S.biUnion P.wireSupport).card ≤ S.card + programBinaryGateCount P`. -/
theorem program_biUnion_wireSupport_le_card_add_binary {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (S : Finset (Wire m g)),
      (S.biUnion P.wireSupport).card ≤ S.card + programBinaryGateCount P
  | 0, .empty, S => by
      rw [programBinaryGateCount_empty, add_zero]
      calc (S.biUnion Program.empty.wireSupport).card
          ≤ ∑ w ∈ S, (Program.empty.wireSupport w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S, 1 := by
            refine Finset.sum_le_sum fun w _ => ?_
            cases w with
            | input a => simp [Program.wireSupport_input]
            | gate u => exact Fin.elim0 u
        _ = S.card := by simp
  | g + 1, .gate P line, S => by
      let S₀ := uncastWireFinset S
      by_cases hlast : Wire.gate (Fin.last g) ∈ S
      · let Wline : Finset (Wire m g) := Finset.univ.image line.wires
        have hsub : S.biUnion (P.gate line).wireSupport ⊆ (S₀ ∪ Wline).biUnion P.wireSupport := by
          intro a ha
          rcases Finset.mem_biUnion.mp ha with ⟨w, hwS, haw⟩
          refine Wire.lastCases ?_ (fun u => ?_) w hwS haw
          · intro _ hal
            rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hal
            rcases hal with ⟨idx, hidx⟩
            exact Finset.mem_biUnion.mpr
              ⟨line.wires idx, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx)), hidx⟩
          · intro huS hau
            rw [Program.wireSupport_gate_castSucc] at hau
            exact Finset.mem_biUnion.mpr
              ⟨u, Finset.mem_union_left _ ((mem_uncastWireFinset S u).mpr huS), hau⟩
        have hih := program_biUnion_wireSupport_le_card_add_binary P (S₀ ∪ Wline)
        have hcard_S : S₀.card + 1 = S.card := card_uncastWireFinset_of_mem S hlast
        have hcard_W : Wline.card ≤ 1 + if isBinaryOp line.op = true then 1 else 0 := by
          calc Wline.card
              ≤ (Finset.univ : Finset (Fin (Boolean.signature.Arity line.op))).card := Finset.card_image_le
            _ = Boolean.signature.Arity line.op := by simp
            _ ≤ 1 + if isBinaryOp line.op = true then 1 else 0 := by
                cases line.op <;> simp [isBinaryOp]
        have hbin := programBinaryGateCount_gate P line
        have hunion : (S₀ ∪ Wline).card ≤ S₀.card + Wline.card := Finset.card_union_le S₀ Wline
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : S.biUnion (P.gate line).wireSupport ⊆ S₀.biUnion P.wireSupport := by
          intro a ha
          rcases Finset.mem_biUnion.mp ha with ⟨w, hwS, haw⟩
          refine Wire.lastCases ?_ (fun u => ?_) w hwS haw
          · intro hl _; exact absurd hl hlast
          · intro huS hau
            rw [Program.wireSupport_gate_castSucc] at hau
            exact Finset.mem_biUnion.mpr ⟨u, (mem_uncastWireFinset S u).mpr huS, hau⟩
        have hih := program_biUnion_wireSupport_le_card_add_binary P S₀
        have hcard_S : S₀.card = S.card := card_uncastWireFinset_of_notMem S hlast
        have hbin := programBinaryGateCount_gate P line
        have hle := Finset.card_le_card hsub
        omega

/-- **Connected Fan-In-2 Spanning Lower Bound (`circuit_binary_gates_ge_support_sub_one`):**
Every single-output `BoolCircuit m 1` satisfies
`(C.program.wireSupport (C.outputs 0)).card ≤ 1 + binaryGateCount C`. -/
theorem circuit_binary_gates_ge_support_sub_one {m : ℕ} (C : BoolCircuit m 1) :
    (C.program.wireSupport (C.outputs 0)).card ≤ 1 + binaryGateCount C := by
  have h := program_biUnion_wireSupport_le_card_add_binary C.program {C.outputs 0}
  simpa [binaryGateCount] using h

/-! ### 3b. Polarity Supports & General Bipolar-Frontier `Φ₂` All-Non-Unate Binary-Gate Theorem -/

/-- Computes `(posSupport, negSupport)` for wire `w` in `P`: the inputs reachable along an
even-parity (resp. odd-parity) `.not` path to `w`. -/
def wirePolaritySupport {m : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature m g → Wire m g → Finset (Fin m) × Finset (Fin m)
  | 0, .empty, w =>
      match w with
      | .input a => ({a}, ∅)
      | .gate u => Fin.elim0 u
  | _, .gate P line, w =>
      Wire.lastCases
        (match line with
         | ⟨.const _, _⟩ => (∅, ∅)
         | ⟨.not, wires⟩ =>
             let r := wirePolaritySupport P (wires 0)
             (r.2, r.1)
         | ⟨.and, wires⟩ =>
             let r0 := wirePolaritySupport P (wires 0)
             let r1 := wirePolaritySupport P (wires 1)
             (r0.1 ∪ r1.1, r0.2 ∪ r1.2)
         | ⟨.or, wires⟩ =>
             let r0 := wirePolaritySupport P (wires 0)
             let r1 := wirePolaritySupport P (wires 1)
             (r0.1 ∪ r1.1, r0.2 ∪ r1.2))
        (wirePolaritySupport P)
        w

private theorem wirePolaritySupport_gate_last {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) :
    wirePolaritySupport (P.gate line) (.gate (Fin.last g)) =
      match line with
      | ⟨.const _, _⟩ => (∅, ∅)
      | ⟨.not, wires⟩ =>
          let r := wirePolaritySupport P (wires 0)
          (r.2, r.1)
      | ⟨.and, wires⟩ =>
          let r0 := wirePolaritySupport P (wires 0)
          let r1 := wirePolaritySupport P (wires 1)
          (r0.1 ∪ r1.1, r0.2 ∪ r1.2)
      | ⟨.or, wires⟩ =>
          let r0 := wirePolaritySupport P (wires 0)
          let r1 := wirePolaritySupport P (wires 1)
          (r0.1 ∪ r1.1, r0.2 ∪ r1.2) := by
  rw [wirePolaritySupport.eq_def]
  simp [Wire.lastCases]

private theorem wirePolaritySupport_gate_castSucc {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (w : Wire m g) :
    wirePolaritySupport (P.gate line) w.castSucc = wirePolaritySupport P w := by
  rw [wirePolaritySupport.eq_def]
  exact wire_lastCases_castSucc_cdp _ _ w

private theorem trace_gate_last_eq {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (x : Fin m → Bool) :
    (P.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation line.op (fun idx => P.trace Boolean.interpretation x (line.wires idx)) := by
  simp [Line.eval, Program.trace]; rfl

/-- **Unateness from Polarity Support:**
If coordinate `i` does not occur negatively (resp. positively) in `wirePolaritySupport P w`, then
wire `w` is monotone increasing (resp. decreasing) in coordinate `i`. -/
theorem trace_unate_of_not_mem_polaritySupport {m : ℕ} (i : Fin m) :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (w : Wire m g),
      (i ∉ (wirePolaritySupport P w).2 → ∀ x : Fin m → Bool, x i = false →
        P.trace Boolean.interpretation x w ≤ P.trace Boolean.interpretation (flip i x) w) ∧
      (i ∉ (wirePolaritySupport P w).1 → ∀ x : Fin m → Bool, x i = false →
        P.trace Boolean.interpretation (flip i x) w ≤ P.trace Boolean.interpretation x w)
  | 0, .empty, w => by
      cases w with
      | input a =>
          constructor
          · intro _ x hxi
            simp only [Program.trace_input]
            by_cases hai : a = i
            · subst hai; rw [hxi, flip_apply_same, hxi]; exact Bool.false_le true
            · simp [flip_apply_ne i x a hai]
          · intro hnot x _
            simp only [wirePolaritySupport, Finset.mem_singleton] at hnot
            simp [Program.trace_input, flip_apply_ne i x a (Ne.symm hnot)]
      | gate u => exact Fin.elim0 u
  | g + 1, .gate P line, w => by
      refine Wire.lastCases ?_ (fun u => ?_) w
      · rw [wirePolaritySupport_gate_last]
        rcases line with ⟨op, wires⟩
        cases op with
        | const c =>
            constructor <;> intro _ x _ <;>
              (rw [trace_gate_last_eq, trace_gate_last_eq]; exact le_refl _)
        | not =>
            have ih := trace_unate_of_not_mem_polaritySupport i P (wires 0)
            constructor
            · intro hnot x hxi
              have hdec := ih.2 hnot x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert hdec
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;> decide
            · intro hnot x hxi
              have hinc := ih.1 hnot x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert hinc
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;> decide
        | and =>
            have ih0 := trace_unate_of_not_mem_polaritySupport i P (wires 0)
            have ih1 := trace_unate_of_not_mem_polaritySupport i P (wires 1)
            constructor
            · intro hnot x hxi
              simp only [Finset.mem_union, not_or] at hnot
              have h0 := ih0.1 hnot.1 x hxi
              have h1 := ih1.1 hnot.2 x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert h0 h1
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation x (wires 1) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 1) <;> decide
            · intro hnot x hxi
              simp only [Finset.mem_union, not_or] at hnot
              have h0 := ih0.2 hnot.1 x hxi
              have h1 := ih1.2 hnot.2 x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert h0 h1
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation x (wires 1) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 1) <;> decide
        | or =>
            have ih0 := trace_unate_of_not_mem_polaritySupport i P (wires 0)
            have ih1 := trace_unate_of_not_mem_polaritySupport i P (wires 1)
            constructor
            · intro hnot x hxi
              simp only [Finset.mem_union, not_or] at hnot
              have h0 := ih0.1 hnot.1 x hxi
              have h1 := ih1.1 hnot.2 x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert h0 h1
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation x (wires 1) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 1) <;> decide
            · intro hnot x hxi
              simp only [Finset.mem_union, not_or] at hnot
              have h0 := ih0.2 hnot.1 x hxi
              have h1 := ih1.2 hnot.2 x hxi
              simp only [trace_gate_last_eq, Boolean.interpretation]
              revert h0 h1
              cases P.trace Boolean.interpretation x (wires 0) <;>
                cases P.trace Boolean.interpretation x (wires 1) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 0) <;>
                cases P.trace Boolean.interpretation (flip i x) (wires 1) <;> decide
      · rw [wirePolaritySupport_gate_castSucc]
        have ih := trace_unate_of_not_mem_polaritySupport i P u
        constructor
        · intro hnot x hxi
          rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
          exact ih.1 hnot x hxi
        · intro hnot x hxi
          rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
          exact ih.2 hnot x hxi

/-- Phase bonus of a bipolar frontier `(P_set, N_set)`: `0` when disjoint, `1` when overlapping
with at least one unipolar wire remaining, `2` when nonempty and completely bipolar (`P_set = N_set`). -/
private def phi2Phase {α : Type*} [DecidableEq α] (P_set N_set : Finset α) : ℕ :=
  if (P_set ∩ N_set).Nonempty then (if P_set = N_set then 2 else 1) else 0

/-- Bipolar frontier potential `Φ₂(P_set, N_set) = |P_set ∪ N_set| + phi2Phase P_set N_set`. -/
private def phi2 {α : Type*} [DecidableEq α] (P_set N_set : Finset α) : ℕ :=
  (P_set ∪ N_set).card + phi2Phase P_set N_set

private def frontierPos {m g : ℕ} (P : Program Boolean.signature m g)
    (P_set N_set : Finset (Wire m g)) : Finset (Fin m) :=
  P_set.biUnion (fun w => (wirePolaritySupport P w).1) ∪
  N_set.biUnion (fun w => (wirePolaritySupport P w).2)

private def frontierNeg {m g : ℕ} (P : Program Boolean.signature m g)
    (P_set N_set : Finset (Wire m g)) : Finset (Fin m) :=
  P_set.biUnion (fun w => (wirePolaritySupport P w).2) ∪
  N_set.biUnion (fun w => (wirePolaritySupport P w).1)

private def frontierDetermines {m g : ℕ} (P : Program Boolean.signature m g)
    (W : Finset (Wire m g)) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x y : Fin m → Bool,
    (∀ w ∈ W, P.trace Boolean.interpretation x w = P.trace Boolean.interpretation y w) →
    f x = f y

private theorem phi2_eq_uncast_of_notMem {m g : ℕ} (P_set N_set : Finset (Wire m (g + 1)))
    (hnot : Wire.gate (Fin.last g) ∉ P_set ∪ N_set) :
    phi2 (uncastWireFinset P_set) (uncastWireFinset N_set) = phi2 P_set N_set := by
  have hnotP : Wire.gate (Fin.last g) ∉ P_set := fun h => hnot (Finset.mem_union_left _ h)
  have hnotN : Wire.gate (Fin.last g) ∉ N_set := fun h => hnot (Finset.mem_union_right _ h)
  unfold phi2 phi2Phase
  rw [← uncastWireFinset_union, card_uncastWireFinset_of_notMem _ hnot]
  have hinter_iff : (uncastWireFinset P_set ∩ uncastWireFinset N_set).Nonempty ↔
      (P_set ∩ N_set).Nonempty := by
    rw [← uncastWireFinset_inter]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w.castSucc, (mem_uncastWireFinset _ w).mp hw⟩
    · rintro ⟨w, hw⟩
      refine Wire.lastCases ?_ (fun u => ?_) w hw
      · intro hbad; exact absurd (Finset.mem_inter.mp hbad).1 hnotP
      · intro hu; exact ⟨u, (mem_uncastWireFinset _ u).mpr hu⟩
  have heq_iff : uncastWireFinset P_set = uncastWireFinset N_set ↔ P_set = N_set := by
    constructor
    · intro h
      ext w
      refine Wire.lastCases ?_ (fun u => ?_) w
      · simp [hnotP, hnotN]
      · rw [← mem_uncastWireFinset P_set u, ← mem_uncastWireFinset N_set u, h]
    · intro h; rw [h]
  simp only [hinter_iff, heq_iff]

private theorem phi2_const_step {m g : ℕ} (P_set N_set : Finset (Wire m (g + 1)))
    (hmem : Wire.gate (Fin.last g) ∈ P_set ∪ N_set) :
    phi2 (uncastWireFinset P_set) (uncastWireFinset N_set) ≤ phi2 P_set N_set := by
  unfold phi2 phi2Phase
  rw [← uncastWireFinset_union]
  have hcard : (uncastWireFinset (P_set ∪ N_set)).card + 1 = (P_set ∪ N_set).card :=
    card_uncastWireFinset_of_mem _ hmem
  by_cases hne : (P_set ∩ N_set).Nonempty
  · simp only [hne, ↓reduceIte]
    split_ifs <;> omega
  · have hne0 : ¬ (uncastWireFinset P_set ∩ uncastWireFinset N_set).Nonempty := by
      rintro ⟨w, hw⟩
      rw [← uncastWireFinset_inter, mem_uncastWireFinset] at hw
      exact hne ⟨w.castSucc, hw⟩
    simp only [hne, hne0, ↓reduceIte]
    omega

private theorem phi2_not_step {m g : ℕ} (P_set N_set : Finset (Wire m (g + 1)))
    (a : Wire m g) (hmem : Wire.gate (Fin.last g) ∈ P_set ∪ N_set) :
    let u := Wire.gate (Fin.last g)
    let P₀ := uncastWireFinset P_set
    let N₀ := uncastWireFinset N_set
    let P' := if u ∈ N_set then insert a P₀ else P₀
    let N' := if u ∈ P_set then insert a N₀ else N₀
    phi2 P' N' ≤ phi2 P_set N_set ∨ (P' ∪ N' = {a} ∧ phi2 P_set N_set = 2) := by
  intro u P₀ N₀ P' N'
  change u ∈ P_set ∪ N_set at hmem
  have hW₀ : P₀ ∪ N₀ = uncastWireFinset (P_set ∪ N_set) := (uncastWireFinset_union P_set N_set).symm
  have hcard₀ : (P₀ ∪ N₀).card + 1 = (P_set ∪ N_set).card := by
    rw [hW₀]; exact card_uncastWireFinset_of_mem _ hmem
  have hW' : P' ∪ N' = insert a (P₀ ∪ N₀) := by
    ext w
    rcases Finset.mem_union.mp hmem with huP | huN
    · by_cases huN' : u ∈ N_set
      · simp [P', N', huP, huN']
      · simp [P', N', huP, huN']
    · by_cases huP' : u ∈ P_set
      · simp [P', N', huP', huN]
      · simp [P', N', huP', huN]
  by_cases ha : a ∈ P₀ ∪ N₀
  · have hW'_eq : P' ∪ N' = P₀ ∪ N₀ := by rw [hW', Finset.insert_eq_of_mem ha]
    have hcard' : (P' ∪ N').card + 1 = (P_set ∪ N_set).card := by rw [hW'_eq]; exact hcard₀
    by_cases hph : phi2Phase P' N' ≤ phi2Phase P_set N_set + 1
    · left; unfold phi2; omega
    · right
      have hph0 : phi2Phase P_set N_set = 0 := by
        unfold phi2Phase at hph ⊢; split_ifs at hph ⊢ <;> omega
      have hph2 : phi2Phase P' N' = 2 := by
        unfold phi2Phase at hph ⊢; split_ifs at hph ⊢ <;> omega
      have hdisj : ¬ (P_set ∩ N_set).Nonempty := by
        intro hne
        unfold phi2Phase at hph0
        simp only [hne, ↓reduceIte] at hph0
        split_ifs at hph0
      have hdisj₀ : P₀ ∩ N₀ = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        rw [Finset.mem_inter] at hw
        exact hdisj ⟨w.castSucc, Finset.mem_inter.mpr
          ⟨(mem_uncastWireFinset P_set w).mp hw.1, (mem_uncastWireFinset N_set w).mp hw.2⟩⟩
      have heq' : P' = N' := by
        by_contra hne
        unfold phi2Phase at hph2
        simp only [hne, ↓reduceIte] at hph2
        split_ifs at hph2; omega
      rcases Finset.mem_union.mp hmem with huP | huN
      · have huN : u ∉ N_set := fun h => hdisj ⟨u, Finset.mem_inter.mpr ⟨huP, h⟩⟩
        have hP'_eq : P' = P₀ := by simp [P', huN]
        have hN'_eq : N' = insert a N₀ := by simp [N', huP]
        rw [hP'_eq, hN'_eq] at heq'
        have hN0_empty : N₀ = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hwN
          have hwP : w ∈ P₀ := by rw [heq']; exact Finset.mem_insert_of_mem hwN
          have hwI : w ∈ P₀ ∩ N₀ := Finset.mem_inter.mpr ⟨hwP, hwN⟩
          rw [hdisj₀] at hwI; exact Finset.notMem_empty w hwI
        have hP0_sing : P₀ = {a} := by rw [heq', hN0_empty]; rfl
        have hW'_sing : P' ∪ N' = {a} := by rw [hW'_eq, hP0_sing, hN0_empty, Finset.union_empty]
        refine ⟨hW'_sing, ?_⟩
        unfold phi2; rw [hph0, add_zero]
        rw [hW'_sing, Finset.card_singleton] at hcard'; omega
      · have huP : u ∉ P_set := fun h => hdisj ⟨u, Finset.mem_inter.mpr ⟨h, huN⟩⟩
        have hP'_eq : P' = insert a P₀ := by simp [P', huN]
        have hN'_eq : N' = N₀ := by simp [N', huP]
        rw [hP'_eq, hN'_eq] at heq'
        have hP0_empty : P₀ = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hwP
          have hwN : w ∈ N₀ := by rw [← heq']; exact Finset.mem_insert_of_mem hwP
          have hwI : w ∈ P₀ ∩ N₀ := Finset.mem_inter.mpr ⟨hwP, hwN⟩
          rw [hdisj₀] at hwI; exact Finset.notMem_empty w hwI
        have hN0_sing : N₀ = {a} := by rw [← heq', hP0_empty]; rfl
        have hW'_sing : P' ∪ N' = {a} := by rw [hW'_eq, hP0_empty, hN0_sing, Finset.empty_union]
        refine ⟨hW'_sing, ?_⟩
        unfold phi2; rw [hph0, add_zero]
        rw [hW'_sing, Finset.card_singleton] at hcard'; omega
  · left
    have hcard' : (P' ∪ N').card = (P_set ∪ N_set).card := by
      rw [hW', Finset.card_insert_of_notMem ha]; omega
    have haP₀ : a ∉ P₀ := fun h => ha (Finset.mem_union_left _ h)
    have haN₀ : a ∉ N₀ := fun h => ha (Finset.mem_union_right _ h)
    have hinter_iff : (P' ∩ N').Nonempty ↔ (P_set ∩ N_set).Nonempty := by
      constructor
      · rintro ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwP', hwN'⟩
        by_cases hwa : w = a
        · subst hwa
          have huN : u ∈ N_set := by
            by_contra h; simp [P', h] at hwP'; exact haP₀ hwP'
          have huP : u ∈ P_set := by
            by_contra h; simp [N', h] at hwN'; exact haN₀ hwN'
          exact ⟨u, Finset.mem_inter.mpr ⟨huP, huN⟩⟩
        · have hwP₀ : w ∈ P₀ := by
            by_cases h : u ∈ N_set <;> simp [P', h, hwa] at hwP' <;> exact hwP'
          have hwN₀ : w ∈ N₀ := by
            by_cases h : u ∈ P_set <;> simp [N', h, hwa] at hwN' <;> exact hwN'
          exact ⟨w.castSucc, Finset.mem_inter.mpr
            ⟨(mem_uncastWireFinset P_set w).mp hwP₀, (mem_uncastWireFinset N_set w).mp hwN₀⟩⟩
      · rintro ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwP, hwN⟩
        refine Wire.lastCases ?_ (fun v => ?_) w hwP hwN
        · intro huP huN
          change u ∈ P_set at huP; change u ∈ N_set at huN
          exact ⟨a, Finset.mem_inter.mpr ⟨by simp [P', huN], by simp [N', huP]⟩⟩
        · intro hvP hvN
          have hvP₀ : v ∈ P₀ := (mem_uncastWireFinset P_set v).mpr hvP
          have hvN₀ : v ∈ N₀ := (mem_uncastWireFinset N_set v).mpr hvN
          refine ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · by_cases h : u ∈ N_set <;> simp [P', h, hvP₀]
          · by_cases h : u ∈ P_set <;> simp [N', h, hvN₀]
    have heq_iff : P' = N' ↔ P_set = N_set := by
      constructor
      · intro hEq
        have ha_mem : a ∈ P' ↔ a ∈ N' := by rw [hEq]
        have hu_iff : u ∈ N_set ↔ u ∈ P_set := by
          by_cases huN : u ∈ N_set <;> by_cases huP : u ∈ P_set <;>
            simp [P', N', huN, huP, haP₀, haN₀] at ha_mem ⊢
        ext w
        refine Wire.lastCases ?_ (fun v => ?_) w
        · exact hu_iff.symm
        · rw [← mem_uncastWireFinset P_set v, ← mem_uncastWireFinset N_set v]
          change v ∈ P₀ ↔ v ∈ N₀
          by_cases hva : v = a
          · subst hva; simp [haP₀, haN₀]
          · have hv_mem : v ∈ P' ↔ v ∈ N' := by rw [hEq]
            by_cases huN : u ∈ N_set <;> by_cases huP : u ∈ P_set <;>
              simpa [P', N', huN, huP, hva] using hv_mem
      · intro hEq
        have huN : u ∈ N_set := by
          rcases Finset.mem_union.mp hmem with h | h
          · rwa [← hEq]
          · exact h
        simp [P', N', P₀, N₀, huN, hEq]
    unfold phi2 phi2Phase
    rw [hcard']
    simp only [hinter_iff, heq_iff]
    exact le_refl _

private theorem phi2_bin_step {m g : ℕ} (P_set N_set : Finset (Wire m (g + 1)))
    (a b : Wire m g) (hmem : Wire.gate (Fin.last g) ∈ P_set ∪ N_set) :
    let u := Wire.gate (Fin.last g)
    let P₀ := uncastWireFinset P_set
    let N₀ := uncastWireFinset N_set
    let P' := if u ∈ P_set then insert a (insert b P₀) else P₀
    let N' := if u ∈ N_set then insert a (insert b N₀) else N₀
    phi2 P' N' ≤ phi2 P_set N_set + 1 ∨ (P' ∪ N' = {a} ∧ phi2 P_set N_set = 2) := by
  intro u P₀ N₀ P' N'
  change u ∈ P_set ∪ N_set at hmem
  have hW₀ : P₀ ∪ N₀ = uncastWireFinset (P_set ∪ N_set) := (uncastWireFinset_union P_set N_set).symm
  have hcard₀ : (P₀ ∪ N₀).card + 1 = (P_set ∪ N_set).card := by
    rw [hW₀]; exact card_uncastWireFinset_of_mem _ hmem
  have hW' : P' ∪ N' = insert a (insert b (P₀ ∪ N₀)) := by
    ext w
    rcases Finset.mem_union.mp hmem with huP | huN
    · by_cases huN' : u ∈ N_set
      · simp [P', N', huP, huN']
      · simp [P', N', huP, huN']
    · by_cases huP' : u ∈ P_set
      · simp [P', N', huP', huN]
      · simp [P', N', huP', huN]
  have hcard_le2 : (P' ∪ N').card ≤ (P_set ∪ N_set).card + 1 := by
    rw [hW']
    have h1 := Finset.card_insert_le a (insert b (P₀ ∪ N₀))
    have h2 := Finset.card_insert_le b (P₀ ∪ N₀)
    omega
  by_cases hph_le : phi2Phase P' N' ≤ phi2Phase P_set N_set
  · left; unfold phi2; omega
  · have hab_in : a ∈ P₀ ∪ N₀ ∨ b ∈ P₀ ∪ N₀ := by
      by_contra hneither
      push Not at hneither
      have haP₀ : a ∉ P₀ := fun h => hneither.1 (Finset.mem_union_left _ h)
      have haN₀ : a ∉ N₀ := fun h => hneither.1 (Finset.mem_union_right _ h)
      have hbP₀ : b ∉ P₀ := fun h => hneither.2 (Finset.mem_union_left _ h)
      have hbN₀ : b ∉ N₀ := fun h => hneither.2 (Finset.mem_union_right _ h)
      apply hph_le
      by_cases huP : u ∈ P_set
      · by_cases huN : u ∈ N_set
        · have hne : (P_set ∩ N_set).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huP, huN⟩⟩
          have hne' : (P' ∩ N').Nonempty := ⟨a, Finset.mem_inter.mpr ⟨by simp [P', huP], by simp [N', huN]⟩⟩
          have heq_imp : P' = N' → P_set = N_set := by
            intro hEq
            ext w
            refine Wire.lastCases ?_ (fun v => ?_) w
            · change u ∈ P_set ↔ u ∈ N_set; simp [huP, huN]
            · rw [← mem_uncastWireFinset P_set v, ← mem_uncastWireFinset N_set v]
              change v ∈ P₀ ↔ v ∈ N₀
              by_cases hva : v = a
              · subst hva; simp [haP₀, haN₀]
              · by_cases hvb : v = b
                · subst hvb; simp [hbP₀, hbN₀]
                · have hv : v ∈ P' ↔ v ∈ N' := by rw [hEq]
                  simpa [P', N', huP, huN, hva, hvb] using hv
          unfold phi2Phase
          simp only [hne, hne', ↓reduceIte]
          split_ifs with h1 h2
          · exact le_refl 2
          · exact absurd (heq_imp h1) h2
          · omega
          · exact le_refl 1
        · have hP'_ne_N' : P' ≠ N' := by
            intro hEq
            have haN' : a ∈ N' := by rw [← hEq]; simp [P', huP]
            simp [N', huN] at haN'
            exact haN₀ haN'
          have hinter_sub : (P' ∩ N').Nonempty → (P_set ∩ N_set).Nonempty := by
            rintro ⟨w, hw⟩
            rcases Finset.mem_inter.mp hw with ⟨hwP', hwN'⟩
            simp only [N', huN, ↓reduceIte] at hwN'
            have hwa : w ≠ a := fun h => haN₀ (h ▸ hwN')
            have hwb : w ≠ b := fun h => hbN₀ (h ▸ hwN')
            simp only [P', huP, ↓reduceIte, Finset.mem_insert, hwa, hwb, false_or] at hwP'
            exact ⟨w.castSucc, Finset.mem_inter.mpr
              ⟨(mem_uncastWireFinset P_set w).mp hwP', (mem_uncastWireFinset N_set w).mp hwN'⟩⟩
          unfold phi2Phase
          simp only [hP'_ne_N', ↓reduceIte]
          by_cases h1 : (P' ∩ N').Nonempty
          · have h2 := hinter_sub h1
            simp only [h1, h2, ↓reduceIte]
            split_ifs <;> omega
          · simp only [h1, ↓reduceIte]
            exact Nat.zero_le _
      · have huN : u ∈ N_set := (Finset.mem_union.mp hmem).resolve_left huP
        have hP'_ne_N' : P' ≠ N' := by
          intro hEq
          have haP' : a ∈ P' := by rw [hEq]; simp [N', huN]
          simp [P', huP] at haP'
          exact haP₀ haP'
        have hinter_sub : (P' ∩ N').Nonempty → (P_set ∩ N_set).Nonempty := by
          rintro ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hwP', hwN'⟩
          simp only [P', huP, ↓reduceIte] at hwP'
          have hwa : w ≠ a := fun h => haP₀ (h ▸ hwP')
          have hwb : w ≠ b := fun h => hbP₀ (h ▸ hwP')
          simp only [N', huN, ↓reduceIte, Finset.mem_insert, hwa, hwb, false_or] at hwN'
          exact ⟨w.castSucc, Finset.mem_inter.mpr
            ⟨(mem_uncastWireFinset P_set w).mp hwP', (mem_uncastWireFinset N_set w).mp hwN'⟩⟩
        unfold phi2Phase
        simp only [hP'_ne_N', ↓reduceIte]
        by_cases h1 : (P' ∩ N').Nonempty
        · have h2 := hinter_sub h1
          simp only [h1, h2, ↓reduceIte]
          split_ifs <;> omega
        · simp only [h1, ↓reduceIte]
          exact Nat.zero_le _
    have hcard_le1 : (P' ∪ N').card ≤ (P_set ∪ N_set).card := by
      rw [hW']
      rcases hab_in with ha | hb
      · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha]
        have h1 := Finset.card_insert_le b (P₀ ∪ N₀); omega
      · rw [Finset.insert_eq_of_mem hb]
        have h1 := Finset.card_insert_le a (P₀ ∪ N₀); omega
    by_cases hph1 : phi2Phase P' N' ≤ phi2Phase P_set N_set + 1
    · left; unfold phi2; omega
    · have hph0 : phi2Phase P_set N_set = 0 := by
        unfold phi2Phase at hph1 ⊢; split_ifs at hph1 ⊢ <;> omega
      have hph2 : phi2Phase P' N' = 2 := by
        unfold phi2Phase at hph1 ⊢; split_ifs at hph1 ⊢ <;> omega
      have hdisj : ¬ (P_set ∩ N_set).Nonempty := by
        intro hne
        unfold phi2Phase at hph0
        simp only [hne, ↓reduceIte] at hph0
        split_ifs at hph0
      have hdisj₀ : P₀ ∩ N₀ = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        rw [Finset.mem_inter] at hw
        exact hdisj ⟨w.castSucc, Finset.mem_inter.mpr
          ⟨(mem_uncastWireFinset P_set w).mp hw.1, (mem_uncastWireFinset N_set w).mp hw.2⟩⟩
      have heq' : P' = N' := by
        by_contra hne
        unfold phi2Phase at hph2
        simp only [hne, ↓reduceIte] at hph2
        split_ifs at hph2; omega
      have hW'_pair : P' ∪ N' = {a, b} ∧ P₀ ∪ N₀ = {a, b} := by
        rcases Finset.mem_union.mp hmem with huP | huN
        · have huN : u ∉ N_set := fun h => hdisj ⟨u, Finset.mem_inter.mpr ⟨huP, h⟩⟩
          have hP'_eq : P' = insert a (insert b P₀) := by simp [P', huP]
          have hN'_eq : N' = N₀ := by simp [N', huN]
          rw [hP'_eq, hN'_eq] at heq'
          have hP0_empty : P₀ = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hwP
            have hwN : w ∈ N₀ := by
              rw [← heq']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwP)
            have hwI : w ∈ P₀ ∩ N₀ := Finset.mem_inter.mpr ⟨hwP, hwN⟩
            rw [hdisj₀] at hwI; exact Finset.notMem_empty w hwI
          have hN0_eq : N₀ = {a, b} := by rw [← heq', hP0_empty]; rfl
          exact ⟨by rw [hP'_eq, hN'_eq, hP0_empty, hN0_eq]; simp,
                 by rw [hP0_empty, hN0_eq, Finset.empty_union]⟩
        · have huP : u ∉ P_set := fun h => hdisj ⟨u, Finset.mem_inter.mpr ⟨h, huN⟩⟩
          have hP'_eq : P' = P₀ := by simp [P', huP]
          have hN'_eq : N' = insert a (insert b N₀) := by simp [N', huN]
          rw [hP'_eq, hN'_eq] at heq'
          have hN0_empty : N₀ = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hwN
            have hwP : w ∈ P₀ := by
              rw [heq']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwN)
            have hwI : w ∈ P₀ ∩ N₀ := Finset.mem_inter.mpr ⟨hwP, hwN⟩
            rw [hdisj₀] at hwI; exact Finset.notMem_empty w hwI
          have hP0_eq : P₀ = {a, b} := by rw [heq', hN0_empty]; rfl
          exact ⟨by rw [hP'_eq, hN'_eq, hN0_empty, hP0_eq]; simp,
                 by rw [hN0_empty, hP0_eq, Finset.union_empty]⟩
      by_cases hab : a = b
      · subst hab
        right
        have hsing : ({a, a} : Finset (Wire m g)) = {a} := by simp
        rw [hsing] at hW'_pair
        refine ⟨hW'_pair.1, ?_⟩
        unfold phi2
        rw [hph0, add_zero]
        rw [hW'_pair.2, Finset.card_singleton] at hcard₀
        omega
      · left
        unfold phi2
        rw [hph0, hph2, hW'_pair.1, Finset.card_pair hab]
        rw [hW'_pair.2, Finset.card_pair hab] at hcard₀
        omega

private theorem backward_phi2_bound {m : ℕ} (hm : 2 ≤ m) (f : (Fin m → Bool) → Bool) :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (P_set N_set : Finset (Wire m g)),
      frontierDetermines P (P_set ∪ N_set) f →
      frontierPos P P_set N_set = Finset.univ →
      frontierNeg P P_set N_set = Finset.univ →
      m + 2 ≤ phi2 P_set N_set + programBinaryGateCount P ∨
        ∃ (g' : ℕ) (P' : Program Boolean.signature m g') (w' : Wire m g'),
          programBinaryGateCount P' + 1 < phi2 P_set N_set + programBinaryGateCount P ∧
          frontierDetermines P' {w'} f
  | 0, .empty, P_set, N_set, _, hpos, hneg => by
      left
      rw [programBinaryGateCount_empty, add_zero]
      have hP_univ : P_set = Finset.univ := by
        ext w
        cases w with
        | gate u => exact Fin.elim0 u
        | input i =>
            simp only [Finset.mem_univ, iff_true]
            have hi : i ∈ frontierPos Program.empty P_set N_set := by rw [hpos]; exact Finset.mem_univ i
            unfold frontierPos at hi
            rcases Finset.mem_union.mp hi with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨w', hw', hmem⟩
              cases w' with
              | gate u => exact Fin.elim0 u
              | input j =>
                  simp only [wirePolaritySupport, Finset.mem_singleton] at hmem
                  rwa [hmem]
            · rcases Finset.mem_biUnion.mp h2 with ⟨w', _, hmem⟩
              cases w' with
              | gate u => exact Fin.elim0 u
              | input j => simp [wirePolaritySupport] at hmem
      have hN_univ : N_set = Finset.univ := by
        ext w
        cases w with
        | gate u => exact Fin.elim0 u
        | input i =>
            simp only [Finset.mem_univ, iff_true]
            have hi : i ∈ frontierNeg Program.empty P_set N_set := by rw [hneg]; exact Finset.mem_univ i
            unfold frontierNeg at hi
            rcases Finset.mem_union.mp hi with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨w', _, hmem⟩
              cases w' with
              | gate u => exact Fin.elim0 u
              | input j => simp [wirePolaritySupport] at hmem
            · rcases Finset.mem_biUnion.mp h2 with ⟨w', hw', hmem⟩
              cases w' with
              | gate u => exact Fin.elim0 u
              | input j =>
                  simp only [wirePolaritySupport, Finset.mem_singleton] at hmem
                  rwa [hmem]
      rw [hP_univ, hN_univ]
      have hne : (Finset.univ : Finset (Wire m 0)).Nonempty :=
        ⟨Wire.input ⟨0, by omega⟩, Finset.mem_univ _⟩
      have hcard_univ : (Finset.univ : Finset (Wire m 0)).card = m := by
        have hbij : (Finset.univ : Finset (Wire m 0)) = Finset.univ.image Wire.input := by
          ext w
          cases w with
          | input i => simp
          | gate u => exact Fin.elim0 u
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      unfold phi2 phi2Phase
      simp [hne, hcard_univ]
  | g + 1, .gate P line, P_set, N_set, hdet, hpos, hneg => by
      let u : Wire m (g + 1) := Wire.gate (Fin.last g)
      let P₀ := uncastWireFinset P_set
      let N₀ := uncastWireFinset N_set
      have hbin := programBinaryGateCount_gate P line
      have lift_res : ∀ (P' N' : Finset (Wire m g)),
          phi2 P' N' + programBinaryGateCount P ≤
            phi2 P_set N_set + programBinaryGateCount (P.gate line) →
          frontierDetermines P (P' ∪ N') f →
          frontierPos P P' N' = Finset.univ →
          frontierNeg P P' N' = Finset.univ →
          m + 2 ≤ phi2 P_set N_set + programBinaryGateCount (P.gate line) ∨
            ∃ (g' : ℕ) (Q : Program Boolean.signature m g') (w' : Wire m g'),
              programBinaryGateCount Q + 1 <
                phi2 P_set N_set + programBinaryGateCount (P.gate line) ∧
              frontierDetermines Q {w'} f := by
        intro P' N' hle hdet' hpos' hneg'
        rcases backward_phi2_bound hm f P P' N' hdet' hpos' hneg' with h1 | ⟨g', Q, w', hlt, hd⟩
        · exact Or.inl (le_trans h1 hle)
        · exact Or.inr ⟨g', Q, w', lt_of_lt_of_le hlt hle, hd⟩
      by_cases hmem : u ∈ P_set ∪ N_set
      · rcases line with ⟨op, wires⟩
        cases op with
        | const c =>
            have hdet' : frontierDetermines P (P₀ ∪ N₀) f := by
              intro x y hxy
              apply hdet x y
              intro w hw
              refine Wire.lastCases ?_ (fun v => ?_) w hw
              · intro _; simp [Program.trace_gateWire, Line.eval, Boolean.interpretation]
              · intro hv
                rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
                exact hxy v ((mem_uncastWireFinset (P_set ∪ N_set) v).mpr hv |> fun h => by
                  rwa [uncastWireFinset_union] at h)
            have hpos' : frontierPos P P₀ N₀ = Finset.univ := by
              rw [← hpos]; ext i
              simp only [frontierPos, Finset.mem_union, Finset.mem_biUnion, P₀, N₀, mem_uncastWireFinset]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · left; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · right; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro _ hbad; rw [wirePolaritySupport_gate_last] at hbad; simp at hbad
                  · intro hv hi'; left; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro _ hbad; rw [wirePolaritySupport_gate_last] at hbad; simp at hbad
                  · intro hv hi'; right; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
            have hneg' : frontierNeg P P₀ N₀ = Finset.univ := by
              rw [← hneg]; ext i
              simp only [frontierNeg, Finset.mem_union, Finset.mem_biUnion, P₀, N₀, mem_uncastWireFinset]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · left; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · right; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro _ hbad; rw [wirePolaritySupport_gate_last] at hbad; simp at hbad
                  · intro hv hi'; left; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro _ hbad; rw [wirePolaritySupport_gate_last] at hbad; simp at hbad
                  · intro hv hi'; right; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
            have hle_phi : phi2 P₀ N₀ ≤ phi2 P_set N_set := phi2_const_step P_set N_set hmem
            exact lift_res P₀ N₀ (by simp only [isBinaryOp, Bool.false_eq_true, ↓reduceIte, add_zero] at hbin; omega)
              hdet' hpos' hneg'
        | not =>
            let a := wires 0
            let P' := if u ∈ N_set then insert a P₀ else P₀
            let N' := if u ∈ P_set then insert a N₀ else N₀
            have ha_mem : a ∈ P' ∪ N' := by
              rcases Finset.mem_union.mp hmem with huP | huN
              · exact Finset.mem_union_right _ (by simp [N', huP])
              · exact Finset.mem_union_left _ (by simp [P', huN])
            have hdet' : frontierDetermines P (P' ∪ N') f := by
              intro x y hxy
              apply hdet x y
              intro w hw
              refine Wire.lastCases ?_ (fun v => ?_) w hw
              · intro _
                simp only [trace_gate_last_eq, Boolean.interpretation]
                change (!P.trace Boolean.interpretation x a) = (!P.trace Boolean.interpretation y a)
                rw [hxy a ha_mem]
              · intro hv
                rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
                have hv0 : v ∈ P₀ ∪ N₀ := by
                  rw [← uncastWireFinset_union, mem_uncastWireFinset]; exact hv
                have hv' : v ∈ P' ∪ N' := by
                  rcases Finset.mem_union.mp hv0 with h | h
                  · exact Finset.mem_union_left _ (by by_cases hn : u ∈ N_set <;> simp [P', hn, h])
                  · exact Finset.mem_union_right _ (by by_cases hp : u ∈ P_set <;> simp [N', hp, h])
                exact hxy v hv'
            have hpos' : frontierPos P P' N' = Finset.univ := by
              rw [← hpos]; ext i
              simp only [frontierPos, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huN : u ∈ N_set
                  · simp only [P', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩
                      rw [wirePolaritySupport_gate_last]; exact hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀,
                        by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huN, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv,
                      by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huP : u ∈ P_set
                  · simp only [N', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩
                      rw [wirePolaritySupport_gate_last]; exact hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀,
                        by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huP, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv,
                      by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    right; exact ⟨a, by simp [N', huP], hi'⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [P', hn, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    left; exact ⟨a, by simp [P', huN], hi'⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [N', hp, hv0], hi'⟩
            have hneg' : frontierNeg P P' N' = Finset.univ := by
              rw [← hneg]; ext i
              simp only [frontierNeg, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huN : u ∈ N_set
                  · simp only [P', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩
                      rw [wirePolaritySupport_gate_last]; exact hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀,
                        by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huN, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv,
                      by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huP : u ∈ P_set
                  · simp only [N', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩
                      rw [wirePolaritySupport_gate_last]; exact hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀,
                        by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huP, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv,
                      by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    right; exact ⟨a, by simp [N', huP], hi'⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [P', hn, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    left; exact ⟨a, by simp [P', huN], hi'⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [N', hp, hv0], hi'⟩
            simp only [isBinaryOp, Bool.false_eq_true, ↓reduceIte, add_zero] at hbin
            have hstep : phi2 P' N' ≤ phi2 P_set N_set ∨ (P' ∪ N' = {a} ∧ phi2 P_set N_set = 2) :=
              phi2_not_step P_set N_set a hmem
            rcases hstep with hle | ⟨hsing, hphi2⟩
            · exact lift_res P' N' (by omega) hdet' hpos' hneg'
            · rw [hsing] at hdet'
              exact Or.inr ⟨g, P, a, by omega, hdet'⟩
        | and =>
            let a := wires 0
            let b := wires 1
            let P' := if u ∈ P_set then insert a (insert b P₀) else P₀
            let N' := if u ∈ N_set then insert a (insert b N₀) else N₀
            have ha_mem : a ∈ P' ∪ N' := by
              rcases Finset.mem_union.mp hmem with huP | huN
              · exact Finset.mem_union_left _ (by simp [P', huP])
              · exact Finset.mem_union_right _ (by simp [N', huN])
            have hb_mem : b ∈ P' ∪ N' := by
              rcases Finset.mem_union.mp hmem with huP | huN
              · exact Finset.mem_union_left _ (by simp [P', huP])
              · exact Finset.mem_union_right _ (by simp [N', huN])
            have hdet' : frontierDetermines P (P' ∪ N') f := by
              intro x y hxy
              apply hdet x y
              intro w hw
              refine Wire.lastCases ?_ (fun v => ?_) w hw
              · intro _
                simp only [trace_gate_last_eq, Boolean.interpretation]
                have ha_eq : P.trace Boolean.interpretation x (wires 0) =
                    P.trace Boolean.interpretation y (wires 0) := hxy a ha_mem
                have hb_eq : P.trace Boolean.interpretation x (wires 1) =
                    P.trace Boolean.interpretation y (wires 1) := hxy b hb_mem
                rw [ha_eq, hb_eq]
              · intro hv
                rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
                have hv0 : v ∈ P₀ ∪ N₀ := by
                  rw [← uncastWireFinset_union, mem_uncastWireFinset]; exact hv
                have hv' : v ∈ P' ∪ N' := by
                  rcases Finset.mem_union.mp hv0 with h | h
                  · exact Finset.mem_union_left _ (by by_cases hp : u ∈ P_set <;> simp [P', hp, h])
                  · exact Finset.mem_union_right _ (by by_cases hn : u ∈ N_set <;> simp [N', hn, h])
                exact hxy v hv'
            have hpos' : frontierPos P P' N' = Finset.univ := by
              rw [← hpos]; ext i
              simp only [frontierPos, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huP : u ∈ P_set
                  · simp only [P', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huP, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huN : u ∈ N_set
                  · simp only [N', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huN, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · left; exact ⟨a, by simp [P', huP], h0⟩
                    · left; exact ⟨b, by simp [P', huP], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [P', hp, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · right; exact ⟨a, by simp [N', huN], h0⟩
                    · right; exact ⟨b, by simp [N', huN], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [N', hn, hv0], hi'⟩
            have hneg' : frontierNeg P P' N' = Finset.univ := by
              rw [← hneg]; ext i
              simp only [frontierNeg, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huP : u ∈ P_set
                  · simp only [P', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huP, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huN : u ∈ N_set
                  · simp only [N', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huN, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · left; exact ⟨a, by simp [P', huP], h0⟩
                    · left; exact ⟨b, by simp [P', huP], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [P', hp, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · right; exact ⟨a, by simp [N', huN], h0⟩
                    · right; exact ⟨b, by simp [N', huN], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [N', hn, hv0], hi'⟩
            simp only [isBinaryOp, ↓reduceIte] at hbin
            have hstep : phi2 P' N' ≤ phi2 P_set N_set + 1 ∨ (P' ∪ N' = {a} ∧ phi2 P_set N_set = 2) :=
              phi2_bin_step P_set N_set a b hmem
            rcases hstep with hle | ⟨hsing, hphi2⟩
            · exact lift_res P' N' (by omega) hdet' hpos' hneg'
            · rw [hsing] at hdet'
              exact Or.inr ⟨g, P, a, by omega, hdet'⟩
        | or =>
            let a := wires 0
            let b := wires 1
            let P' := if u ∈ P_set then insert a (insert b P₀) else P₀
            let N' := if u ∈ N_set then insert a (insert b N₀) else N₀
            have ha_mem : a ∈ P' ∪ N' := by
              rcases Finset.mem_union.mp hmem with huP | huN
              · exact Finset.mem_union_left _ (by simp [P', huP])
              · exact Finset.mem_union_right _ (by simp [N', huN])
            have hb_mem : b ∈ P' ∪ N' := by
              rcases Finset.mem_union.mp hmem with huP | huN
              · exact Finset.mem_union_left _ (by simp [P', huP])
              · exact Finset.mem_union_right _ (by simp [N', huN])
            have hdet' : frontierDetermines P (P' ∪ N') f := by
              intro x y hxy
              apply hdet x y
              intro w hw
              refine Wire.lastCases ?_ (fun v => ?_) w hw
              · intro _
                simp only [trace_gate_last_eq, Boolean.interpretation]
                have ha_eq : P.trace Boolean.interpretation x (wires 0) =
                    P.trace Boolean.interpretation y (wires 0) := hxy a ha_mem
                have hb_eq : P.trace Boolean.interpretation x (wires 1) =
                    P.trace Boolean.interpretation y (wires 1) := hxy b hb_mem
                rw [ha_eq, hb_eq]
              · intro hv
                rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
                have hv0 : v ∈ P₀ ∪ N₀ := by
                  rw [← uncastWireFinset_union, mem_uncastWireFinset]; exact hv
                have hv' : v ∈ P' ∪ N' := by
                  rcases Finset.mem_union.mp hv0 with h | h
                  · exact Finset.mem_union_left _ (by by_cases hp : u ∈ P_set <;> simp [P', hp, h])
                  · exact Finset.mem_union_right _ (by by_cases hn : u ∈ N_set <;> simp [N', hn, h])
                exact hxy v hv'
            have hpos' : frontierPos P P' N' = Finset.univ := by
              rw [← hpos]; ext i
              simp only [frontierPos, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huP : u ∈ P_set
                  · simp only [P', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huP, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huN : u ∈ N_set
                  · simp only [N', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huN, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · left; exact ⟨a, by simp [P', huP], h0⟩
                    · left; exact ⟨b, by simp [P', huP], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [P', hp, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · right; exact ⟨a, by simp [N', huN], h0⟩
                    · right; exact ⟨b, by simp [N', huN], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [N', hn, hv0], hi'⟩
            have hneg' : frontierNeg P P' N' = Finset.univ := by
              rw [← hneg]; ext i
              simp only [frontierNeg, Finset.mem_union, Finset.mem_biUnion]
              constructor
              · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
                · by_cases huP : u ∈ P_set
                  · simp only [P', huP, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · left; refine ⟨u, huP, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [P', huP, ↓reduceIte] at hv
                    left; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
                · by_cases huN : u ∈ N_set
                  · simp only [N', huN, ↓reduceIte, Finset.mem_insert] at hv
                    rcases hv with rfl | rfl | hv₀
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_left _ hi
                    · right; refine ⟨u, huN, ?_⟩; rw [wirePolaritySupport_gate_last]; exact Finset.mem_union_right _ hi
                    · right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv₀, by rwa [wirePolaritySupport_gate_castSucc]⟩
                  · simp only [N', huN, ↓reduceIte] at hv
                    right; exact ⟨v.castSucc, (mem_uncastWireFinset _ v).mp hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
              · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huP hi'
                    change u ∈ P_set at huP
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · left; exact ⟨a, by simp [P', huP], h0⟩
                    · left; exact ⟨b, by simp [P', huP], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ P₀ := (mem_uncastWireFinset _ v).mpr hv
                    left; exact ⟨v, by by_cases hp : u ∈ P_set <;> simp [P', hp, hv0], hi'⟩
                · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
                  · intro huN hi'
                    change u ∈ N_set at huN
                    rw [wirePolaritySupport_gate_last] at hi'
                    rcases Finset.mem_union.mp hi' with h0 | h1
                    · right; exact ⟨a, by simp [N', huN], h0⟩
                    · right; exact ⟨b, by simp [N', huN], h1⟩
                  · intro hv hi'
                    rw [wirePolaritySupport_gate_castSucc] at hi'
                    have hv0 : v ∈ N₀ := (mem_uncastWireFinset _ v).mpr hv
                    right; exact ⟨v, by by_cases hn : u ∈ N_set <;> simp [N', hn, hv0], hi'⟩
            simp only [isBinaryOp, ↓reduceIte] at hbin
            have hstep : phi2 P' N' ≤ phi2 P_set N_set + 1 ∨ (P' ∪ N' = {a} ∧ phi2 P_set N_set = 2) :=
              phi2_bin_step P_set N_set a b hmem
            rcases hstep with hle | ⟨hsing, hphi2⟩
            · exact lift_res P' N' (by omega) hdet' hpos' hneg'
            · rw [hsing] at hdet'
              exact Or.inr ⟨g, P, a, by omega, hdet'⟩
      · have hnotP : u ∉ P_set := fun h => hmem (Finset.mem_union_left _ h)
        have hnotN : u ∉ N_set := fun h => hmem (Finset.mem_union_right _ h)
        have hdet' : frontierDetermines P (P₀ ∪ N₀) f := by
          intro x y hxy
          apply hdet x y
          intro w hw
          refine Wire.lastCases ?_ (fun v => ?_) w hw
          · intro hl; exact absurd hl hmem
          · intro hv
            rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
            exact hxy v ((mem_uncastWireFinset (P_set ∪ N_set) v).mpr hv |> fun h => by
              rwa [uncastWireFinset_union] at h)
        have hpos' : frontierPos P P₀ N₀ = Finset.univ := by
          rw [← hpos]; ext i
          simp only [frontierPos, Finset.mem_union, Finset.mem_biUnion, P₀, N₀, mem_uncastWireFinset]
          constructor
          · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
            · left; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
            · right; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
          · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
            · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
              · intro hbad _; exact absurd hbad hnotP
              · intro hv hi'; left; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
            · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
              · intro hbad _; exact absurd hbad hnotN
              · intro hv hi'; right; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
        have hneg' : frontierNeg P P₀ N₀ = Finset.univ := by
          rw [← hneg]; ext i
          simp only [frontierNeg, Finset.mem_union, Finset.mem_biUnion, P₀, N₀, mem_uncastWireFinset]
          constructor
          · rintro (⟨v, hv, hi⟩ | ⟨v, hv, hi⟩)
            · left; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
            · right; exact ⟨v.castSucc, hv, by rwa [wirePolaritySupport_gate_castSucc]⟩
          · rintro (⟨w, hw, hi⟩ | ⟨w, hw, hi⟩)
            · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
              · intro hbad _; exact absurd hbad hnotP
              · intro hv hi'; left; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
            · refine Wire.lastCases ?_ (fun v => ?_) w hw hi
              · intro hbad _; exact absurd hbad hnotN
              · intro hv hi'; right; rw [wirePolaritySupport_gate_castSucc] at hi'; exact ⟨v, hv, hi'⟩
        have heq_phi : phi2 P₀ N₀ = phi2 P_set N_set := phi2_eq_uncast_of_notMem P_set N_set hmem
        exact lift_res P₀ N₀ (by omega) hdet' hpos' hneg'

private theorem eval_eq_or_neg_of_singleton_determines {m g : ℕ}
    (P : Program Boolean.signature m g) (w : Wire m g) (f : (Fin m → Bool) → Bool)
    (hdet : frontierDetermines P {w} f) (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    (∀ x, P.trace Boolean.interpretation x w = f x) ∨
    (∀ x, P.trace Boolean.interpretation x w = !(f x)) := by
  rcases hnc with ⟨x₁, x₂, hne⟩
  have hw_ne : P.trace Boolean.interpretation x₁ w ≠ P.trace Boolean.interpretation x₂ w := by
    intro hEq
    exact hne (hdet x₁ x₂ (by intro v hv; rw [Finset.mem_singleton.mp hv]; exact hEq))
  have hex_t : ∃ xt, P.trace Boolean.interpretation xt w = true := by
    cases h1 : P.trace Boolean.interpretation x₁ w
    · cases h2 : P.trace Boolean.interpretation x₂ w
      · exact absurd (h1.trans h2.symm) hw_ne
      · exact ⟨x₂, h2⟩
    · exact ⟨x₁, h1⟩
  have hex_f : ∃ xf, P.trace Boolean.interpretation xf w = false := by
    cases h1 : P.trace Boolean.interpretation x₁ w
    · exact ⟨x₁, h1⟩
    · cases h2 : P.trace Boolean.interpretation x₂ w
      · exact ⟨x₂, h2⟩
      · exact absurd (h1.trans h2.symm) hw_ne
  rcases hex_t with ⟨xt, hxt⟩
  rcases hex_f with ⟨xf, hxf⟩
  have htf_ne : f xt ≠ f xf := by
    intro hEq
    have hconst : ∀ x, f x = f xt := by
      intro x
      cases hx : P.trace Boolean.interpretation x w
      · rw [hEq]
        exact hdet x xf (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxf])
      · exact hdet x xt (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxt])
    exact hne ((hconst x₁).trans (hconst x₂).symm)
  cases hft : f xt
  · have hff : f xf = true := by
      cases h : f xf
      · exact absurd (hft.trans h.symm) htf_ne
      · rfl
    right
    intro x
    cases hx : P.trace Boolean.interpretation x w
    · have hfx := hdet x xf (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxf])
      rw [hfx, hff]; rfl
    · have hfx := hdet x xt (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxt])
      rw [hfx, hft]; rfl
  · have hff : f xf = false := by
      cases h : f xf
      · rfl
      · exact absurd (hft.trans h.symm) htf_ne
    left
    intro x
    cases hx : P.trace Boolean.interpretation x w
    · have hfx := hdet x xf (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxf])
      rw [hfx, hff]
    · have hfx := hdet x xt (by intro v hv; rw [Finset.mem_singleton.mp hv, hx, hxt])
      rw [hfx, hft]

/-- **General Bipolar-Frontier `Φ₂` All-Non-Unate Binary-Gate Lower Bound (`nonunate_all_binaryGateCount_ge`):**
For ANY `m ≥ 2` and ANY Boolean function `f : Cube m → Bool` that is non-unate in EVERY coordinate
`i : Fin m`, EVERY unrestricted `Cslib` `BoolCircuit m 1` computing `f` (or `¬f`) requires at least
**`m + 1`** binary (`.and`/`.or`) gates (`m + 1 ≤ binaryGateCount C`). -/
theorem nonunate_all_binaryGateCount_ge {m : ℕ} (hm : 2 ≤ m) (f : (Fin m → Bool) → Bool)
    (hnonunate : ∀ i : Fin m,
      (∃ x : Fin m → Bool, x i = false ∧ f x = false ∧ f (flip i x) = true) ∧
      (∃ y : Fin m → Bool, y i = false ∧ f y = true ∧ f (flip i y) = false)) :
    ∀ (C : BoolCircuit m 1),
      ((∀ x, evalBool C x 0 = f x) ∨ (∀ x, evalBool C x 0 = !(f x))) →
      m + 1 ≤ binaryGateCount C := by
  have haux : ∀ k : ℕ, ∀ (C : BoolCircuit m 1),
      binaryGateCount C = k →
      ((∀ x, evalBool C x 0 = f x) ∨ (∀ x, evalBool C x 0 = !(f x))) →
      m + 1 ≤ binaryGateCount C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro C hk hcomp
        have hpos : frontierPos C.program {C.outputs 0} ∅ = Finset.univ := by
          ext i
          simp only [frontierPos, Finset.singleton_biUnion, Finset.biUnion_empty,
            Finset.union_empty, Finset.mem_univ, iff_true]
          by_contra hnot
          have hdec := (trace_unate_of_not_mem_polaritySupport i C.program (C.outputs 0)).2 hnot
          rcases hcomp with hposC | hnegC
          · obtain ⟨x, hxi, hfx, hff⟩ := (hnonunate i).1
            have hle := hdec x hxi
            change evalBool C (flip i x) 0 ≤ evalBool C x 0 at hle
            rw [hposC, hposC, hff, hfx] at hle
            exact Bool.noConfusion (hle rfl)
          · obtain ⟨y, hyi, hfy, hff⟩ := (hnonunate i).2
            have hle := hdec y hyi
            change evalBool C (flip i y) 0 ≤ evalBool C y 0 at hle
            rw [hnegC, hnegC, hff, hfy] at hle
            exact Bool.noConfusion (hle rfl)
        have hneg : frontierNeg C.program {C.outputs 0} ∅ = Finset.univ := by
          ext i
          simp only [frontierNeg, Finset.singleton_biUnion, Finset.biUnion_empty,
            Finset.union_empty, Finset.mem_univ, iff_true]
          by_contra hnot
          have hinc := (trace_unate_of_not_mem_polaritySupport i C.program (C.outputs 0)).1 hnot
          rcases hcomp with hposC | hnegC
          · obtain ⟨y, hyi, hfy, hff⟩ := (hnonunate i).2
            have hle := hinc y hyi
            change evalBool C y 0 ≤ evalBool C (flip i y) 0 at hle
            rw [hposC, hposC, hfy, hff] at hle
            exact Bool.noConfusion (hle rfl)
          · obtain ⟨x, hxi, hfx, hff⟩ := (hnonunate i).1
            have hle := hinc x hxi
            change evalBool C x 0 ≤ evalBool C (flip i x) 0 at hle
            rw [hnegC, hnegC, hfx, hff] at hle
            exact Bool.noConfusion (hle rfl)
        have hdet : frontierDetermines C.program ({C.outputs 0} ∪ ∅) f := by
          intro x y hxy
          have h0 := hxy (C.outputs 0) (by simp)
          change evalBool C x 0 = evalBool C y 0 at h0
          rcases hcomp with hposC | hnegC
          · rw [hposC, hposC] at h0; exact h0
          · rw [hnegC, hnegC] at h0
            cases hx : f x <;> cases hy : f y <;> simp [hx, hy] at h0 ⊢
        have hphi1 : phi2 ({C.outputs 0} : Finset (Wire m C.size)) ∅ = 1 := by
          unfold phi2 phi2Phase; simp
        rcases backward_phi2_bound hm f C.program {C.outputs 0} ∅ hdet hpos hneg with
          hbound | ⟨g', P', w', hlt, hdet'⟩
        · rw [hphi1] at hbound
          change m + 2 ≤ 1 + binaryGateCount C at hbound
          omega
        · rw [hphi1] at hlt
          have hlt_k : programBinaryGateCount P' < k := by
            change programBinaryGateCount P' + 1 < 1 + binaryGateCount C at hlt; omega
          obtain ⟨x, _, hfx, hff⟩ := (hnonunate ⟨0, by omega⟩).1
          have hnc : ∃ x₁ x₂, f x₁ ≠ f x₂ := ⟨x, flip ⟨0, by omega⟩ x, by rw [hfx, hff]; decide⟩
          let C' : BoolCircuit m 1 := ⟨P', fun _ => w'⟩
          have hcomp' : (∀ x, evalBool C' x 0 = f x) ∨ (∀ x, evalBool C' x 0 = !(f x)) :=
            eval_eq_or_neg_of_singleton_determines P' w' f hdet' hnc
          have hih := ih (binaryGateCount C') hlt_k C' rfl hcomp'
          have hlt' : binaryGateCount C' < binaryGateCount C := by
            change programBinaryGateCount P' < binaryGateCount C; omega
          omega
  intro C hcomp
  exact haux (binaryGateCount C) C rfl hcomp

/-! ### 3c. Markov's 1957 Inversion Complexity Theorem on `Cslib` `BoolCircuit` -/

/-- Returns `true` iff a `Boolean.Op` is `.not`. -/
def isNotOp : Boolean.Op → Bool
  | .not => true
  | .and => false
  | .or => false
  | .const _ => false

/-- The `Finset` of `.not` gate indices in a Boolean `Program`. -/
def programNotGates {m g : ℕ} (P : Program Boolean.signature m g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isNotOp (P.lines u).op = true

/-- Number of `.not` gates in a Boolean `Program`. -/
def programNotGateCount {m g : ℕ} (P : Program Boolean.signature m g) : ℕ :=
  (programNotGates P).card

/-- Number of `.not` gates in a `BoolCircuit m n`. -/
def notGateCount {m n : ℕ} (C : BoolCircuit m n) : ℕ :=
  programNotGateCount C.program

/-- Binary gates and `.not` gates are disjoint, so `binaryGateCount C + notGateCount C ≤ C.size`. -/
theorem binaryGateCount_add_notGateCount_le_size {m n : ℕ} (C : BoolCircuit m n) :
    binaryGateCount C + notGateCount C ≤ C.size := by
  unfold binaryGateCount notGateCount programBinaryGateCount programNotGateCount
  have hdisj : Disjoint (programBinaryGates C.program) (programNotGates C.program) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hb := (Finset.mem_filter.mp h1).2
    have hn := (Finset.mem_filter.mp h2).2
    cases hop : (C.program.lines u).op <;> simp [hop, isBinaryOp, isNotOp] at hb hn
  rw [← Finset.card_union_of_disjoint hdisj]
  calc (programBinaryGates C.program ∪ programNotGates C.program).card
      ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_le_univ _
    _ = C.size := by simp

/-- Number of `true → false` drops of `f` along a list of inputs `xs`. -/
def countDrops {m : ℕ} (f : (Fin m → Bool) → Bool) : List (Fin m → Bool) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (if f x = true ∧ f y = false then 1 else 0) + countDrops f (y :: rest)

/-- Monotone chain predicate on `{0,1}^m`: each consecutive pair satisfies `x ≤ y` coordinatewise. -/
def isMonoChain {m : ℕ} : List (Fin m → Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (∀ i, x i ≤ y i) ∧ isMonoChain (y :: rest)

private theorem countDrops_congr {m : ℕ} {f g : (Fin m → Bool) → Bool}
    (xs : List (Fin m → Bool)) (h : ∀ x ∈ xs, f x = g x) :
    countDrops f xs = countDrops g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y tail =>
          simp only [countDrops]
          rw [h x (by simp), h y (by simp), ih (fun z hz => h z (by simp [hz]))]

private theorem countDrops_eq_zero_of_monotone {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hmono : ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → f x ≤ f y) :
    ∀ xs : List (Fin m → Bool), isMonoChain xs → countDrops f xs = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hch => by
      have hle := hmono x y hch.1
      have h0 : (if f x = true ∧ f y = false then 1 else 0) = 0 := by
        split_ifs with h
        · rw [h.1, h.2] at hle; exact absurd (hle rfl) (by decide)
        · rfl
      simp only [countDrops, h0, zero_add]
      exact countDrops_eq_zero_of_monotone hmono (y :: rest) hch.2

private theorem countDrops_append_le {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ∀ (l₁ l₂ : List (Fin m → Bool)),
      countDrops f (l₁ ++ l₂) ≤ countDrops f l₁ + countDrops f l₂ + 1
  | [], l₂ => by simp [countDrops]
  | [x], l₂ => by
      cases l₂ with
      | nil => simp [countDrops]
      | cons y rest =>
          simp only [List.singleton_append, countDrops]
          split_ifs <;> omega
  | x :: y :: rest, l₂ => by
      have ih := countDrops_append_le f (y :: rest) l₂
      simp only [List.cons_append, countDrops] at ih ⊢
      omega

private theorem replaceLineWithConst_eval_at {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool) (x : Fin m → Bool),
      p.eval Boolean.interpretation x u = b →
      (replaceLineWithConst p u b).eval Boolean.interpretation x =
        p.eval Boolean.interpretation x
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | g + 1, .gate p line, u, b, x, hev => by
      cases u using Fin.lastCases with
      | last =>
          funext v
          cases v using Fin.lastCases with
          | last =>
              rw [Program.eval_gate_last] at hev
              simp only [replaceLineWithConst, Fin.lastCases_last, Program.eval_gate_last]
              exact hev.symm
          | cast v' =>
              simp [replaceLineWithConst]
      | cast u' =>
          rw [Program.eval_gate_castSucc] at hev
          have ih := replaceLineWithConst_eval_at p u' b x hev
          funext v
          cases v using Fin.lastCases with
          | last =>
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_last, ih]
          | cast v' =>
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact congrFun ih v'

private theorem replaceLineWithConst_lines_op_ne {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u v : Fin g) (b : Bool),
      v ≠ u → ((replaceLineWithConst p u b).lines v).op = (p.lines v).op
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | g + 1, .gate p line, u, v, b, hne => by
      cases u using Fin.lastCases with
      | last =>
          cases v using Fin.lastCases with
          | last => exact absurd rfl hne
          | cast v' =>
              simp [replaceLineWithConst]
      | cast u' =>
          cases v using Fin.lastCases with
          | last =>
              simp [replaceLineWithConst]
          | cast v' =>
              have hne' : v' ≠ u' := fun h => hne (by rw [h])
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.lines_gate_castSucc,
                Line.mapWires_op]
              exact replaceLineWithConst_lines_op_ne p u' v' b hne'

private theorem programNotGateCount_replaceLineWithConst {m g : ℕ}
    (P : Program Boolean.signature m g) (u : Fin g) (b : Bool)
    (hnot : (P.lines u).op = .not) :
    programNotGateCount (replaceLineWithConst P u b) + 1 = programNotGateCount P := by
  unfold programNotGateCount
  have hu_mem : u ∈ programNotGates P := by
    simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hnot]; rfl
  have heq : programNotGates (replaceLineWithConst P u b) = (programNotGates P).erase u := by
    ext v
    by_cases hvu : v = u
    · subst hvu
      simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      rw [replaceLineWithConst_lines_op]; simp [isNotOp]
    · simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, hvu, not_false_eq_true, true_and,
        replaceLineWithConst_lines_op_ne P u v b hvu]
  rw [heq, Finset.card_erase_of_mem hu_mem]
  have hpos : 0 < (programNotGates P).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
  omega

private theorem eval_monotone_of_no_not_lt {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (k : ℕ),
      (∀ v : Fin g, v.val < k → (P.lines v).op ≠ .not) →
      ∀ (x y : Fin m → Bool), (∀ i, x i ≤ y i) →
        ∀ (w : Wire m g), (match w with | .input _ => True | .gate v => v.val < k) →
          P.trace Boolean.interpretation x w ≤ P.trace Boolean.interpretation y w
  | 0, .empty, _, _, x, y, hxy, w, _ => by
      cases w with
      | input a => exact hxy a
      | gate u => exact Fin.elim0 u
  | g + 1, .gate P line, k, hno, x, y, hxy, w, hwlt => by
      have hno' : ∀ v : Fin g, v.val < k → (P.lines v).op ≠ .not := by
        intro v hv
        have h1 := hno v.castSucc hv
        simpa [Program.lines_gate_castSucc] using h1
      refine Wire.lastCases ?_ (fun u => ?_) w hwlt
      · intro hglt
        have hnot_last : line.op ≠ .not := by
          have h1 := hno (Fin.last g) hglt
          simpa [Program.lines_gate_last] using h1
        have hwire_lt : ∀ idx : Fin (Boolean.signature.Arity line.op),
            match line.wires idx with | .input _ => True | .gate v => v.val < k := by
          intro idx
          cases hw : line.wires idx with
          | input _ => trivial
          | gate v => exact lt_trans v.isLt hglt
        rcases line with ⟨op, wires⟩
        cases op with
        | const c => rw [trace_gate_last_eq, trace_gate_last_eq]; exact le_refl _
        | not => exact absurd rfl hnot_last
        | and =>
            have h0 := eval_monotone_of_no_not_lt P k hno' x y hxy (wires 0) (hwire_lt 0)
            have h1 := eval_monotone_of_no_not_lt P k hno' x y hxy (wires 1) (hwire_lt 1)
            simp only [trace_gate_last_eq, Boolean.interpretation]
            revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
        | or =>
            have h0 := eval_monotone_of_no_not_lt P k hno' x y hxy (wires 0) (hwire_lt 0)
            have h1 := eval_monotone_of_no_not_lt P k hno' x y hxy (wires 1) (hwire_lt 1)
            simp only [trace_gate_last_eq, Boolean.interpretation]
            revert h0 h1
            cases P.trace Boolean.interpretation x (wires 0) <;>
              cases P.trace Boolean.interpretation x (wires 1) <;>
              cases P.trace Boolean.interpretation y (wires 0) <;>
              cases P.trace Boolean.interpretation y (wires 1) <;> decide
      · intro hult
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact eval_monotone_of_no_not_lt P k hno' x y hxy u (by cases u <;> exact hult)

private theorem list_split_monotone_bool {m : ℕ}
    (h : (Fin m → Bool) → Bool)
    (hmono : ∀ a b : Fin m → Bool, (∀ i, a i ≤ b i) → h a ≤ h b) :
    ∀ xs : List (Fin m → Bool), isMonoChain xs →
      ∃ l₁ l₂ : List (Fin m → Bool),
        xs = l₁ ++ l₂ ∧
        isMonoChain l₁ ∧ isMonoChain l₂ ∧
        (∀ x ∈ l₁, h x = false) ∧ (∀ x ∈ l₂, h x = true)
  | [], _ => ⟨[], [], rfl, trivial, trivial, by simp, by simp⟩
  | [x], _ => by
      cases hx : h x
      · exact ⟨[x], [], by simp, trivial, trivial, by simp [hx], by simp⟩
      · exact ⟨[], [x], by simp, trivial, trivial, by simp, by simp [hx]⟩
  | x :: y :: rest, hch => by
      obtain ⟨l₁, l₂, hcat, hc1, hc2, hf, ht⟩ := list_split_monotone_bool h hmono (y :: rest) hch.2
      cases hx : h x
      · cases l₁ with
        | nil =>
            refine ⟨[x], y :: rest, rfl, trivial, hch.2, by simp [hx], ?_⟩
            rw [hcat]; simpa using ht
        | cons z zs =>
            have hzy : z = y := by
              have := congrArg List.head? hcat; simpa using this.symm
            subst hzy
            refine ⟨x :: z :: zs, l₂, by simp [hcat], ⟨hch.1, hc1⟩, hc2, ?_, ht⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hx
            · exact hf a ha'
      · have hy : h y = true := by
          have hle := hmono x y hch.1
          rw [hx] at hle
          cases h' : h y
          · rw [h'] at hle; exact absurd (hle rfl) (by decide)
          · rfl
        have hl1_nil : l₁ = [] := by
          cases l₁ with
          | nil => rfl
          | cons z zs =>
              have hzy : z = y := by
                have := congrArg List.head? hcat; simpa using this.symm
              subst hzy
              have hzf := hf z (by simp)
              rw [hy] at hzf; exact Bool.noConfusion hzf
        subst hl1_nil
        simp only [List.nil_append] at hcat
        refine ⟨[], x :: y :: rest, rfl, trivial, hch, by simp, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx
        · rw [← hcat] at ht; exact ht a ha'

/-- **Markov's 1957 Inversion Complexity Theorem (`Program` Form):**
Along any monotone chain `xs`, every wire `w` of a Boolean `Program` `P` has at most
`2 ^ (programNotGateCount P) - 1` `true → false` drops. -/
theorem program_countDrops_le_two_pow_notGateCount {m : ℕ} :
    ∀ (r : ℕ) {g : ℕ} (P : Program Boolean.signature m g) (w : Wire m g)
      (xs : List (Fin m → Bool)),
      programNotGateCount P = r →
      isMonoChain xs →
      countDrops (fun x => P.trace Boolean.interpretation x w) xs + 1 ≤ 2 ^ r
  | 0, g, P, w, xs, hr, hch => by
      have hno : ∀ v : Fin g, v.val < g → (P.lines v).op ≠ .not := by
        intro v _ hvnot
        have hvmem : v ∈ programNotGates P := by
          simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hvnot]; rfl
        have hpos : 0 < (programNotGates P).card := Finset.card_pos.mpr ⟨v, hvmem⟩
        change (programNotGates P).card = 0 at hr
        omega
      have hmono : ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) →
          P.trace Boolean.interpretation x w ≤ P.trace Boolean.interpretation y w := by
        intro x y hxy
        exact eval_monotone_of_no_not_lt P g hno x y hxy w (by cases w with | input _ => trivial | gate v => exact v.isLt)
      rw [countDrops_eq_zero_of_monotone hmono xs hch]
      decide
  | r + 1, g, P, w, xs, hr, hch => by
      have hne : (programNotGates P).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        change (programNotGates P).card = r + 1 at hr
        rw [hempty, Finset.card_empty] at hr
        omega
      let u₀ : Fin g := (programNotGates P).min' hne
      have hu₀_mem : u₀ ∈ programNotGates P := Finset.min'_mem _ hne
      have hu₀_not : (P.lines u₀).op = .not := by
        have h := (Finset.mem_filter.mp hu₀_mem).2
        cases hop : (P.lines u₀).op <;> simp [hop, isNotOp] at h ⊢
      have hno_lt : ∀ v : Fin g, v.val < u₀.val → (P.lines v).op ≠ .not := by
        intro v hv hvnot
        have hvmem : v ∈ programNotGates P := by
          simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hvnot]; rfl
        have hle : u₀ ≤ v := Finset.min'_le _ v hvmem
        change u₀.val ≤ v.val at hle
        omega
      have hex_arg : ∃ w₀ : Wire m g,
          (match w₀ with | .input _ => True | .gate v => v.val < u₀.val) ∧
          ∀ x : Fin m → Bool, P.eval Boolean.interpretation x u₀ =
            !(P.trace Boolean.interpretation x w₀) := by
        rcases hlu : P.lines u₀ with ⟨op, wires⟩
        rw [hlu] at hu₀_not; dsimp only at hu₀_not; subst hu₀_not
        refine ⟨wires 0, ?_, fun x => ?_⟩
        · cases hw : wires 0 with
          | input _ => trivial
          | gate v =>
              have h0 : ∃ idx : Fin (Boolean.signature.Arity (P.lines u₀).op),
                  (P.lines u₀).wires idx = Wire.gate v := by
                rw [hlu]; exact ⟨0, hw⟩
              rcases h0 with ⟨idx, hidx⟩
              exact program_lines_gate_lt P u₀ idx v hidx
        · rw [← Program.lines_eval, hlu]; rfl
      rcases hex_arg with ⟨w₀, hw₀_lt, hu₀_ev⟩
      let hfn : (Fin m → Bool) → Bool := fun x => P.trace Boolean.interpretation x w₀
      have hh_mono : ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → hfn x ≤ hfn y := by
        intro x y hxy
        exact eval_monotone_of_no_not_lt P u₀.val hno_lt x y hxy w₀ hw₀_lt
      obtain ⟨l₁, l₂, hcat, hc1, hc2, hf, ht⟩ :=
        list_split_monotone_bool hfn hh_mono xs hch
      let P_f := replaceLineWithConst P u₀ true
      let P_t := replaceLineWithConst P u₀ false
      have hr_f : programNotGateCount P_f = r := by
        have h : programNotGateCount P_f + 1 = programNotGateCount P :=
          programNotGateCount_replaceLineWithConst P u₀ true hu₀_not
        omega
      have hr_t : programNotGateCount P_t = r := by
        have h : programNotGateCount P_t + 1 = programNotGateCount P :=
          programNotGateCount_replaceLineWithConst P u₀ false hu₀_not
        omega
      have heq1 : countDrops (fun x => P.trace Boolean.interpretation x w) l₁ =
          countDrops (fun x => P_f.trace Boolean.interpretation x w) l₁ := by
        refine countDrops_congr l₁ fun x hx => ?_
        have hfx : P.trace Boolean.interpretation x w₀ = false := hf x hx
        have hu1 : P.eval Boolean.interpretation x u₀ = true := by
          rw [hu₀_ev x, hfx]; rfl
        have hev := replaceLineWithConst_eval_at P u₀ true x hu1
        cases w with
        | input _ => rfl
        | gate v => simp only [Program.trace_gateWire, Program.gateFunction_apply, P_f, hev]
      have heq2 : countDrops (fun x => P.trace Boolean.interpretation x w) l₂ =
          countDrops (fun x => P_t.trace Boolean.interpretation x w) l₂ := by
        refine countDrops_congr l₂ fun x hx => ?_
        have htx : P.trace Boolean.interpretation x w₀ = true := ht x hx
        have hu1 : P.eval Boolean.interpretation x u₀ = false := by
          rw [hu₀_ev x, htx]; rfl
        have hev := replaceLineWithConst_eval_at P u₀ false x hu1
        cases w with
        | input _ => rfl
        | gate v => simp only [Program.trace_gateWire, Program.gateFunction_apply, P_t, hev]
      have ih1 := program_countDrops_le_two_pow_notGateCount r P_f w l₁ hr_f hc1
      have ih2 := program_countDrops_le_two_pow_notGateCount r P_t w l₂ hr_t hc2
      have hsplit := countDrops_append_le (fun x => P.trace Boolean.interpretation x w) l₁ l₂
      rw [← hcat, heq1, heq2] at hsplit
      rw [pow_succ']
      omega

/-- **Markov's 1957 Inversion Complexity Theorem (`BoolCircuit` Form):**
For EVERY unrestricted `Cslib` `BoolCircuit m 1` computing `f` and EVERY monotone chain
`xs : List (Fin m → Bool)`, **`countDrops f xs + 1 ≤ 2 ^ (notGateCount C)`**. -/
theorem markov_drops_le_two_pow_notGateCount {m : ℕ} (C : BoolCircuit m 1)
    (f : (Fin m → Bool) → Bool) (hcomp : ∀ x, evalBool C x 0 = f x)
    (xs : List (Fin m → Bool)) (hch : isMonoChain xs) :
    countDrops f xs + 1 ≤ 2 ^ (notGateCount C) := by
  have h := program_countDrops_le_two_pow_notGateCount (notGateCount C) C.program (C.outputs 0)
    xs rfl hch
  have heq : countDrops (fun x => C.program.trace Boolean.interpretation x (C.outputs 0)) xs =
      countDrops f xs := countDrops_congr xs fun x _ => hcomp x
  rwa [heq] at h

/-! ### 3d. Concrete `secp256k1` `isValidSecpXBool` Witnesses: All-256 Non-Unate, `128`-Drop Chain, and `265 ≤ C.size` -/

private theorem secp_p_lt_two_pow_256 : Secp256k1.p < 2 ^ 256 := by decide

private theorem isValidSecpXBool_encodeNat_of_lt {x : ℕ} (hx : x < Secp256k1.p) :
    isValidSecpXBool (encodeNat 256 x) = isValidSecpXNat x := by
  unfold isValidSecpXBool
  rw [decodeNat_encodeNat 256 x (lt_trans hx secp_p_lt_two_pow_256)]

private theorem isValidSecpXBool_allOnes :
    isValidSecpXBool (encodeNat 256 (2 ^ 256 - 1)) = false := by
  unfold isValidSecpXBool
  rw [decodeNat_encodeNat 256 (2 ^ 256 - 1) (by decide)]
  cases hv : isValidSecpXNat (2 ^ 256 - 1)
  · rfl
  · exfalso
    have hlt := ((isValidSecpXNat_eq_true_iff _).mp hv).1
    have hge : Secp256k1.p ≤ 2 ^ 256 - 1 := by decide
    omega

private theorem allOnes_testBit (i : Fin 256) : (2 ^ 256 - 1).testBit i.val = true := by
  revert i; decide

private theorem flip_encodeNat_eq_or {m : ℕ} (j : Fin m) (x : ℕ) (hbit : x.testBit j.val = false) :
    flip j (encodeNat m x) = encodeNat m (x ||| (1 <<< j.val)) := by
  funext k
  unfold encodeNat
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj
    simp only [flip_apply_same, hbit, Bool.not_false, Nat.le_refl, Nat.sub_self,
      decide_true, Bool.true_and]
    decide
  · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    rw [flip_apply_ne j _ k hkj]
    have h1 : (decide (j.val ≤ k.val) && (1 : ℕ).testBit (k.val - j.val)) = false := by
      by_cases hle : j.val ≤ k.val
      · have hpos : 1 ≤ k.val - j.val := by omega
        have hlt : 1 < 2 ^ (k.val - j.val) :=
          lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
        simp [hle, Nat.testBit_lt_two_pow hlt]
      · simp [hle]
    rw [h1, Bool.or_false]

private def checkValidX (x y : ℕ) : Bool :=
  decide (x < Secp256k1.p) &&
  decide ((y * y) % Secp256k1.p = (x * x % Secp256k1.p * x + 7) % Secp256k1.p)

private def checkInvalidX (x w : ℕ) : Bool :=
  let r := (x * x % Secp256k1.p * x + 7) % Secp256k1.p
  decide (x < Secp256k1.p) &&
  decide (r ≠ 0) &&
  decide ((w * w) % Secp256k1.p = Secp256k1.p - r)

private theorem isValidSecpXNat_of_checkValidX {x y : ℕ} (h : checkValidX x y = true) :
    x < Secp256k1.p ∧ isValidSecpXNat x = true := by
  simp only [checkValidX, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, isValidSecpXNat_of_sqRoot_cdp h.1 h.2⟩

private theorem isValidSecpXNat_of_checkInvalidX {x w : ℕ} (h : checkInvalidX x w = true) :
    x < Secp256k1.p ∧ isValidSecpXNat x = false := by
  simp only [checkInvalidX, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, isValidSecpXNat_false_of_negSqRoot h.1.1 h.1.2 h.2⟩

private def invalidBase7Witnesses : List (ℕ × ℕ) := [
  (0, 0x8F537EEFDFC1606A0727CD69B4A7333D38ED44E3932A7179EECB4B6FBA9360DC),
  (5, 0x350AE3B48047ADACDEEA49FB8A0B289A94F726801078408ABA79631FA7A1B6BA),
  (7, 0x46FF56067DB77014A475505E0CCE5270031AF120D71CB2815308D0A174712702),
  (9, 0x57820B4C969CF838368CA38A830D8D26FCB83E816151A1F5611512499A8DFC74),
  (10, 0x1DE79599A5A0136887CE8F39B6637591793C3B70BAEEBCA975CAD0E2D6333633),
  (11, 0x1E39FEB7DF3A5F270848CF4665DEDB501A90EF0060676C542675A1D18BD1F0FC),
  (15, 0x1CE2A2A98BB1E76BFF2ED74946AED7D0444099194AEAF3C0A6013F91677F1E44)
]

private def validBase7Witnesses : List (ℕ × ℕ) := [
  (1, 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE),
  (2, 0x990418D84D45F61F60A56728F5A10317BDB3A05BDA4425E3AEE079F8A847A8D1),
  (3, 0xD0DCCC6A374F85C7CB5F1A6425BC6BB4A20C877AD1A9F143F0DD788060B640E4),
  (4, 0x598EC453728E0FFE0AE2F5E174243CF58F2A3F2C83D2457B43036DB568B11093),
  (6, 0x2A410A830399BCCCD3F8B867BBADB95CB5A17786B4E7A0250DFF50B7873A9A40),
  (8, 0xCAD0D0112833C87BDB1FF9472F0F1EB5AED3118E35BACAA6465E79761176F3DE),
  (13, 0x2CCEF9496DC270F1A6308428A780587E97CAA63C6109C3ED4D6B63373049C314)
]

private def incXFlipTable : List (ℕ × ℕ) := [
  (0, 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE),
  (0, 0x990418D84D45F61F60A56728F5A10317BDB3A05BDA4425E3AEE079F8A847A8D1),
  (0, 0x598EC453728E0FFE0AE2F5E174243CF58F2A3F2C83D2457B43036DB568B11093),
  (0, 0xCAD0D0112833C87BDB1FF9472F0F1EB5AED3118E35BACAA6465E79761176F3DE),
  (0, 0xD74EC70FF4377777092FE3E7622FD0B12C9E23CF9F8268732822C9C7757F357),
  (0, 0x38375C2B8764EBAB2CC8C3D86737D81EA7D15C0F682A0D5391BCA3DC36B606DC),
  (0, 0xA4C62CE46ABE5F938C3F09744B0FBD463F30FA864117645CBA4055DF671E20D1),
  (5, 0x7F28501EAD0C270CB61A9E2596A5F27AA2F2D35E6850B629B771DFD1586C4C5C),
  (7, 0x1807249CB18B61C98C0BFA7BD4C49DB83BC1D3C9A38373FB9D90CFF26B2C225A),
  (5, 0x61F150103EDF651414CDCF45CA3AD9190C09E00DABDDE6633A8E8227E8B81E47),
  (0, 0x6FBBA4721AA1BDD9B3F7451CCB98F9C7A4C303B8E35B081DDEE8E44F3B59905B),
  (0, 0xA272359EAAE279C49612104379997CD5EBF61418A1569E1F2CB39B837D86D870),
  (5, 0x3DE0B216139DA2394A977AE19BBF0908B63F4789ED6EEFD85A092EED48A5661C),
  (0, 0xFDC562912B090CBA702F263D86C2B565E2B7863623A3B9FE7D119B418CE92D52),
  (7, 0xFB4015B0C9559BFF496533740068E84D80094FE011C3492D3702323D3C83C8EA),
  (9, 0xBFEE1282FB998E532A410F0FF6A5F5D3B5AE677AB0923735C1DC76C7BE79CB27),
  (0, 0x3C81E87241D9451D286DDBE65B14D47234307B80CE74B8921AF7D4935707549D),
  (9, 0x79976F25068FC66FEB25493972F35F398D96DE063BFC1C462C579150655BB2BC),
  (7, 0x3E38230E231F6EB5B4D4A604A8BE213916395C1D62A4D32F6248C9800648969B),
  (5, 0x594F4C8226766CA0A6228A352C90404CA8FD973CE1B70C3FC45025554A9F6354),
  (10, 0x5E8A944AD1DC82D322FA5F30D3CE150452CBECC258C63159C223913492B2C59D),
  (9, 0xAEAEE61BB8B1D4EF5D8AD03314E53D1A2E1CE9DB705735822753E694DB20196E),
  (0, 0x6A7E614CDBE67EA41DAD2CF9547ADB3E90CEEE64A8BFB53594C55FA966814871),
  (0, 0xC2A35969DA91E49612D70E32A2028053EB4AA9778C22E52A0131E1AAD60E16B1),
  (5, 0x12B818788FDD75A4F915805797B653A7AE4D1D035C1AD816383A002657CAF654),
  (5, 0x979C4C497F9F9221615ABFDE6ED6DFFF8194BA961F787FA395AB83C2C174687),
  (0, 0x8AE8AD47E9E2812D4655693DB6E215F86AF092DB542120331C4E0B04D09DF0E7),
  (5, 0xA8FE8FCAF69142FF681AF1A68C42208FEF6C6A3C9A80683CFD442ECDC2FA6C3E),
  (0, 0x7A06D40443E815CBB9A81C0276E043E7F5183AA6181C1C7881F3F9FB6EA3CD78),
  (15, 0x86349F455EAEC4833E027C3061AEE51F1C48C10838ABCBB312C3BBDDB9DF48EF),
  (0, 0x7CA06182FE8DAF4D4104EC5B6C0D090242B6B9D08B9ADBE055C8BD71D392EA2C),
  (0, 0x670355B776B659446D7AFE1CCE5261517C87B5871D7C43D3F8E7E8A5B8FC9B98),
  (7, 0x15098598DC12CF294EA5AC1EB5EEAE9139F5CFD3D0FFDCFA7297A01DCE1EE9DF),
  (5, 0x7496E4E6FB73600C995AB52714406E75445005A3139275658CF64B6569A48F29),
  (0, 0x5122B0CDD5272833AE436C892B04549632D1AEED377F54B0288BFE7BDFC595C2),
  (0, 0x6941F27C6634EDE920FFD33DD4B3E4BD2777DEE36C262E533E4DEB40C8FF7D93),
  (0, 0x2E43B9C9FC48DD8F1118D261D8DA6788ECF1858D3E33D842AA0F8B0F81A76CE2),
  (0, 0x7463EEC7893CC4DDE7AEA81C9062842D2CD318447AA863BB9B5765B5E91E2819),
  (5, 0x5D8706BB83801645E7CEA932F0E23519B2438531F168DB0187512ADFDAE09978),
  (0, 0xEFE92D051F4FAB92649AA1540F459427CB68EBB9914BF586AE95BFCB920ECC87),
  (7, 0xB5DDDB5F66A779E59FDAE22D90AFD0048F9A36F2E0F8B686C3385E93083B3382),
  (0, 0x134AE4D1B78D340E1A895CAF7F33B5AEBD341AD01443128D38DB22096888D936),
  (5, 0x55C5B8D60547D9B19C737A247EFFABED32659900971565E22804B4A441BC45C8),
  (0, 0xD6EFC0C4558BC2E994D62BAE25035F76135A368174AC7BD79E51E6E6FA024E8D),
  (7, 0x1BEF906FF604F5AE353B718EBF722EED55F79F39A4F13A13394E00B4657A2DA3),
  (0, 0x4ED3BF9C699CBC4831E718632C4F81538F40A9722547D96A802ECAB697C973D5),
  (0, 0x1E1F3A8D7D43997A640868A79B303AECD8095644A89F387D1992DB08D5E7C109),
  (0, 0x18FE20CA7F8840AB4DD17506FBF31215A695882B9B6DC4A5C5ED1F44C66E83F7),
  (0, 0x5EE3979DC9CF329E9257AAC73FCA0D1812DF52AAE163B5F893259CD908AC18FC),
  (0, 0x51C3AACBA55ECA73F87AA76D1875C95CC1E0253D5AFD9D9CFDAD8A54A5D0004B),
  (0, 0x351BDD3656F2BF0CD933DC56AE633D8664E9927A7B13E90E0FB2786D779FAA81),
  (5, 0x9916B1461B0B80FBCC880186A1A961AEC57AFE86ED84313B3E40023477EA4031),
  (5, 0x3159DF47DADF35D818AA28D0EBBD80E0044E2F08C12B3DBA023D39DC12A8DE0D),
  (0, 0x5B57A79FE04DAD44D59D8D347C3CF2B9E1C6728807FF67F24D82AD0F84157D09),
  (0, 0x9F67A93FF861913088763675D679B1A69A5DA39B6EA52FC71CEBFC7F711509D8),
  (0, 0x422D7284ACDF160B4FE865931936FC9639F36CDF41E5CAAA1D075AE6AA6C1934),
  (0, 0xA5FF6BAAF61B5E800CA8C8A8DF431DDE0495E7FF10C71E0EB601774F9E57C747),
  (9, 0xAECD3522E8591716CEE93F5B8ACCF2D7BF18887A5AFF116A6545C3AC0563C908),
  (15, 0xE1553555665EB0E25148F91495DE4C62C363E94263DE4EDE7384359AF720BC5),
  (9, 0xA135F605E347DAE1F83A1E2BC453EFEA2C48C06AD5B0B2D929869D858C90F7C2),
  (0, 0xFBF6B959FAFCBE405FDD74E460ECA38192F2DFF1FE64EE62A525E5B3C90F4D47),
  (5, 0x2CA0AF2257BF33D164153785532EB509F2FD0F3BEB57C564EA49D525AA7B6197),
  (9, 0x63A9CF4FCA8E0A9EA8BEDEC4AA922B3879882103839F4DC434787DAF578DF870),
  (7, 0x7A72F92038329B84E885526773E2F10EE991B2CB87C3BF9826C4BB9A87B9D1F1),
  (7, 0xB95FAD1254FFAB9401FA136652B52251D40053BF1646F9E9AF59CA460E5B11C2),
  (0, 0x1B90B996B22E3824C3BE2C45C8486B654CBF1C072EB02A389F2D57CAF127960C),
  (7, 0x3187F4F0F1C3C1F639AB12021B8ED162EDDC287DEBCADB12D69C300FA01A9244),
  (0, 0xB01AC7E0D2A6F792E23D98F95A77C87AA70EED2B33B968D69DFBE6C6C7B61DF1),
  (10, 0x774BA036AD33A4535836D6C7D43FC35E0E7246CBBBEB71FD9B8C5FD8C5BF9B5A),
  (0, 0xB76D9ABB1A8FEC4D706FD6EDB53D1C28BBE0B20D5865410D9CDFDF0A75C920CF),
  (7, 0x7DF0457986AEB4DE56A0C9985148C301B16BB184F506766858D4EEDAB039EE33),
  (7, 0xDDA925FCB69902F4C2FC94404714EFEFCF4D733D2E255836435866BB6D091A13),
  (9, 0x96D8942A7428AA4B1CB2C855E3DD00D0505D0B32567162CA22D265E96345D165),
  (5, 0xF41EA51138401DF7183BC679127BB9CDB488ADE35548645C7016150DCE23D814),
  (0, 0x19D0AA80C69441CCFCBF2651872457F8256A98E734B3ABA4402056CD81371586),
  (5, 0x72456C35E90696C674FD48BEC20CC3C6BB25E31656C9BF45D71A360E5E2F83C0),
  (0, 0xDCC44B5A7E7873FBF24AFEC505E4F5AD9F2ADA36B244842C306A65B64B75DBBD),
  (0, 0x805D9639FDC7FF139B4E3CEE56C20435410E8033A131DF4904359D97284DD5F8),
  (5, 0x3340824DCD5BA831A561B33353CCB6BA9F84435C1AE8D0AB78F744D22C16D191),
  (5, 0xD238AC3E26C1F37A6B8CB372B2D09B3F0BFCA8005EF8FE6A57B1035263017677),
  (0, 0x9DD058B329719960402A43AAD1FE04CEFAF010D3AA4A4D76506B85510AD82D17),
  (0, 0x6AFD1E53E262EC4A177EEF05B6C85D84040E8C30B2EF9710F88F83975D87B20B),
  (7, 0xB29280DD60FC3FAA6691C533E1DDEEA20D5FBE7D0960FCD1A1D4BF15EC0B8C06),
  (5, 0x55FD48EFE91FF11B61081255C59C2C2668953B3D2FEAA28072D832B7B8207CA8),
  (0, 0xD1B5261FE9DECDF1C4C364FFA23E8AA3FA34CEA78F572FE5DDE72793C4613D1F),
  (0, 0x590A42847E5EE446274EDE0AFF97D4BC444399858E4896A9DD5313FC39C39A6B),
  (7, 0x85921C09A4873A33E7427CDD60ABFF401460065B0B1B3FD15EE953A94276BFBE),
  (0, 0x6DE388B6DD2E2FF1FD795B7B543925464214E09D7CEDB429ABC57358B5E04A3C),
  (5, 0x2ECC09747B069533C8FE583157E2A1B91112867DBC3E6FEDC1393AC8B254360E),
  (0, 0xA2BA7036514E0AD6D63BA79A33C3CF258C1A6669334B5B30B368F7B311AD0951),
  (5, 0x3A5AEDE4F88A15AA56732F325EB630822AD650EC6A86915F612B569EB3C4A73E),
  (5, 0x25CFB9777BC633F0EB5847AEFA879B7D4B9FFAC65063D8F4DEAB182899FED38B),
  (0, 0xCC9FFCCD2C8CCE7133D0DED5CF5A8AF2D1537D8495CD4CC2CD9330C864ED4A71),
  (0, 0xCACFAF401CC48DB19F5F39FF045A9A5649DDE84E42CA4067B70D547A83A670FF),
  (5, 0xED00185CE5941E0730AC0E004F70B403AD4808B284C46954E343049C8C1B89C5),
  (0, 0xA63073578AE67473B0DBB22076867B5BE7941220A0E9FA2348152AE5218B3398),
  (5, 0xC5CA494D56EE771BA40A5F61EC8360EFCBB351E02A491406AB7F3F1D0BA607D1),
  (0, 0xDF7555B73C65B5EA6D194CA62F09E3E2CA7F17FC29E2A34B061C24FA7A038CD8),
  (7, 0x1BD78E7069DE05A707D0EC0C4BE86065B957ADD188C2F3B49FFB252F41DDD14A),
  (0, 0xA48BBC2E53171493F1FAC740F0855D66C799A10394DABEAF556C609778ACEA53),
  (0, 0x608B2FCD5575E2BBF9FB1781F99E049E382F6B798AF7232330E0A76806B9D30),
  (9, 0x527B0728F562EFAAA48DF7030FB27074BF76752E68C7E358ECD34A10E77D1C6C),
  (0, 0x93E8AAC695B08C76773B73595D28BAD92E2234CBF12A980D5658A18A4B483BF3),
  (15, 0x70D46D36F30C4FF173D93A96F584C252316CB5E59EFC6EB616CD04238735554C),
  (0, 0x50833BF308118354BD75CC1166E49F0BDB97A23EAB8799B9B0F1C204CC7A6A77),
  (10, 0xBA8BC49ACCE70BA0AADFD818DEDF2CA6767B22DDEBDAE49D97CD86739384ACA5),
  (9, 0xC3CA527016D9253197B5406C986D73F9B543DC36CBB89DDD8532219A16589844),
  (9, 0x4EB258D989226A8D4711EC557BADB7C66F9E45E471A49926FB93BDB367056BBA),
  (5, 0x50CE01F029DD537469A4F2D485BA31004C0FAC8C89BFF997425BE0542B5E8E2E),
  (9, 0x43E2A64D71DE474E7856B0D75A50BFC0E8CDA30712D04C23BB100A8BD841785C),
  (0, 0x32D54CE9CD185C93396570B9AA6EAF6B7857388D77419F855E2858D0CFA5305E),
  (0, 0x50CD5839171FD2400C270C4EB9D6863739D3BBC1FD06CDC67EF2C1FF9EB57FE9),
  (5, 0x1620AC9C2AEE2ED91DB83F25464E2EF1DA7A64743A15014AFD825D7A851A0B5),
  (0, 0x6B483093ED6193D26E62F8E5C66BD7C3655F59D9294FD32CE6288798D8892039),
  (0, 0x68492760C0365419D74CD3E8A7EB48F218DAFD3BAF3017A5E1AB015EBE183097),
  (5, 0xD039D6FA73C79D6E1F9B862BDB3E356B218B74CA94EDA11A50563FC77F6BBFAF),
  (5, 0x63ECF1741A08A751A05B3E49EA025C3A9866868B92BF41980919F6C82FDBC5A5),
  (0, 0xB211684DF0A4C0535CA8A929A3485D5C290213E85B5610E3674A78C8E1062DB),
  (0, 0x93DF358040B2861F957CAC9D3A803148D2A3C194DADF89AC1A087A81ED09AFA5),
  (9, 0xC89DE34CC1BDF6E7EDC88561EBC810DB5C08D5C78525DD3E7E26D6E0E48A3975),
  (0, 0x1D6050E9E1A1F46954E37833F88C55940C45B16DFF8AE3A6B185B43BE49E48F4),
  (0, 0xCA27C6D9535A281EFB99954958DBF68D10412A3313593DD580B7B5C41DDA657),
  (7, 0xC21DEA0FC05C696B6353D4AB57CBEC43C98EA6D18668F325352170FA90B845E1),
  (0, 0xA17B367F94FA123B69D9E711526D2B293110DE9DA7AE317D5F03006735083EED),
  (5, 0xE7B9A51A6B46AAB0146B8479D6008930C063D9BF292718D2AC2DE12F6C44CE55),
  (5, 0xAFFF1AB4F4099B173F8C284151B7DFEC52168ED9B50248E56A9244369FD93333),
  (0, 0x27F4E2E5F9E58897ADF9C12879099888495B22161DD36C2E49E9818CA13DB714),
  (5, 0xDED4A49CA51318420CB4173B3CA923C50DD2195CCA4F7627BAE05EB0E5B6582F),
  (5, 0x2BE32635C15252DDF76CE0425F9DE2CD210D0C1884461DEFF7FC101E7FE7EEB0),
  (0, 0x75BF87A4ADD5839BF0CAE4891714E6BDD496E8BC565D835204C8152BC9D8907A),
  (0, 0x39DC1A8362E96E18AC6B25E54C8AD2D3C1F291CF58ECA66DE17FB413EC4E8D5F),
  (15, 0xA88858A8FF72EF0481977AAD8A38DE9C56D2786CB5AC90234E68252F5F3A863F),
  (0, 0x2B98FC710E00DBBA351BF73B7C2A7D54AF26551E659E3408CA4EF54C4636CAA1),
  (9, 0xE36ECDDC518796E1D156288A6500DD289A28EBC78260F575EDFD9F7305B4935F),
  (5, 0xEA8BA775F82E64C5643DE6A4B6E12E0833E5FBE2D9D3A7289DEDCF42F91163E9),
  (7, 0x971D9E4B80E83FF5A2F4215C782A359BAFAFC69BE958A076D85C172984285F2E),
  (0, 0x619551E9BDB81771A47BC7AEA6E06E12C8D4A725C1BB643C80760B2D1413E3B4),
  (0, 0x45AEC69C2ECF00449F9FC122F2C16E02D4692B50A98A70CCD17A1FDA60948CD),
  (0, 0x932E7AF4B602E19D5DCA44D1F90D0EB791438854E8C6D523D38758E05CFC9F29),
  (5, 0x88F336CD9D5DDE517F93759260A3C8EE5E1C573C4B84599E9E9BA1AD9E735917),
  (0, 0x90CD774A99DD5B833F094BFF2F9E2CDB48A219CBF558B5DD1891B29FF045224D),
  (5, 0xC2282C38CAA7EF721758DFD34CBA51C121CABE1AEEF2BA0817173E33018CE3C5),
  (9, 0xBDA0A7DFA4DE82D31399453F077E3F6C75FECAA6C5B25FA1E825EFDD6AAFB8C7),
  (7, 0x8880445096CAE3412806479D618B019F02262FF0D92178187FB497CE08D23C99),
  (5, 0xB4528CD4C4BED7FFBA61AF9E427206BA2E584841C3135F2230B0AA5B6AFE8427),
  (5, 0x9FBD16B37A4770E064C2A900B6C068479E9A9711965A53911F18B21B131146AC),
  (9, 0xA3B6209A03DC608094F9DC6245D0395175302AC184AC4443679BCC79E925C815),
  (0, 0x4B9FCD4724C3E0266A01EE557FDE64DC09F4B5C1C002B3808790B205DF256438),
  (0, 0xCB2B3F8A3AEC764DE10D7FCA2EB47C65DCF3F66A4461B3C62FCA8C6BE60912AD),
  (9, 0xAD5156E7B70E486DCB16B41FB1D65EF4AB05EA92B151B91D37A5ECD044E01E57),
  (0, 0x3C9487E723ADF364A05F67BEE62581D1B52D46C89CF57C8BBFD82A9E9ABDE679),
  (5, 0x99B7B2EC04DDFAB893F9B4F3B7ED6821AFC31656F783919EFFC0A0537B933B8D),
  (7, 0x7FB9393F7900BCBC7918901059758E8DC67DCDFED1EDA7EAF108C447F2C25CA0),
  (0, 0xA485B6EBF668CF9F705FF11DAA3BC16BAD357CA4B2F30E44D8A3449C35117AE5),
  (0, 0x68D7C04E54865E105E429A5F2EE264442998F5B2FF435143BF492157CB4CBB0C),
  (0, 0xDAE1EBEA4AF9C3F3F777E5CA2E168544B3AE65CEBF46ACCF7379FE7F1DCB0944),
  (7, 0x479BA4281FE8BFC6D566C43066F8D9D5E37A9C9EE3FF52D5774282A28D95135D),
  (5, 0x9125336B15DF1875486B4387F8EAAB23F841C4DDFB9A53251C6A2A1541E44CA3),
  (0, 0xAE7ECA846B9A28DAFD241A98A1CAEF5FA3798372127699853E30972B7AA1A544),
  (0, 0xC8C2724483BBE6B550F1808AAD79D93727E0EDE9F04E97C2CEFAF37E7A6402DE),
  (9, 0xFA1FD3D946F9AA09E98C51E26E7BFA83A4E6E44A18CD96636BBEAF98A9334C32),
  (0, 0xB58CF7BC73F465DA42E355892078679C771D797EC6CC354662223CB4CAE32B47),
  (10, 0x90121A68C068CD8B5100329710F9A8EC4F03E4A5F5F2363457E52643C8837622),
  (5, 0x311917CF5A24A02B7B971E24889A87201E41D3DF3857959C918F2D10C8F42692),
  (15, 0xB011BC9FA7C7F43DF05C64B9A0F1FF5ED7DF34E911ED93C86278EB864F80433C),
  (7, 0x52B9B57D47CEAC3B860AAC89501A08568AE10B1C86FDC1EC8ABD1DA5BC89CB4A),
  (9, 0x90DE28529C8C213BA4BB8A008D8FD60944152EA9D1CAEC52B4A4C16E3B09C799),
  (0, 0xA1A7E42A0B078B7BABD6D47DAD9ED74AE404CDD819D88CB6D9B54EEA75717D6E),
  (0, 0x93A8C05B73B38AA7BEA1B3C2B77033D854F9F4E5AB6713539C740976E29D550B),
  (0, 0x1433837543357A5DE3A8E9144EC419095135473E37E038D97D91EBEDDF093C15),
  (0, 0x817226A7E1F6B7E0EDAE219C69955F4DC3B5D2E4372FACB3419F2C589C13E4E9),
  (7, 0x2E77A1450B59429069E2698629EA0AB4AF91E9D07CCE71E3DB0B50742BEB8B43),
  (5, 0x317B22306A7016EB5505910227E3CBF736FB5C00C7D5AB77828B022138CE49D8),
  (0, 0x838702193A63BF1BBE18ABED84821CB9FE5194C0BE7B6923A87547FBACB5CD82),
  (7, 0x46CBAF211E3688674EA9733FB3F1FFE68E9B1513C77D9794BBE3510E5C8D61A1),
  (0, 0x3BF5ED39A2E2A5D34B9412B5B25B7552A5589441F21F3A3C3E5ECDA3BD9FEF48),
  (5, 0x9C62628DCFD6594615C41E2D2F3493BD1AAB0E97027BA938EF3CD0ED462EA0B8),
  (0, 0x443F9E0C7C2CB9232169B7514F5B8BC12963AC581C6A60620999DE2FE0AAB313),
  (0, 0x37876528F69D225712B6A47A91B635A26AED1C171BC9B9A8F61B0E1471940597),
  (11, 0x9AD44D49CFE17EFB027F6D4A717DDF04BF265B2CB72B2AD9C85FB79AD19C5CEA),
  (9, 0x2EE2E6A70263D65AD234688032465FC2A46A6019DA50F19DEE6C9B4E6036DD85),
  (0, 0xDCB1F889F7C63451B3B9A2A14025A80FF7F49951A57BB3E4E65F058B203ECBAB),
  (7, 0x2DDED9F3D4B37C113F8E8E23D4B99CE2453C04ABB746DF50EB3297929B059AD5),
  (0, 0xFC98B2B8BD5F5296D0D1EEB5430865CFAC50A203EA313B0A14437B257B691970),
  (7, 0x2B253411C84E059BBAD1557E0C46934EB9B9E168C5C64BFDD30E0D323F62C2B3),
  (0, 0xB13E05583A9610C9357093F72BA0C8BDD3791655183B990DE9D14859612593F3),
  (0, 0x7CD1A886E87B9216AB3D0CBE0127E62F08DD2A5CC1F590E143948B3BA51F8208),
  (0, 0x9EC64C8DD3357957CAD09A7012B72AA6C6CB8EBCABEC514309B3147841F2057F),
  (5, 0xFA810D3E0C17B8D6A3B30C12CEDFD5C2395038970D2B9EA1F490FC411A68DB5E),
  (5, 0x4BA32B581061BAB3A9C4F1CC03C692FE6F8275CD07727E3803AA69BC78D4B510),
  (5, 0xF86924E9FCA85AC1763B8A23B503FCE3A2BC3709093DA13B6F09C6A7068B364C),
  (0, 0x44EBF2E76FE287651E3702E35EBD0AAD6E557ECC7D32475B835DF19490608FD8),
  (0, 0xE7A28508EF9552CBB235AC534F72D4B70C4D19B29F589D33C03C00AB367DD5A3),
  (0, 0x5128B6BE02F81CB40A75E02A351F310C8E56BC9DF394D4CE97E21D748EB6AD46),
  (5, 0xCB4009E08D2ADC613722894CC2287052FC96A895C4EEC8A2276C939000AB62FB),
  (5, 0x841CE8372B6A2826A66A70C2BA5540D803BB972794A4A239E0B3AC627CA0C8A0),
  (11, 0x1D4DE5D063383B473818414BDEE3E0E6A3DE37F4FAB1FFD585127557101DB7E3),
  (0, 0x26237C133ADE08420D39EE155295CB0B9CD8169FB058D856B1B7B940F53AA967),
  (5, 0x2C22E05421477BF847705BB5DDB589DCB333CAF67CDA23B371D4D6AB74703A86),
  (0, 0x871376D30B6D73ADBAA7199C7E605ECFB59BDAD4349473E382CF4DB1AF1EC486),
  (0, 0xFB4201469EB8DE46071C312920BA8159D93AE6B0D08276A5741AF5EF62094E8),
  (0, 0x5669AE7748EA839DAC595696F4D488CD01307AD3D66E448639DFBAA074DFB058),
  (7, 0x719F5154DE2F812A9A3979BA68D4F7567A7AEBE580AE772FD7F54AD99E64953B),
  (7, 0x1AD48EE1EA75C9786C31E2B80F7CFDA39DCF6F8A3456A9767002881992299212),
  (9, 0x5572C55E2A20F4785FF1B19CCD7C1315F86CF0FF29211A9DDF6503FC8D3FFA1A),
  (0, 0x97CB50DB0D1FE24DB0A6F05E0837E2BED0B90D56BAC431323C911BE6A3B06077),
  (10, 0xD24FB144817568A38042B916571636F43B79DE38B22B57BB240306303DD3C045),
  (7, 0xE2F59C545518E5B67E12390925575DE92835A46E45AD52C304BFA0C94DFBC03D),
  (0, 0xDD5887FB968266AD093D5160FF935A0BC03B37A815E528B65252049D13C72EDC),
  (0, 0xABBBF3BF3F9DFC85087EA860AB43C5B203FCE1A1E73CA7251755CA058347EB3),
  (0, 0x70B220C07FB7BBACAAB703C7F1957A0FA8116A74E2ABA4AB6B7F7B2CBFD6AF0D),
  (5, 0x84FEA3834DACA65B3E172131D51D308B587C7D0B8A60EEC7306B26B38029A6D4),
  (5, 0xDDA34B47CE70ED14C949299591EC97E69DA7402BAABC9A05D1703C848C455D7E),
  (7, 0xFB5F383443DEBD639BCA5C38B3490D0413298BABAA35E654FF15BBE7687A9C66),
  (0, 0xD8E24D5FC34362447A369608079AA94412D014E99FAEE831C256454F5E3FE52D),
  (0, 0xED9DE36795EC8FDE43723CD31B43286F6DD1B3810616312DC55694D060FA832D),
  (0, 0x327721187E2C2C7CF1E87AB904E9DD0B652E5147120EE2A7797A7ACB4D5DDF54),
  (0, 0x60D4681DA9F53ADEDC4339672C6E4A94120D0D14959B7D43A7903EC079EA2614),
  (0, 0xF3A4F6B8973793D2806BF42860D2E21604184B99BE302E9855F9B871B51098E5),
  (0, 0xD01A2479ECAA38E3E385AACFBC91273F6F4F8ADEA7B5ECBDF7C49EB74C59EBF0),
  (0, 0xE7479CBD915679C2F722DBF31C1D8D61CEC48ADEC3FC69F3DDA7A2C100550DBC),
  (5, 0xF8CE0AB9BAA824215EE9E3097B8651DEC904D2144CFFF3C15FEF8E18D8EAEFE7),
  (0, 0x4E8382F27CF6BF6E28B18359394AE8A98E74CDC8B1E825986FFAEB0342EEC735),
  (0, 0x2A2599F6E8E7F9C53BA721E8E58CFE468555C5C30507612E2C7891F01A1893EB),
  (0, 0x466479E1FA74C98685DC27622186509B67A490432386A8AE79D30DC2A37191F6),
  (0, 0x45AF9028B4A474479791892C74BCE2244DBDDFE4BF5B59921B34A1EBBD5D140C),
  (10, 0x8A146DE4B0B156D3B4B2F1E5502CBEEBD4232CE857365D1E86B40E285FD5C84B),
  (5, 0x1CCB2B25633B34DE9FE17FEA4340CB3B9505411D56428552AF80D2C6F564D538),
  (0, 0x8884737D37B46DCB087FCF13B59AD051FABE757EB8A46A5BCC7548D6A98DC727),
  (5, 0x207E4689240BD2075254D0786F96E2D5F919F80F4B5E967979A09C7852FC12AF),
  (0, 0xAF7F5704543D149BAD65EF0CA9885D8E83B6951518A40CE794EADA051E6DB2E5),
  (9, 0x2A69B0F1134BF267B122DACB868F5DD239988AAE70282643ADCAF97CC20C6704),
  (0, 0x1BC00D00C47B8E3DEC2435A0AD6C3BB2A716B148A923B5A2AC0E16B32D3435E2),
  (0, 0x1B6F3DDED7CA619167F3105D0C0B5D861B038D0D3AE2527EDE200F53D29D4240),
  (7, 0xA4C566DFADB243CE0FA05C17AE42BD8D05C0ADCB43BA9255E2BFAAE6E76EA6B7),
  (0, 0x2ECBEE8466EA060597310BF476C400B30A81357DDCD7536646CD0CA4797EA793),
  (5, 0xAEC00A46AEC666C8AD02DEBD15977B15248F863F0FAC5D23AE0AD920FFA06980),
  (5, 0x72FC003938E5DD43688975267B5E2C547838ACAC6D806FC094863B401BFABAD4),
  (7, 0xE91547FE111AFF6867DA73A6E3E22B3220B1306959148FBABAE239FE4F4BA581),
  (0, 0xE4D1B5E3334B2A95E6997A81510F7DC68BACC89A471F63B935D62D22C65A127C),
  (0, 0x1E26F8C7E0154E25D273F1E50F291F4C999F1634866CD16CC00EB09FF6C2C7),
  (5, 0x3A7B972D54929070487B1E4433DC6502763BB9A08865C58F200A3DF0954FC628),
  (0, 0xC7A6A432C19562C747B1C85E8C0D9B52F463B0E12447BE3DE636DCA66117E6C7),
  (5, 0xC451F740EFE320F4A41A1A0AEB58DC2F344EEC4E1965B29FB8458E5356602AE0),
  (7, 0xB098E46DD586FB51F2412B314D9B3A6FB4958F2709087AFC61719DD56E71F852),
  (0, 0xA9A01C7D07C4143CC6B4F6354737074D7C9BB82290F8E1C8C8C16ECC5C2DFDC3),
  (7, 0x39465CB3AE0C8EF2061433B8F83250E001B988AB5B5699F353335B4B18C92BFF),
  (0, 0xEB46F561412A61658178674620E2D7EBB53ACFB96A2C8471BF7BCEFDEBD9E09F),
  (5, 0x6D3C5D007055DF93014A8A5EA9B1CC9F1D4886437790A8A08B34D7727D744261),
  (5, 0x99F6CB1FF5B445296E30579EBD9CB698ED914E30082598577A27BD6DF83F6625),
  (5, 0x94BABB17B4EC8F6E35570EECCB5D13B081DCD4951C1E43DEFB1FDDF8B94B1E79),
  (0, 0x83CE93B7D733FF57C22384B514618CEF3A443822FBB093D1A1063434B3872712),
  (9, 0x20F01AF8AEEE86FD8CAA46DC9E65B56AD7B4D4CF860965014C4719DB9230AF98),
  (0, 0x8D4538590F1DF34DA709C8FC677FC83FA601A1F0D4E5B8CEC47AC1B787E585E),
  (0, 0x66C51D0E39A90D06896AAE38BD703D3882DF9D56BBBD7E3B2F2C07E668644344),
  (0, 0x962C32F38F0EB7B2B4C444297F98610B885DD5F820F7A9CB0EE83BE2F740E9FF)
]

private def decXFlipTable : List (ℕ × ℕ) := [
  (4, 0x350AE3B48047ADACDEEA49FB8A0B289A94F726801078408ABA79631FA7A1B6BA),
  (8, 0x1DE79599A5A0136887CE8F39B6637591793C3B70BAEEBCA975CAD0E2D6333633),
  (1, 0x350AE3B48047ADACDEEA49FB8A0B289A94F726801078408ABA79631FA7A1B6BA),
  (1, 0x57820B4C969CF838368CA38A830D8D26FCB83E816151A1F5611512499A8DFC74),
  (1, 0x75A5F22E4F58C64D1CF8563017FA7C61729523DC4D5B9283E46488820436DA74),
  (2, 0xAC185BCB097FF7C2836B150F67A10601256CFDF3B36F6DA64174275500220283),
  (1, 0x3C42C33F82C253734C41727A5CA36606729A22338DBBDE435AD1AEB42D51993D),
  (3, 0xEE39D62BE401AFE1494B85CE5FBC2199390660741BB2BCFC0FC680E64549ED39),
  (2, 0x26E3759633771180A4D34932DDBD430ACBFD98E97A73488592042AC675569F96),
  (2, 0x9D9E576335C903BC4C9DCB762E94734A7FC179F8085EDB8E4C4175DC3155EE9F),
  (3, 0x14E700DCDFCDE4239D88681D43B483CB008A9B9295DD24BC4C230B527BF3759B),
  (1, 0x50C74891C8A42546EE040DCC0E8EA0897FD5E0947F056800E36A8DBC60F16E02),
  (1, 0xC6EDA413B80D738B2F0139483BE9D0CD1809B3E34AD60B9992DA747622777947),
  (1, 0xD4A234D4E6CDBF4C24234D0EB579D8455F12ECFEA24464F6C26B2D5034B52C60),
  (3, 0xEF0C75BD8B28062566CDDED69FF66B3E8301C1C91BDDF52C96469F3B37DEFBBC),
  (6, 0xE2977D4DA8D80C6621586DCE1A3B6324EDC958CBCD01BC427CB863D87EBE62E0),
  (2, 0xB367F99F1EF4BD4EE35DFCF909BF1C844B388A33D19C31E644F85F023FDA4D40),
  (3, 0x710110F4255E1AFFB595D65C44AEB2204F55F97561803BB94FE09770DFEAE5B0),
  (1, 0xC0929855F377DE8BDDA17B2BB8F46705DF39373BD350A15483987E273A153A5F),
  (4, 0xC02707CB5546C5689E54EE8015DEB5F7A5884A41E792E9E1C2C9F2E45C3DED95),
  (2, 0x9334B31BB4005DFCA9EB180E84BF4C5F312FBE6967FA4A5B8C00696383D94FC0),
  (1, 0x3114E7B1BCC9894C925DCA60112394C41DDE271570AEBC2BC0CEE76F25ACB42B),
  (3, 0xF77821D29F59F90F2D1FAEAD6FEF04ABD96F473BF6A9027D6FDBA482A44A84E4),
  (2, 0xF12F04C4300E3E021D26A001B427F9CAF171C7B6FC9FDB0E149628D8D471E380),
  (1, 0xD9CE6A23EC95E67778C8B0A06D4EC2342861F168AF59FA51262F2FFAFE550C9C),
  (4, 0xED5E610AADFC5BA84D02B1112AB5A69025A6A246AE7718F58C6B40C9C40E1FCD),
  (2, 0xEBFA459966C3576DA21917EFE97E6A0DFAAFC30FFCFAB8D5789A2C5B1DDB1819),
  (2, 0xB2EED49DAF9B717B12C7D899C450EA59C0695895FCEFBE37673C804D8E3CD049),
  (1, 0xFA80416C3D89AAC0FF4109985E10DDC9AE34ACD9D053566ADDAB633F638A36E1),
  (2, 0x3516031CB4F241AFF26A0B3D3CBB849F0E9E35E238FEE9C2429F67446B31A64D),
  (1, 0x410E170E7F66D7480B7F5E7B86D6FBA511766810A58056CE39CB154FCC01B5FB),
  (1, 0x7DF677FDA8690079DF5F041D9F7F4336D46D1E77A4DD949AAE93C92FA96D6140),
  (1, 0x67D27ED836178874C2149EB2CEFDFDCBB06C630FCB1F2626D2D3A43C8E1315E6),
  (2, 0xF19032678AF6751AEEA47C12B41BC829C636A09B4BF1549F42F64014F1C9572B),
  (1, 0x9E2220398CDBE5D4C0A46D6A9B0FE0C1F82D9715A718B14BC54230E2A87B4044),
  (1, 0xB2F9059A044949F12E55338B65248CE6373EAF31F3D38FC8AF78F3E52F6ED655),
  (1, 0x8AF2A1F0DCDBAC6BEB87B6D1C08866FAF3E667B3198AF2F2D19AD2CC9DB6DA57),
  (1, 0x70A5DFD826FC7D8CAE6631326756949C136755E7B6555537F6666FC8BBD6DA6F),
  (4, 0x878C977E923330B400A8B909F7FC069B2F1AA2E3AFC68E68800652108C532BB5),
  (1, 0x3CD0FD281A1B3E71D51A51D103F991EA6C02268ABCEF5819FE9AC72C8C24E481),
  (3, 0x296C7C3A859B8C540EF6B00EF48451A5D75A3B7EFD4D92C1449CD926F328791B),
  (1, 0x7BC1FD0F2E469101737A033CF31729B9CE8027DE39330EA30E0BADCF92C2722E),
  (1, 0x5F660328E182E95B7C715F9468899BE32A2C1FA36AE7ED0B7668CC7E713CB7E4),
  (3, 0xAD6ADA265AE0E39DA4D1D6D96B775C1B7A2CE0C7F1592DC725B388662EE0CE01),
  (3, 0x5AB625326C45A499A0E620987677263A36ED40BFA555D06D548F06BEE314557E),
  (1, 0x10BBD4D97E4749F66DD68761AE6215F4746D0F4E0FF540797431C2E18FA42648),
  (1, 0x95B528B9D657A90D517E669F93C6F49E57A27399088063A7B0485F32B99CAC8D),
  (1, 0xF9503B0FC57EE4ED7605FDCD63320B2FE44503F14BA1721EBFE9FF3A154F26F0),
  (1, 0x7D1B6CCAE8762602487F40198555A63203EBEFF6E69CCC3A3BC478C1E0462E77),
  (3, 0x43ACE61BF2C4F0A9E6FAD4775BD27A4767023B95ADAEA5519E50859F7DC1F0E4),
  (3, 0xD74BA1F8A3D4B3E76FE8031A70E57BD0AF709EF6DF019229915D0A02AF86DADA),
  (1, 0xB0C7078765B662A6CE4941C68ACD9CAF216B1C8E9983378F183DA84CCDDBD7CE),
  (1, 0x947B2B2003B36FF3C9582912C3248DA2558C13D4E5D82333DDB038ADE02D9A62),
  (1, 0xC34C7F44F87EF9476D0F15F12EB1832274217E7A95392DD0858FDEEED0ADDE4),
  (2, 0xDE5C485D91A14FFE037E0ECA0E3EC8F25F084710EDCC9E2615A49CCA1A1D0469),
  (2, 0x62D333D90527A3F3B0C4AC1A747EC33C21263FFA241F8CB6BBAEB22C52F0F52E),
  (8, 0x7BC37A7BC9F7A3A6E74F153DC3209884A8B8F1268CF30C7210849A93D4C1054C),
  (1, 0x511592165C2F04197353AF57516CA381F2BE2FFD7CB58027E1FDF6EB68D0C7C9),
  (1, 0x1FF4248856058B639C84A78EB432F01FCC87D70ACA0F81E384A6129F28173894),
  (1, 0x2236D3D5254E5BD5088EE03555766A1B516F9EDA23B1CE31514C8A0E5E6B4633),
  (1, 0x8160B7A0F3375DE78D64928F9C2714971DCF09E9F63F1835812CD95441B201BA),
  (3, 0x11A09770DAD9A448FEBA140CF27AA25F2A078FDEB214812A7EAF60BC13A9DDF5),
  (4, 0xEEBDF7E7A5EF74B536AAA53A97A2EBAACA16AEA10FE8D848CDDE512CF7794E37),
  (2, 0xAB4AADBCC169688158820335429A41A720A97D999E9B0AFF9F4383CB0C99FD11),
  (4, 0x70DB78A004E0EF6D84941D7D5C04E98C7A304191540359FD75792F5B354D0031),
  (2, 0x3EDBAF72A917B72811B7D29EDCF02069C94812733B6B287E2A278FFD66B09557),
  (2, 0x7EB09F8FC1F09C0F66C1EA4CE39F200B8EFCBB1D734C15D749DFA0D6A065E8DA),
  (1, 0xE8D4DF31807E9652B8113FC90CB7FA1B8FC72D1E66822820B87790FEBE45C82D),
  (2, 0xDEC521C1E7BE865353A3137D41608739F073237CAC2C0A44A41210AC345DD3AB),
  (1, 0x368D66C7EC2D5ABCDE171D93BE41E97AB485227C517F12DD7B0F33387E8DE6BA),
  (1, 0xA6F710FE59B08314D1E7AC7784B07C0BAF477FB6C4C4337AC8E90A24BDC69B17),
  (6, 0xE69BAFFE87EF801288A0B823F6563FEC326B8AC3C071C9652635A7D7ED3BAF92),
  (4, 0x27AF82E89C7A22C825C9D930DD1C0E0E4ECC822A45DB88CC80C3872EB1109201),
  (1, 0xBD5BA636816DA4F2738FCF7BF8CCCECCF1A56CBE8625B9FC14951013023C0DD),
  (1, 0xC67A1FAF7B76D42DED876C6FA82ABEE9565BF126E4C6FD67D301956005D92F3E),
  (3, 0xE30988F220BB075F97A17AB3765E4D0C2B381D856579D656D606316BC2EEF0CB),
  (1, 0x2ED5B9A7DDF0AE84E2D08A5661E555FB56DB5DE7C9C1BE34EB7976C54C29BF13),
  (1, 0x19FE3E586B920A2079078398561C922AFF72308993C4FBDDD77B94DF07D07D0A),
  (3, 0x5F384C28AC09BF1C6CA953BFFFFAE65FBED86A310D453DC41F28BE4347FB5B68),
  (2, 0xBD183ABF91ADC203E6F07172D937FE5529522980D66B9E730FB9B198E4D0CF2B),
  (3, 0xD13FEC55E85EBA3D7D46473708D28221B3E1B366DDC387AACA5636F352ED1C99),
  (2, 0xB14823D35DE067E6ABCE9AF033C3882F814DF53F8C96E104C7B46F888AD9CD81),
  (1, 0x1FFA4A6261D68652D138AEAA5DC31262FBAEE941B311E341614812DAEC62B7A1),
  (1, 0xEB87AE957E00FFEBD0B244070EA36A52566A085488EF03F6229B852D9D57647C),
  (4, 0x6C36EC2F821FA5031BAEC603578904771FD7DAEC2E6FD61944C37AE80CABA607),
  (2, 0x17CDE0C0834580421E59C9E77E4B1A9C781C65488B931AABD074C5E87CC658C6),
  (1, 0xC00903CF566A842761999D8C3EEFD4A65886462E1B331FF12499766939D40A7D),
  (2, 0xAAE1B6A5E9D5D8FD24F715A09B6DDFD95B81B768F56340B33ECBD2D7E4313DB2),
  (2, 0xDCB87A2159EFFECF7A7C3BA58C6E6A12119476B4099E57D074830FF2872AD4A4),
  (2, 0xECAF283C4E2CF2AB0A326A61500C725EF6640712789D44AC805173F25D1C04A1),
  (3, 0x8DDC97DB9F562B653B6A5CD411602C1FF8DE2199EE5B9C847968E16ADCA4EA91),
  (1, 0x4E6FC38471A35F3B89D8EB2B7444469C270BCFC9BDFF51043DC9B340EE602481),
  (1, 0xC90715D4AAE2B7670DA000B42F345BFBD6C14FB295F7C7F59A3E3BCAB36C52D6),
  (1, 0x2FE94C5CF037AB5F48A49622FC71071477ECBEB0C37E378CC1A93EFA4CF50CA9),
  (1, 0xC2EAC1958BE0C5CAFC25849C84ED281F03EA6400C4FB864F58739DA208EA338F),
  (1, 0x2987C8DFA06D165EF8A3A13EFDE5C6BE57C099A15CF8FAA3B70CD0800051E495),
  (3, 0x785B56CDE88E39D2264311E951EB2868144657AF7B9B198E0C6C54019CEF9D24),
  (2, 0xFFD7853CC531802F4A333D1B3175EE5D75026269D579E89178650D330F8C3DFA),
  (2, 0x22FB239A715437AB57305A544AF23090C56EB23C588C6342D14822F536FCA8E9),
  (4, 0x2285EA2F31769F225FD240566DBB9CBF282EE9DEE5C97DBDCF8D705D6C257228),
  (3, 0xB694D13D936B949C77969DEDCCD392525D125B1EBDA04006CB652858090D7687),
  (1, 0x40809D27DC8FFD57E1A2EC47A0826BE758EC7EC2DE65C61B31352C55DBCCCF07),
  (6, 0xCE841EF61A049B4D10795F699677CEEE29354D0D514C0B4D1D018E52004CF142),
  (1, 0x6AD7DFC82908CDE9AED67482C51E9FA880208872F58600876721F0BED15381C5),
  (1, 0x5DF48050D2CD547FF4C78231FFB60567C97D996D159ADCDCCBD66ECB5BA27AAB),
  (1, 0xE15B131FA461076BBBDFDF1B1A7DEC43C28D25506F69268270A5FF152B59627A),
  (2, 0xEF4A16831C3EC34444B9AE107A2ADAA2BE69CF627CDD9D6D25A9526DF638A797),
  (1, 0xD8A9D4D72A18813BAB2BADF691E3F758B8F9726AFC254AF6C9F55B146C7DBE2E),
  (2, 0x570736BC539C9681A7151507F2F5B5425CDC71DE35FC0D83FC81832A03418C06),
  (1, 0xFA06CB6FC0E52046FD88604F5DEC4ACFDE66B279214AE6EFBF07F0AECE977F7D),
  (2, 0x81FD2AD4F12616D3F2BC78186D51BA8DC1C11EBF46E8DDB8F597B6019824F1DF),
  (2, 0xB55B5D4A3EDEBC99274B004E92820BB53E3267F05BDBC4A4FBA9D6D07588C566),
  (3, 0xBB5333F3BA4798F5564B9A4F31AB1CDE6C481835314142B3BF336C1D5A1ABD54),
  (2, 0xE00AF4BDCA60DCE8E5C32F68F7C6CF4D9CC8AF0745482E43598E98AB908729F9),
  (2, 0x213329A55F993C414C77D9731F642258A3EBE7C4B6B01A68840E673B3B8368AE),
  (1, 0xF10E57B36F1E8C3F5851C77D67948218AD373DB4A3E46734D117957D383DF9ED),
  (1, 0x18AF33C7C414FC73202BD9FE6F6823E9439C7AB9181DC41A65724E5661654B13),
  (3, 0xA088C6076D1538282EBC768A28B31AEFD98946869645C74C517A92FFB379B83F),
  (1, 0x4796736D3D65A58A7B051CE512E50FBA5D0365345A27DE1A13C813B1BD3E7F88),
  (1, 0x46896F12329D012074FC6639FB1A888FC501106DD025ADD2B5AFB2893555CEC7),
  (2, 0x79DF6AF0196C5E19470744879409578C7FCD068C883E04628352A25319B591EF),
  (1, 0x39BF0AA2E4B76C423F315A6AEBA906D4D727687860A2063ED4B63635837AAF5E),
  (1, 0x6CAA19A66258B55192DDDDE95798B292CD722D7794E073C35D1B5B2175F4A027),
  (4, 0x33766812FFC2B36C55EC9DE64E893297B896CD1CF942DBB34C855C6943651A00),
  (3, 0xEC12201FBE6C897290F2CDF6CE8038E51A8FA342139C8F7CACBC7006BD426214),
  (1, 0x8C30995985888A2E76907925538A575BE7ABD5AAD7BC47C06FD01CD4A75F9A66),
  (3, 0x3D083C5F4B3E8723C3491C88C3FF494D365716E7FFD314F89CFB34E92232A98E),
  (2, 0x3E266D6ACDCD60BD36544E04E68EF81CC768D2D0B90151F777273258B745E46A),
  (1, 0xA6243646030254DB2AA2293FAA21CCB0997D6EBEF0E7C8FBCAA0BE9C047371C4),
  (1, 0xCC93395FCB2EC7405F668D1FB98FACCC9C215E59BE708287ADEF514E0F16403C),
  (3, 0xDBD40B68F0E0B6014D8C2734E0E2FB97AED9E6338BDD45F97E31729AFAA0F9E5),
  (2, 0x81FC7CBEC3A93A8B660F8F64D746CAAC1C4C94B3AE44AF04CC499199C50EA627),
  (2, 0x43AEA91C819D742D383C2AB4082EFCD898E3D6089459968397A1CC9AB93B839B),
  (3, 0x181428127D8E5AD0EAB14CC43990B02F17F72CE50D519FDEE1BC47FEC8CBFC44),
  (1, 0x5701E38DD81849E6E2F10DF873151AC9B4BFBAA38D052E2EA4544FFB8FE0E6C7),
  (2, 0x9F9FD2BBDB496F30D4257F156035F201EDC2847207866E35CBA09763EE3609CB),
  (8, 0x71E7E217CB8B222022E61A556F9923F11353F53BC11389260566DD46194C8608),
  (2, 0xD02DAEB226F0E531308DC6503C4A4B52B6E0CABCB2CB9925CD8A0BF8D4606DA),
  (1, 0xED0DB44A2DBE6F453743BB38FEB3CB569212316DB98C8C03CBC8F0A00FC979D0),
  (1, 0xAE4741444045BB31C691ECCC86287B6D2811D073F7342DC6DA4E6001F128DC24),
  (1, 0xF890D00E46D5A8BE2034187B524127B5B57E03B21789A76F8952095A0F64DF69),
  (1, 0xE8248A9A13825750637F374DAFDED913F747ACB2629461BF17FBC3C71DDC8322),
  (1, 0xBA6B5678D6DF240A4635F29968F41EAF3B58C8953EA91D14AD2CB7A94CB0DEBA),
  (1, 0xE1C3B05876C0BA35BE32296E4A15A7C6634562C3066B7370FA2E49DA485BF4AA),
  (3, 0xCBE4E2B82C2C3BF12753C10F130C06C09962C85F754721CDE48A6226D7246D96),
  (1, 0xB7398256CEEBA8BF17EAF5B4F532041AD175647EB991301A32FC470F4302C406),
  (1, 0xFD32BA53CADAF66C9D20891CBD433FFC57F27E08267C35FB000744AE83478BAC),
  (1, 0x5FB418B1511B9C0EF5C3BE3C692AF8E70C2F8993C7211D5B28A5488C292D52B9),
  (4, 0x9F18F53B211CDD2475CAC2304BEFA01A092D99F17BA148DDDD56A540A81D211C),
  (3, 0x743AB91BE7B244152BBF23B814655350E274CF0021E3F8E860F4AE45FB830AB4),
  (1, 0x9911163B855D70AFC8978C2D3C95345C31161B7A6FDDFF275F277AFB950F5676),
  (2, 0xD8041EC6EE9EF6967329DB69F5010FE96D11CE13F7F878738A605716478D2BC4),
  (4, 0x927FA95B3B35C9E639E450B0F254CCA2571C0F8D6FF0BDCCB8CAC847BA095B97),
  (1, 0x2BD188BF15AAD7B2F66C54B50179DE9BDD44D1BA036EE2727809A68C41787A1D),
  (1, 0xBFF291AD343C011753C535FF434D7A1D9E59A15BC4CBD7EA8F519536502ED653),
  (2, 0x563D588FE65A93FF8A899DD8BCD70653EB8870D898ABD206612F89A54E872CCB),
  (1, 0x9197BE893BD95DC5E5DB600AE8FC68593A70CB919BA32BB77FB983574782970D),
  (1, 0x9891630A541634606B2A155354FE9EA23DEDEA4FA9C3A9ADE46C425B5E15942C),
  (1, 0x11F5DBDD30550417D5F8C3292B5E99E02D1A6BA8E771844143F4D63E55444BB1),
  (2, 0xA7B5B32119FEEB42C8C5D883165F017B846541478566FD3A473C008FECC55150),
  (1, 0x45019D33D4FBEBB3AD7A291F00F28BFF5D2C1FFED5AD3661683AA153B5157E12),
  (13, 0x149F065EC841CAF03C0AB850B8FC000E4D8B15DDDF7B65779E78BAB58EB2F272),
  (1, 0x8C2BEA6905B494E5522ADC8F7BC815E826BA8827E5E91D460CB5CEA09F008D60),
  (2, 0xDBB0D1BD66F9BE6D30912A89169742320AF4BEEAC9A1A9D6CC111F5D3BCED1F1),
  (1, 0x2A8B06C382878E8E45664BB086CAC7D1F3E15BF6C45EB1C76FF38383DFAE0),
  (2, 0xF34786EA2C87D76A0BFBBCAE41249F6E88D147E0FAA00568CADBDC03B5F221F8),
  (1, 0xC47D441224ADC09926B537E389C36049FAD225E645B7D7BD962116FE03F3A601),
  (2, 0x5475C5F85317B3815818856534ED4FEF32A3109E7F0A1B8BB2C1F9F9C958ABB0),
  (1, 0x154A126D6BDC37AD44C5114A24CFCDD08559E8DEF1FED3E3FFAF0C385F078F0C),
  (1, 0x395B9484104939003406EF126B53F279FE1AD3219AD5A133728AF82653245F07),
  (2, 0x69DFC5E290FF6831EA30856C04FBD5A9B335DAD2CBA06D125A653E1894562A1C),
  (1, 0x55B9DC054A8BB349423163F4331DA1BE66833ACA5630332F9C06404B24E4880B),
  (2, 0x26EC02668D5BF3CC8FE6137BABC1ABDAE51FFDB96C62C72ABA7346E12911C8F3),
  (1, 0xA774CA1D1955FBC0B14EBECDB12F3F46CAC05A09543B3BE74E35E8CB5626C95D),
  (3, 0x51CFAF5C08D8CFA1AD7C308B611CD6ADA7BDD673CDB405779B309FB0CB34F9E5),
  (3, 0xC4897ADACF89C2F340A1BF9CBD8FEE1004447F5CC67C87A5B1E26F0365486A34),
  (2, 0x7893C812BF6BF9C8D50503CFC6DBB891FD8B098117A11807F4F79B666E1AD375),
  (3, 0x3C5CCE69DB85790FEB9393CED9952079E3FB011AE53470E5EB733E04A0DB1E0B),
  (1, 0x45B73948BC27A374722956A69708BE2FA5CF0D42B8A96084175EB049C69DB90D),
  (1, 0xB834E0D1060AB39F5A0693905CF63CD29ED90498D2ABE6088CEE16E8825BBA2C),
  (3, 0x226D364CD2C5A7E7DF7FE2FB2D7DCD9D5D34A4CE637577A5B54B8EE2BF926386),
  (2, 0x5EA17841BFD18D5FF6516D0DE4EB82C933AEE49A1AB2D9A753ECAD5DCDC32727),
  (2, 0x3C6DC501264D16BCC1693398CA932A4FD6FA2B8B0BDE2DE7EC6699ABAE0F064A),
  (2, 0x94BD67CBC7158AE9AAFBD8A9C95F37B71D92DAF88E15EF62D052A066FF3AF240),
  (1, 0x1182565E47C1EB93CE15127D4D047EC299DD773FBD1CB018AB7C16C819C1AB70),
  (1, 0xD7CEB0CA89319054AD0C0377970725801E4207C41CB106D51FE5123C3E6A66D6),
  (1, 0xA9A2842F1290BCA638E6DE83A380FB881F35FFC6F6AC0B4910DC2765716A2E9),
  (3, 0x8AB92328B069285577A1629CB69EB4B734DB69390440CFBAF696D13866F56F43),
  (8, 0x4BF0A17F34D68A71209F763FA91C9C6428540F01112A7C1B08DBCE436AE5A62F),
  (2, 0x8067DA0BD9E465696F026104DFD516BB4A03CE543325DBF1B3D64065549B0824),
  (2, 0xAE4B059DCA3600ECC0527DF63B2CF273C9E202D0903C3C969224176DE0307E63),
  (1, 0x8A0678795E06EAE25A04A23F8213F7DA17C9388D273E5DC1CB9F270503E000E1),
  (1, 0x938DE3DCA7ADEDE5C417CC2E14600B0DED83B8B8B26F0E8ECB50175CBA1B7392),
  (8, 0x63B5F2AE367603468BD3FC7D33A263D6A7AC999296DC54B75875BA2D2AD33236),
  (4, 0xAD29B8A23878F2120B511D7FE00E7F8E268688B33516CAF6E9AA35A8510636D),
  (3, 0xD6BE32EE7C84A37C78D9F78E3ED3696CC95FBE24A4FCA9AA6DDCDD8131B1EFEF),
  (3, 0x71D69ADD52F666397B4351B3D379DC61DD446F3C8774810735A59D52FC4915C2),
  (1, 0x7EE765B9F0EF1747DB8EA419623F95072A90CB740205088F511C53772B37E953),
  (2, 0xF59ACD5B9A72A4D9E241E0275A507431147B9E8812861CF4AF0D0AED65B730B0),
  (1, 0x60DEE9E26C69E43A867DDD626687DB2754A3AADDA23A8F7F102D97F6B4F53B94),
  (3, 0xA41C4B5EEF6CA8EBB7C23BE60C94B557403D6BAF9E2C874B2D1439A70993CD79),
  (2, 0xE0FE8C5387F0E4CC347759C8851D2C2F88BB6B969387B43047E194E8DEEA8197),
  (1, 0xA77D269BEA8D041F7B823EBB28E9925BD5C718F8138CBEFF487D07D7EB3FED4),
  (1, 0x9CE4C8B5A5E4A809BE40C60925FA8CFF4299B3F34FE2D4AA1A4346F74D0E5CA8),
  (2, 0x66DEA43279F751B4F3B8D0308FE4A2CE4C6347CC88A23D5ECE6852DA36F118B1),
  (1, 0x3081CDC04393A7BE6E932E826B3949EC39F785C6ADBB3B8A4E8D4D3A0D212F5C),
  (1, 0xBFF6F6A7AEBD2B071E9990ADCF3A9401C1CEF8F4E4A4104454A0C3E0A1DA9E96),
  (1, 0xB1027F169BEF1052CF3FA306458F3C110E97D432A7FD38956E2BE45AF949057B),
  (2, 0x149AB644A9335F62AB14D8D83535FC9DEDF9307084430E3C296090CF2F00C659),
  (1, 0x857E0EFD10AFCC190FE74A2A547213ED116DD5A2E5BB8004E74EE0E093C308FC),
  (1, 0x58F1A3D0151A55F65551DB3810BF86AEE3A141C7B852856DDC3E6609F6A5372E),
  (2, 0xC187679AC67E73ACEAF83F20F82A81BCFAED6688C23359CE57D88EA75AF23C9E),
  (8, 0x8241424F71B5B7C73983E0E2389854D51FBD78631E4658CCB6DE4F402B45C819),
  (1, 0xFB7CDAFC8BC6A55312E91EDE03A27DE8FA2A42B09897DC08A8643A021DF1364B),
  (4, 0x7CC5B87DFD5DE9ACE6810AD4750C6B4705C02FFACB99F174C11AAEEB27BC8B82),
  (2, 0xD889C134003AF59B9FD6392441B2168FF244B5211008BD7BEDD79CDC344F6E64),
  (1, 0x95D57901EFF9B13933DF7C9CF867F645BBAAAA21E2387088C1D3CADD1B6BD689),
  (3, 0xDF35729A9208312FEEA0E96BF76632F2EE2EEEC7119397DDEBACF58E5418DEDF),
  (8, 0x8C7EA40FAEEF01453312EC72F7FFA0614FE10CB7CF1D023D087DB3110D1E1B6A),
  (1, 0xDB67DF680C81C3F1261F0C7C085AA8A58E2945BE38EF987D1AA23312ABE55949),
  (1, 0x1F0C8627EB9C009A773A7F2485DB6393E9EE23C4F604ACAE0F247CA328FCAC1),
  (2, 0x8C2076FCE0E963860C0EF0CA209163B69695243089358D40759CD9F1F0FDC1A0),
  (1, 0x18C31E6D6BE8DD850D4DCD49C2EC8B9C72AE99B8121CEC7462B4AC452D02B372),
  (1, 0xE01978633BDA285CBC06AF8620B1A47023D758E6C33B02F071BDC80BBB1F5025),
  (8, 0xF9D8B87EB48529F75F0C5EFC571BA4182CF88E784635B5224CDF5583BA59B357),
  (1, 0x1B715245572EB9449E6546331756D2621548B82C1143B5623B8FE48E8DD78C3D),
  (2, 0xAE48CF360A03D651000371BDA2D73661EAD9A1DC4B7EBFD41459D93C0EF1CA7),
  (1, 0x4E40C9579B198F534E419B060CCFD17ADAEF02DB42D20C2035C77D74E1B4160D),
  (2, 0xFF69673F8717D181975732113BA2F891E3730352CE44D3E1F8E13F5A02FF9B98),
  (1, 0xA52962673469C564B366EE3036E85BC2D32266ACDD2355EB0E4C96F89C2F9818),
  (1, 0x9762C7DC0578DAC688324FA1EDC95F4EEBA05D043D94C7BE4729400C691122E7),
  (1, 0x2AE21F007FB1DE66EFEAE1A21C2C47CF11BC5B3AADA3EC239DAA698090945DF9),
  (1, 0x48A071B12C3DEEC3B86FB15F6F76F456CCE1240EFD9F5D7879627B32734F2CB8),
  (1, 0x45AB45B4EDA613F30DE24C13410E8ADCBAF3B08397D2A288F7E204E63D0C6B9),
  (1, 0x1A22AF99280AE2C73A8750AB7B388055C688C1D241B84BC1A6CF15361B4FFC01),
  (1, 0x8A50F853D7AE76234CAF1FC873FE100AB9C3FDDA5B26D0E8786CBF3C2B86D015),
  (3, 0x99BBFB31BF942DB0C9D532229A4642D773741EEBBFD6992E91D1431C9E748B15),
  (2, 0x96E6D1D84780E98E75F34D366330544BF9337403816DBB6AE958C6D330246169),
  (1, 0x485CA5403EF5990170237604731F1013E35A95CE2903D706191D942C091D213A),
  (4, 0xD35B0E1914147E26785DD9E780C10EEF32A23C1A4E304AF205CB8DEFC77582E5),
  (1, 0x4AF65B0E4528BD8B76CAB674A6C186AA166932E03E6D5E9776F324EEDA2DE90D),
  (1, 0x199829358391C2F1C9F78169E9225C8025E2C1E97639FC69C89E5CEBF2B29FC6),
  (3, 0x63793469B63BE9FA8846F802E203573291B8982E7C08B742B6B0FC9F72A35811),
  (1, 0x5856A36CF575FF74FCBC3C6D8A4DC1E843442B072BF08B90EB14113421ADCA4C),
  (2, 0x62D26680FEEAC10FC716372664340E90D090B38B6651C4DAF5F8C219ABAB6C8B),
  (1, 0x756054A1BF91BC829A52C611F828821FAC891EE32693FA422726513E7B47177C),
  (2, 0x7664DC4B75F2A8DD8355C6E96128BB76FAC96F2093E5635786F8AD547B62BB39),
  (1, 0x7B60684F003A547BEA3946F26C26AB99B98B5AB08B158C3112EC90DC10D2A918),
  (4, 0xE2DECEB32D0701F5EA8FE50F50C94871EE4ACDCD441A1351794C77DBE0233508),
  (1, 0x76094CC6DC7A86112AF3A0AAB506E16E73AB08E4080AF1030DEC114E7D00E5D5),
  (1, 0xE71B323195C3FFEB9FC0FAB551B197AE887B4994889E3747B02F3DF8C4910F50),
  (3, 0x65227CFCE25AE489EC72409D0ADD696163CC3FFC1AF884544B96854A856363A),
  (1, 0xB498C2C967A0A392D2C01CADCB5BF14A1937C6E6C5C3E7C1BB5387884494317E),
  (3, 0x9294C3ACE7628E140F64E8AC65E8AE9F40D4A289D74D4C2CCC7343680FDF529D),
  (1, 0xA28C1DAE34AC1ABFA55B567DB12F1CABD633577B4DB49D3F3B3F6BF0EA02764C),
  (2, 0x28BFE89A9CB7E3F722E38FF95C38F6CEA087DEB93F19D909831344676734769F)
]

private def altChain255 : List (ℕ × ℕ) := [
  (0, 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE),
  (2, 0x350AE3B48047ADACDEEA49FB8A0B289A94F726801078408ABA79631FA7A1B6BA),
  (3, 0x2CCEF9496DC270F1A6308428A780587E97CAA63C6109C3ED4D6B63373049C314),
  (1, 0x1CE2A2A98BB1E76BFF2ED74946AED7D0444099194AEAF3C0A6013F91677F1E44),
  (5, 0xACC61A1BB728AF791FB0E2DA69E2FB7E8E445C488D0CCBB5A26489628BB48941),
  (7, 0xDD7BC5B2719469D3D898B72AADBAAE711DD31D0748A87D1226D16C2190792627),
  (4, 0xA2BA545A96C2AB9BB8FB1212381ABC582DA48D878A66C3594574D8A6E3DBBF56),
  (8, 0xF964742571379274D89F6E4C095F3245C65E59B736D848DFF52F0795C04AE5DD),
  (15, 0xDBBF432588D862E1FD39C24848A8D00F2ECCA24C6642CE3D2D0F6121A1B1B866),
  (6, 0xC25AFCD832CC57DB795930BA92B7B2B0302B812A9AFB463509EB53FDFC819648),
  (10, 0x452912F29496464D7FA14C17BAC174DE87DD3AF1EFF79F2A0A0BC15F9DDEA7E0),
  (9, 0xD0A1A333A6B5D56BD0CAF2F3C968BE383FD066FB97B53704E1E20E66382DDBB),
  (11, 0x584A8E061AB7758BF00B05AB28A5F5858E3FEED754FFD845C1BF25012D022875),
  (12, 0x5F58D6AE77E770B4B51C446BC77A145F83BC6FF1760DFF7F1BF69EEFDAFEB81A),
  (13, 0xF23FDBFD495385F739A66B4C08AF11134A6DC12A359E3A2064F07CB3FAB95AAA),
  (19, 0x765A422717290BB0FF95EFD5948D2714610310CD81C604F4C61E63D13CE694C7),
  (17, 0x269F9103A52FB15EDD89F0350C6C77FD0AE9C89CB15DA9670373337B6C9760E8),
  (14, 0xBF02EF04142D5534F03E8E88028C82F76AB88AF278CB2FAB144F396AC7D57168),
  (16, 0x39D14FDC8D76DD27B4D501CFE454794888D52821E97746E2D36FB50439BE0078),
  (20, 0xE363BAF662BE17B7FE52E246E9C08E02E617D63B482922785E0EF71303A0973D),
  (23, 0x70D10C33C982F0E7BEAC4D0D41FB07301B1F37020BF4436A80DBCBE5883D964A),
  (18, 0xF0549F19B27AF6F5F5821C2714FD8BCF7A1E9F4AA4D38FF0BA5D15ABD1859F4D),
  (21, 0x1F862F08392A59242185664072F6B6728608E4CAC92BA78171DA1367E48604FE),
  (22, 0xA922C20456DE12CD531D466A89858B58860B20DD7945767611EC1276A44070E),
  (27, 0xA8BBD59BC9E2C0DD36378C5CF5D8A1DD92CC1FD554B0D493ED3A34BEE4FB6A11),
  (31, 0xB4A2B1CB9331B357C935BDCDBED8487BEE14D94F05FABFD7BC946959DDB9DA8C),
  (25, 0xFD27DFAC486B6CB419590AA00A0CE6B73BDC99A646FB898FBE5E257213452A35),
  (24, 0xB305BFAC2FBADB6C8507D8C6F927D8C2CE7B2AE0CC05F85FE478320713F33483),
  (28, 0x7488598CA2053E7733D4DC94400564DB877065C49CFC81FDF761D6B47A71247E),
  (30, 0xCD9A92F080A36D8E90DFCF1F50E5CB6D205AA7418C5D009B4350B60933713072),
  (26, 0xBB470078563BF16C04AA594A22E432A8A16A0E8DEDE8F6C0A766369F4529757D),
  (32, 0xA15D5B0AB3173170F390ABE9B3B9341F409107FE00FED434C771D1B96EDAEDFD),
  (29, 0x7A8E9D4DEC016275B836A2F16E371F9520469B77FEBADD9CB196D746DF323EC5),
  (37, 0xBBD0D37B6B68A2B23F5B273FEECD53E925E1AA2CA6D47009A9AA2A1E0CB234BF),
  (35, 0xE220FB0DBFB78C7B151ACA34ECB60A14041688794933180B1F880A5B2C937FAB),
  (34, 0x589FEE89CEB801DDD58424675FFCEB1A05C0C1C15A8AD9465439D311A63AB3D7),
  (36, 0x7BE56E9C970A867F9F195E6AC88FBA70B3F8A5901FCA27D6DBE71E04C3D1DB83),
  (38, 0xF5D20B6480DAC94BC3D3B8B84BE1B1E61DAD59FE8506CD95FDF40068B5C9CD16),
  (40, 0xC6E7D729F6076425FFF154388E48C398741822B65B38FC8492EAF74C2F6D8D8D),
  (43, 0x9457A17633E2BB1A7428E1AAF2C3FE3F05B86CFF65E62509B8C8E3FD72792983),
  (39, 0x7BCD94BAC58E3A34D5A9244828725F44A659BF901682E2779CF42AA54DA0460D),
  (41, 0x7F292E6E93FE14682922B3843D78CA5C0F7B8F0EC3AED544E592DC4D23287D97),
  (45, 0x4DD4685F49E4FA18A601434EE0AA945B5E570BAC5524739A70D6A5620AC396B),
  (44, 0x2584F8576FA0A7E6B20444EB05D86D71972C2C43E7323CCD7BF65B6A09C4541F),
  (42, 0x53942147D6F732488A6FA2FDCF70D6C988B519B110F0886BA692677ECB979252),
  (54, 0xA4E5D6D144393EEB37E64E0F9729B60A368ACB1E2A20ABC785075CED6E265E0C),
  (46, 0x323D7622EBB38B6B80311AC2039CB9B1C3CFE8F93C06831F832F09ED47F70182),
  (47, 0xD366F9E95C799835F0012B1261C77591C008A42C4A1BDDCB88C0F1E20DACC613),
  (49, 0x1AA1BE00644BE2EA9558F48C35EE17ABC53E849891829D7517832FE23C77E55),
  (48, 0xBFB3B10AE960DCE51A10224BBA9EC5332E0F73D92707F2A553481E7F7B5F2897),
  (51, 0xA426D4B25623AC6DFEDABAB624ABE1E056CDA4F3625B33A33F45367B47114B20),
  (52, 0x1CAA908B68F39C93335356E058CE98C190DD785C91EDA6410D0DF13CBF773D15),
  (53, 0x5D9F7DF9F1BEE9635BEC9D0A995C25DC1CCB3D221D6492D6625A1A684E0BA313),
  (56, 0x58928E98A160A7BD196F96DC5B27DB12566C813ACF5FCA282B3DE71FE0E25C1D),
  (50, 0x804A3F67DD237B0AEEF227B017424FAD1A42C540E6185F2815CA796B71DE95BE),
  (57, 0x51D6DA34B7C1D59D9F48CAD931E1BB89D2A4FF08A1078772E38DFBF689B5AEF5),
  (58, 0x3EA0A15ED600E168F1F07483C149E34F3E87252CDA2622C4941F286E4C887F89),
  (55, 0xA0FC86FF69C73999A965AAB3E5EC9B653D559A43CFD0167AE6BC71500507C804),
  (59, 0x4FB90FE44284E94B3DF8D640B4BE5D38E2FD7B3BF790D3A1CB536E982FAF7965),
  (60, 0x3B8B4C00AA31507C91AEAFC4C43C5026E2A3145AD6989620CAF302760A6E9471),
  (62, 0xE66E6E4211F4EDED433124CA76321475E7427070FF880611E6F4CA3966AC5E82),
  (61, 0x9900298E376F2BDFBC8FFD608F862534698F7C34410B04F9DFC7815A24DB40A4),
  (67, 0x1C554A8B61B8CE3605EE12FC73617F98F6901D5D0C64C8CA5F1B47AE88864893),
  (63, 0x76FC8DF28CF6142719AAB879467FED696045544321431528E5A359061996E2AA),
  (68, 0x81E1C13F6513D5BA6C99FCC687AE843F4A61C07D66BBD970B9BECC5C622851CF),
  (64, 0xCBC8A752B0A8C1937451D3067DECEFA2D2B90CA09837C358777BE411F25AA0A3),
  (66, 0xE3C8A0560F88C807834D389CDBDFDB24C1A45264162CF0D19DAA094434E2BB2F),
  (69, 0xADF0581970FCDC1441C3559FF4C689D0114249ED6899695A14DFAD8D342B7F06),
  (65, 0x7E3F8756829FF744628A9F0776F00330BE41DB386C63005250AD1AB2BE16A4F4),
  (70, 0x82A2329938C7A2A76000AA3BD6C0C2AFC9020DBD769A757A8B006FC757C4E523),
  (72, 0x961552F733149E2DF53F35ACF20925A26BF98E1B23253099C883B2D883733AEA),
  (77, 0x8A57EA0155BBFC25F894E09C6C8051C73380E527BBE55337398A0675E16E8981),
  (71, 0x4F0DC50616932B6A2EC60199061CE02BCAD6F9BF8671882EF076637F9FFAF3B9),
  (74, 0x180E0F68395F6FA752148460BB484D5BA2DAE50856C4C272F0212450B98EFE40),
  (73, 0x31C708C2A9C3C549B3485F267F62D71CBB8CFA660B7B83B16594C5B570847B66),
  (75, 0x70227DA10A81263E79CFED6CAEF0CF3F335ECADD431E0B650F4E3B2C1507BC76),
  (76, 0xCF725E2E7F805E08DAD63622B5FAD610F146C6E1963E1E84F37277F59574253A),
  (80, 0x750CDB7F10A06020ADC48FDDF7552AB7E504E69ACD259334646007CE803CB82D),
  (79, 0xBCE843C6FBF95311999EE216542EC80EAB698916F57A274E810ACD47D06C7562),
  (78, 0xC68279044A629465289B653A77854EA28D5FAFB7E1B194EC2D98549518A20914),
  (83, 0x78645827C61B96EABF56A7D480F0EBBAA237EFA028005DDFF390476D60ACC667),
  (85, 0x4EB255EB17B64CA4BC44067A70F52AFE13933817D43013787A6DE838E8AA7467),
  (81, 0xE9F928AF64E9425DD3C6E7E73D313D6F754B6E5738B6433C777C4617F2912FDA),
  (82, 0xC54BBCD4F79100CDBF830FFB50F87E10C8E028A75B9980250BB525EB929B582F),
  (87, 0x83821DA986031C88B609E7177FF8273EE1ED466BD4775B6CF85F7AD675013702),
  (86, 0xE150FE09DA39ACA7C3669E7C7EF674C56B1B23F2423E1E8FADD429A695D9B444),
  (84, 0xCC7AECF878B058197799BB9506CA357107B39D29443168028567B7B9E0B17E87),
  (90, 0x7EEBF5D277A7175EE52E24A682E67DAEE7C71091BA44B0461EC8A88B47214871),
  (88, 0xA0523434EC81618BD47827E9EF7083A1E6B03D289864DC3BA6B26EE00510B133),
  (89, 0xC353D65442804DFC90C645518FC1D4CEC9E17C7C74B629596A46003096B67176),
  (97, 0x9896F754F3F52B838D9A9E9640D706F034B0E261052A0E7D44F6F066CB04E91C),
  (91, 0x2D6948D1B27FF92B5E43ACA00BC6CD699E791DD674A58843B505C6A416A16F20),
  (94, 0x2B5D338971DC18D0B7387FDE14860C4FC6BDB5A85F7216362509A058018E2B8B),
  (98, 0x150043E771D7E0E96944FA8EE2E288D2E3A8A25FF1CBBC221AC74EFFD039D916),
  (92, 0x123C2BD3E6BB990AC868054B1647FBD4CA67A721617F0BEC5B3B8CB83EA44502),
  (99, 0x5996962EC9F1C184164EA81642F2F853717519000934A1FA802E1539F907813C),
  (96, 0x26F5CE682423835C7B8F06F8A5D65E50E83C7E6797198EDAF6ED3204FDDE45ED),
  (93, 0xA94DE6B3AD1B9123516BB43E669DE0D6C5EC8E08C3EA00F41EB875B10BE14DD8),
  (101, 0x103BAA525240EB07D1B825C1EA1E1EA2C9E184289AA386C2C53BEBDB483F1D16),
  (95, 0x37F21FB3FD0B3A56EE0DE4B2E50D4A7BBC17A0B31D6F34A037FECB518F165F9C),
  (103, 0x6D2483F41E8AA71EB042E822134CE09F102C2307F7E8F3EA32EE4C02A2715F3C),
  (102, 0xD6E541E1C4182D169C84ED8AC49F3BB430D2822BB5284B0EAA2580B53C2102B3),
  (104, 0xC9C83A16BC337AB2D1B9D380C274747D39B451815B461AC1656372FADCAC819A),
  (105, 0xECCFAB6BAECAACC826674F935E3361DF20564319AC20D0E8A34B1A29D503DB23),
  (106, 0x5C22A24B9C62038B5645B810245EB8B76C278E5BF29A8A4D1C7E5AFA4E169EE),
  (100, 0x36F96D08E7FCD27A5E0628C4566B8B2883A28CC210864D31407180CEC4E31E96),
  (107, 0xF4A144159867BB7C6FF833013ECDBC8790181F78E9405CDDA9C84EFB6891C7FD),
  (109, 0x6E6BA1116DBBBC382E641A17770210459BB66B104CC47CA1FFDB3799812F32D3),
  (110, 0x6B7434CD9B2438436BE171DF1E986E6BD1C7B05EAB246A3824DB8EB20993919C),
  (113, 0x14A948E39B1E56219480B5788D2EA9A7B5FB505E0ADDCE9905273D7E661CC48C),
  (108, 0xCE4DE2F6BA0AC866560136C952A02D8BF008DEA5BAC20178F40B2CBBE9B9579B),
  (111, 0xBAF0C432BFF8F37982A760B974CC430D4B6DFC52FBF592A60008F14625256D8A),
  (112, 0xA8744D4A0547C7E997E097125558BD742FE0DDBF0D91247ADFC4271201BE990),
  (114, 0xB7E010CD5245CA002779A113A7DE1A205124773235CCAF3284BD86440592DBF5),
  (115, 0x998C6C2A05728A32A66200FE1723F5D38208DB2AB9C1379E5FFF279285D10563),
  (116, 0x5A17A3E3289693490BE694B4D3485AD6CA223016CB5EEE09BBC3696AB1B62B08),
  (117, 0x3FB9663E347B6F4D1D0472FBBFD7E2E09A20565CDA5C56678B25A61D78D6AD1E),
  (118, 0x46EE3662034B81C64BD90CD45859C306889387DC80957BFEE65984584632C0F7),
  (120, 0x6E9FADD4477935719F17B43EB1A42E589EB56D3E1FFEB140FF5E2CD4766196B1),
  (122, 0xE6734480C0A75B4EC9C1987C648BB401356FF0B5488612064C3E3A865BF2BAD1),
  (119, 0xE0F612CEC0141056B05618B6503F0C51160F585087674DC2A8BF4C5A7F5BA066),
  (126, 0xF25C2835291880420C230A89CFE6BB1DDA7897E751AFE70CCC3AD72A421B3167),
  (121, 0xF35740DFACBBEA02565521A10241C198FCED473E251FA925A665EBB0663884D3),
  (123, 0xCC95EC51F3EF1681FA0388C4D15A5F717B47126AB0EAD4EA9B9D9F968DC40CAB),
  (127, 0xBA1D17D3EEB1F504933687F79B2B1A5641C24EAE4B3629EBED520DAC794CE323),
  (124, 0x5AF3AB49BA4CC55240508EE4C93F657440CCBE6BE6092DDA19030FF2934ABBC9),
  (125, 0x5344BBD2A611E365736A8AD2C5C6F8E13F4401CF76D7608C1A61F271CA908C1),
  (128, 0x852A0A18250C9598D68F1422D386B9D8B52C69049423581860BB1791B52D2E5C),
  (129, 0xAD09DDBED2DBB001EBC72D55C33F4441897B5103BE173136B69E840C3F63D20C),
  (131, 0x427B304BF748079D1C3511E71E75FCB97A1A6F2E2C7CEE414B418821BB5FE53A),
  (132, 0x5A02CBAD922B155FFCC94241CBA6109ECA9ACE4E10B4F9FDA3DBCB566A8FB869),
  (130, 0xA7807F5267F82CE4667B91B5658333BBE219460ED2286353F4FD529EB64DE415),
  (133, 0x23E1F7848328E730D356C2B96E5371858A5609236F2A26DD30DA02D1F3A287FE),
  (136, 0x4481D8465E994D90ADAF1744EE6FB7745F1DD538C41C4E23DEAA7B541D1E330C),
  (134, 0x9B34FD833360B84C5757F2827377DE17ACF33B2A6B83C1EDE3721B462B4842E8),
  (139, 0x73590147344EC6D60B2EEF69186F0B6A9F362D65AC7D3CCD6F497178B9E8A606),
  (135, 0xCF091BD6861EEE85DB402C0602822C73E40C95E19A0D6CE0B2E2702C39D02E9C),
  (138, 0xB53DE91E2007CAF987D904E8878108A631EA30BBDFF3E624FC2CC22F05D11C9B),
  (141, 0xC46C01F901112FB82CB9DFC99DBBCEC080EC59B5759D840F841EB3454C150305),
  (140, 0x86BE17C6BAB119799DE20F353FCF828C84F69FB2318FBCC7BC868D5E74D85E22),
  (142, 0x9CC5A54FF4667B3C97C2652B32D688AF6CD8A8A95CAE1E0FAA160DF6DE33B858),
  (137, 0x35881D6AF3B58EDBE1B3C5992D82616E2007F079E3A80646497937045EFB0A0B),
  (144, 0x379FE13FD7656E330E6B820FD9A3D6F326CBFFCA24A378BB7B6649F29BE40739),
  (143, 0xFEE3AFA09729CD57DEC64AFFC3E4746685B55EDA6DEA9655B3AB56F8E625829D),
  (146, 0xC87ACD1857C1E868F440AD23575D13C69A84C7DB065A5DC555067EB26DEB628E),
  (149, 0x527A6AF9A909293A53373694FF31C8F0E77296F9EBB87061E40BEB734BE662A),
  (145, 0x168AF5FAA2DC08EBDB7B4BEA018CDCF895E3DE96B4452AE72F0026AD613D51D5),
  (148, 0x71AC73E06BAA60B900BFB49C02E3ACE2ECC320D878409412795F449862944D5C),
  (150, 0xDC38F60D416577E6E24E24D0C1DED99EE6A295BD65D81EFCA50D060D6156C678),
  (152, 0x83484367ADD26870ED2AE165C3A386A617D5E3DFD2CAB5F6DA533CE283295F56),
  (147, 0x2BC93594572C5AFA1084316A7A123CF83E4637503E2681B85B4BD6A5D183AC85),
  (151, 0x6E4557C3094F79A5D15A9C82C8AAE85B1CE6877E75743A3BE32783CCF054FFB6),
  (153, 0xAD754A69DAD0B1C22C47776337838AD483D172D7D817A4EE380DCA5B852CCB9A),
  (154, 0xE587DCA993D4627F906D8C27186FA7D3F0F065E2DC74264C6009DA35EA92972A),
  (155, 0xDE2AB403F75BB8282676895356C9C46CDBF72CB7C0E6E380DD21F801CD01139C),
  (157, 0x12499283D7B2F513E13AB23A2FDC26175010EB42F203CAB849E0BA6D26820268),
  (156, 0x5A27562442F20F2ACAFCD0849D0FC4FFC05164352087CE833687E219A12EBD25),
  (162, 0xF0D49BF0B9685F90E793D7DD6AE8E772176DEA67B09BCFC358A6E09FFF34ACA6),
  (161, 0x1D8B3F91CFC5E289F63276CC0539C4D67B92582C27D1F33766D5B4C02EF930DE),
  (158, 0x699281D07DEA8D84FE8742E0D3BF25AE08D02E2AE3A95FB57DAE6BDFAAD7871C),
  (160, 0x14A41DD15C12607DB929A8F7FC392AC7102996BF4AE271CCBA8856F2197FD9EA),
  (159, 0x7AFCFB23EDD116FE29A51DF5FDE7D0A380183E4351E0523C7994C2D89463DDDF),
  (163, 0xBA9263E037F24753D61324BF0037AAEB6222CC5F403C7C5557288E4788B8E0A9),
  (164, 0x4DF1FE40946E3624120E30C107A2B14AEE060608CB4C2DC6C1566C747EFD40E2),
  (172, 0x4BE4715A3A6621FDDD643133FEFE9EB357862154E473D67DBE0E18B2C2B22946),
  (165, 0x25C974FD988220B564E6966AFF096F8B3E205196E902D8B5A663C7851299198B),
  (166, 0xE9AC2338C795B58DFE381C3634EF1B16F4C71FFCD7CF0FBC780D7B642D0F59A5),
  (167, 0x76C36D0389C0104E185B78442856C42DCF66D267D97110559BB6090FC91B512),
  (168, 0x9428EA032B0D90E2FE7E12CBA5E1377697B8CBD1859481824BE4715BE7B52F7),
  (170, 0x213BF97F5CD7665FE09BE90D9B87161285D888D839AE1D6FBAF95C31E368990D),
  (174, 0x53D7BD09A62AF1DEA387A57B94A8CB04B203337984EB1E53AB45DF1B89DBC1B5),
  (169, 0xF10DDBF2B8CDA8F9B72FAAB9F13D92E9195D4974940F57DA769F9D862A938AF6),
  (173, 0x75F695EC8779521E88A553E4017063FDC890C2C2B30B47218CB9F506AE33FE5),
  (171, 0xEDCF9ECFBC21B6F21CEF9600BC49CD5F0673E2C73B747C64BEC8C2011798EC97),
  (177, 0x6D61CDB367CD783E2DBDA7A2412A1350E3F141D5B95BCFB347B748FE2AD096D9),
  (178, 0x329F40AB7495B5CA4873A6F13B7E9D574FBF10C9540762EAC741C4AE3076D992),
  (175, 0x92280F5D9DAAB69EE9FAF02469A89C2D648B1DE928F90647522322F17812A6ED),
  (181, 0x91DBEB934F9DE6A57C03D968E483C7F171E9C2F72B589575EF750C8E295A96AF),
  (176, 0x983DCA7C77CEC0BE8852BF3E95B1ECACEEE1374482D3767AED4817ED3ECCF1C5),
  (179, 0x7BBDB25B89AB24AC8C3F53B53C593290DB3657863EA9AA1B8CD4D897688B7A92),
  (185, 0xDC8C73CE0E3D60372F8AAB875E6D70947BA8C3A1B4541DD436703849AEE356E4),
  (182, 0x394B3501799FF3E368B3A9EDB8B1525D4C99935328FEE6EE1559AC191695DBDF),
  (180, 0x5B4EA3DE303846C784FC6D247D928A33B23047424B0E68C84FE5F27A014D2656),
  (184, 0xEC90E9E32DBAF8FAEFE684D85C892890BA44D5B7B4D316F19460B4FE2D2F8CF7),
  (186, 0x19E35BFA5C7B34CE655F5628833BEE8E277D52A9B6CF04F04106FD07D11D0AC6),
  (187, 0x6853832D780B08D09C7E4C9292E797CF7755B59115FC1751ECA11AC5F14E2C98),
  (188, 0x7EFFB25BE57792B45E838900D5A5277D076C23C6A3BE7671324FE0F417D4CAA3),
  (183, 0xCFA85A1970807D988681AF22F17823FEEB6CAE592A94D171656F0B025C556E4A),
  (190, 0x8A8E2F851263EB43B34C2B3AC1C695F5BDCD701BF9447C3B4910972900C3A158),
  (189, 0xF99C11DF49D5F8FB2083C7BE6EFBA3139AA1C3100B08F999D4B2035497EF5DD1),
  (191, 0xA331AB94676F69AF54E5547DC100E88CBF1AD2C1F4E02F7FD8A11CAB65EF5BB4),
  (192, 0x797FDC8E87CF30C74478C51FCBA1436F0098D6F301AB947264999E39DA6063EF),
  (193, 0x711D7CB025B44FC70D62A0DDA2A5AC6F703B2C7506AAEA54645DD195CCAB7FE5),
  (194, 0xD903DF30B5E4E2355798EBB5C33312D735472C3061C27CB0F7F605CCA26A8C09),
  (195, 0x4E7038535D43FDF25C7B0356661770D7F129E60213E5B879A004911DF315490),
  (196, 0x46F58144CE82F120420471E61AD6CCAA57A4CD367BDC95FDB5C703F30EF8C9D8),
  (197, 0xF0CA0EF1E12D8C9662605851F65DAB1C465AAD0D518B5812020F70340E6C73B4),
  (203, 0xDB077190B0C7245AFBB7AF31328264F8727194CB8A9E7D1E7772A7DFE42B3489),
  (205, 0x20316FB7FE47FEF34F90F82EC224DA58296B85446D1A32F38B8107E695EE35FB),
  (201, 0x9EF8CD13D56C8A0F83B1CAA8D7B049FA2DD6A1C0DDB40756D5D22EE4573C3ACC),
  (199, 0xD066D109F5BBFCD9B4678A0E4132557BC2DB86794FE2F7436B0F2F093309894B),
  (200, 0x103EDE9CE3D51B5675ED34AED581E18B88295B6B179AECE63AABF9396D922F33),
  (198, 0xDD189D4250F80B759FF804F22C48AC65246B819F39E6F404104F1645C428137C),
  (202, 0x81A0BBF8CD5D7A19A992CAC60CAD57FEA1FB3642DDDED4294E4616B2764E6D6),
  (206, 0x207FBF9577670C358F084B11F98A1BC748F35C333DD2E6AADF629305ED568515),
  (204, 0x2880AF80C468611257BFA1ADF4FA23BBC2C9054726DE0E86C0FF6DC9547D3163),
  (209, 0x3D213E78BA1984B2318493150026BAC990CA0E1854B01139115F5F8CBFB7455D),
  (212, 0x4E725F3C131C0AD2FB7B970B2985ABC74BE715D22610367A3E13040B718CF1BF),
  (207, 0x697D80B19708574149E7B82E4CD9ABCFF6519433CC779AF73194500B4940B749),
  (208, 0xC7D1E821E6E7E7B564D3B0FE2357A5EE721E2A6A8B9934D35A03C1CDA25BB2D6),
  (210, 0xD366D82653A91130717C86E5E30D4B8B535576D6208FC4013FAF5473F52616E0),
  (211, 0xCFEA67C887B4CBE7B9FF755FC40E995066348DD73C7BB228B58C2DD999CF4C66),
  (216, 0x5AF49D86FD4878C9988973C85316798086A347888BD617D956DDA758C2BF88B8),
  (218, 0x623077FE94A29900642BFDF0C8959C10D19DCB6F53B1F9B0259E840612EAD3C9),
  (214, 0xA37546BDBDF1566BA19416560F4DD6C8C97BB13EF7E405F51FF87963B35BFBEC),
  (221, 0x589BB191A17A38843B37AA1238CD2242B59735EE3BF23F21058E557B41A74EDB),
  (219, 0x4BF330C7AB3FFBAC86408C7CFF7DDE1F348F04BA4CB35FED4A33C66EA9600801),
  (213, 0x644B5CAB0190A8B7AEBEA89C0B3BB08BD47849CDEDC1A3F17A39B479A0CDD73D),
  (220, 0xFC75ADC584F478F4E7A2B9D79AF9A1B993DAB0AB56D29941D70C3E1550B83473),
  (215, 0x37C50169FA94328E532197A335398AA717DEB7F85F3962191E16E63A5A3852E7),
  (223, 0x545F2869A0DE41C63FE5C218A6CF8320E4BE8C120F7B12FD4009F50FAC92B690),
  (224, 0xCAFC739DF79C1CD3320EFA6F960EB170CC7E7C3316295F0C2A7935C134398E7C),
  (217, 0xD570D088F008A628C18BDA73E7E2A166F7DB3C3BC959EDD0116D3967EEE0889),
  (231, 0xEB41DD4656AE973AD845FDCB1B8784BDFDC6F1E9D27826AF979922AC1DD646DC),
  (222, 0x177AE67C7D3D55D4C48FEDD3F9C04B78AF2AE2C54C9081C58662F82F8E5C87B),
  (228, 0x8D84825060C8AB6E502A03DBC5DF6E24578E4B5C7A2832506FD8D5DD4E30E58),
  (225, 0x4B55580F854355146E2A6AADA58249BE0FFDA3726E439A09F28F92FD6D04D267),
  (226, 0x8111AF98081D73F48490A422F1090C00AA76E68F6D29F80CBFF26C305D3EF342),
  (227, 0x442EFB2E71F11A69EA275AFE395B0115FD694E578B160931C442C1F65BE7CB61),
  (230, 0x7E0F526B7641233333A3872C1B9BE4BE6074129AFABA9663AF04317F23207C0),
  (229, 0xC7A582E3AEBF89FD979D98E1C43BE1255F6164A3E69DA74E980995E7B4FC450F),
  (232, 0x3FE491E0AF9B8530A81C4AF954E575E43806969C48059529BE5C07A865B9E263),
  (233, 0x80FC51D3C9E796AC107CF253C16B55A6408FF9157D2EDD8350347A8EC7D44154),
  (234, 0xAD2DCD9EA909CA11275CAEC7B561AEBCA1353ECB700543D5038E98127C536D7E),
  (236, 0x9F1D5A601CC55D18C48F03D94C2CEFFB644C1DEBED8EE469AA38736F2B170C6D),
  (235, 0x534DD8C107740F29C83777511938763CAC5E8579A6FCCD350348C85DB630125),
  (238, 0x82DD5AD7764780FB7BD6E943F805D91B945B4CD41B6B3B8F76115C574171DDD1),
  (239, 0x178A4CE105615723B1260D07E39BC646BDA0530265E8D8831FFC0369FD4E7C29),
  (237, 0x8588A4A9BE1640948D0B5BA6AA274F16A29D2067624CA4D03E6D3F635CA6D415),
  (240, 0xDD2C484CA6FE17E3ED45674EA0040D8C496230D76F8F5E93F8386FEE8956B2AB),
  (241, 0x765EDFF8A3CBD8D53A6B433CA9A0607F89EF719E50B29C396F362C59E93CC06D),
  (242, 0xE8064774C9A952DDA6BCB8192F5315F9775D1E0960CD945E648925980BEFADCB),
  (247, 0x8F414EB932AC5EDF5B6AC6F9DBF5CBE5A0DBAD929E5FC2738E943649D84E63DD),
  (243, 0x255B1CD5DE1EE0F9BA6241EA309EBEB2387998AD3FB5832E5DB5757B5A330F84),
  (244, 0xC669C8E9E41BF867FFD79663FC94AB0671319FFFF0E967984349368649F11C8C),
  (245, 0x547487FE84F08295C4D49F811FB4BA57A3B2F9B3D413881A39A671544EC16E45),
  (250, 0x508EA04EFA8A1F7218D33D0B61C5A8A668A501C1B3FB4406B2D8387809F20594),
  (246, 0x789E2FF812AC2B2B84648CBC20B082BB8C0AF84D8D2CC85DEC31B76302184214),
  (249, 0xCF65235F91C8F7416FA6C00245E410850291EB7D4BD0A2EC0503A76FFAC82931),
  (248, 0xF4D23E94104CED1C9DCA859B1CC8654FE37F56C9C5FECE8DC74B5EC755BEDB66),
  (251, 0x124FD17D78DA6EE9BFBF89EE86F4038C5B1FCA22C377BB4886FA6BB5B4293507),
  (252, 0x13E13F0D0C5E2C3F7F83A809E7F65750ADE3120128F0AA41B132D5F9DB4050D6),
  (254, 0x6E4EF75F825CC53853B45B0961B0B8D120A2A5FAC83E4B10D3642EF07F2FFA32),
  (253, 0x92C21AE14EF1D98EF221686D081A581BF8C4F87A8A031FCA530A71BE45322AC0),
  (255, 0x1AFD11215674DDD719AC7C46C50EC5EEE9944E2D2A7472A9EAA619DC60434952)
]

private def checkBase7Invalid (l : List (ℕ × ℕ)) : Bool :=
  l.all fun p => checkInvalidX p.1 p.2

private def checkBase7Valid (l : List (ℕ × ℕ)) : Bool :=
  l.all fun p => checkValidX p.1 p.2

private theorem checkBase7Invalid_ok : checkBase7Invalid invalidBase7Witnesses = true := by
  decide +kernel

private theorem checkBase7Valid_ok : checkBase7Valid validBase7Witnesses = true := by
  decide +kernel

private theorem invalidBase7_sound {xb : ℕ}
    (h : invalidBase7Witnesses.any (fun p => decide (p.1 = xb)) = true) :
    xb < Secp256k1.p ∧ isValidSecpXNat xb = false := by
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp, hpeq⟩
  rw [decide_eq_true_eq] at hpeq
  have hall := List.all_eq_true.mp checkBase7Invalid_ok p hp
  rw [← hpeq]
  exact isValidSecpXNat_of_checkInvalidX hall

private theorem validBase7_sound {xb : ℕ}
    (h : validBase7Witnesses.any (fun p => decide (p.1 = xb)) = true) :
    xb < Secp256k1.p ∧ isValidSecpXNat xb = true := by
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp, hpeq⟩
  rw [decide_eq_true_eq] at hpeq
  have hall := List.all_eq_true.mp checkBase7Valid_ok p hp
  rw [← hpeq]
  exact isValidSecpXNat_of_checkValidX hall

private def checkIncTable (j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (xb, y) :: rest =>
      invalidBase7Witnesses.any (fun p => decide (p.1 = xb)) &&
      !(xb.testBit j) &&
      checkValidX (xb ||| (1 <<< j)) y &&
      checkIncTable (j + 1) rest

private def checkDecTable (j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (xb, w) :: rest =>
      validBase7Witnesses.any (fun p => decide (p.1 = xb)) &&
      !(xb.testBit j) &&
      checkInvalidX (xb ||| (1 <<< j)) w &&
      checkDecTable (j + 1) rest

private theorem incXFlipTable_len : incXFlipTable.length = 256 := by decide
private theorem decXFlipTable_len : decXFlipTable.length = 256 := by decide
private theorem checkIncTable_ok : checkIncTable 0 incXFlipTable = true := by decide +kernel
private theorem checkDecTable_ok : checkDecTable 0 decXFlipTable = true := by decide +kernel

private theorem checkIncTable_sound :
    ∀ (l : List (ℕ × ℕ)) (start k : ℕ) (hk : k < l.length),
      checkIncTable start l = true →
      invalidBase7Witnesses.any (fun q => decide (q.1 = (l[k]).1)) = true ∧
      (l[k]).1.testBit (start + k) = false ∧
      checkValidX ((l[k]).1 ||| (1 <<< (start + k))) (l[k]).2 = true
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | (xb, y) :: rest, start, 0, _, h => by
      simp only [checkIncTable, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  | (xb, y) :: rest, start, k + 1, hk, h => by
      simp only [checkIncTable, Bool.and_eq_true] at h
      have ih := checkIncTable_sound rest (start + 1) k (Nat.lt_of_succ_lt_succ hk) h.2
      have hidx : start + 1 + k = start + (k + 1) := by omega
      simpa [hidx] using ih

private theorem checkDecTable_sound :
    ∀ (l : List (ℕ × ℕ)) (start k : ℕ) (hk : k < l.length),
      checkDecTable start l = true →
      validBase7Witnesses.any (fun q => decide (q.1 = (l[k]).1)) = true ∧
      (l[k]).1.testBit (start + k) = false ∧
      checkInvalidX ((l[k]).1 ||| (1 <<< (start + k))) (l[k]).2 = true
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | (xb, w) :: rest, start, 0, _, h => by
      simp only [checkDecTable, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  | (xb, w) :: rest, start, k + 1, hk, h => by
      simp only [checkDecTable, Bool.and_eq_true] at h
      have ih := checkDecTable_sound rest (start + 1) k (Nat.lt_of_succ_lt_succ hk) h.2
      have hidx : start + 1 + k = start + (k + 1) := by omega
      simpa [hidx] using ih

/-- **All-256 Non-Unateness of Concrete `secp256k1` Curve Membership:**
In EVERY one of the `256` input bit positions `i : Fin 256`, `isValidSecpXBool` exhibits BOTH
an increasing (`false → true`) edge and a decreasing (`true → false`) edge. -/
theorem secp256k1_isValidSecpX_all_256_nonunate (i : Fin 256) :
    (∃ x : Cube 256, x i = false ∧ isValidSecpXBool x = false ∧ isValidSecpXBool (flip i x) = true) ∧
    (∃ y : Cube 256, y i = false ∧ isValidSecpXBool y = true ∧ isValidSecpXBool (flip i y) = false) := by
  constructor
  · have hk : i.val < incXFlipTable.length := by rw [incXFlipTable_len]; exact i.isLt
    obtain ⟨hbase, hbit, hflip⟩ := checkIncTable_sound incXFlipTable 0 i.val hk checkIncTable_ok
    simp only [Nat.zero_add] at hbit hflip
    set xb := (incXFlipTable[i.val]).1
    obtain ⟨hxb_lt, hxb_false⟩ := invalidBase7_sound hbase
    obtain ⟨hxf_lt, hxf_true⟩ := isValidSecpXNat_of_checkValidX hflip
    refine ⟨encodeNat 256 xb, hbit, ?_, ?_⟩
    · rw [isValidSecpXBool_encodeNat_of_lt hxb_lt, hxb_false]
    · rw [flip_encodeNat_eq_or i xb hbit, isValidSecpXBool_encodeNat_of_lt hxf_lt, hxf_true]
  · have hk : i.val < decXFlipTable.length := by rw [decXFlipTable_len]; exact i.isLt
    obtain ⟨hbase, hbit, hflip⟩ := checkDecTable_sound decXFlipTable 0 i.val hk checkDecTable_ok
    simp only [Nat.zero_add] at hbit hflip
    set xb := (decXFlipTable[i.val]).1
    obtain ⟨hxb_lt, hxb_true⟩ := validBase7_sound hbase
    obtain ⟨hxf_lt, hxf_false⟩ := isValidSecpXNat_of_checkInvalidX hflip
    refine ⟨encodeNat 256 xb, hbit, ?_, ?_⟩
    · rw [isValidSecpXBool_encodeNat_of_lt hxb_lt, hxb_true]
    · rw [flip_encodeNat_eq_or i xb hbit, isValidSecpXBool_encodeNat_of_lt hxf_lt, hxf_false]

private def checkAltChain (acc : ℕ) (wantValid : Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | (b, w) :: rest =>
      let nx := acc ||| (1 <<< b)
      (if wantValid then checkValidX nx w else checkInvalidX nx w) &&
      checkAltChain nx (!wantValid) rest

private def buildAltCubes (acc : ℕ) : List (ℕ × ℕ) → List (Cube 256)
  | [] => [encodeNat 256 (2 ^ 256 - 1)]
  | (b, _) :: rest =>
      let nx := acc ||| (1 <<< b)
      encodeNat 256 nx :: buildAltCubes nx rest

private theorem altChain255_len : altChain255.length = 255 := by decide
private theorem checkAltChain_ok : checkAltChain 0 true altChain255 = true := by decide +kernel

private theorem encodeNat_le_or (x y : ℕ) (i : Fin 256) :
    encodeNat 256 x i ≤ encodeNat 256 (x ||| y) i := by
  unfold encodeNat
  rw [Nat.testBit_or]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

private theorem encodeNat_le_allOnes (x : ℕ) (i : Fin 256) :
    encodeNat 256 x i ≤ encodeNat 256 (2 ^ 256 - 1) i := by
  unfold encodeNat
  rw [allOnes_testBit i]
  exact Bool.le_true _

private theorem buildAltCubes_isMonoChain :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ), isMonoChain (buildAltCubes acc l)
  | [], _ => trivial
  | [(b, _)], acc =>
      ⟨fun i => encodeNat_le_allOnes (acc ||| (1 <<< b)) i, trivial⟩
  | (b₁, _) :: (b₂, w₂) :: rest, acc =>
      ⟨fun i => encodeNat_le_or (acc ||| (1 <<< b₁)) (1 <<< b₂) i,
       buildAltCubes_isMonoChain ((b₂, w₂) :: rest) (acc ||| (1 <<< b₁))⟩

private theorem buildAltCubes_eval_and_drops :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      checkAltChain acc (decide (l.length % 2 = 1)) l = true →
      ∃ (hd : Cube 256) (tl : List (Cube 256)),
        buildAltCubes acc l = hd :: tl ∧
        isValidSecpXBool hd = decide (l.length % 2 = 1) ∧
        countDrops isValidSecpXBool (hd :: tl) = (l.length + 1) / 2
  | [], acc, _ =>
      ⟨encodeNat 256 (2 ^ 256 - 1), [], rfl, isValidSecpXBool_allOnes, rfl⟩
  | (b, w) :: rest, acc, h => by
      simp only [List.length_cons, checkAltChain, Bool.and_eq_true] at h
      set nx := acc ||| (1 <<< b)
      set v := decide ((rest.length + 1) % 2 = 1) with hv_def
      have h' : (if v = true then checkValidX nx w else checkInvalidX nx w) = true ∧
          checkAltChain nx (!v) rest = true := h
      have hv_not : (!v) = decide (rest.length % 2 = 1) := by
        rw [hv_def]
        by_cases hpar : rest.length % 2 = 1
        · have hpar' : (rest.length + 1) % 2 ≠ 1 := by omega
          simp [hpar, hpar']
        · have hpar' : (rest.length + 1) % 2 = 1 := by omega
          simp [hpar, hpar']
      have hnx_eval : isValidSecpXBool (encodeNat 256 nx) = v := by
        cases hv : v
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h'
          obtain ⟨hlt, hfalse⟩ := isValidSecpXNat_of_checkInvalidX h'.1
          rw [isValidSecpXBool_encodeNat_of_lt hlt, hfalse]
        · simp only [hv, ↓reduceIte] at h'
          obtain ⟨hlt, htrue⟩ := isValidSecpXNat_of_checkValidX h'.1
          rw [isValidSecpXBool_encodeNat_of_lt hlt, htrue]
      have hrest : checkAltChain nx (decide (rest.length % 2 = 1)) rest = true := by
        rw [← hv_not]; exact h'.2
      obtain ⟨hd', tl', hbuild, hhd', hdrops⟩ := buildAltCubes_eval_and_drops rest nx hrest
      refine ⟨encodeNat 256 nx, hd' :: tl', ?_, ?_, ?_⟩
      · simp only [buildAltCubes, nx, hbuild]
      · simp only [List.length_cons, ← hv_def, hnx_eval]
      · simp only [countDrops, hnx_eval, hhd', ← hv_not, hdrops, List.length_cons]
        cases hv : v
        · have hpar : rest.length % 2 = 1 := by
            have hne : (rest.length + 1) % 2 ≠ 1 := by
              intro h1
              have ht : v = true := by rw [hv_def]; simp [h1]
              rw [hv] at ht; exact Bool.noConfusion ht
            omega
          simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
          omega
        · have hpar : rest.length % 2 = 0 := by
            have heq : (rest.length + 1) % 2 = 1 := by
              by_contra h1
              have hf : v = false := by rw [hv_def]; simp [h1]
              rw [hv] at hf; exact Bool.noConfusion hf
            omega
          simp only [Bool.not_true, and_self, ↓reduceIte]
          omega

/-- **Maximal `128`-Drop Monotone Chain on Concrete `secp256k1` Curve Membership:**
There exists an explicit `256`-vertex monotone chain `xs` in `{0,1}^256` along which
`isValidSecpXBool` achieves **`128`** `true → false` drops (hitting the universal maximum
`⌈log₂(128 + 1)⌉ = 8` for Markov inversion complexity on `256`-bit functions!). -/
theorem secp256k1_isValidSecpX_exists_128_drop_chain :
    ∃ xs : List (Cube 256), isMonoChain xs ∧ countDrops isValidSecpXBool xs = 128 := by
  have hchk : checkAltChain 0 (decide (altChain255.length % 2 = 1)) altChain255 = true := by
    rw [altChain255_len]; exact checkAltChain_ok
  obtain ⟨hd, tl, hbuild, _, hdrops⟩ := buildAltCubes_eval_and_drops altChain255 0 hchk
  refine ⟨hd :: tl, ?_, ?_⟩
  · rw [← hbuild]; exact buildAltCubes_isMonoChain altChain255 0
  · rw [hdrops, altChain255_len]

/-- **Unconditional `257` Binary-Gate Floor on Concrete `secp256k1` Curve Membership:**
Every unrestricted `Cslib` `BoolCircuit 256 1` deciding `isValidSecpXBool` requires at least
**`257`** binary (`.and`/`.or`) gates (`257 ≤ binaryGateCount C`). -/
theorem secp256k1_isValidSecpX_binaryGateCount_ge_257 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    257 ≤ binaryGateCount C :=
  nonunate_all_binaryGateCount_ge (by decide) isValidSecpXBool
    secp256k1_isValidSecpX_all_256_nonunate C (Or.inl hcomp)

/-- **Unconditional `8` `.not`-Gate Floor on Concrete `secp256k1` Curve Membership:**
By Markov's 1957 Inversion Complexity Theorem applied to the explicit `128`-drop monotone chain,
every unrestricted `Cslib` `BoolCircuit 256 1` deciding `isValidSecpXBool` requires at least
**`8`** `.not` gates (`8 ≤ notGateCount C`) — matching the universal maximum
`⌊log₂ 256⌋ = ⌈log₂(128 + 1)⌉ = 8` for `256`-bit Boolean functions! -/
theorem secp256k1_isValidSecpX_notGateCount_ge_8 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    8 ≤ notGateCount C := by
  obtain ⟨xs, hch, hdrops⟩ := secp256k1_isValidSecpX_exists_128_drop_chain
  have hmarkov := markov_drops_le_two_pow_notGateCount C isValidSecpXBool hcomp xs hch
  rw [hdrops] at hmarkov
  by_contra hlt
  have hle : notGateCount C ≤ 7 := by omega
  have hpow : 2 ^ (notGateCount C) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle
  omega

/-- **Headline Unconditional `265`-Gate Floor on Concrete `secp256k1` Curve Membership:**
Combining the `Φ₂` all-non-unate binary-gate floor (`257 ≤ binaryGateCount C`) with Markov's
inversion-complexity floor (`8 ≤ notGateCount C`) via gate-type disjointness proves
**`265 ≤ C.size`** for EVERY unrestricted `Cslib` De Morgan fan-in-2 circuit deciding
Bitcoin's concrete `secp256k1` curve-membership predicate `isValidSecpXBool`! -/
theorem secp256k1_isValidSecpX_circuit_size_ge_265 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    265 ≤ C.size := by
  have hbin := secp256k1_isValidSecpX_binaryGateCount_ge_257 C hcomp
  have hnot := secp256k1_isValidSecpX_notGateCount_ge_8 C hcomp
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-- Corollary (`258 ≤ C.size`) on concrete `secp256k1` curve membership `isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_circuit_size_ge_258 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    258 ≤ C.size :=
  le_trans (by decide : 258 ≤ 265) (secp256k1_isValidSecpX_circuit_size_ge_265 C hcomp)

/-- Corollary (`257 ≤ C.size`) on concrete `secp256k1` curve membership `isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_circuit_size_ge_257 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    257 ≤ C.size :=
  le_trans (by decide : 257 ≤ 265) (secp256k1_isValidSecpX_circuit_size_ge_265 C hcomp)

/-- Corollary (`256 ≤ C.size`) on concrete `secp256k1` curve membership `isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_circuit_size_ge_256 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    256 ≤ C.size :=
  le_trans (by decide : 256 ≤ 265) (secp256k1_isValidSecpX_circuit_size_ge_265 C hcomp)

/-- **Combined Unconditional Depth + Size + Gate-Type Floor on Concrete `secp256k1` Curve Membership:**
Simultaneously certifies `9 ≤ C.outputDepths 0`, `9 ≤ C.depth`, `257 ≤ binaryGateCount C`,
`8 ≤ notGateCount C`, and `265 ≤ C.size` on every unrestricted `Cslib` `BoolCircuit 256 1`
deciding `isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_circuit_depth_and_size_floor (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    9 ≤ C.outputDepths 0 ∧ 9 ≤ C.depth ∧ 257 ≤ binaryGateCount C ∧
    8 ≤ notGateCount C ∧ 265 ≤ C.size :=
  ⟨(secp256k1_isValidSecpX_circuit_depth_ge_9 C hcomp).1,
   (secp256k1_isValidSecpX_circuit_depth_ge_9 C hcomp).2,
   secp256k1_isValidSecpX_binaryGateCount_ge_257 C hcomp,
   secp256k1_isValidSecpX_notGateCount_ge_8 C hcomp,
   secp256k1_isValidSecpX_circuit_size_ge_265 C hcomp⟩

end RhoFloor.ConcreteCircuitDepthPush
