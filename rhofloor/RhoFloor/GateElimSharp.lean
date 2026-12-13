module

public import RhoFloor.GateElimFloor

/-!
# Sharp De Morgan Gate Elimination (`3(n-1)` Binary, `4(n-1)` Total) & Concrete `secp256k1` Depth `≥ 3`

This module sharpens the unconditional De Morgan circuit lower bounds of `RhoFloor.GateElimFloor`
and `RhoFloor.CircuitFloor2` to their exact classical ceilings over `Cslib.Circuits.Circuit
Boolean.signature` (`{AND, OR, NOT}`):

1. **Part 1 — Sharp Schnorr `3 * (n - 1)` Binary-Gate Lower Bound (`schnorr_parity_binary_gates_ge`):**
   * Defines `binaryGateCount C` counting only binary `.and` and `.or` gates in `C.program`
     (unary `.not` and `.const` gates cost `0`), with `binaryGateCount_le_size`.
   * Proves unconditionally for every `n : ℕ`, `b : Bool`, and `C : BoolCircuit n 1` computing
     `x ↦ xor b (parityFn n x)` that **`3 * (n - 1) ≤ binaryGateCount C`**.
2. **Part 2 — Exact Red'kin (1973) `4 * (n - 1)` Total-Gate Lower Bound & Tight Upper Bound:**
   * Constructs `parityDeMorganCircuit n : BoolCircuit n 1` via `x ⊕ y = (x ∨ y) ∧ ¬(x ∧ y)`,
     proving `parityDeMorganCircuit_eval`, `parityDeMorganCircuit_size` (`= 4 * (n - 1)` for
     `n ≥ 1`), and `parityDeMorganCircuit_binaryGateCount` (`= 3 * (n - 1)`).
   * Proves Red'kin's matching exact lower bound `redkin_parity_size_ge`: every `BoolCircuit n 1`
     computing `xor b (parityFn n x)` satisfies **`4 * (n - 1) ≤ C.size`**.
3. **Part 3 — Sharp Pullback onto `m`-Point `secp256k1` Summation:**
   * Lifts `GateElimFloor`'s `3 * (m - 1)` bound to **`3 * (m - 1) ≤ binaryGateCount C`**
     (`secp256k1_iterAdd_binary_gates_ge`) and **`4 * (m - 1) ≤ C.size`**
     (`secp256k1_iterAdd_size_ge_sharp`).
4. **Part 4 — Unconditional `3 ≤ C.depth` Breakthrough on Concrete `secp256k1` `BoolCircuit 513 256`:**
   * Pushes `CircuitFloor2`'s `2 ≤ C.depth` unconditionally to **`3 ≤ C.outputDepths 0`** and
     **`3 ≤ C.depth`** (`secp256k1_exact_output0_depth_ge_three`, `secp256k1_exact_depth_ge_three`)
     for every exact `secp256k1` solver `SolvesSecpExact C`.
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.GateElimSharp

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge
open RhoFloor.CircuitFloor2
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.GateElimFloor

/-! ## 1. `binaryGateCount` & Binary-Gate-Aware `Program` Manipulation Primitives -/

/-- Returns `true` iff a `Boolean.Op` is a binary gate (`.and` or `.or`). -/
def isBinaryOp : Boolean.Op → Bool
  | .and => true
  | .or => true
  | .const _ => false
  | .not => false

/-- The `Finset` of binary (`.and` / `.or`) gate indices in a Boolean `Program`. -/
def programBinaryGates {m g : ℕ} (P : Program Boolean.signature m g) : Finset (Fin g) :=
  Finset.univ.filter fun u => isBinaryOp (P.lines u).op = true

/-- Number of binary (`.and` / `.or`) gates in a Boolean `Program`. -/
def programBinaryGateCount {m g : ℕ} (P : Program Boolean.signature m g) : ℕ :=
  (programBinaryGates P).card

/-- Number of binary (`.and` / `.or`) gates in a `BoolCircuit m n` (unary `.not` and `.const`
gates cost `0`). -/
def binaryGateCount {m n : ℕ} (C : BoolCircuit m n) : ℕ :=
  programBinaryGateCount C.program

/-- The number of binary gates in a circuit never exceeds its total gate count. -/
theorem binaryGateCount_le_size {m n : ℕ} (C : BoolCircuit m n) :
    binaryGateCount C ≤ C.size := by
  unfold binaryGateCount programBinaryGateCount programBinaryGates
  calc (Finset.univ.filter fun u : Fin C.size => isBinaryOp (C.program.lines u).op = true).card
      ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_filter_le _ _
    _ = C.size := by simp

theorem programBinaryGateCount_empty {m : ℕ} :
    programBinaryGateCount (Program.empty : Program Boolean.signature m 0) = 0 := by
  simp [programBinaryGateCount, programBinaryGates]

private theorem programBinaryGates_gate {m g : ℕ}
    (p : Program Boolean.signature m g) (line : Line Boolean.signature m g) :
    programBinaryGates (p.gate line) =
      if isBinaryOp line.op = true then
        insert (Fin.last g) ((programBinaryGates p).map Fin.castSuccEmb)
      else
        (programBinaryGates p).map Fin.castSuccEmb := by
  ext u
  cases u using Fin.lastCases with
  | last =>
      cases hbin : isBinaryOp line.op
      · simp only [programBinaryGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_last, Line.mapWires_op, hbin, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map, false_iff, not_exists, not_and]
        intro v _ hv
        exact Fin.castSucc_ne_last v hv
      · simp [programBinaryGates, hbin]
  | cast u' =>
      cases hbin : isBinaryOp line.op
      · simp only [programBinaryGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_castSucc, Line.mapWires_op, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map]
        constructor
        · intro hu
          exact ⟨u', hu, rfl⟩
        · rintro ⟨v, hv, hveq⟩
          have : v = u' := Fin.castSucc_injective g hveq
          rwa [← this]
      · simp only [programBinaryGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_castSucc, Line.mapWires_op, ↓reduceIte, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hu
          right
          exact ⟨u', hu, rfl⟩
        · rintro (hlast | ⟨v, hv, hveq⟩)
          · exact absurd hlast (Fin.castSucc_ne_last u')
          · have : v = u' := Fin.castSucc_injective g hveq
            rwa [← this]

theorem programBinaryGateCount_gate {m g : ℕ}
    (p : Program Boolean.signature m g) (line : Line Boolean.signature m g) :
    programBinaryGateCount (p.gate line) =
      programBinaryGateCount p + if isBinaryOp line.op = true then 1 else 0 := by
  unfold programBinaryGateCount
  rw [programBinaryGates_gate]
  cases hbin : isBinaryOp line.op
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_map, add_zero]
  · simp only [↓reduceIte]
    have hnot : Fin.last g ∉ (programBinaryGates p).map Fin.castSuccEmb := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
      exact Fin.castSucc_ne_last v hv
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

private theorem simplifyLine_keep_op {m g m' k : ℕ}
    (env : Wire m g → SymWire m' k) (line : Line Boolean.signature m g)
    (line' : Line Boolean.signature m' k)
    (h : simplifyLine env line = .keep line') :
    line'.op = line.op := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b => simp [simplifyLine] at h
  | not =>
      simp only [simplifyLine] at h
      cases h0 : env (wires 0) with
      | inl _ => simp [h0] at h
      | inr _ =>
          simp only [h0, SimplifyLineResult.keep.injEq] at h
          rw [← h]
  | and =>
      simp only [simplifyLine] at h
      cases h0 : env (wires 0) with
      | inl b0 =>
          cases b0
          · simp [h0] at h
          · cases h1 : env (wires 1) with
            | inl b1 => cases b1 <;> simp [h0, h1] at h
            | inr _ => simp [h0, h1] at h
      | inr w0 =>
          cases h1 : env (wires 1) with
          | inl b1 => cases b1 <;> simp [h0, h1] at h
          | inr w1 =>
              by_cases hw : w0 = w1
              · simp [h0, h1, hw] at h
              · simp only [h0, h1, hw, ↓reduceIte, SimplifyLineResult.keep.injEq] at h
                rw [← h]
  | or =>
      simp only [simplifyLine] at h
      cases h0 : env (wires 0) with
      | inl b0 =>
          cases b0
          · cases h1 : env (wires 1) with
            | inl b1 => cases b1 <;> simp [h0, h1] at h
            | inr _ => simp [h0, h1] at h
          · simp [h0] at h
      | inr w0 =>
          cases h1 : env (wires 1) with
          | inl b1 => cases b1 <;> simp [h0, h1] at h
          | inr w1 =>
              by_cases hw : w0 = w1
              · simp [h0, h1, hw] at h
              · simp only [h0, h1, hw, ↓reduceIte, SimplifyLineResult.keep.injEq] at h
                rw [← h]

private theorem simplifyProgramFrom_gate' {m m' k₀ g : ℕ}
    (base : Program Boolean.signature m' k₀) (inSym : Fin m → SymWire m' k₀)
    (p : Program Boolean.signature m g) (line : Line Boolean.signature m g) :
    simplifyProgramFrom base inSym (p.gate line) =
      let prev := simplifyProgramFrom base inSym p
      match simplifyLine prev.env line with
      | .elim val =>
          { size := prev.size
            program := prev.program
            env := Wire.lastCases val prev.env
            eliminated := insert (Fin.last g) (prev.eliminated.map Fin.castSuccEmb) }
      | .keep line' =>
          { size := prev.size + 1
            program := prev.program.gate line'
            env := Wire.lastCases (.inr (.gate (Fin.last prev.size)))
              (fun w => Sum.map id Wire.castSucc (prev.env w))
            eliminated := prev.eliminated.map Fin.castSuccEmb } := rfl

/-- Exact binary-gate conservation for `simplifyProgramFrom`:
`programBinaryGateCount S.program + (programBinaryGates p ∩ S.eliminated).card =
  programBinaryGateCount base + programBinaryGateCount p`. -/
theorem simplifyProgramFrom_binaryGateCount_add_eliminated {m m' k₀ g : ℕ}
    (base : Program Boolean.signature m' k₀) (inSym : Fin m → SymWire m' k₀)
    (p : Program Boolean.signature m g) :
    programBinaryGateCount (simplifyProgramFrom base inSym p).program +
      (programBinaryGates p ∩ (simplifyProgramFrom base inSym p).eliminated).card =
      programBinaryGateCount base + programBinaryGateCount p := by
  induction p with
  | empty =>
      simp only [simplifyProgramFrom, programBinaryGateCount_empty, Finset.inter_empty,
        Finset.card_empty, add_zero]
  | @gate g p line ih =>
      rw [simplifyProgramFrom_gate']
      dsimp only
      set prev := simplifyProgramFrom base inSym p
      have hlast_not : ∀ S : Finset (Fin g), Fin.last g ∉ S.map Fin.castSuccEmb := by
        intro S hmem
        rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
        exact Fin.castSucc_ne_last v hv
      have hmap_inter : (programBinaryGates p).map Fin.castSuccEmb ∩
          prev.eliminated.map Fin.castSuccEmb =
          (programBinaryGates p ∩ prev.eliminated).map Fin.castSuccEmb := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          have : b = a := Fin.castSucc_injective g hba
          subst this
          exact ⟨b, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [programBinaryGateCount_gate, programBinaryGates_gate]
      cases h : simplifyLine prev.env line with
      | elim val =>
          dsimp only
          cases hbin : isBinaryOp line.op
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hinter : (programBinaryGates p).map Fin.castSuccEmb ∩
                insert (Fin.last g) (prev.eliminated.map Fin.castSuccEmb) =
                (programBinaryGates p ∩ prev.eliminated).map Fin.castSuccEmb := by
              rw [Finset.inter_insert_of_notMem (hlast_not _), hmap_inter]
            rw [hinter, Finset.card_map]
            omega
          · simp only [↓reduceIte]
            have hinter : insert (Fin.last g) ((programBinaryGates p).map Fin.castSuccEmb) ∩
                insert (Fin.last g) (prev.eliminated.map Fin.castSuccEmb) =
                insert (Fin.last g) ((programBinaryGates p ∩ prev.eliminated).map Fin.castSuccEmb) := by
              ext u
              simp only [Finset.mem_inter, Finset.mem_insert]
              by_cases hu : u = Fin.last g
              · subst hu; simp
              · simp [hu, ← hmap_inter]
            rw [hinter, Finset.card_insert_of_notMem (hlast_not _), Finset.card_map]
            omega
      | keep line' =>
          dsimp only
          have hop' : line'.op = line.op := simplifyLine_keep_op prev.env line line' h
          rw [programBinaryGateCount_gate, hop']
          cases hbin : isBinaryOp line.op
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hmap_inter, Finset.card_map]
            omega
          · simp only [↓reduceIte]
            have hinter : insert (Fin.last g) ((programBinaryGates p).map Fin.castSuccEmb) ∩
                prev.eliminated.map Fin.castSuccEmb =
                (programBinaryGates p ∩ prev.eliminated).map Fin.castSuccEmb := by
              rw [Finset.insert_inter_of_notMem (hlast_not _), hmap_inter]
            rw [hinter, Finset.card_map]
            omega

/-- Exact binary-gate conservation for `simplifyProgram`. -/
theorem simplifyProgram_binaryGateCount_add_eliminated {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g) :
    programBinaryGateCount (simplifyProgram inMap p).program +
      (programBinaryGates p ∩ (simplifyProgram inMap p).eliminated).card =
      programBinaryGateCount p := by
  simpa [simplifyProgram, programBinaryGateCount_empty] using
    simplifyProgramFrom_binaryGateCount_add_eliminated Program.empty
      (fun i => Sum.map id Wire.input (inMap i)) p

/-- Exact binary-gate conservation for `boolCircuit_substPosConst`. -/
theorem binaryGateCount_boolCircuit_substPosConst {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) :
    binaryGateCount (boolCircuit_substPosConst C inMap) +
      (programBinaryGates C.program ∩ (simplifyProgram inMap C.program).eliminated).card =
      binaryGateCount C := by
  unfold boolCircuit_substPosConst binaryGateCount
  dsimp only
  cases (simplifyProgram inMap C.program).env (C.outputs 0) with
  | inr w =>
      exact simplifyProgram_binaryGateCount_add_eliminated inMap C.program
  | inl b =>
      dsimp only
      rw [programBinaryGateCount_gate]
      simp only [isBinaryOp, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact simplifyProgram_binaryGateCount_add_eliminated inMap C.program

/-- Exact binary-gate conservation for `boolCircuit_restrict`. -/
theorem binaryGateCount_boolCircuit_restrict {n : ℕ} (C : BoolCircuit (n + 1) 1)
    (i : Fin (n + 1)) (b : Bool) :
    binaryGateCount (boolCircuit_restrict C i b) +
      (programBinaryGates C.program ∩ (simplifyProgram (restrictInMap i b) C.program).eliminated).card =
      binaryGateCount C :=
  binaryGateCount_boolCircuit_substPosConst C (restrictInMap i b)

private theorem programBinaryGateCount_negPrefixAux (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), programBinaryGateCount (negPrefixAux m k hk) = 0
  | 0, _ => programBinaryGateCount_empty
  | k + 1, hk => by
      simp only [negPrefixAux, programBinaryGateCount_gate, isBinaryOp, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      exact programBinaryGateCount_negPrefixAux m k (by omega)

/-- General depth-0 input substitution `boolCircuit_substInput` never increases `binaryGateCount`
(even when `.neg` literals are present, since `negPrefixAux` uses only unary `.not` gates). -/
theorem binaryGateCount_boolCircuit_substInput_le {N m : ℕ} (C : BoolCircuit N 1)
    (σ : Fin N → AC0ECBridge.InputLit m) :
    binaryGateCount (boolCircuit_substInput C σ) ≤ binaryGateCount C := by
  unfold boolCircuit_substInput
  split_ifs with hno
  · let inMap : Fin N → Bool ⊕ Fin m := fun j =>
      match σ j with | .const b => .inl b | .pos i => .inr i | .neg _ => .inl false
    have h := binaryGateCount_boolCircuit_substPosConst C inMap
    change binaryGateCount (boolCircuit_substPosConst C inMap) ≤ binaryGateCount C
    omega
  · dsimp only [binaryGateCount]
    have hacc := simplifyProgramFrom_binaryGateCount_add_eliminated
      (negPrefixAux m m (le_refl m))
      (fun j => match σ j with
        | .const b => .inl b
        | .pos i => .inr (.input i)
        | .neg i => .inr (.gate i))
      C.program
    have hbase0 : programBinaryGateCount (negPrefixAux m m (le_refl m)) = 0 :=
      programBinaryGateCount_negPrefixAux m m (le_refl m)
    have hle : programBinaryGateCount (simplifyProgramFrom (negPrefixAux m m (le_refl m))
        (fun j => match σ j with
          | .const b => .inl b
          | .pos i => .inr (.input i)
          | .neg i => .inr (.gate i))
        C.program).program ≤ programBinaryGateCount C.program := by
      omega
    split
    · exact hle
    · dsimp only
      rw [programBinaryGateCount_gate]
      simp only [isBinaryOp, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hle

/-! ### Additional `simplifyProgram` & `Program` Rewrite Primitives -/

private theorem wire_lastCases_castSucc' {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α)
    (w : Wire m g) : Wire.lastCases last f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

private theorem wire_lastCases_gate_last' {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α) :
    Wire.lastCases last f (.gate (Fin.last g)) = last := by
  simp [Wire.lastCases]

private theorem sum_map_castSucc_eq_inl_iff' {m' k : ℕ} (s : SymWire m' k) (b : Bool) :
    Sum.map id Wire.castSucc s = .inl b ↔ s = .inl b := by
  cases s <;> simp

private theorem simplifyProgram_env_castSucc_eq_inl_iff' {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (w : Wire m g) (b : Bool) :
    (simplifyProgram inMap (p.gate line)).env w.castSucc = .inl b ↔
      (simplifyProgram inMap p).env w = .inl b := by
  unfold simplifyProgram
  rw [simplifyProgramFrom_gate']
  dsimp only
  cases simplifyLine (simplifyProgramFrom Program.empty
      (fun i => Sum.map id Wire.input (inMap i)) p).env line with
  | elim val =>
      dsimp only
      rw [wire_lastCases_castSucc']
  | keep line' =>
      dsimp only
      rw [wire_lastCases_castSucc', sum_map_castSucc_eq_inl_iff']

/-- Any non-eliminated gate `u` in `simplifyProgram` is mapped to `.inr (.gate u')` for some
gate `u'` in the simplified program. -/
theorem simplifyProgram_env_gate_of_not_eliminated {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g) (u : Fin g)
    (hnot : u ∉ (simplifyProgram inMap p).eliminated) :
    ∃ u' : Fin (simplifyProgram inMap p).size,
      (simplifyProgram inMap p).env (.gate u) = .inr (.gate u') := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      unfold simplifyProgram at hnot ⊢
      rw [simplifyProgramFrom_gate'] at hnot ⊢
      dsimp only at hnot ⊢
      set prev := simplifyProgramFrom Program.empty (fun i => Sum.map id Wire.input (inMap i)) p
      cases h : simplifyLine prev.env line with
      | elim val =>
          rw [h] at hnot
          dsimp only at hnot ⊢
          cases u using Fin.lastCases with
          | last =>
              exact absurd (Finset.mem_insert_self _ _) hnot
          | cast u' =>
              have hu' : u' ∉ prev.eliminated := by
                intro hmem
                exact hnot (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', hmem, rfl⟩))
              obtain ⟨v', hv'⟩ := ih u' hu'
              exact ⟨v', (wire_lastCases_castSucc' val prev.env (Wire.gate u')).trans hv'⟩
      | keep line' =>
          rw [h] at hnot
          dsimp only at hnot ⊢
          cases u using Fin.lastCases with
          | last =>
              refine ⟨Fin.last prev.size, ?_⟩
              exact wire_lastCases_gate_last' _ _
          | cast u' =>
              have hu' : u' ∉ prev.eliminated := by
                intro hmem
                exact hnot (Finset.mem_map.mpr ⟨u', hmem, rfl⟩)
              obtain ⟨v', hv'⟩ := ih u' hu'
              change prev.env (.gate u') = .inr (.gate v') at hv'
              refine ⟨v'.castSucc, ?_⟩
              exact (wire_lastCases_castSucc' (.inr (.gate (Fin.last prev.size)))
                (fun w => Sum.map id Wire.castSucc (prev.env w)) (Wire.gate u')).trans
                (by rw [hv'])

/-- If both inputs of a binary gate `u` simplify to the same constant `c`, then `u` is eliminated
and mapped to `.inl c`. -/
theorem simplifyProgram_bin_both_const {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g) (c : Bool)
    (hbin : (p.lines u).op = .and ∨ (p.lines u).op = .or)
    (hargs : ∀ idx : Fin (Boolean.signature.Arity (p.lines u).op),
      (simplifyProgram inMap p).env ((p.lines u).wires idx) = .inl c) :
    u ∈ (simplifyProgram inMap p).eliminated ∧
      (simplifyProgram inMap p).env (.gate u) = .inl c := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.lines_gate_last, Line.mapWires_op] at hbin
          have hargs' : ∀ idx : Fin (Boolean.signature.Arity line.op),
              (simplifyProgram inMap p).env (line.wires idx) = .inl c := by
            intro idx
            have h0 : ∀ idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines (Fin.last g)).wires idx') = .inl c := hargs
            rw [Program.lines_gate_last] at h0
            have h1 := h0 idx
            exact (simplifyProgram_env_castSucc_eq_inl_iff' inMap p line (line.wires idx) c).mp h1
          rcases line with ⟨op, wires⟩
          dsimp only at hbin hargs'
          have hline_res : simplifyLine (simplifyProgram inMap p).env ⟨op, wires⟩ = .elim (.inl c) := by
            rcases hbin with rfl | rfl
            · have h0 := hargs' 0
              have h1 := hargs' 1
              cases c <;> simp [simplifyLine, h0, h1]
            · have h0 := hargs' 0
              have h1 := hargs' 1
              cases c <;> simp [simplifyLine, h0, h1]
          unfold simplifyProgram at hline_res ⊢
          rw [simplifyProgramFrom_gate']
          dsimp only
          rw [hline_res]
          exact ⟨Finset.mem_insert_self _ _, wire_lastCases_gate_last' _ _⟩
      | cast u' =>
          rw [Program.lines_gate_castSucc, Line.mapWires_op] at hbin
          have hargs' : ∀ idx : Fin (Boolean.signature.Arity (p.lines u').op),
              (simplifyProgram inMap p).env ((p.lines u').wires idx) = .inl c := by
            intro idx
            have h0 : ∀ idx' : Fin (Boolean.signature.Arity ((p.gate line).lines u'.castSucc).op),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines u'.castSucc).wires idx') = .inl c := hargs
            rw [Program.lines_gate_castSucc] at h0
            have h1 := h0 idx
            exact (simplifyProgram_env_castSucc_eq_inl_iff' inMap p line ((p.lines u').wires idx) c).mp h1
          obtain ⟨helim, hconst⟩ := ih u' hbin hargs'
          refine ⟨?_, (simplifyProgram_env_castSucc_eq_inl_iff' inMap p line (.gate u') c).mpr hconst⟩
          unfold simplifyProgram at helim ⊢
          rw [simplifyProgramFrom_gate']
          dsimp only
          cases simplifyLine (simplifyProgramFrom Program.empty
              (fun i => Sum.map id Wire.input (inMap i)) p).env line with
          | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', helim, rfl⟩)
          | keep _ => exact Finset.mem_map.mpr ⟨u', helim, rfl⟩

/-- Binary-gate-aware version of `exists_deleteGate_of_equiv`. -/
theorem exists_deleteGate_of_equiv_bin {m g : ℕ}
    (p : Program Boolean.signature m g)
    (u : Fin g) (w_rep : Wire m g) (hlt : wireLt w_rep u)
    (heq : ∀ x, p.trace Boolean.interpretation x w_rep = p.trace Boolean.interpretation x (.gate u)) :
    ∃ (k : ℕ) (_ : k + 1 = g) (q : Program Boolean.signature m k) (ρ : Wire.Renaming m g k),
      (∀ x w, q.trace Boolean.interpretation x (ρ w) = p.trace Boolean.interpretation x w) ∧
      programBinaryGateCount q + (if isBinaryOp (p.lines u).op = true then 1 else 0) =
        programBinaryGateCount p := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          have hw_cast : ∃ w₀ : Wire m g, w_rep = w₀.castSucc := by
            cases w_rep with
            | input a => exact ⟨.input a, rfl⟩
            | gate v =>
                have hvlt : v.val < g := hlt
                exact ⟨.gate ⟨v.val, hvlt⟩, rfl⟩
          rcases hw_cast with ⟨w₀, rfl⟩
          refine ⟨g, rfl, p, Wire.Renaming.id.skipLast w₀, fun x w => ?_, ?_⟩
          · refine Wire.lastCases ?_ (fun w' => ?_) w
            · simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]
              have h1 := heq x
              rw [Program.trace_gate_castSucc] at h1
              exact h1
            · simp only [Wire.Renaming.skipLast_castSucc, Wire.Renaming.id_apply,
                Program.trace_gate_castSucc]
          · rw [programBinaryGateCount_gate, Program.lines_gate_last, Line.mapWires_op]
      | cast u' =>
          have hw_cast : ∃ w₀ : Wire m g, w_rep = w₀.castSucc ∧ wireLt w₀ u' := by
            cases w_rep with
            | input a => exact ⟨.input a, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < u'.val := hlt
                have hvg : v.val < g := lt_trans hvlt u'.isLt
                exact ⟨.gate ⟨v.val, hvg⟩, rfl, hvlt⟩
          rcases hw_cast with ⟨w₀, rfl, hlt₀⟩
          have heq₀ : ∀ x, p.trace Boolean.interpretation x w₀ =
              p.trace Boolean.interpretation x (.gate u') := by
            intro x
            have h1 := heq x
            change (p.gate line).trace Boolean.interpretation x w₀.castSucc =
              (p.gate line).trace Boolean.interpretation x (Wire.gate u').castSucc at h1
            rwa [Program.trace_gate_castSucc, Program.trace_gate_castSucc] at h1
          obtain ⟨k, hk, q, ρ, hρ, hbin⟩ := ih u' w₀ hlt₀ heq₀
          refine ⟨k + 1, by omega, q.gate (line.mapWires ρ), ρ.appendLast, fun x w => ?_, ?_⟩
          · refine Wire.lastCases ?_ (fun w' => ?_) w
            · simp only [Wire.Renaming.apply_gate, Wire.Renaming.appendLast_gates_last,
                Program.trace_gateWire, Program.gateFunction_gate_last]
              exact line.eval_mapWires ρ Boolean.interpretation x x
                (p.eval Boolean.interpretation x) (q.eval Boolean.interpretation x) (hρ x)
            · simp only [Wire.Renaming.appendLast_castSucc, Program.trace_gate_castSucc]
              exact hρ x w'
          · rw [programBinaryGateCount_gate, programBinaryGateCount_gate, Line.mapWires_op,
              Program.lines_gate_castSucc, Line.mapWires_op]
            omega

/-- Binary-gate-aware version of `exists_deleteDeadGate`. -/
theorem exists_deleteDeadGate_bin {m g : ℕ}
    (p : Program Boolean.signature m g)
    (u : Fin g) (hm : 0 < m)
    (hdead : ∀ (v : Fin g) (idx : Fin (Boolean.signature.Arity (p.lines v).op)),
      (p.lines v).wires idx ≠ .gate u) :
    ∃ (k : ℕ) (_ : k + 1 = g) (q : Program Boolean.signature m k) (ρ : Wire.Renaming m g k),
      (∀ x w, w ≠ .gate u →
        q.trace Boolean.interpretation x (ρ w) = p.trace Boolean.interpretation x w) ∧
      programBinaryGateCount q + (if isBinaryOp (p.lines u).op = true then 1 else 0) =
        programBinaryGateCount p := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          refine ⟨g, rfl, p, Wire.Renaming.id.skipLast (.input ⟨0, hm⟩), fun x w => ?_, ?_⟩
          · refine Wire.lastCases ?_ (fun w' => ?_) w
            · intro hw; exact absurd rfl hw
            · intro _
              simp only [Wire.Renaming.skipLast_castSucc, Wire.Renaming.id_apply,
                Program.trace_gate_castSucc]
          · rw [programBinaryGateCount_gate, Program.lines_gate_last, Line.mapWires_op]
      | cast u' =>
          have hdead_line : ∀ idx : Fin (Boolean.signature.Arity line.op),
              line.wires idx ≠ .gate u' := by
            intro idx hEq
            have h1 := hdead (Fin.last g)
            have hcur : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                ((p.gate line).lines (Fin.last g)).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_last]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          have hdead_prev : ∀ (v : Fin g) (idx : Fin (Boolean.signature.Arity (p.lines v).op)),
              (p.lines v).wires idx ≠ .gate u' := by
            intro v idx hEq
            have h1 := hdead v.castSucc
            have hcur : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines v.castSucc).op)),
                ((p.gate line).lines v.castSucc).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_castSucc]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          obtain ⟨k, hk, q, ρ, hρ, hbin⟩ := ih u' hdead_prev
          refine ⟨k + 1, by omega, q.gate (line.mapWires ρ), ρ.appendLast, fun x w => ?_, ?_⟩
          · refine Wire.lastCases ?_ (fun w' => ?_) w
            · intro _
              simp only [Wire.Renaming.apply_gate, Wire.Renaming.appendLast_gates_last,
                Program.trace_gateWire, Program.gateFunction_gate_last]
              unfold Line.mapWires Line.eval
              congr 1
              funext idx
              exact hρ x (line.wires idx) (hdead_line idx)
            · intro hw
              simp only [Wire.Renaming.appendLast_castSucc, Program.trace_gate_castSucc]
              have hw' : w' ≠ .gate u' := by
                intro hEq; apply hw; rw [hEq]; rfl
              exact hρ x w' hw'
          · rw [programBinaryGateCount_gate, programBinaryGateCount_gate, Line.mapWires_op,
              Program.lines_gate_castSucc, Line.mapWires_op]
            omega

theorem replaceLineWithConst_binaryGateCount_le {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool),
      programBinaryGateCount (replaceLineWithConst p u b) ≤ programBinaryGateCount p
  | 0, .empty, u, _ => Fin.elim0 u
  | _ + 1, .gate p line, u, b => by
      cases u using Fin.lastCases with
      | last =>
          simp only [replaceLineWithConst, Fin.lastCases_last, programBinaryGateCount_gate,
            isBinaryOp, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
      | cast u' =>
          simp only [replaceLineWithConst, Fin.lastCases_castSucc, programBinaryGateCount_gate]
          have ih := replaceLineWithConst_binaryGateCount_le p u' b
          omega

theorem replaceLineWithConst_lines_ne {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u v : Fin g) (b : Bool),
      v ≠ u → (replaceLineWithConst p u b).lines v = p.lines v
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | _ + 1, .gate p line, u, v, b, hne => by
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
              have hne' : v' ≠ u' := fun h => hne (congrArg Fin.castSucc h)
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.lines_gate_castSucc]
              rw [replaceLineWithConst_lines_ne p u' v' b hne']

/-- Replacing a dead gate `u` by `.const b` preserves the evaluation of every wire other than
`.gate u`. -/
theorem replaceDeadLineWithConst_trace {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool)
      (_ : ∀ (v : Fin g) (idx : Fin (Boolean.signature.Arity (p.lines v).op)),
        (p.lines v).wires idx ≠ .gate u)
      (x : Fin m → Bool) (w : Wire m g),
      w ≠ .gate u →
      (replaceLineWithConst p u b).trace Boolean.interpretation x w =
        p.trace Boolean.interpretation x w
  | 0, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate p line, u, b, hdead, x, w => by
      cases u using Fin.lastCases with
      | last =>
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · intro hw; exact absurd rfl hw
          · intro _; simp [replaceLineWithConst]
      | cast u' =>
          have hdead_line : ∀ idx : Fin (Boolean.signature.Arity line.op),
              line.wires idx ≠ .gate u' := by
            intro idx hEq
            have h1 := hdead (Fin.last g)
            have hcur : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                ((p.gate line).lines (Fin.last g)).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_last]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          have hdead_prev : ∀ (v : Fin g) (idx : Fin (Boolean.signature.Arity (p.lines v).op)),
              (p.lines v).wires idx ≠ .gate u' := by
            intro v idx hEq
            have h1 := hdead v.castSucc
            have hcur : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines v.castSucc).op)),
                ((p.gate line).lines v.castSucc).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_castSucc]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · intro _
            simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.trace_gateWire,
              Program.gateFunction_gate_last]
            unfold Line.eval
            congr 1
            funext idx
            exact replaceDeadLineWithConst_trace p u' b hdead_prev x (line.wires idx) (hdead_line idx)
          · intro hw
            have hw' : w' ≠ .gate u' := by
              intro hEq; apply hw; rw [hEq]; rfl
            simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.trace_gate_castSucc]
            exact replaceDeadLineWithConst_trace p u' b hdead_prev x w' hw'

/-- Replace gate `u` in-place with an equivalent line using only strictly earlier wires. -/
theorem exists_replaceLine_of_equiv {m g : ℕ}
    (p : Program Boolean.signature m g)
    (u : Fin g) (op' : Boolean.Op) (wires' : Fin (Boolean.signature.Arity op') → Wire m g)
    (hlt : ∀ idx, wireLt (wires' idx) u)
    (heq : ∀ x, Line.eval ⟨op', wires'⟩ Boolean.interpretation x (p.eval Boolean.interpretation x) =
      p.eval Boolean.interpretation x u) :
    ∃ q : Program Boolean.signature m g,
      (∀ x, q.eval Boolean.interpretation x = p.eval Boolean.interpretation x) ∧
      q.lines u = ⟨op', wires'⟩ ∧
      (∀ v : Fin g, v ≠ u → q.lines v = p.lines v) := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          have hw_cast : ∀ idx, ∃ w₀ : Wire m g, wires' idx = w₀.castSucc := by
            intro idx
            cases hw : wires' idx with
            | input a => exact ⟨.input a, rfl⟩
            | gate v =>
                have hvlt : v.val < g := by
                  have h := hlt idx
                  rw [hw] at h
                  exact h
                exact ⟨.gate ⟨v.val, hvlt⟩, rfl⟩
          choose w₀ hw₀ using hw_cast
          refine ⟨p.gate ⟨op', w₀⟩, fun x => ?_, ?_, fun v hv => ?_⟩
          · funext v
            cases v using Fin.lastCases with
            | last =>
                simp only [Program.eval_gate_last]
                have h1 := heq x
                rw [Program.eval_gate_last] at h1
                rw [← h1]
                unfold Line.eval
                congr 1
                funext idx
                simp only [Function.comp_apply, hw₀ idx]
                cases w₀ idx with
                | input a => rfl
                | gate w => simp [Wire.castSucc, Program.eval_gate_castSucc]
            | cast v' =>
                simp only [Program.eval_gate_castSucc]
          · rw [Program.lines_gate_last]
            unfold Line.mapWires
            congr 1
            funext idx
            exact (hw₀ idx).symm
          · cases v using Fin.lastCases with
            | last => exact absurd rfl hv
            | cast v' => simp
      | cast u' =>
          have hw_cast : ∀ idx, ∃ w₀ : Wire m g, wires' idx = w₀.castSucc ∧ wireLt w₀ u' := by
            intro idx
            cases hw : wires' idx with
            | input a => exact ⟨.input a, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < u'.val := by
                  have h := hlt idx
                  rw [hw] at h
                  exact h
                have hvg : v.val < g := lt_trans hvlt u'.isLt
                exact ⟨.gate ⟨v.val, hvg⟩, rfl, hvlt⟩
          choose w₀ hw₀ hlt₀ using hw_cast
          have heq₀ : ∀ x, Line.eval ⟨op', w₀⟩ Boolean.interpretation x
              (p.eval Boolean.interpretation x) = p.eval Boolean.interpretation x u' := by
            intro x
            have h1 := heq x
            rw [Program.eval_gate_castSucc] at h1
            rw [← h1]
            unfold Line.eval
            congr 1
            funext idx
            simp only [Function.comp_apply, hw₀ idx]
            cases w₀ idx with
            | input a => rfl
            | gate w => simp [Wire.castSucc, Program.eval_gate_castSucc]
          obtain ⟨q₀, hq₀_eval, hq₀_u, hq₀_ne⟩ := ih u' w₀ hlt₀ heq₀
          refine ⟨q₀.gate line, fun x => ?_, ?_, fun v hv => ?_⟩
          · funext v
            cases v using Fin.lastCases with
            | last =>
                simp only [Program.eval_gate_last, hq₀_eval x]
            | cast v' =>
                simp only [Program.eval_gate_castSucc, hq₀_eval x]
          · rw [Program.lines_gate_castSucc, hq₀_u]
            unfold Line.mapWires
            congr 1
            funext idx
            exact (hw₀ idx).symm
          · cases v using Fin.lastCases with
            | last => simp
            | cast v' =>
                have hne' : v' ≠ u' := fun h => hv (congrArg Fin.castSucc h)
                rw [Program.lines_gate_castSucc, Program.lines_gate_castSucc, hq₀_ne v' hne']

/-- Wire renaming that shifts all gate indices up by `+1` (`u ↦ u.succ`), preserving inputs. -/
def renShiftSucc (m g : ℕ) : Wire.Renaming m g (g + 1) where
  gates := fun u => .gate u.succ

/-- Prepend a single `NOT(.input j)` gate at index `0` of a Boolean program, shifting all
existing gate indices by `+1` and preserving `binaryGateCount`. -/
def prependNotInput {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ}, Program Boolean.signature m g → Program Boolean.signature m (g + 1)
  | 0, .empty => Program.empty.gate ⟨.not, fun _ => .input j⟩
  | g + 1, .gate p line => (prependNotInput j p).gate (line.mapWires (renShiftSucc m g))

private theorem renShiftSucc_castSucc {m g : ℕ} (w : Wire m g) :
    renShiftSucc m (g + 1) w.castSucc = (renShiftSucc m g w).castSucc := by
  cases w <;> rfl

theorem prependNotInput_binaryGateCount {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature m g),
      programBinaryGateCount (prependNotInput j p) = programBinaryGateCount p
  | 0, .empty => by
      simp [prependNotInput, programBinaryGateCount_gate, programBinaryGateCount_empty, isBinaryOp]
  | g + 1, .gate p line => by
      simp only [prependNotInput, programBinaryGateCount_gate, Line.mapWires_op,
        prependNotInput_binaryGateCount j p]
      rfl

theorem prependNotInput_eval_zero {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (x : Fin m → Bool),
      (prependNotInput j p).eval Boolean.interpretation x 0 = !(x j)
  | 0, .empty, x => by
      change (Program.empty.gate ⟨Boolean.Op.not, fun _ => .input j⟩).eval
        Boolean.interpretation x (Fin.last 0) = _
      rw [Program.eval_gate_last]
      rfl
  | g + 1, .gate p line, x => by
      have h0 : (0 : Fin (g + 2)) = (0 : Fin (g + 1)).castSucc := rfl
      rw [h0]
      simp only [prependNotInput, Program.eval_gate_castSucc]
      exact prependNotInput_eval_zero j p x

theorem prependNotInput_eval_succ {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (x : Fin m → Bool) (u : Fin g),
      (prependNotInput j p).eval Boolean.interpretation x u.succ =
        p.eval Boolean.interpretation x u
  | 0, .empty, _, u => Fin.elim0 u
  | g + 1, .gate p line, x, u => by
      cases u using Fin.lastCases with
      | last =>
          have hlast : (Fin.last g).succ = Fin.last (g + 1) := rfl
          rw [hlast]
          simp only [prependNotInput, Program.eval_gate_last]
          refine line.eval_mapWires (renShiftSucc m g) Boolean.interpretation x x
            (p.eval Boolean.interpretation x)
            ((prependNotInput j p).eval Boolean.interpretation x) ?_
          intro w
          cases w with
          | input a => rfl
          | gate v => exact prependNotInput_eval_succ j p x v
      | cast u' =>
          have hcast : u'.castSucc.succ = u'.succ.castSucc := rfl
          rw [hcast]
          simp only [prependNotInput, Program.eval_gate_castSucc]
          exact prependNotInput_eval_succ j p x u'

theorem prependNotInput_trace {m g : ℕ} (j : Fin m) (p : Program Boolean.signature m g)
    (x : Fin m → Bool) (w : Wire m g) :
    (prependNotInput j p).trace Boolean.interpretation x (renShiftSucc m g w) =
      p.trace Boolean.interpretation x w := by
  cases w with
  | input a => rfl
  | gate u => exact prependNotInput_eval_succ j p x u

theorem prependNotInput_lines_zero {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature m g),
      (prependNotInput j p).lines 0 = ⟨.not, fun _ => .input j⟩
  | 0, .empty => by
      change (Program.empty.gate (⟨Boolean.Op.not, fun _ => .input j⟩ : Line Boolean.signature m 0)).lines
        (Fin.last 0) = _
      rw [Program.lines_gate_last]
      rfl
  | g + 1, .gate p line => by
      have h0 : (0 : Fin (g + 2)) = (0 : Fin (g + 1)).castSucc := rfl
      rw [h0]
      simp only [prependNotInput, Program.lines_gate_castSucc, prependNotInput_lines_zero j p]
      rfl

theorem prependNotInput_lines_succ {m : ℕ} (j : Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g),
      (prependNotInput j p).lines u.succ = (p.lines u).mapWires (renShiftSucc m g)
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate p line, u => by
      cases u using Fin.lastCases with
      | last =>
          have hlast : (Fin.last g).succ = Fin.last (g + 1) := rfl
          rw [hlast]
          simp only [prependNotInput, Program.lines_gate_last]
          unfold Line.mapWires
          congr 1
          funext idx
          exact (renShiftSucc_castSucc (line.wires idx)).symm
      | cast u' =>
          have hcast : u'.castSucc.succ = u'.succ.castSucc := rfl
          rw [hcast]
          simp only [prependNotInput, Program.lines_gate_castSucc, prependNotInput_lines_succ j p u']
          unfold Line.mapWires
          congr 1
          funext idx
          exact (renShiftSucc_castSucc ((p.lines u').wires idx)).symm

/-! ### Local Parity & Helper Lemmas -/

private theorem line_mapWires_renShiftSucc_gate {m g : ℕ}
    (l : Line Boolean.signature m g)
    (idx : Fin (Boolean.signature.Arity (l.mapWires (renShiftSucc m g)).op))
    (u : Fin g)
    (h : (l.mapWires (renShiftSucc m g)).wires idx = .gate u.succ) :
    ∃ idx₀ : Fin (Boolean.signature.Arity l.op), l.wires idx₀ = .gate u := by
  refine ⟨idx, ?_⟩
  change renShiftSucc m g (l.wires idx) = .gate u.succ at h
  cases hw : l.wires idx with
  | input _ => rw [hw] at h; cases h
  | gate w =>
      rw [hw] at h
      have : w = u := Fin.succ_injective _ (Wire.gate.inj h)
      subst this; rfl

private theorem fin_arity_lt_two {op : Boolean.Op} (h : isBinaryOp op = true)
    (a : Fin (Boolean.signature.Arity op)) : a.val < 2 := by
  cases op <;> simp [isBinaryOp] at h
  · exact a.isLt
  · exact a.isLt

private theorem line_has_wire_transport {σ : Signature} {m g : ℕ}
    {l₁ l₂ : Line σ m g} (h : l₁ = l₂) {w : Wire m g}
    (hex : ∃ idx : Fin (σ.Arity l₁.op), l₁.wires idx = w) :
    ∃ idx : Fin (σ.Arity l₂.op), l₂.wires idx = w := by
  subst h; exact hex

private theorem program_lines_gate_lt_of_eq {σ : Signature} {m g : ℕ}
    (P : Program σ m g) (u : Fin g) {op : σ.Op} {wires : Fin (σ.Arity op) → Wire m g}
    (hl : P.lines u = ⟨op, wires⟩) (idx : Fin (σ.Arity op)) (v : Fin g)
    (hw : wires idx = Wire.gate v) :
    v.val < u.val := by
  obtain ⟨idx', hidx'⟩ := line_has_wire_transport hl.symm ⟨idx, hw⟩
  exact program_lines_gate_lt P u idx' v hidx'

private theorem wireLt_of_lines_eq {σ : Signature} {m g : ℕ}
    (P : Program σ m g) (u : Fin g) {op : σ.Op} {wires : Fin (σ.Arity op) → Wire m g}
    (hl : P.lines u = ⟨op, wires⟩) (idx : Fin (σ.Arity op)) :
    wireLt (wires idx) u := by
  obtain ⟨idx', hidx'⟩ := line_has_wire_transport hl.symm ⟨idx, rfl⟩
  dsimp only at hidx'
  rw [← hidx']
  exact wireLt_of_lines_wire P u idx'

private theorem parityFn_eq_countP_mod_two {m : ℕ} (x : Fin m → Bool) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil =>
        intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

private theorem countP_finRange_eq_card_filter {m : ℕ} (x : Fin m → Bool) :
    ((List.finRange m).countP fun i => x i) =
      (Finset.univ.filter fun i : Fin m => x i = true).card := by
  rw [List.countP_eq_length_filter]
  have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1; ext i; simp

private theorem parityFn_flip_bit {n : ℕ} (x : Fin n → Bool) (v : Fin n) :
    parityFn n (fun i => if i = v then !(x v) else x i) = !(parityFn n x) := by
  rw [parityFn_eq_countP_mod_two, parityFn_eq_countP_mod_two,
    countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  set S := Finset.univ.filter (fun i : Fin n => x i = true)
  set S' := Finset.univ.filter (fun i : Fin n => (if i = v then !(x v) else x i) = true)
  cases hv : x v
  · have hnot : v ∉ S := by simp [S, hv]
    have hS' : S' = insert v S := by
      ext i; by_cases h : i = v
      · subst h; simp [S, S', hv]
      · simp [S, S', h]
    rw [hS', Finset.card_insert_of_notMem hnot]
    rcases Nat.mod_two_eq_zero_or_one S.card with hm | hm <;> simp [hm, Nat.add_mod]
  · have hmem : v ∈ S := by simp [S, hv]
    have hS' : S' = S.erase v := by
      ext i; by_cases h : i = v
      · subst h; simp [S, S', hv]
      · simp [S, S', h]
    have hcard : S'.card + 1 = S.card := by
      rw [hS']; exact Finset.card_erase_add_one hmem
    rcases Nat.mod_two_eq_zero_or_one S'.card with hm | hm
    · rw [← hcard]; simp [hm, Nat.add_mod]
    · rw [← hcard]; simp [hm, Nat.add_mod]

private theorem insertBit_succAbove {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool)
    (j : Fin n) :
    insertBit i b y (i.succAbove j) = y j := by
  unfold insertBit
  have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
  simp only [hne, ↓reduceDIte]
  by_cases hlt : j.castSucc < i
  · have hval : (i.succAbove j).val = j.val := by
      rw [Fin.succAbove_of_castSucc_lt i j hlt]; rfl
    have hlt' : (i.succAbove j).val < i.val := by rw [hval]; exact hlt
    simp only [hlt', ↓reduceDIte]
    congr 1; exact Fin.ext hval
  · have hle : i ≤ j.castSucc := not_lt.mp hlt
    have hval : (i.succAbove j).val = j.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc i j hle]; rfl
    have hnlt : ¬ (i.succAbove j).val < i.val := by
      rw [hval]; have : i.val ≤ j.val := hle; omega
    simp only [hnlt, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem insertBit_self {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    insertBit i b y i = b := by
  simp [insertBit]

private theorem parityFn_insertBit {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    parityFn (n + 1) (insertBit i b y) = xor b (parityFn n y) := by
  rw [parityFn_eq_countP_mod_two, parityFn_eq_countP_mod_two,
    countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  set T := Finset.univ.filter (fun j : Fin n => y j = true)
  set U := Finset.univ.filter (fun k : Fin (n + 1) => insertBit i b y k = true)
  have hTimg : U.erase i = T.image i.succAbove := by
    ext k
    simp only [U, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hne, hk⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [insertBit_succAbove] at hk
      exact ⟨j, hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Fin.succAbove_ne i j, ?_⟩
      rw [insertBit_succAbove]; exact hj
  have hcard_erase : (U.erase i).card = T.card := by
    rw [hTimg, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  cases b
  · have hnot : i ∉ U := by simp [U, insertBit_self]
    rw [Finset.erase_eq_of_notMem hnot] at hcard_erase
    simp [hcard_erase]
  · have hmem : i ∈ U := by simp [U, insertBit_self]
    have hcard : U.card = T.card + 1 := by
      have := Finset.card_erase_add_one hmem; omega
    rw [hcard]
    rcases Nat.mod_two_eq_zero_or_one T.card with hm | hm <;> simp [hm, Nat.add_mod]

private theorem parity_xor_nonconst {n : ℕ} (hn : 1 ≤ n) (neg : Bool) :
    ∃ x₁ x₂ : Fin n → Bool,
      xor neg (parityFn n x₁) ≠ xor neg (parityFn n x₂) := by
  let x₁ : Fin n → Bool := fun _ => false
  let v : Fin n := ⟨0, by omega⟩
  let x₂ : Fin n → Bool := fun i => if i = v then !(x₁ v) else x₁ i
  refine ⟨x₁, x₂, ?_⟩
  have hflip := parityFn_flip_bit x₁ v
  intro heq
  change xor neg (parityFn n x₁) = xor neg (parityFn n x₂) at heq
  rw [hflip] at heq
  cases neg <;> cases parityFn n x₁ <;> simp at heq

/-! ## 2. Part 1 — Sharp Schnorr `3 * (n - 1)` Binary-Gate Lower Bound (`binaryGateCount`) -/

/-- A gate `h` in `P` reads a literal of wire `w` if `h` is binary and reads either `w` directly
or `.gate v` where `v` is a `.not` gate reading `w`. -/
private def litReads {m g : ℕ} (P : Program Boolean.signature m g)
    (w : Wire m g) (h : Fin g) : Prop :=
  isBinaryOp (P.lines h).op = true ∧
  ∃ idx : Fin (Boolean.signature.Arity (P.lines h).op),
    (P.lines h).wires idx = w ∨
    ∃ v : Fin g, (P.lines h).wires idx = .gate v ∧ (P.lines v).op = .not ∧
      ∃ idxv : Fin (Boolean.signature.Arity (P.lines v).op), (P.lines v).wires idxv = w

private theorem simplifyProgram_elim_of_litReads {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (P : Program Boolean.signature m g)
    (w : Wire m g) (c : Bool) (h : Fin g)
    (hw : (simplifyProgram inMap P).env w = .inl c)
    (hread : litReads P w h) :
    h ∈ programBinaryGates P ∩ (simplifyProgram inMap P).eliminated := by
  rcases hread with ⟨hbin, idx, hdir | ⟨v, hv_wire, hv_not, idxv, hidxv⟩⟩
  · refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, hbin⟩, ?_⟩
    exact simplifyProgram_elim_of_const_arg inMap P h idx c (by rw [hdir]; exact hw)
  · have hv_res := simplifyProgram_not_const inMap P v c hv_not ⟨idxv, by rw [hidxv]; exact hw⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, hbin⟩, ?_⟩
    exact simplifyProgram_elim_of_const_arg inMap P h idx (!c) (by rw [hv_wire]; exact hv_res.2)

private theorem litReads_gate_lt {m g : ℕ} (P : Program Boolean.signature m g)
    (u h : Fin g) (hread : litReads P (.gate u) h) : u.val < h.val := by
  rcases hread with ⟨_, idx, hdir | ⟨v, hv_wire, _, idxv, hidxv⟩⟩
  · exact program_lines_gate_lt P h idx u hdir
  · exact lt_trans (program_lines_gate_lt P v idxv u hidxv)
      (program_lines_gate_lt P h idx v hv_wire)

/-- **Sharp Schnorr `3 * (n - 1)` Binary-Gate Lower Bound for Parity:**
For every `n : ℕ`, `b : Bool`, and `C : BoolCircuit n 1` computing `x ↦ xor b (parityFn n x)`,
`C` contains at least **`3 * (n - 1)`** binary (`.and` / `.or`) gates (unary `.not` gates are
completely free). -/
theorem schnorr_parity_binary_gates_ge :
    ∀ (n : ℕ) (b : Bool) (C : BoolCircuit n 1),
      (∀ x : Fin n → Bool, evalBool C x 0 = xor b (AC0Floor.parityFn n x)) →
      3 * (n - 1) ≤ binaryGateCount C := by
  intro n
  induction n with
  | zero => intro _ _ _; omega
  | succ n ih =>
      cases n with
      | zero => intro _ _ _; omega
      | succ m =>
          intro b C hcomp
          -- Lexicographic strong induction on `(binaryGateCount C, C.size)`.
          suffices hstrong : ∀ (bc : ℕ) (s : ℕ) (b : Bool) (C : BoolCircuit (m + 2) 1),
              binaryGateCount C = bc → C.size = s →
              (∀ x : Fin (m + 2) → Bool, evalBool C x 0 = xor b (parityFn (m + 2) x)) →
              3 * (m + 1) ≤ bc from
            hstrong (binaryGateCount C) C.size b C rfl rfl hcomp
          intro bc
          induction bc using Nat.strong_induction_on with
          | ind bc ihbc =>
              intro s
              induction s using Nat.strong_induction_on with
              | ind s ihs =>
                  intro b C hbc hsize hcomp
                  -- If ANY circuit with fewer binary gates computes `xor b' (parityFn (m + 2))`, done.
                  by_cases hlt_bc : ∃ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                      binaryGateCount C' < bc ∧
                      ∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)
                  · rcases hlt_bc with ⟨C', b', hlt, hcomp'⟩
                    have := ihbc (binaryGateCount C') hlt C'.size b' C' rfl rfl hcomp'
                    omega
                  -- If ANY circuit with same binary gates and smaller size computes it, done.
                  by_cases hlt_sz : ∃ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                      binaryGateCount C' = bc ∧ C'.size < s ∧
                      ∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)
                  · rcases hlt_sz with ⟨C', b', hbc', hsz', hcomp'⟩
                    exact ihs C'.size hsz' b' C' hbc' rfl hcomp'
                  have hmin_bc : ∀ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                      (∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)) →
                      bc ≤ binaryGateCount C' := by
                    intro C' b' hcomp'
                    by_contra hlt
                    exact hlt_bc ⟨C', b', by omega, hcomp'⟩
                  have hmin_lex : ∀ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                      binaryGateCount C' ≤ bc →
                      (∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)) →
                      s ≤ C'.size := by
                    intro C' b' hle' hcomp'
                    have heq' : binaryGateCount C' = bc := le_antisymm hle' (hmin_bc C' b' hcomp')
                    by_contra hlt
                    exact hlt_sz ⟨C', b', heq', by omega, hcomp'⟩
                  -- P1: No gate in `C` is constant-valued (hence no `.const` op).
                  have hno_const_gate : ∀ (u : Fin C.size) (c : Bool),
                      ¬ (∀ x, C.program.eval Boolean.interpretation x u = c) := by
                    intro u c hconst
                    let p' := replaceLineWithConst C.program u c
                    let C1 : BoolCircuit (m + 2) 1 := ⟨p', C.outputs⟩
                    have hC1_eval : ∀ x, evalBool C1 x 0 = evalBool C x 0 := by
                      intro x
                      simp only [C1, evalBool, Circuit.eval, Function.comp_apply, Program.trace]
                      rw [replaceLineWithConst_eval C.program u c hconst x]
                    let C2 := boolCircuit_substPosConst C1 Sum.inr
                    have hC2_eval : ∀ x, evalBool C2 x 0 = xor b (parityFn (m + 2) x) := by
                      intro x
                      rw [eval_boolCircuit_substPosConst]
                      have hin : evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) x = x := rfl
                      rw [hin, hC1_eval, hcomp]
                    have hC2_bc : binaryGateCount C2 ≤ bc := by
                      have h1 := binaryGateCount_boolCircuit_substPosConst C1 Sum.inr
                      have h2 := replaceLineWithConst_binaryGateCount_le C.program u c
                      change binaryGateCount C1 ≤ binaryGateCount C at h2
                      rw [hbc] at h2
                      change binaryGateCount C2 + _ = binaryGateCount C1 at h1
                      omega
                    have hnc : ∃ y₁ y₂ : Fin (m + 2) → Bool,
                        evalBool C1 (evalInMap Sum.inr y₁) 0 ≠ evalBool C1 (evalInMap Sum.inr y₂) 0 := by
                      obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 2) (by omega) b
                      refine ⟨y₁, y₂, ?_⟩
                      have hin : ∀ y, evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) y = y :=
                        fun _ => rfl
                      rw [hin, hin, hC1_eval, hC1_eval, hcomp, hcomp]
                      exact hne
                    have hacc := size_boolCircuit_substPosConst_of_nonconst C1 Sum.inr hnc
                    have hop : (p'.lines u).op = .const c := replaceLineWithConst_lines_op C.program u c
                    have helim := (simplifyProgram_elim_of_const_op Sum.inr p' u c hop).1
                    have hcard : 1 ≤ (simplifyProgram Sum.inr p').eliminated.card :=
                      Finset.card_pos.mpr ⟨u, helim⟩
                    have hle := hmin_lex C2 b hC2_bc hC2_eval
                    change C2.size + (simplifyProgram Sum.inr p').eliminated.card = C.size at hacc
                    omega
                  have hno_const_op : ∀ (u : Fin C.size) (c : Bool),
                      (C.program.lines u).op ≠ .const c := by
                    intro u c hop
                    apply hno_const_gate u c
                    intro x
                    rw [← Program.lines_eval]
                    rcases hline : C.program.lines u with ⟨op, wires⟩
                    rw [hline] at hop; dsimp only at hop; subst hop; rfl
                  -- P2: No gate computes the same function as a strictly earlier wire.
                  have hno_equiv_earlier : ∀ (u : Fin C.size) (w_rep : Wire (m + 2) C.size),
                      wireLt w_rep u →
                      ¬ (∀ x, C.program.trace Boolean.interpretation x w_rep =
                          C.program.trace Boolean.interpretation x (.gate u)) := by
                    intro u w_rep hlt heq
                    obtain ⟨k, hk, q, ρ, hρ, hq_bc⟩ :=
                      exists_deleteGate_of_equiv_bin C.program u w_rep hlt heq
                    let C' : BoolCircuit (m + 2) 1 := ⟨q, ρ ∘ C.outputs⟩
                    have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                      intro x
                      change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                      rw [hρ x (C.outputs 0)]
                      exact hcomp x
                    have hbc' : binaryGateCount C' ≤ bc := by
                      have hbc_p : programBinaryGateCount C.program = bc := hbc
                      change programBinaryGateCount q ≤ bc; omega
                    have hle := hmin_lex C' b hbc' hcomp'
                    change s ≤ k at hle
                    omega
                  -- P3: Every gate is used.
                  have hgate_used : ∀ u : Fin C.size,
                      C.outputs 0 = .gate u ∨
                      ∃ (v : Fin C.size) (idx : Fin (Boolean.signature.Arity (C.program.lines v).op)),
                        (C.program.lines v).wires idx = .gate u := by
                    intro u
                    by_contra hunused
                    push Not at hunused
                    rcases hunused with ⟨hout_ne, hdead⟩
                    obtain ⟨k, hk, q, ρ, hρ, hq_bc⟩ :=
                      exists_deleteDeadGate_bin C.program u (by omega) hdead
                    let C' : BoolCircuit (m + 2) 1 := ⟨q, ρ ∘ C.outputs⟩
                    have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                      intro x
                      change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                      rw [hρ x (C.outputs 0) hout_ne]
                      exact hcomp x
                    have hbc' : binaryGateCount C' ≤ bc := by
                      have hbc_p : programBinaryGateCount C.program = bc := hbc
                      change programBinaryGateCount q ≤ bc; omega
                    have hle := hmin_lex C' b hbc' hcomp'
                    change s ≤ k at hle
                    omega
                  -- P4: No double negation (`NOT` never reads another `NOT`).
                  have hno_double_not : ∀ (u v : Fin C.size),
                      (C.program.lines u).op = .not →
                      (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idx = .gate v) →
                      (C.program.lines v).op ≠ .not := by
                    intro u v hu_not ⟨idxu, hidxu⟩ hv_not
                    rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                    rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                    rw [hlu] at hu_not; rw [hlv] at hv_not
                    dsimp only at hu_not hv_not; subst hu_not; subst hv_not
                    have hwu0 : wiresu 0 = .gate v := by
                      obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                      have : idx' = 0 := Subsingleton.elim idx' 0
                      rwa [← this]
                    have hvlt : v.val < u.val :=
                      program_lines_gate_lt_of_eq C.program u hlu 0 v hwu0
                    have hlt_w : wireLt (wiresv 0) u := by
                      cases hw : wiresv 0 with
                      | input _ => trivial
                      | gate v' =>
                          exact lt_trans (program_lines_gate_lt_of_eq C.program v hlv 0 v' hw) hvlt
                    apply hno_equiv_earlier u (wiresv 0) hlt_w
                    intro x
                    change C.program.trace Boolean.interpretation x (wiresv 0) =
                      C.program.eval Boolean.interpretation x u
                    rw [← Program.lines_eval, hlu]
                    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwu0,
                      Wire.elim_gate]
                    rw [← Program.lines_eval, hlv]
                    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, Bool.not_not]
                    rfl
                  -- P5: Uniqueness of `NOT` on a given wire.
                  have hnot_unique : ∀ (u₁ u₂ : Fin C.size) (w : Wire (m + 2) C.size),
                      (C.program.lines u₁).op = .not →
                      (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u₁).op),
                        (C.program.lines u₁).wires idx = w) →
                      (C.program.lines u₂).op = .not →
                      (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u₂).op),
                        (C.program.lines u₂).wires idx = w) →
                      u₁ = u₂ := by
                    intro u₁ u₂ w h1 ⟨idx1, hidx1⟩ h2 ⟨idx2, hidx2⟩
                    by_contra hne
                    have hev : ∀ (u : Fin C.size), (C.program.lines u).op = .not →
                        (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                          (C.program.lines u).wires idx = w) →
                        ∀ x, C.program.eval Boolean.interpretation x u =
                          !(C.program.trace Boolean.interpretation x w) := by
                      intro u hun ⟨idxu, hidxu⟩ x
                      rw [← Program.lines_eval]
                      rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                      rw [hlu] at hun; dsimp only at hun; subst hun
                      obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                      have : idx' = 0 := Subsingleton.elim idx' 0
                      subst this
                      dsimp only at h'
                      simp [Line.eval, Boolean.interpretation, h', Program.trace]
                    have hval_ne : u₁.val ≠ u₂.val := fun h => hne (Fin.ext h)
                    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
                    · apply hno_equiv_earlier u₂ (.gate u₁) hlt
                      intro x
                      change C.program.eval Boolean.interpretation x u₁ =
                        C.program.eval Boolean.interpretation x u₂
                      rw [hev u₁ h1 ⟨idx1, hidx1⟩ x, hev u₂ h2 ⟨idx2, hidx2⟩ x]
                    · apply hno_equiv_earlier u₁ (.gate u₂) hgt
                      intro x
                      change C.program.eval Boolean.interpretation x u₂ =
                        C.program.eval Boolean.interpretation x u₁
                      rw [hev u₁ h1 ⟨idx1, hidx1⟩ x, hev u₂ h2 ⟨idx2, hidx2⟩ x]
                  -- P6: `C` contains at least one binary gate.
                  have hex_bin : ∃ u : Fin C.size, isBinaryOp (C.program.lines u).op = true := by
                    by_contra hnobin
                    push Not at hnobin
                    have hsingle : ∀ w : Wire (m + 2) C.size,
                        ∃ (i : Fin (m + 2)) (fl : Bool),
                          ∀ x, C.program.trace Boolean.interpretation x w = xor fl (x i) := by
                      have hgate_single : ∀ k (hk : k < C.size),
                          ∃ (i : Fin (m + 2)) (fl : Bool),
                            ∀ x, C.program.eval Boolean.interpretation x ⟨k, hk⟩ = xor fl (x i) := by
                        intro k
                        induction k using Nat.strong_induction_on with
                        | ind k ihk =>
                            intro hk
                            let u : Fin C.size := ⟨k, hk⟩
                            have hnot_op : (C.program.lines u).op = .not := by
                              have hnb := hnobin u
                              rcases hop : (C.program.lines u).op with c | _ | _ | _
                              · exact absurd hop (hno_const_op u c)
                              · rfl
                              · simp [hop, isBinaryOp] at hnb
                              · simp [hop, isBinaryOp] at hnb
                            rcases hline : C.program.lines u with ⟨op, wires⟩
                            rw [hline] at hnot_op; dsimp only at hnot_op; subst hnot_op
                            have hwire_eval : ∀ x,
                                C.program.eval Boolean.interpretation x u =
                                  !(C.program.trace Boolean.interpretation x (wires 0)) := by
                              intro x; rw [← Program.lines_eval, hline]; rfl
                            cases hw : wires 0 with
                            | input a =>
                                refine ⟨a, true, fun x => ?_⟩
                                rw [hwire_eval x, hw]; simp only [Program.trace_input]
                                cases x a <;> rfl
                            | gate v =>
                                have hvlt : v.val < k :=
                                  program_lines_gate_lt_of_eq C.program u hline 0 v hw
                                obtain ⟨i, fl, hfl⟩ := ihk v.val hvlt v.isLt
                                refine ⟨i, !fl, fun x => ?_⟩
                                rw [hwire_eval x, hw, Program.trace_gateWire,
                                  Program.gateFunction_apply]
                                have hv_eq : (⟨v.val, v.isLt⟩ : Fin C.size) = v := Fin.ext rfl
                                rw [← hv_eq, hfl x]
                                cases fl <;> cases x i <;> rfl
                      intro w
                      cases w with
                      | input i => exact ⟨i, false, fun x => by simp⟩
                      | gate u => exact hgate_single u.val u.isLt
                    obtain ⟨i, fl, hfl⟩ := hsingle (C.outputs 0)
                    let j : Fin (m + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                    have hji : j ≠ i := by
                      intro hEq; have hv := congrArg Fin.val hEq
                      dsimp only [j] at hv
                      split_ifs at hv with h0
                      · simp at hv; omega
                      · simp at hv; exact h0 hv.symm
                    let x₀ : Fin (m + 2) → Bool := fun _ => false
                    let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                    have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                      change C.program.trace Boolean.interpretation x₁ (C.outputs 0) =
                        C.program.trace Boolean.interpretation x₀ (C.outputs 0)
                      rw [hfl x₁, hfl x₀]
                      simp only [x₁, hji.symm, ↓reduceIte]
                    rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                    cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                  -- Pick topologically first binary gate `g₁`!
                  let isBinNat : ℕ → Prop := fun k =>
                    ∃ hk : k < C.size, isBinaryOp (C.program.lines ⟨k, hk⟩).op = true
                  have hex_nat : ∃ k, isBinNat k := by
                    rcases hex_bin with ⟨u, hu⟩; exact ⟨u.val, u.isLt, hu⟩
                  classical
                  let k₁ := Nat.find hex_nat
                  rcases Nat.find_spec hex_nat with ⟨hk₁_lt, hg₁_bin⟩
                  let g₁ : Fin C.size := ⟨k₁, hk₁_lt⟩
                  have hg₁_first : ∀ v : Fin C.size, v.val < g₁.val →
                      (C.program.lines v).op = .not := by
                    intro v hvlt
                    rcases hop : (C.program.lines v).op with c | _ | _ | _
                    · exact absurd hop (hno_const_op v c)
                    · rfl
                    · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, by simp [hop, isBinaryOp]⟩
                    · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, by simp [hop, isBinaryOp]⟩
                  -- Every wire strictly earlier than `g₁` is `.input a` or `NOT(.input a)`.
                  have hearlier_lit : ∀ w : Wire (m + 2) C.size, wireLt w g₁ →
                      ∃ (a : Fin (m + 2)) (pol : Bool),
                        (∀ x, C.program.trace Boolean.interpretation x w = xor pol (x a)) ∧
                        ((pol = false ∧ w = .input a) ∨
                         (pol = true ∧ ∃ v : Fin C.size, w = .gate v ∧
                           (C.program.lines v).op = .not ∧
                           ∃ idx : Fin (Boolean.signature.Arity (C.program.lines v).op),
                             (C.program.lines v).wires idx = .input a)) := by
                    intro w hwlt
                    cases w with
                    | input a => exact ⟨a, false, fun x => by simp, Or.inl ⟨rfl, rfl⟩⟩
                    | gate v =>
                        have hvlt : v.val < g₁.val := hwlt
                        have hv_not : (C.program.lines v).op = .not := hg₁_first v hvlt
                        rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                        rw [hlv] at hv_not; dsimp only at hv_not; subst hv_not
                        cases hw0 : wiresv 0 with
                        | input a =>
                            refine ⟨a, true, fun x => ?_, Or.inr ⟨rfl, v, rfl, by rw [hlv], ?_⟩⟩
                            · change C.program.eval Boolean.interpretation x v = xor true (x a)
                              rw [← Program.lines_eval, hlv]
                              simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                                hw0, Wire.elim_input]
                              cases x a <;> rfl
                            · rw [hlv]; exact ⟨0, hw0⟩
                        | gate v' =>
                            exfalso
                            have hv'lt : v'.val < v.val :=
                              program_lines_gate_lt_of_eq C.program v hlv 0 v' hw0
                            exact hno_double_not v v' (by rw [hlv])
                              (by rw [hlv]; exact ⟨0, hw0⟩)
                              (hg₁_first v' (lt_trans hv'lt hvlt))
                  -- Helper: win immediately whenever restricting `var := val` kills `≥ 3` binary gates!
                  have hwin_of_bin3 : ∀ (var : Fin (m + 2)) (val : Bool),
                      3 ≤ (programBinaryGates C.program ∩
                        (simplifyProgram (restrictInMap var val) C.program).eliminated).card →
                      3 * (m + 1) ≤ bc := by
                    intro var val helim3
                    let D := boolCircuit_restrict C var val
                    have hD_eval : ∀ y : Fin (m + 1) → Bool,
                        evalBool D y 0 = xor (xor b val) (parityFn (m + 1) y) := by
                      intro y
                      rw [eval_boolCircuit_restrict, hcomp, parityFn_insertBit]
                      cases b <;> cases val <;> cases parityFn (m + 1) y <;> rfl
                    have hD_lb : 3 * m ≤ binaryGateCount D := by
                      simpa using ih (xor b val) D hD_eval
                    have hacc := binaryGateCount_boolCircuit_restrict C var val
                    change binaryGateCount D + _ = binaryGateCount C at hacc
                    omega
                  -- Unpack `g₁` uniformly for `op₁ = .and` / `.or`.
                  rcases hline₁ : C.program.lines g₁ with ⟨op₁, wires₁⟩
                  rw [hline₁] at hg₁_bin; dsimp only at hg₁_bin
                  have hop₁_cases : ∃ isOr : Bool, op₁ = if isOr then .or else .and := by
                    cases op₁ with
                    | const _ => simp [isBinaryOp] at hg₁_bin
                    | not => simp [isBinaryOp] at hg₁_bin
                    | and => exact ⟨false, rfl⟩
                    | or => exact ⟨true, rfl⟩
                  rcases hop₁_cases with ⟨isOr, rfl⟩
                  let idx0 : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.or else .and)) :=
                    ⟨0, by cases isOr <;> decide⟩
                  let idx1 : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.or else .and)) :=
                    ⟨1, by cases isOr <;> decide⟩
                  let w₁ := wires₁ idx0
                  let w₂ := wires₁ idx1
                  have hw₁_lt : wireLt w₁ g₁ := wireLt_of_lines_eq C.program g₁ hline₁ idx0
                  have hw₂_lt : wireLt w₂ g₁ := wireLt_of_lines_eq C.program g₁ hline₁ idx1
                  have hg₁_eval : ∀ x, C.program.eval Boolean.interpretation x g₁ =
                      if isOr then
                        (C.program.trace Boolean.interpretation x w₁ ||
                         C.program.trace Boolean.interpretation x w₂)
                      else
                        (C.program.trace Boolean.interpretation x w₁ &&
                         C.program.trace Boolean.interpretation x w₂) := by
                    intro x; rw [← Program.lines_eval, hline₁]; cases isOr <;> rfl
                  obtain ⟨i, p₁, hp₁_eval, hp₁_str⟩ := hearlier_lit w₁ hw₁_lt
                  obtain ⟨j, p₂, hp₂_eval, hp₂_str⟩ := hearlier_lit w₂ hw₂_lt
                  -- Prove `i ≠ j`.
                  have hij : i ≠ j := by
                    intro hEq; subst hEq
                    by_cases hpol : p₁ = p₂
                    · subst hpol
                      apply hno_equiv_earlier g₁ w₁ hw₁_lt
                      intro x
                      change C.program.trace Boolean.interpretation x w₁ =
                        C.program.eval Boolean.interpretation x g₁
                      rw [hg₁_eval x, hp₁_eval x, hp₂_eval x]
                      cases isOr <;> cases xor p₁ (x i) <;> rfl
                    · apply hno_const_gate g₁ isOr
                      intro x
                      rw [hg₁_eval x, hp₁_eval x, hp₂_eval x]
                      cases isOr <;> cases p₁ <;> cases p₂ <;> cases x i <;> simp at hpol ⊢
                  -- Prove `C.outputs 0 ≠ .gate g₁` and `C.outputs 0 ≠ .gate u` for `u = NOT(.gate g₁)`.
                  have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := by
                    intro hout
                    let x₀ : Fin (m + 2) → Bool := fun t => if t = i then xor p₁ isOr else false
                    let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                    have hxi0 : x₀ i = xor p₁ isOr := by simp [x₀]
                    have hxi1 : x₁ i = xor p₁ isOr := by simp [x₁, hij, hxi0]
                    have hg0 : C.program.eval Boolean.interpretation x₀ g₁ = isOr := by
                      rw [hg₁_eval x₀, hp₁_eval x₀, hxi0]; cases isOr <;> cases p₁ <;> simp
                    have hg1 : C.program.eval Boolean.interpretation x₁ g₁ = isOr := by
                      rw [hg₁_eval x₁, hp₁_eval x₁, hxi1]; cases isOr <;> cases p₁ <;> simp
                    have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                      simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                        Wire.elim_gate, hg0, hg1]
                    rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                    cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                  have hnot_g₁_not_out : ∀ u : Fin C.size,
                      (C.program.lines u).op = .not →
                      (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idx = .gate g₁) →
                      C.outputs 0 ≠ .gate u := by
                    intro u hu_not ⟨idxu, hidxu⟩ hout
                    have hu_eval : ∀ x, C.program.eval Boolean.interpretation x u =
                        !(C.program.eval Boolean.interpretation x g₁) := by
                      intro x
                      rw [← Program.lines_eval]
                      rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                      rw [hlu] at hu_not; dsimp only at hu_not; subst hu_not
                      obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                      have : idx' = 0 := Subsingleton.elim idx' 0
                      subst this
                      dsimp only at h'
                      simp [Line.eval, Boolean.interpretation, h']
                    let x₀ : Fin (m + 2) → Bool := fun t => if t = i then xor p₁ isOr else false
                    let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                    have hxi0 : x₀ i = xor p₁ isOr := by simp [x₀]
                    have hxi1 : x₁ i = xor p₁ isOr := by simp [x₁, hij, hxi0]
                    have hg0 : C.program.eval Boolean.interpretation x₀ g₁ = isOr := by
                      rw [hg₁_eval x₀, hp₁_eval x₀, hxi0]; cases isOr <;> cases p₁ <;> simp
                    have hg1 : C.program.eval Boolean.interpretation x₁ g₁ = isOr := by
                      rw [hg₁_eval x₁, hp₁_eval x₁, hxi1]; cases isOr <;> cases p₁ <;> simp
                    have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                      simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                        Wire.elim_gate, hu_eval, hg0, hg1]
                    rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                    cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                  -- Prove `g₁` has at least one binary consumer `k` (`litReads C.program (.gate g₁) k`).
                  have hk_ex : ∃ k : Fin C.size, litReads C.program (.gate g₁) k := by
                    rcases hgate_used g₁ with hout | ⟨u, idxu, hidxu⟩
                    · exact absurd hout hg₁_not_out
                    · rcases hopu : (C.program.lines u).op with c | _ | _ | _
                      · exact absurd hopu (hno_const_op u c)
                      · -- `u = NOT(.gate g₁)`; by `hgate_used`, `u` has a consumer `k`, which must be binary!
                        rcases hgate_used u with hout_u | ⟨k, idxk, hidxk⟩
                        · exact absurd hout_u (hnot_g₁_not_out u hopu ⟨idxu, hidxu⟩)
                        · rcases hopk : (C.program.lines k).op with c | _ | _ | _
                          · exact absurd hopk (hno_const_op k c)
                          · exact absurd hopu (hno_double_not k u hopk ⟨idxk, hidxk⟩)
                          · exact ⟨k, by simp [hopk, isBinaryOp], idxk,
                              Or.inr ⟨u, hidxk, hopu, idxu, hidxu⟩⟩
                          · exact ⟨k, by simp [hopk, isBinaryOp], idxk,
                              Or.inr ⟨u, hidxk, hopu, idxu, hidxu⟩⟩
                      · exact ⟨u, by simp [hopu, isBinaryOp], idxu, Or.inl hidxu⟩
                      · exact ⟨u, by simp [hopu, isBinaryOp], idxu, Or.inl hidxu⟩
                  rcases hk_ex with ⟨k, hk_read⟩
                  have hg₁_lt_k : g₁.val < k.val := litReads_gate_lt C.program g₁ k hk_read
                  have hg₁_ne_k : g₁ ≠ k := fun hEq => by
                    rw [hEq] at hg₁_lt_k; exact Nat.lt_irrefl _ hg₁_lt_k
                  -- Prove `x_i` has at least one binary consumer `h ≠ g₁` (`litReads C.program (.input i) h`).
                  have hh_ex : ∃ h : Fin C.size, h ≠ g₁ ∧ litReads C.program (.input i) h := by
                    by_contra hno_h
                    push Not at hno_h
                    -- `C.outputs 0` cannot be `.input i` or `NOT(.input i)`.
                    have hout_ne_i : C.outputs 0 ≠ .input i := by
                      intro hout
                      let x₀ : Fin (m + 2) → Bool := fun _ => false
                      let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                      have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                        simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                          Wire.elim_input, x₁, hij, ↓reduceIte]
                      rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                      cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                    have hout_ne_noti : ∀ u : Fin C.size,
                        (C.program.lines u).op = .not →
                        (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                          (C.program.lines u).wires idx = .input i) →
                        C.outputs 0 ≠ .gate u := by
                      intro u hun ⟨idxu, hidxu⟩ hout
                      have hu_eval : ∀ x, C.program.eval Boolean.interpretation x u = !(x i) := by
                        intro x
                        rw [← Program.lines_eval]
                        rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                        rw [hlu] at hun; dsimp only at hun; subst hun
                        obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                        have : idx' = 0 := Subsingleton.elim idx' 0
                        subst this
                        dsimp only at h'
                        simp [Line.eval, Boolean.interpretation, h']
                      let x₀ : Fin (m + 2) → Bool := fun _ => false
                      let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                      have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                        simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                          Wire.elim_gate, hu_eval, x₁, hij, ↓reduceIte]
                      rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                      cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                    -- Fix `x_j := xor p₂ isOr` (annihilates `g₁`) and flip `x_i`!
                    let x₀ : Fin (m + 2) → Bool := fun t => if t = j then xor p₂ isOr else false
                    let x₁ : Fin (m + 2) → Bool := fun t => if t = i then !(x₀ i) else x₀ t
                    have hxj0 : x₀ j = xor p₂ isOr := by simp [x₀]
                    have hxj1 : x₁ j = xor p₂ isOr := by simp [x₁, hij.symm, hxj0]
                    let isNotI : Fin C.size → Prop := fun u =>
                      (C.program.lines u).op = .not ∧
                      ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idx = .input i
                    have hall_same : ∀ t (ht : t < C.size),
                        ¬ isNotI ⟨t, ht⟩ →
                        C.program.eval Boolean.interpretation x₁ ⟨t, ht⟩ =
                          C.program.eval Boolean.interpretation x₀ ⟨t, ht⟩ := by
                      intro t
                      induction t using Nat.strong_induction_on with
                      | ind t iht =>
                          intro ht hnotI
                          let u : Fin C.size := ⟨t, ht⟩
                          change C.program.eval Boolean.interpretation x₁ u =
                            C.program.eval Boolean.interpretation x₀ u
                          by_cases hug₁ : u = g₁
                          · rw [hug₁, hg₁_eval x₁, hg₁_eval x₀, hp₂_eval x₁, hp₂_eval x₀, hxj1, hxj0]
                            cases isOr <;> cases p₂ <;> simp
                          · rw [← Program.lines_eval, ← Program.lines_eval]
                            unfold Line.eval
                            congr 1
                            funext idx
                            simp only [Function.comp_apply]
                            cases hwi : (C.program.lines u).wires idx with
                            | input a =>
                                have hai : a ≠ i := by
                                  intro hEq; subst hEq
                                  rcases hopu : (C.program.lines u).op with c | _ | _ | _
                                  · exact hno_const_op u c hopu
                                  · exact hnotI ⟨hopu, idx, hwi⟩
                                  · exact hno_h u hug₁ ⟨by simp [hopu, isBinaryOp], idx, Or.inl hwi⟩
                                  · exact hno_h u hug₁ ⟨by simp [hopu, isBinaryOp], idx, Or.inl hwi⟩
                                simp only [Wire.elim_input, x₁, hai, ↓reduceIte]
                            | gate v =>
                                have hvlt : v.val < t :=
                                  program_lines_gate_lt C.program u idx v hwi
                                have hv_notI : ¬ isNotI v := by
                                  rintro ⟨hv_not, idxv, hidxv⟩
                                  rcases hopu : (C.program.lines u).op with c | _ | _ | _
                                  · exact hno_const_op u c hopu
                                  · exact hno_double_not u v hopu ⟨idx, hwi⟩ hv_not
                                  · exact hno_h u hug₁ ⟨by simp [hopu, isBinaryOp], idx,
                                      Or.inr ⟨v, hwi, hv_not, idxv, hidxv⟩⟩
                                  · exact hno_h u hug₁ ⟨by simp [hopu, isBinaryOp], idx,
                                      Or.inr ⟨v, hwi, hv_not, idxv, hidxv⟩⟩
                                simp only [Wire.elim_gate]
                                exact iht v.val hvlt v.isLt hv_notI
                    have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                      simp only [evalBool, Circuit.eval, Function.comp_apply]
                      cases hout : C.outputs 0 with
                      | input a =>
                          have hai : a ≠ i := fun hEq => by subst hEq; exact hout_ne_i hout
                          simp only [Program.trace_input, x₁, hai, ↓reduceIte]
                      | gate u =>
                          have hu_notI : ¬ isNotI u := fun ⟨hun, hex⟩ => hout_ne_noti u hun hex hout
                          simp only [Program.trace_gateWire, Program.gateFunction_apply]
                          exact hall_same u.val u.isLt hu_notI
                    rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ i] at hsame
                    cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                  rcases hh_ex with ⟨h, hh_ne_g₁, hh_read⟩
                  -- Helper: under `x_i := xor p₁ isOr`, `g₁`, any `litReads (.input i) z`, and
                  -- any `litReads (.gate g₁) z` are ALL in `programBinaryGates ∩ S.eliminated`!
                  have hrestrict_kills :
                      let b₀ := xor p₁ isOr
                      let S := simplifyProgram (restrictInMap i b₀) C.program
                      g₁ ∈ programBinaryGates C.program ∩ S.eliminated ∧
                      (∀ z, litReads C.program (.input i) z →
                        z ∈ programBinaryGates C.program ∩ S.eliminated) ∧
                      (∀ z, litReads C.program (.gate g₁) z →
                        z ∈ programBinaryGates C.program ∩ S.eliminated) := by
                    dsimp only
                    set b₀ := xor p₁ isOr
                    set S := simplifyProgram (restrictInMap i b₀) C.program
                    have hi_c : S.env (.input i) = .inl b₀ := by
                      rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                    have hw₁_c : S.env w₁ = .inl isOr := by
                      rcases hp₁_str with ⟨rfl, hw₁_in⟩ | ⟨rfl, v₁, hw₁_g, hv₁_not, idxv₁, hidxv₁⟩
                      · rw [hw₁_in, hi_c]; simp [b₀]
                      · have hv₁_res := simplifyProgram_not_const (restrictInMap i b₀) C.program
                          v₁ b₀ hv₁_not ⟨idxv₁, by rw [hidxv₁]; exact hi_c⟩
                        rw [hw₁_g, hv₁_res.2]
                        simp [b₀]
                    have hg₁_res : g₁ ∈ S.eliminated ∧ S.env (.gate g₁) = .inl isOr := by
                      have harg : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₁).op),
                          S.env ((C.program.lines g₁).wires idx) = .inl isOr := by
                        rw [hline₁]; exact ⟨idx0, hw₁_c⟩
                      cases isOr
                      · exact simplifyProgram_and_false (restrictInMap i b₀) C.program g₁
                          (by rw [hline₁]; rfl) harg
                      · exact simplifyProgram_or_true (restrictInMap i b₀) C.program g₁
                          (by rw [hline₁]; rfl) harg
                    refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                        ⟨Finset.mem_univ g₁, by rw [hline₁]; cases isOr <;> rfl⟩, hg₁_res.1⟩,
                      fun z hz => simplifyProgram_elim_of_litReads _ C.program (.input i) b₀ z hi_c hz,
                      fun z hz => simplifyProgram_elim_of_litReads _ C.program (.gate g₁) isOr z
                        hg₁_res.2 hz⟩
                  -- Case split: either we find 3 distinct binary gates killed under `x_i := xor p₁ isOr`,
                  -- OR `k` is the UNIQUE binary consumer of `g₁` and `h = k`!
                  by_cases hhk : h ≠ k
                  · -- 3 distinct binary gates `{g₁, h, k}`!
                    apply hwin_of_bin3 i (xor p₁ isOr)
                    have hsub : ({g₁, h, k} : Finset (Fin C.size)) ⊆
                        programBinaryGates C.program ∩
                          (simplifyProgram (restrictInMap i (xor p₁ isOr)) C.program).eliminated := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with hu | hu | hu
                      · rw [hu]; exact hrestrict_kills.1
                      · rw [hu]; exact hrestrict_kills.2.1 h hh_read
                      · rw [hu]; exact hrestrict_kills.2.2 k hk_read
                    have hcard3 : ({g₁, h, k} : Finset (Fin C.size)).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair hhk]
                      simp [hh_ne_g₁.symm, hg₁_ne_k]
                    rw [← hcard3]
                    exact Finset.card_le_card hsub
                  · push Not at hhk
                    rcases hhk with rfl
                    -- Now `h = k`! Check if `g₁` has ANOTHER binary consumer `k' ≠ h`!
                    by_cases hk'_ex : ∃ k' : Fin C.size, k' ≠ h ∧ litReads C.program (.gate g₁) k'
                    · rcases hk'_ex with ⟨k', hk'_ne_k, hk'_read⟩
                      have hg₁_ne_k' : g₁ ≠ k' := by
                        have hlt := litReads_gate_lt C.program g₁ k' hk'_read
                        intro hEq; rw [hEq] at hlt; exact Nat.lt_irrefl _ hlt
                      apply hwin_of_bin3 i (xor p₁ isOr)
                      have hsub : ({g₁, h, k'} : Finset (Fin C.size)) ⊆
                          programBinaryGates C.program ∩
                            (simplifyProgram (restrictInMap i (xor p₁ isOr)) C.program).eliminated := by
                        intro u hu
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                        rcases hu with hu | hu | hu
                        · rw [hu]; exact hrestrict_kills.1
                        · rw [hu]; exact hrestrict_kills.2.2 h hk_read
                        · rw [hu]; exact hrestrict_kills.2.2 k' hk'_read
                      have hcard3 : ({g₁, h, k'} : Finset (Fin C.size)).card = 3 := by
                        rw [Finset.card_insert_of_notMem, Finset.card_pair hk'_ne_k.symm]
                        simp [hg₁_ne_k, hg₁_ne_k']
                      rw [← hcard3]
                      exact Finset.card_le_card hsub
                    · -- `h` is the UNIQUE binary consumer of `g₁`, AND `h` reads BOTH a literal of `x_i`
                      -- AND a literal of `g₁`! Derive a contradiction with `(bc, s)`-minimality!
                      exfalso
                      push Not at hk'_ex
                      let k := h
                      have hk_unique : ∀ k' : Fin C.size, litReads C.program (.gate g₁) k' → k' = k := by
                        intro k' hk'
                        by_contra hne
                        exact hk'_ex k' hne hk'
                      -- Unpack line `k` as a binary gate `opK` (`isOrK`) reading `w_i` and `w_g`.
                      rcases hlineK : C.program.lines k with ⟨opK, wiresK⟩
                      have hopK_bin : isBinaryOp opK = true := by
                        have := hk_read.1; rw [hlineK] at this; exact this
                      have hopK_cases : ∃ isOrK : Bool, opK = if isOrK then .or else .and := by
                        cases opK with
                        | const _ => simp [isBinaryOp] at hopK_bin
                        | not => simp [isBinaryOp] at hopK_bin
                        | and => exact ⟨false, rfl⟩
                        | or => exact ⟨true, rfl⟩
                      rcases hopK_cases with ⟨isOrK, rfl⟩
                      -- Extract literal of `x_i` (`w_i, q₁`) and literal of `g₁` (`w_g, q₂`) at `k`.
                      have hwi_ex : ∃ (idx_i : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)))
                          (q₁ : Bool),
                          (∀ x, C.program.trace Boolean.interpretation x (wiresK idx_i) = xor q₁ (x i)) ∧
                          ((q₁ = false ∧ wiresK idx_i = .input i) ∨
                           (q₁ = true ∧ ∃ vi : Fin C.size, wiresK idx_i = .gate vi ∧
                             (C.program.lines vi).op = .not ∧
                             ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines vi).op),
                               (C.program.lines vi).wires idxv = .input i)) := by
                        rcases hh_read.2 with ⟨idx_raw, hdir | ⟨vi, hvi_w, hvi_not, idxv, hidxv⟩⟩
                        · obtain ⟨idx_i, hidx_i⟩ := line_has_wire_transport hlineK ⟨idx_raw, hdir⟩
                          dsimp only at hidx_i
                          exact ⟨idx_i, false, fun x => by simp [hidx_i], Or.inl ⟨rfl, hidx_i⟩⟩
                        · obtain ⟨idx_i, hidx_i⟩ := line_has_wire_transport hlineK ⟨idx_raw, hvi_w⟩
                          dsimp only at hidx_i
                          refine ⟨idx_i, true, fun x => ?_, Or.inr ⟨rfl, vi, hidx_i, hvi_not, idxv, hidxv⟩⟩
                          rw [hidx_i, Program.trace_gateWire, Program.gateFunction_apply, ← Program.lines_eval]
                          rcases hlvi : C.program.lines vi with ⟨opv, wiresv⟩
                          rw [hlvi] at hvi_not; dsimp only at hvi_not; subst hvi_not
                          obtain ⟨idx', h'⟩ := line_has_wire_transport hlvi ⟨idxv, hidxv⟩
                          have : idx' = 0 := Subsingleton.elim idx' 0
                          subst this
                          dsimp only at h'
                          simp only [Line.eval, Boolean.interpretation, Function.comp_apply, h',
                            Wire.elim_input]
                          cases x i <;> rfl
                      have hwg_ex : ∃ (idx_g : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)))
                          (q₂ : Bool),
                          (∀ x, C.program.trace Boolean.interpretation x (wiresK idx_g) =
                            xor q₂ (C.program.eval Boolean.interpretation x g₁)) ∧
                          ((q₂ = false ∧ wiresK idx_g = .gate g₁) ∨
                           (q₂ = true ∧ ∃ ug : Fin C.size, wiresK idx_g = .gate ug ∧
                             (C.program.lines ug).op = .not ∧
                             ∃ idxu : Fin (Boolean.signature.Arity (C.program.lines ug).op),
                               (C.program.lines ug).wires idxu = .gate g₁)) := by
                        rcases hk_read.2 with ⟨idx_raw, hdir | ⟨ug, hug_w, hug_not, idxu, hidxu⟩⟩
                        · obtain ⟨idx_g, hidx_g⟩ := line_has_wire_transport hlineK ⟨idx_raw, hdir⟩
                          dsimp only at hidx_g
                          exact ⟨idx_g, false, fun x => by simp [hidx_g], Or.inl ⟨rfl, hidx_g⟩⟩
                        · obtain ⟨idx_g, hidx_g⟩ := line_has_wire_transport hlineK ⟨idx_raw, hug_w⟩
                          dsimp only at hidx_g
                          refine ⟨idx_g, true, fun x => ?_, Or.inr ⟨rfl, ug, hidx_g, hug_not, idxu, hidxu⟩⟩
                          rw [hidx_g, Program.trace_gateWire, Program.gateFunction_apply, ← Program.lines_eval]
                          rcases hlug : C.program.lines ug with ⟨opu, wiresu⟩
                          rw [hlug] at hug_not; dsimp only at hug_not; subst hug_not
                          obtain ⟨idx', h'⟩ := line_has_wire_transport hlug ⟨idxu, hidxu⟩
                          have : idx' = 0 := Subsingleton.elim idx' 0
                          subst this
                          dsimp only at h'
                          simp only [Line.eval, Boolean.interpretation, Function.comp_apply, h',
                            Wire.elim_gate]
                          cases C.program.eval Boolean.interpretation x g₁ <;> rfl
                      rcases hwi_ex with ⟨idx_i, q₁, hwi_eval, hwi_str⟩
                      rcases hwg_ex with ⟨idx_g, q₂, hwg_eval, hwg_str⟩
                      -- Prove `wiresK idx_i ≠ wiresK idx_g`, hence `idx_i ≠ idx_g`.
                      have hidx_ne : idx_i ≠ idx_g := by
                        intro hEq
                        have hweq : wiresK idx_i = wiresK idx_g := congrArg wiresK hEq
                        rcases hwi_str with ⟨_, hwi_in⟩ | ⟨_, vi, hvi_w, hvi_not, idxv, hidxv⟩
                        · rcases hwg_str with ⟨_, hwg_g⟩ | ⟨_, ug, hug_w, _, _, _⟩
                          · rw [hwi_in, hwg_g] at hweq; cases hweq
                          · rw [hwi_in, hug_w] at hweq; cases hweq
                        · rcases hwg_str with ⟨_, hwg_g⟩ | ⟨_, ug, hug_w, hug_not, idxu, hidxu⟩
                          · rw [hvi_w, hwg_g] at hweq
                            cases hweq
                            rw [hline₁] at hvi_not; cases isOr <;> simp at hvi_not
                          · rw [hvi_w, hug_w] at hweq
                            cases hweq
                            rcases hlvi : C.program.lines vi with ⟨opv, wiresv⟩
                            rw [hlvi] at hvi_not; dsimp only at hvi_not; subst hvi_not
                            obtain ⟨a1, ha1⟩ := line_has_wire_transport hlvi ⟨idxv, hidxv⟩
                            obtain ⟨a2, ha2⟩ := line_has_wire_transport hlvi ⟨idxu, hidxu⟩
                            have : a1 = a2 := Subsingleton.elim a1 a2
                            rw [this, ha2] at ha1; cases ha1
                      -- Evaluate `k` in terms of `wiresK idx_i` and `wiresK idx_g`.
                      have hk_eval : ∀ x, C.program.eval Boolean.interpretation x k =
                          if isOrK then
                            (xor q₁ (x i) || xor q₂ (C.program.eval Boolean.interpretation x g₁))
                          else
                            (xor q₁ (x i) && xor q₂ (C.program.eval Boolean.interpretation x g₁)) := by
                        intro x
                        rw [← Program.lines_eval, hlineK]
                        have har : Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and) = 2 := by
                          cases isOrK <;> rfl
                        have hpair : (idx_i.val = 0 ∧ idx_g.val = 1) ∨ (idx_i.val = 1 ∧ idx_g.val = 0) := by
                          have h1 : idx_i.val < 2 := har ▸ idx_i.isLt
                          have h2 : idx_g.val < 2 := har ▸ idx_g.isLt
                          have h3 : idx_i.val ≠ idx_g.val := fun h => hidx_ne (Fin.ext h)
                          omega
                        cases isOrK
                        · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval, Boolean.interpretation]
                          rcases hpair with ⟨hi0, hg1⟩ | ⟨hi1, hg0⟩
                          · have e0 : (0 : Fin 2) = idx_i := Fin.ext hi0.symm
                            have e1 : (1 : Fin 2) = idx_g := Fin.ext hg1.symm
                            rw [e0, e1]
                            exact congrArg₂ (· && ·) (hwi_eval x) (hwg_eval x)
                          · have e0 : (0 : Fin 2) = idx_g := Fin.ext hg0.symm
                            have e1 : (1 : Fin 2) = idx_i := Fin.ext hi1.symm
                            rw [e0, e1]
                            exact (congrArg₂ (· && ·) (hwg_eval x) (hwi_eval x)).trans (Bool.and_comm _ _)
                        · simp only [↓reduceIte, Line.eval, Boolean.interpretation]
                          rcases hpair with ⟨hi0, hg1⟩ | ⟨hi1, hg0⟩
                          · have e0 : (0 : Fin 2) = idx_i := Fin.ext hi0.symm
                            have e1 : (1 : Fin 2) = idx_g := Fin.ext hg1.symm
                            rw [e0, e1]
                            exact congrArg₂ (· || ·) (hwi_eval x) (hwg_eval x)
                          · have e0 : (0 : Fin 2) = idx_g := Fin.ext hg0.symm
                            have e1 : (1 : Fin 2) = idx_i := Fin.ext hi1.symm
                            rw [e0, e1]
                            exact (congrArg₂ (· || ·) (hwg_eval x) (hwi_eval x)).trans (Bool.or_comm _ _)
                      -- Truth-table 4-way split on `(q₁ == xor q₂ p₁)` and `(isOrK == xor q₂ isOr)`!
                      let effP₁ := xor q₂ p₁
                      let effP₂ := xor q₂ p₂
                      let effIsOr := xor q₂ isOr
                      by_cases hqeq : q₁ = effP₁
                      · by_cases hopeq : isOrK = effIsOr
                        · -- Subcase 1: `k ≡ wiresK idx_g` (strictly earlier)!
                          apply hno_equiv_earlier k (wiresK idx_g)
                            (wireLt_of_lines_eq C.program k hlineK idx_g)
                          intro x
                          change C.program.trace Boolean.interpretation x (wiresK idx_g) =
                            C.program.eval Boolean.interpretation x k
                          rw [hwg_eval x, hk_eval x, hg₁_eval x, hp₁_eval x, hp₂_eval x]
                          dsimp only [effP₁, effIsOr] at hqeq hopeq
                          cases isOr <;> cases isOrK <;> cases q₂ <;> cases q₁ <;> cases p₁ <;>
                            cases p₂ <;> cases x i <;> cases x j <;> simp at hqeq hopeq ⊢
                        · -- Subcase 2: `k ≡ wiresK idx_i` (strictly earlier)!
                          apply hno_equiv_earlier k (wiresK idx_i)
                            (wireLt_of_lines_eq C.program k hlineK idx_i)
                          intro x
                          change C.program.trace Boolean.interpretation x (wiresK idx_i) =
                            C.program.eval Boolean.interpretation x k
                          rw [hwi_eval x, hk_eval x, hg₁_eval x, hp₁_eval x, hp₂_eval x]
                          dsimp only [effP₁, effIsOr] at hqeq hopeq
                          cases isOr <;> cases isOrK <;> cases q₂ <;> cases q₁ <;> cases p₁ <;>
                            cases p₂ <;> cases x i <;> cases x j <;> simp at hqeq hopeq ⊢
                      · by_cases hopeq : isOrK = effIsOr
                        · -- Subcase 3: `k ≡ const isOrK`!
                          apply hno_const_gate k isOrK
                          intro x
                          rw [hk_eval x, hg₁_eval x, hp₁_eval x, hp₂_eval x]
                          dsimp only [effP₁, effIsOr] at hqeq hopeq
                          cases isOr <;> cases isOrK <;> cases q₂ <;> cases q₁ <;> cases p₁ <;>
                            cases p₂ <;> cases x i <;> cases x j <;> simp at hqeq hopeq ⊢
                        · -- Subcase 4: `k = (xor q₁ (x i)) ∘_{isOrK} (xor effP₂ (x j))`!
                          -- Prepend `NOT(.input j)` at index `0`, replace `k.succ` in-place,
                          -- neutralize any `NOT(.gate g₁)` consumer, and delete binary gate `g₁.succ`!
                          have hk_simp : ∀ x, C.program.eval Boolean.interpretation x k =
                              if isOrK then (xor q₁ (x i) || xor effP₂ (x j))
                              else (xor q₁ (x i) && xor effP₂ (x j)) := by
                            intro x
                            rw [hk_eval x, hg₁_eval x, hp₁_eval x, hp₂_eval x]
                            dsimp only [effP₁, effP₂, effIsOr] at hqeq hopeq ⊢
                            cases isOr <;> cases isOrK <;> cases q₂ <;> cases q₁ <;> cases p₁ <;>
                              cases p₂ <;> cases x i <;> cases x j <;> simp at hqeq hopeq ⊢
                          let P₁ := prependNotInput j C.program
                          have hP₁_bc : programBinaryGateCount P₁ = bc := by
                            rw [prependNotInput_binaryGateCount, ← hbc]; rfl
                          let wi' : Wire (m + 2) (C.size + 1) := renShiftSucc (m + 2) C.size (wiresK idx_i)
                          let wj' : Wire (m + 2) (C.size + 1) :=
                            if effP₂ then .gate 0 else .input j
                          let newWires : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)) →
                              Wire (m + 2) (C.size + 1) :=
                            fun idx => if idx.val = 0 then wi' else wj'
                          have hlt_new : ∀ idx, wireLt (newWires idx) k.succ := by
                            intro idx
                            dsimp only [newWires]
                            by_cases h0 : idx.val = 0
                            · simp only [h0, ↓reduceIte]
                              have hlt_i := wireLt_of_lines_eq C.program k hlineK idx_i
                              dsimp only [wi']
                              cases hw : wiresK idx_i with
                              | input a => trivial
                              | gate v =>
                                  rw [hw] at hlt_i
                                  change v.val < k.val at hlt_i
                                  change v.val + 1 < k.val + 1
                                  omega
                            · simp only [h0, ↓reduceIte, wj']
                              cases effP₂
                              · simp only [Bool.false_eq_true, ↓reduceIte]; trivial
                              · simp only [↓reduceIte]; change (0 : ℕ) < k.val + 1; omega
                          have heq_new : ∀ x, Line.eval ⟨if isOrK then Boolean.Op.or else Boolean.Op.and, newWires⟩
                              Boolean.interpretation x (P₁.eval Boolean.interpretation x) =
                              P₁.eval Boolean.interpretation x k.succ := by
                            intro x
                            rw [prependNotInput_eval_succ, hk_simp x]
                            have hwi'_ev : P₁.trace Boolean.interpretation x wi' = xor q₁ (x i) := by
                              rw [prependNotInput_trace, hwi_eval x]
                            have hwj'_ev : P₁.trace Boolean.interpretation x wj' = xor effP₂ (x j) := by
                              dsimp only [wj']
                              cases effP₂
                              · simp
                              · simp only [↓reduceIte, Program.trace_gateWire, Program.gateFunction_apply]
                                dsimp only [P₁]
                                rw [prependNotInput_eval_zero]
                                cases x j <;> rfl
                            cases isOrK
                            · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval,
                                Boolean.interpretation, newWires]
                              exact congrArg₂ (· && ·) hwi'_ev hwj'_ev
                            · simp only [↓reduceIte, Line.eval, Boolean.interpretation, newWires]
                              exact congrArg₂ (· || ·) hwi'_ev hwj'_ev
                          obtain ⟨P₂, hP₂_eval, hP₂_k, hP₂_ne⟩ :=
                            exists_replaceLine_of_equiv P₁ k.succ (if isOrK then .or else .and)
                              newWires hlt_new heq_new
                          have hP₂_bc : programBinaryGateCount P₂ = bc := by
                            rw [← hP₁_bc]
                            unfold programBinaryGateCount programBinaryGates
                            congr 1
                            ext v
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                            by_cases hvk : v = k.succ
                            · subst hvk
                              rw [hP₂_k, prependNotInput_lines_succ, Line.mapWires_op, hlineK]
                            · rw [hP₂_ne v hvk]
                          -- Step 1: Neutralize the (at most one) `NOT(.gate g₁)` gate in `P₂` if it exists,
                          -- yielding `P₃` with `g₁.succ` completely dead and `P₃.trace = P₂.trace` on output!
                          have hkill_g₁ : ∃ P₃ : Program Boolean.signature (m + 2) (C.size + 1),
                              (∀ x, P₃.trace Boolean.interpretation x
                                (renShiftSucc (m + 2) C.size (C.outputs 0)) =
                                C.program.trace Boolean.interpretation x (C.outputs 0)) ∧
                              programBinaryGateCount P₃ ≤ bc ∧
                              (P₃.lines g₁.succ).op = (if isOr then .or else .and) ∧
                              (∀ (v : Fin (C.size + 1)) (idx : Fin (Boolean.signature.Arity (P₃.lines v).op)),
                                (P₃.lines v).wires idx ≠ .gate g₁.succ) := by
                            -- Check whether any `NOT(.gate g₁)` gate exists in `C.program`.
                            by_cases hunot : ∃ u : Fin C.size, (C.program.lines u).op = .not ∧
                                ∃ idxu : Fin (Boolean.signature.Arity (C.program.lines u).op),
                                  (C.program.lines u).wires idxu = .gate g₁
                            · rcases hunot with ⟨u, hu_not, idxu, hidxu⟩
                              have hu_ne_k : u ≠ k := by
                                intro hEq; subst hEq; rw [hlineK] at hu_not
                                cases isOrK <;> simp at hu_not
                              have hu_ne_g₁ : u ≠ g₁ := by
                                intro hEq; subst hEq; rw [hline₁] at hu_not
                                cases isOr <;> simp at hu_not
                              -- `u.succ` is DEAD in `P₂`!
                              have hu_dead : ∀ (v : Fin (C.size + 1))
                                  (idx : Fin (Boolean.signature.Arity (P₂.lines v).op)),
                                  (P₂.lines v).wires idx ≠ .gate u.succ := by
                                intro v idx hwire
                                by_cases hvk : v = k.succ
                                · subst hvk
                                  obtain ⟨idx', h'⟩ := line_has_wire_transport hP₂_k ⟨idx, hwire⟩
                                  dsimp only [newWires] at h'
                                  by_cases h0 : idx'.val = 0
                                  · simp only [h0, ↓reduceIte] at h'
                                    rcases hwi_str with ⟨_, hwi_in⟩ | ⟨_, vi, hvi_w, hvi_not, idxvi, hidxvi⟩
                                    · simp only [wi', hwi_in, renShiftSucc, Wire.Renaming.apply_input] at h'
                                      cases h'
                                    · simp only [wi', hvi_w, renShiftSucc, Wire.Renaming.apply_gate] at h'
                                      have hvi_eq : vi = u := Fin.succ_injective _ (Wire.gate.inj h')
                                      subst hvi_eq
                                      rcases hlvi : C.program.lines vi with ⟨opv, wiresv⟩
                                      rw [hlvi] at hvi_not; dsimp only at hvi_not; subst hvi_not
                                      obtain ⟨a1, ha1⟩ := line_has_wire_transport hlvi ⟨idxvi, hidxvi⟩
                                      obtain ⟨a2, ha2⟩ := line_has_wire_transport hlvi ⟨idxu, hidxu⟩
                                      have : a1 = a2 := Subsingleton.elim a1 a2
                                      rw [this, ha2] at ha1; cases ha1
                                  · simp only [h0, ↓reduceIte, wj'] at h'
                                    cases heff : effP₂
                                    · rw [heff] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'; cases h'
                                    · rw [heff] at h'; simp only [↓reduceIte] at h'
                                      exact Fin.succ_ne_zero u (Wire.gate.inj h').symm
                                · obtain ⟨idx', h'⟩ := line_has_wire_transport (hP₂_ne v hvk) ⟨idx, hwire⟩
                                  cases v using Fin.cases with
                                  | zero =>
                                      obtain ⟨idx'', h''⟩ :=
                                        line_has_wire_transport (prependNotInput_lines_zero j C.program)
                                          ⟨idx', h'⟩
                                      cases h''
                                  | succ v' =>
                                      have hv'_ne_k : v' ≠ k := fun h => hvk (congrArg Fin.succ h)
                                      obtain ⟨idx'', h''⟩ :=
                                        line_has_wire_transport (prependNotInput_lines_succ j C.program v')
                                          ⟨idx', h'⟩
                                      obtain ⟨idx₀, hvw⟩ :=
                                        line_mapWires_renShiftSucc_gate (C.program.lines v') idx'' u h''
                                      rcases hopv : (C.program.lines v').op with c | _ | _ | _
                                      · exact hno_const_op v' c hopv
                                      · exact hno_double_not v' u hopv ⟨idx₀, hvw⟩ hu_not
                                      · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                          idx₀, Or.inr ⟨u, hvw, hu_not, idxu, hidxu⟩⟩)
                                      · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                          idx₀, Or.inr ⟨u, hvw, hu_not, idxu, hidxu⟩⟩)
                              -- Replace dead gate `u.succ` by `.const false`!
                              let P₃ := replaceLineWithConst P₂ u.succ false
                              refine ⟨P₃, fun x => ?_, ?_, ?_, fun v idx hwire => ?_⟩
                              · have hout_ne_u : renShiftSucc (m + 2) C.size (C.outputs 0) ≠ .gate u.succ := by
                                  cases hout : C.outputs 0 with
                                  | input _ => simp [renShiftSucc]
                                  | gate w =>
                                      intro hEq
                                      have hwu : w = u := Fin.succ_injective _ (Wire.gate.inj hEq)
                                      subst hwu
                                      exact hnot_g₁_not_out w hu_not ⟨idxu, hidxu⟩ hout
                                rw [replaceDeadLineWithConst_trace P₂ u.succ false hu_dead x _ hout_ne_u]
                                have htr : P₂.trace Boolean.interpretation x
                                    (renShiftSucc (m + 2) C.size (C.outputs 0)) =
                                    P₁.trace Boolean.interpretation x
                                      (renShiftSucc (m + 2) C.size (C.outputs 0)) := by
                                  unfold Program.trace; rw [hP₂_eval x]
                                rw [htr, prependNotInput_trace]
                              · exact le_trans (replaceLineWithConst_binaryGateCount_le P₂ u.succ false)
                                  (le_of_eq hP₂_bc)
                              · have hg₁_ne_u : g₁.succ ≠ u.succ := fun h => hu_ne_g₁ (Fin.succ_injective _ h).symm
                                have hg₁_ne_ks : g₁.succ ≠ k.succ := fun h => hg₁_ne_k (Fin.succ_injective _ h)
                                rw [replaceLineWithConst_lines_ne P₂ u.succ g₁.succ false hg₁_ne_u,
                                  hP₂_ne g₁.succ hg₁_ne_ks, prependNotInput_lines_succ,
                                  Line.mapWires_op, hline₁]
                              · by_cases hvu : v = u.succ
                                · subst hvu
                                  have hopc := replaceLineWithConst_lines_op P₂ u.succ false
                                  rcases hlc : P₃.lines u.succ with ⟨opc, wiresc⟩
                                  rw [hlc] at hopc; dsimp only at hopc; subst hopc
                                  obtain ⟨idx', _⟩ := line_has_wire_transport hlc ⟨idx, hwire⟩
                                  exact Fin.elim0 idx'
                                · obtain ⟨idx₁, h₁⟩ := line_has_wire_transport
                                    (replaceLineWithConst_lines_ne P₂ u.succ v false hvu) ⟨idx, hwire⟩
                                  by_cases hvk : v = k.succ
                                  · subst hvk
                                    obtain ⟨idx', h'⟩ := line_has_wire_transport hP₂_k ⟨idx₁, h₁⟩
                                    dsimp only [newWires] at h'
                                    by_cases h0 : idx'.val = 0
                                    · simp only [h0, ↓reduceIte] at h'
                                      rcases hwi_str with ⟨_, hwi_in⟩ | ⟨_, vi, hvi_w, hvi_not, _, _⟩
                                      · simp only [wi', hwi_in, renShiftSucc, Wire.Renaming.apply_input] at h'
                                        cases h'
                                      · simp only [wi', hvi_w, renShiftSucc, Wire.Renaming.apply_gate] at h'
                                        have hvi_eq : vi = g₁ := Fin.succ_injective _ (Wire.gate.inj h')
                                        subst hvi_eq; rw [hline₁] at hvi_not
                                        cases isOr <;> simp at hvi_not
                                    · simp only [h0, ↓reduceIte, wj'] at h'
                                      cases heff : effP₂
                                      · rw [heff] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'; cases h'
                                      · rw [heff] at h'; simp only [↓reduceIte] at h'
                                        exact Fin.succ_ne_zero g₁ (Wire.gate.inj h').symm
                                  · obtain ⟨idx₂, h₂⟩ := line_has_wire_transport (hP₂_ne v hvk) ⟨idx₁, h₁⟩
                                    cases v using Fin.cases with
                                    | zero =>
                                        obtain ⟨idx'', h''⟩ :=
                                          line_has_wire_transport (prependNotInput_lines_zero j C.program)
                                            ⟨idx₂, h₂⟩
                                        cases h''
                                    | succ v' =>
                                        have hv'_ne_k : v' ≠ k := fun h => hvk (congrArg Fin.succ h)
                                        have hv'_ne_u : v' ≠ u := fun h => hvu (congrArg Fin.succ h)
                                        obtain ⟨idx'', h''⟩ :=
                                          line_has_wire_transport (prependNotInput_lines_succ j C.program v')
                                            ⟨idx₂, h₂⟩
                                        obtain ⟨idx₀, hvw⟩ :=
                                          line_mapWires_renShiftSucc_gate (C.program.lines v') idx'' g₁ h''
                                        rcases hopv : (C.program.lines v').op with c | _ | _ | _
                                        · exact hno_const_op v' c hopv
                                        · exact hv'_ne_u (hnot_unique v' u (.gate g₁) hopv
                                            ⟨idx₀, hvw⟩ hu_not ⟨idxu, hidxu⟩)
                                        · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                            idx₀, Or.inl hvw⟩)
                                        · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                            idx₀, Or.inl hvw⟩)
                            · -- No `NOT(.gate g₁)` gate exists in `C.program`; `g₁.succ` is ALREADY dead in `P₂`!
                              push Not at hunot
                              refine ⟨P₂, fun x => ?_, le_of_eq hP₂_bc, ?_, fun v idx hwire => ?_⟩
                              · have htr : P₂.trace Boolean.interpretation x
                                    (renShiftSucc (m + 2) C.size (C.outputs 0)) =
                                    P₁.trace Boolean.interpretation x
                                      (renShiftSucc (m + 2) C.size (C.outputs 0)) := by
                                  unfold Program.trace; rw [hP₂_eval x]
                                rw [htr, prependNotInput_trace]
                              · have hg₁_ne_ks : g₁.succ ≠ k.succ := fun h => hg₁_ne_k (Fin.succ_injective _ h)
                                rw [hP₂_ne g₁.succ hg₁_ne_ks, prependNotInput_lines_succ,
                                  Line.mapWires_op, hline₁]
                              · by_cases hvk : v = k.succ
                                · subst hvk
                                  obtain ⟨idx', h'⟩ := line_has_wire_transport hP₂_k ⟨idx, hwire⟩
                                  dsimp only [newWires] at h'
                                  by_cases h0 : idx'.val = 0
                                  · simp only [h0, ↓reduceIte] at h'
                                    rcases hwi_str with ⟨_, hwi_in⟩ | ⟨_, vi, hvi_w, hvi_not, _, _⟩
                                    · simp only [wi', hwi_in, renShiftSucc, Wire.Renaming.apply_input] at h'
                                      cases h'
                                    · simp only [wi', hvi_w, renShiftSucc, Wire.Renaming.apply_gate] at h'
                                      have hvi_eq : vi = g₁ := Fin.succ_injective _ (Wire.gate.inj h')
                                      subst hvi_eq; rw [hline₁] at hvi_not
                                      cases isOr <;> simp at hvi_not
                                  · simp only [h0, ↓reduceIte, wj'] at h'
                                    cases heff : effP₂
                                    · rw [heff] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'; cases h'
                                    · rw [heff] at h'; simp only [↓reduceIte] at h'
                                      exact Fin.succ_ne_zero g₁ (Wire.gate.inj h').symm
                                · obtain ⟨idx₂, h₂⟩ := line_has_wire_transport (hP₂_ne v hvk) ⟨idx, hwire⟩
                                  cases v using Fin.cases with
                                  | zero =>
                                      obtain ⟨idx'', h''⟩ :=
                                        line_has_wire_transport (prependNotInput_lines_zero j C.program)
                                          ⟨idx₂, h₂⟩
                                      cases h''
                                  | succ v' =>
                                      have hv'_ne_k : v' ≠ k := fun h => hvk (congrArg Fin.succ h)
                                      obtain ⟨idx'', h''⟩ :=
                                        line_has_wire_transport (prependNotInput_lines_succ j C.program v')
                                          ⟨idx₂, h₂⟩
                                      obtain ⟨idx₀, hvw⟩ :=
                                        line_mapWires_renShiftSucc_gate (C.program.lines v') idx'' g₁ h''
                                      rcases hopv : (C.program.lines v').op with c | _ | _ | _
                                      · exact hno_const_op v' c hopv
                                      · exact hunot v' hopv idx₀ hvw
                                      · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                          idx₀, Or.inl hvw⟩)
                                      · exact hv'_ne_k (hk_unique v' ⟨by simp [hopv, isBinaryOp],
                                          idx₀, Or.inl hvw⟩)
                          -- Step 2: Delete dead binary gate `g₁.succ` from `P₃`, strictly dropping `binaryGateCount`!
                          rcases hkill_g₁ with ⟨P₃, hP₃_out, hP₃_bc, hP₃_g₁_op, hP₃_dead⟩
                          obtain ⟨k₄, hk₄, P₄, ρ₄, hρ₄, hP₄_bc⟩ :=
                            exists_deleteDeadGate_bin P₃ g₁.succ (by omega) hP₃_dead
                          let C' : BoolCircuit (m + 2) 1 :=
                            ⟨P₄, fun _ => ρ₄ (renShiftSucc (m + 2) C.size (C.outputs 0))⟩
                          have hout_ne_g₁s : renShiftSucc (m + 2) C.size (C.outputs 0) ≠ .gate g₁.succ := by
                            cases hout : C.outputs 0 with
                            | input _ => simp [renShiftSucc]
                            | gate w =>
                                intro hEq
                                have hwg : w = g₁ := Fin.succ_injective _ (Wire.gate.inj hEq)
                                subst hwg; exact hg₁_not_out hout
                          have hC'_eval : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                            intro x
                            change P₄.trace Boolean.interpretation x
                              (ρ₄ (renShiftSucc (m + 2) C.size (C.outputs 0))) = _
                            rw [hρ₄ x _ hout_ne_g₁s, hP₃_out x]
                            exact hcomp x
                          have hC'_bc_lt : binaryGateCount C' < bc := by
                            have hg₁_bin' : isBinaryOp (P₃.lines g₁.succ).op = true := by
                              rw [hP₃_g₁_op]; cases isOr <;> rfl
                            simp only [hg₁_bin', ↓reduceIte] at hP₄_bc
                            change programBinaryGateCount P₄ < bc
                            omega
                          exact hlt_bc ⟨C', b, hC'_bc_lt, hC'_eval⟩

/-! ## 3. Part 2 — Tight De Morgan Parity Upper Bound & Exact Red'kin (1973) `4 * (n - 1)` Lower Bound -/

/-! ### 3a. Explicit `4 * (n - 1)`-Gate (`3 * (n - 1)`-Binary-Gate) De Morgan Parity Circuit -/

/-- Append 4 De Morgan gates (`and`, `or`, `not`, `and`) computing
`xor w₁ w₂ = (w₁ ∨ w₂) ∧ ¬(w₁ ∧ w₂)` (3 binary gates + 1 unary `.not` gate). -/
def appendXor {n g : ℕ} (p : Program Boolean.signature n g) (w₁ w₂ : Wire n g) :
    Program Boolean.signature n (g + 4) :=
  let p1 : Program Boolean.signature n (g + 1) :=
    p.gate ⟨.and, fun idx => if idx.val = 0 then w₁ else w₂⟩
  let p2 : Program Boolean.signature n (g + 2) :=
    p1.gate ⟨.or, fun idx => if idx.val = 0 then w₁.castSucc else w₂.castSucc⟩
  let p3 : Program Boolean.signature n (g + 3) :=
    p2.gate ⟨.not, fun _ => .gate (Fin.last g).castSucc⟩
  p3.gate ⟨.and, fun idx =>
    if idx.val = 0 then .gate (Fin.last (g + 1)).castSucc else .gate (Fin.last (g + 2))⟩

private theorem appendXor_eval_last {n g : ℕ} (p : Program Boolean.signature n g)
    (w₁ w₂ : Wire n g) (x : Fin n → Bool) :
    (appendXor p w₁ w₂).eval Boolean.interpretation x (Fin.last (g + 3)) =
      xor (p.trace Boolean.interpretation x w₁) (p.trace Boolean.interpretation x w₂) := by
  unfold appendXor
  let p1 : Program Boolean.signature n (g + 1) :=
    p.gate ⟨.and, fun idx => if idx.val = 0 then w₁ else w₂⟩
  let p2 : Program Boolean.signature n (g + 2) :=
    p1.gate ⟨.or, fun idx => if idx.val = 0 then w₁.castSucc else w₂.castSucc⟩
  let p3 : Program Boolean.signature n (g + 3) :=
    p2.gate ⟨.not, fun _ => .gate (Fin.last g).castSucc⟩
  have h0 : ((0 : Fin 2).val = 0) := rfl
  have h1v : ¬ ((1 : Fin 2).val = 0) := by decide
  have h1 : p1.eval Boolean.interpretation x (Fin.last g) =
      (p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) := by
    simp only [p1, Program.eval_gate_last, Line.eval, Boolean.interpretation, Function.comp_apply,
      h0, h1v, ↓reduceIte]
    rfl
  have h2 : p2.eval Boolean.interpretation x (Fin.last (g + 1)) =
      (p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) := by
    simp only [p2, Program.eval_gate_last, Line.eval, Boolean.interpretation, Function.comp_apply,
      h0, h1v, ↓reduceIte]
    change (p1.trace Boolean.interpretation x w₁.castSucc ||
      p1.trace Boolean.interpretation x w₂.castSucc) = _
    rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
  have h3 : p3.eval Boolean.interpretation x (Fin.last (g + 2)) =
      !(p.trace Boolean.interpretation x w₁ && p.trace Boolean.interpretation x w₂) := by
    simp only [p3, Program.eval_gate_last, Line.eval, Boolean.interpretation, Function.comp_apply,
      Wire.elim_gate, p2, Program.eval_gate_castSucc, h1]
  change (p3.gate ⟨.and, fun idx =>
    if idx.val = 0 then .gate (Fin.last (g + 1)).castSucc else .gate (Fin.last (g + 2))⟩).eval
      Boolean.interpretation x (Fin.last (g + 3)) = _
  simp only [Program.eval_gate_last, Line.eval, Boolean.interpretation, Function.comp_apply,
    h0, h1v, ↓reduceIte, Wire.elim_gate, h3]
  have h4 : p3.eval Boolean.interpretation x (Fin.last (g + 1)).castSucc =
      (p.trace Boolean.interpretation x w₁ || p.trace Boolean.interpretation x w₂) := by
    simp only [p3, Program.eval_gate_castSucc, h2]
  rw [h4]
  cases p.trace Boolean.interpretation x w₁ <;> cases p.trace Boolean.interpretation x w₂ <;> rfl

private theorem appendXor_binaryGateCount {n g : ℕ} (p : Program Boolean.signature n g)
    (w₁ w₂ : Wire n g) :
    programBinaryGateCount (appendXor p w₁ w₂) = programBinaryGateCount p + 3 := by
  unfold appendXor
  simp only [programBinaryGateCount_gate, isBinaryOp, Bool.false_eq_true, ↓reduceIte]

/-- Output wire of the `k`-step iterative De Morgan parity program on `n` inputs (`k < n`). -/
def parityDeMorganWire (n : ℕ) : ∀ (k : ℕ), k < n → Wire n (4 * k)
  | 0, hk => .input ⟨0, hk⟩
  | k' + 1, _ => .gate (Fin.last (4 * k' + 3))

/-- Iterative De Morgan `Program` computing `x_0 ⊕ ... ⊕ x_k` in `4 * k` gates (`3 * k` binary). -/
def parityDeMorganProg (n : ℕ) : ∀ (k : ℕ), k < n → Program Boolean.signature n (4 * k)
  | 0, _ => Program.empty
  | k + 1, hk =>
      appendXor (parityDeMorganProg n k (by omega))
        (parityDeMorganWire n k (by omega))
        (.input ⟨k + 1, hk⟩)

private theorem parityDeMorganProg_binaryGateCount (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n),
      programBinaryGateCount (parityDeMorganProg n k hk) = 3 * k
  | 0, _ => programBinaryGateCount_empty
  | k + 1, hk => by
      simp only [parityDeMorganProg, appendXor_binaryGateCount,
        parityDeMorganProg_binaryGateCount n k (by omega)]
      omega

private theorem parityDeMorganProg_eval (n : ℕ) (x : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k < n),
      (parityDeMorganProg n k hk).trace Boolean.interpretation x (parityDeMorganWire n k hk) =
        ((List.finRange n).take (k + 1)).foldl (fun acc i => xor acc (x i)) false
  | 0, hk => by
      have hlen : 0 < (List.finRange n).length := by simp [hk]
      have htake : (List.finRange n).take 1 = [⟨0, hk⟩] := by
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      rw [htake]
      simp [parityDeMorganProg, parityDeMorganWire]
  | k + 1, hk => by
      have hlen : k + 1 < (List.finRange n).length := by simp [hk]
      have htake : (List.finRange n).take (k + 2) =
          (List.finRange n).take (k + 1) ++ [⟨k + 1, hk⟩] := by
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih := parityDeMorganProg_eval n x k (by omega)
      change (appendXor (parityDeMorganProg n k (by omega))
        (parityDeMorganWire n k (by omega)) (.input ⟨k + 1, hk⟩)).trace
        Boolean.interpretation x (.gate (Fin.last (4 * k + 3))) = _
      rw [Program.trace_gateWire, Program.gateFunction_apply, appendXor_eval_last,
        Program.trace_input, ih]

/-- Explicit optimal De Morgan `BoolCircuit n 1` computing `parityFn n` using
`x ⊕ y = (x ∨ y) ∧ ¬(x ∧ y)`: for all `n ≥ 1`, its size is `4 * (n - 1)` and its binary gate
count is `3 * (n - 1)`, matching Red'kin's and Schnorr's lower bounds identically. -/
def parityDeMorganCircuit : (n : ℕ) → BoolCircuit n 1
  | 0 => ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ => .gate (Fin.last 0)⟩
  | m + 1 =>
      ⟨parityDeMorganProg (m + 1) m (by omega),
       fun _ => parityDeMorganWire (m + 1) m (by omega)⟩

theorem parityDeMorganCircuit_eval (n : ℕ) (x : Fin n → Bool) :
    evalBool (parityDeMorganCircuit n) x 0 = AC0Floor.parityFn n x := by
  cases n with
  | zero =>
      change (Program.empty.gate (⟨Boolean.Op.const false, Fin.elim0⟩ : Line Boolean.signature 0 0)).eval
        Boolean.interpretation x (Fin.last 0) = parityFn 0 x
      rw [Program.eval_gate_last]
      rfl
  | succ m =>
      change (parityDeMorganProg (m + 1) m (by omega)).trace Boolean.interpretation x
        (parityDeMorganWire (m + 1) m (by omega)) = parityFn (m + 1) x
      rw [parityDeMorganProg_eval (m + 1) x m (by omega)]
      have htake : (List.finRange (m + 1)).take (m + 1) = List.finRange (m + 1) := by
        rw [List.take_of_length_le (by simp)]
      rw [htake]
      rfl

theorem parityDeMorganCircuit_size (n : ℕ) (hn : 1 ≤ n) :
    (parityDeMorganCircuit n).size = 4 * (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem parityDeMorganCircuit_binaryGateCount (n : ℕ) :
    binaryGateCount (parityDeMorganCircuit n) = 3 * (n - 1) := by
  cases n with
  | zero =>
      simp [parityDeMorganCircuit, binaryGateCount, programBinaryGateCount_gate,
        programBinaryGateCount_empty, isBinaryOp]
  | succ m =>
      simpa [parityDeMorganCircuit, binaryGateCount] using
        parityDeMorganProg_binaryGateCount (m + 1) m (by omega)

/-! ### 3b. Exact Red'kin (1973) `4 * (n - 1)` De Morgan Total-Gate Lower Bound -/

/-- **Exact Red'kin (1973) `4 * (n - 1)` De Morgan Lower Bound for Parity:**
For every `n : ℕ`, `b : Bool`, and `C : BoolCircuit n 1` computing `x ↦ xor b (parityFn n x)` over
the `Cslib` `{AND, OR, NOT}` basis, **`4 * (n - 1) ≤ C.size`** (matching `parityDeMorganCircuit`
identically for every `n ≥ 1`). -/
theorem redkin_parity_size_ge :
    ∀ (n : ℕ) (b : Bool) (C : BoolCircuit n 1),
      (∀ x : Fin n → Bool, evalBool C x 0 = xor b (AC0Floor.parityFn n x)) →
      4 * (n - 1) ≤ C.size := by
  intro n
  induction n with
  | zero => intro _ _ _; omega
  | succ n ih =>
      cases n with
      | zero => intro _ _ _; omega
      | succ m =>
          intro b C hcomp
          suffices hstrong : ∀ (s : ℕ) (b : Bool) (C : BoolCircuit (m + 2) 1),
              C.size = s →
              (∀ x : Fin (m + 2) → Bool, evalBool C x 0 = xor b (parityFn (m + 2) x)) →
              4 * (m + 1) ≤ s from
            hstrong C.size b C rfl hcomp
          intro s
          induction s using Nat.strong_induction_on with
          | ind s ihs =>
              intro b C hsize hcomp
              by_cases hmin : ∃ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                  C'.size < s ∧ ∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)
              · rcases hmin with ⟨C', b', hlt, hcomp'⟩
                have := ihs C'.size hlt b' C' rfl hcomp'
                omega
              have hno_smaller : ∀ (C' : BoolCircuit (m + 2) 1) (b' : Bool),
                  (∀ x, evalBool C' x 0 = xor b' (parityFn (m + 2) x)) →
                  s ≤ C'.size := by
                intro C' b' hcomp'
                by_contra hlt
                exact hmin ⟨C', b', by omega, hcomp'⟩
              -- P1: No constant gate (hence no `.const` op).
              have hno_const_gate : ∀ (u : Fin C.size) (c : Bool),
                  ¬ (∀ x, C.program.eval Boolean.interpretation x u = c) := by
                intro u c hconst
                let p' := replaceLineWithConst C.program u c
                let C1 : BoolCircuit (m + 2) 1 := ⟨p', C.outputs⟩
                have hC1_eval : ∀ x, evalBool C1 x 0 = evalBool C x 0 := by
                  intro x
                  simp only [C1, evalBool, Circuit.eval, Function.comp_apply, Program.trace]
                  rw [replaceLineWithConst_eval C.program u c hconst x]
                let C2 := boolCircuit_substPosConst C1 Sum.inr
                have hC2_eval : ∀ x, evalBool C2 x 0 = xor b (parityFn (m + 2) x) := by
                  intro x
                  rw [eval_boolCircuit_substPosConst]
                  have hin : evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) x = x := rfl
                  rw [hin, hC1_eval, hcomp]
                have hnc : ∃ y₁ y₂ : Fin (m + 2) → Bool,
                    evalBool C1 (evalInMap Sum.inr y₁) 0 ≠ evalBool C1 (evalInMap Sum.inr y₂) 0 := by
                  obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 2) (by omega) b
                  refine ⟨y₁, y₂, ?_⟩
                  have hin : ∀ y, evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) y = y :=
                    fun _ => rfl
                  rw [hin, hin, hC1_eval, hC1_eval, hcomp, hcomp]
                  exact hne
                have hacc := size_boolCircuit_substPosConst_of_nonconst C1 Sum.inr hnc
                have hop : (p'.lines u).op = .const c := replaceLineWithConst_lines_op C.program u c
                have helim := (simplifyProgram_elim_of_const_op Sum.inr p' u c hop).1
                have hcard : 1 ≤ (simplifyProgram Sum.inr p').eliminated.card :=
                  Finset.card_pos.mpr ⟨u, helim⟩
                have hle := hno_smaller C2 b hC2_eval
                change C2.size + (simplifyProgram Sum.inr p').eliminated.card = C.size at hacc
                omega
              have hno_const_op : ∀ (u : Fin C.size) (c : Bool),
                  (C.program.lines u).op ≠ .const c := by
                intro u c hop
                apply hno_const_gate u c
                intro x
                rw [← Program.lines_eval]
                rcases hline : C.program.lines u with ⟨op, wires⟩
                rw [hline] at hop; dsimp only at hop; subst hop; rfl
              -- P2: No gate computes the same function as a strictly earlier wire.
              have hno_equiv_earlier : ∀ (u : Fin C.size) (w_rep : Wire (m + 2) C.size),
                  wireLt w_rep u →
                  ¬ (∀ x, C.program.trace Boolean.interpretation x w_rep =
                      C.program.trace Boolean.interpretation x (.gate u)) := by
                intro u w_rep hlt heq
                obtain ⟨k, hk, q, ρ, hρ⟩ :=
                  exists_deleteGate_of_equiv Boolean.interpretation C.program u w_rep hlt heq
                let C' : BoolCircuit (m + 2) 1 := ⟨q, ρ ∘ C.outputs⟩
                have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                  intro x
                  change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                  rw [hρ x (C.outputs 0)]; exact hcomp x
                have hle := hno_smaller C' b hcomp'
                change s ≤ k at hle; omega
              -- P3: Every gate is used (either as output or by a later gate).
              have hgate_used : ∀ u : Fin C.size,
                  C.outputs 0 = .gate u ∨
                  ∃ (v : Fin C.size) (idx : Fin (Boolean.signature.Arity (C.program.lines v).op)),
                    (C.program.lines v).wires idx = .gate u := by
                intro u
                by_contra hunused
                push Not at hunused
                rcases hunused with ⟨hout_ne, hdead⟩
                obtain ⟨k, hk, q, ρ, hρ⟩ :=
                  exists_deleteDeadGate Boolean.interpretation C.program u (by omega) hdead
                let C' : BoolCircuit (m + 2) 1 := ⟨q, ρ ∘ C.outputs⟩
                have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                  intro x
                  change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                  rw [hρ x (C.outputs 0) hout_ne]; exact hcomp x
                have hle := hno_smaller C' b hcomp'
                change s ≤ k at hle; omega
              -- P4: Every `.not` gate MUST have a direct consumer in `C.program` (cannot be used ONLY as output!).
              have hnot_has_consumer : ∀ u : Fin C.size,
                  (C.program.lines u).op = .not →
                  ∃ (v : Fin C.size) (idx : Fin (Boolean.signature.Arity (C.program.lines v).op)),
                    (C.program.lines v).wires idx = .gate u := by
                intro u hu_not
                by_contra hdead
                push Not at hdead
                have hout_u : C.outputs 0 = .gate u := by
                  rcases hgate_used u with hout | ⟨v, idx, hidx⟩
                  · exact hout
                  · exact absurd hidx (hdead v idx)
                rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                rw [hlu] at hu_not; dsimp only at hu_not; subst hu_not
                have hw0_ne : wiresu 0 ≠ .gate u := by
                  intro hEq
                  have hlt := program_lines_gate_lt_of_eq C.program u hlu 0 u hEq
                  exact Nat.lt_irrefl _ hlt
                obtain ⟨k, hk, q, ρ, hρ⟩ :=
                  exists_deleteDeadGate Boolean.interpretation C.program u (by omega) hdead
                let C' : BoolCircuit (m + 2) 1 := ⟨q, fun _ => ρ (wiresu 0)⟩
                have hcomp' : ∀ x, evalBool C' x 0 = xor (!b) (parityFn (m + 2) x) := by
                  intro x
                  change q.trace Boolean.interpretation x (ρ (wiresu 0)) = _
                  rw [hρ x (wiresu 0) hw0_ne]
                  have hev := hcomp x
                  simp only [evalBool, Circuit.eval, Function.comp_apply, hout_u,
                    Program.trace_gateWire, Program.gateFunction_apply] at hev
                  rw [← Program.lines_eval, hlu] at hev
                  have hev' : (!(C.program.trace Boolean.interpretation x (wiresu 0))) =
                      xor b (parityFn (m + 2) x) := hev
                  cases b <;> cases hp : parityFn (m + 2) x <;>
                    cases hw : C.program.trace Boolean.interpretation x (wiresu 0) <;>
                    simp [hp, hw] at hev' ⊢
                have hle := hno_smaller C' (!b) hcomp'
                change s ≤ k at hle; omega
              -- P5: No double negation.
              have hno_double_not : ∀ (u v : Fin C.size),
                  (C.program.lines u).op = .not →
                  (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                    (C.program.lines u).wires idx = .gate v) →
                  (C.program.lines v).op ≠ .not := by
                intro u v hu_not ⟨idxu, hidxu⟩ hv_not
                rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                rw [hlu] at hu_not; rw [hlv] at hv_not
                dsimp only at hu_not hv_not; subst hu_not; subst hv_not
                have hwu0 : wiresu 0 = .gate v := by
                  obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                  have : idx' = 0 := Subsingleton.elim idx' 0
                  rwa [← this]
                have hvlt : v.val < u.val :=
                  program_lines_gate_lt_of_eq C.program u hlu 0 v hwu0
                have hlt_w : wireLt (wiresv 0) u := by
                  cases hw : wiresv 0 with
                  | input _ => trivial
                  | gate v' =>
                      exact lt_trans (program_lines_gate_lt_of_eq C.program v hlv 0 v' hw) hvlt
                apply hno_equiv_earlier u (wiresv 0) hlt_w
                intro x
                change C.program.trace Boolean.interpretation x (wiresv 0) =
                  C.program.eval Boolean.interpretation x u
                rw [← Program.lines_eval, hlu]
                simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwu0,
                  Wire.elim_gate]
                rw [← Program.lines_eval, hlv]
                simp only [Line.eval, Boolean.interpretation, Function.comp_apply, Bool.not_not]
                rfl
              -- P6: Win immediately once restricting `var := val` eliminates `≥ 4` gates!
              have hwin_of_elim4 : ∀ (var : Fin (m + 2)) (val : Bool),
                  4 ≤ (simplifyProgram (restrictInMap var val) C.program).eliminated.card →
                  4 * (m + 1) ≤ s := by
                intro var val helim4
                let D := boolCircuit_restrict C var val
                have hD_eval : ∀ y : Fin (m + 1) → Bool,
                    evalBool D y 0 = xor (xor b val) (parityFn (m + 1) y) := by
                  intro y
                  rw [eval_boolCircuit_restrict, hcomp, parityFn_insertBit]
                  cases b <;> cases val <;> cases parityFn (m + 1) y <;> rfl
                have hnc : ∃ y₁ y₂ : Fin (m + 1) → Bool,
                    evalBool C (insertBit var val y₁) 0 ≠ evalBool C (insertBit var val y₂) 0 := by
                  obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 1) (by omega) (xor b val)
                  refine ⟨y₁, y₂, ?_⟩
                  rw [← eval_boolCircuit_restrict, ← eval_boolCircuit_restrict,
                    hD_eval y₁, hD_eval y₂]
                  exact hne
                have hacc := size_boolCircuit_restrict_of_nonconst C var val hnc
                have hD_lb : 4 * m ≤ D.size := by
                  simpa using ih (xor b val) D hD_eval
                change D.size + (simplifyProgram (restrictInMap var val) C.program).eliminated.card = C.size at hacc
                omega
              -- P7: Any gate simplified to constant under `restrictInMap var val` cannot be output,
              -- hence has a direct consumer that is also eliminated!
              have hconst_has_consumer : ∀ (var : Fin (m + 2)) (val : Bool) (u : Fin C.size) (c : Bool),
                  (simplifyProgram (restrictInMap var val) C.program).env (.gate u) = .inl c →
                  ∃ (u' : Fin C.size) (idx : Fin (Boolean.signature.Arity (C.program.lines u').op)),
                    (C.program.lines u').wires idx = .gate u ∧
                    u' ∈ (simplifyProgram (restrictInMap var val) C.program).eliminated := by
                intro var val u c huc
                have hu_not_out : C.outputs 0 ≠ .gate u := by
                  intro hout
                  obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 1) (by omega) (xor b val)
                  have hev : ∀ y : Fin (m + 1) → Bool,
                      evalBool C (insertBit var val y) 0 = c := by
                    intro y
                    have hs := simplifyProgram_eval (restrictInMap var val) C.program y (C.outputs 0)
                    have heq : (simplifyProgram (restrictInMap var val) C.program).env (C.outputs 0) =
                        .inl c := by rw [hout]; exact huc
                    rw [heq, evalInMap_restrictInMap] at hs
                    simp only [evalSymWire] at hs
                    exact hs.symm
                  have h1 : xor (xor b val) (parityFn (m + 1) y₁) = c := by
                    have h := hcomp (insertBit var val y₁)
                    rw [hev y₁, parityFn_insertBit] at h
                    cases b <;> cases val <;> cases hp : parityFn (m + 1) y₁ <;> cases c <;>
                      simp [hp] at h ⊢
                  have h2 : xor (xor b val) (parityFn (m + 1) y₂) = c := by
                    have h := hcomp (insertBit var val y₂)
                    rw [hev y₂, parityFn_insertBit] at h
                    cases b <;> cases val <;> cases hp : parityFn (m + 1) y₂ <;> cases c <;>
                      simp [hp] at h ⊢
                  exact hne (h1.trans h2.symm)
                rcases hgate_used u with hout | ⟨u', idx, hidx⟩
                · exact absurd hout hu_not_out
                · exact ⟨u', idx, hidx, simplifyProgram_elim_of_const_arg (restrictInMap var val)
                    C.program u' idx c (by rw [hidx]; exact huc)⟩
              -- P8: If `x var = c → eval x u = c`, no gate reads BOTH `.input var` and `.gate u`.
              have hno_reads_input_and_implied : ∀ (var : Fin (m + 2)) (u h : Fin C.size) (c : Bool),
                  (∀ x, x var = c → C.program.eval Boolean.interpretation x u = c) →
                  (∃ idx₁ : Fin (Boolean.signature.Arity (C.program.lines h).op),
                    (C.program.lines h).wires idx₁ = .input var) →
                  (∃ idx₂ : Fin (Boolean.signature.Arity (C.program.lines h).op),
                    (C.program.lines h).wires idx₂ = .gate u) →
                  False := by
                intro var u h c himp ⟨idx₁, hidx₁⟩ ⟨idx₂, hidx₂⟩
                rcases hlineh : C.program.lines h with ⟨oph, wiresh⟩
                obtain ⟨a₁, ha₁⟩ := line_has_wire_transport hlineh ⟨idx₁, hidx₁⟩
                obtain ⟨a₂, ha₂⟩ := line_has_wire_transport hlineh ⟨idx₂, hidx₂⟩
                dsimp only at ha₁ ha₂
                have hult : u.val < h.val := program_lines_gate_lt_of_eq C.program h hlineh a₂ u ha₂
                cases oph with
                | const _ => exact Fin.elim0 a₁
                | not =>
                    have : a₁ = a₂ := Subsingleton.elim a₁ a₂
                    rw [this, ha₂] at ha₁; cases ha₁
                | and =>
                    have hne_a : a₁ ≠ a₂ := fun hEq => by rw [hEq, ha₂] at ha₁; cases ha₁
                    have hpair : (wiresh 0 = .input var ∧ wiresh 1 = .gate u) ∨
                        (wiresh 0 = .gate u ∧ wiresh 1 = .input var) := by
                      rcases a₁ with ⟨v1, hv1⟩; rcases a₂ with ⟨v2, hv2⟩
                      change v1 < 2 at hv1; change v2 < 2 at hv2
                      have hne' : v1 ≠ v2 := fun hEq => hne_a (Fin.ext hEq)
                      have hc : (v1 = 0 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 0) := by omega
                      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact Or.inl ⟨ha₁, ha₂⟩
                      · exact Or.inr ⟨ha₂, ha₁⟩
                    have hhev : ∀ x, C.program.eval Boolean.interpretation x h =
                        (x var && C.program.eval Boolean.interpretation x u) := by
                      intro x; rw [← Program.lines_eval, hlineh]
                      simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
                      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
                      · rw [h0, h1]; rfl
                      · rw [h0, h1]; simp [Bool.and_comm]
                    cases c
                    · apply hno_equiv_earlier h (.gate u) hult
                      intro x
                      change C.program.eval Boolean.interpretation x u =
                        C.program.eval Boolean.interpretation x h
                      rw [hhev x]
                      cases hx : x var
                      · rw [himp x hx]; rfl
                      · simp
                    · apply hno_equiv_earlier h (.input var) trivial
                      intro x
                      change x var = C.program.eval Boolean.interpretation x h
                      rw [hhev x]
                      cases hx : x var
                      · rfl
                      · rw [himp x hx]; rfl
                | or =>
                    have hne_a : a₁ ≠ a₂ := fun hEq => by rw [hEq, ha₂] at ha₁; cases ha₁
                    have hpair : (wiresh 0 = .input var ∧ wiresh 1 = .gate u) ∨
                        (wiresh 0 = .gate u ∧ wiresh 1 = .input var) := by
                      rcases a₁ with ⟨v1, hv1⟩; rcases a₂ with ⟨v2, hv2⟩
                      change v1 < 2 at hv1; change v2 < 2 at hv2
                      have hne' : v1 ≠ v2 := fun hEq => hne_a (Fin.ext hEq)
                      have hc : (v1 = 0 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 0) := by omega
                      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact Or.inl ⟨ha₁, ha₂⟩
                      · exact Or.inr ⟨ha₂, ha₁⟩
                    have hhev : ∀ x, C.program.eval Boolean.interpretation x h =
                        (x var || C.program.eval Boolean.interpretation x u) := by
                      intro x; rw [← Program.lines_eval, hlineh]
                      simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
                      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
                      · rw [h0, h1]; rfl
                      · rw [h0, h1]; simp [Bool.or_comm]
                    cases c
                    · apply hno_equiv_earlier h (.input var) trivial
                      intro x
                      change x var = C.program.eval Boolean.interpretation x h
                      rw [hhev x]
                      cases hx : x var
                      · rw [himp x hx]; rfl
                      · rfl
                    · apply hno_equiv_earlier h (.gate u) hult
                      intro x
                      change C.program.eval Boolean.interpretation x u =
                        C.program.eval Boolean.interpretation x h
                      rw [hhev x]
                      cases hx : x var
                      · simp
                      · rw [himp x hx]; rfl
              -- Existence of a binary gate in `C`, and topologically first binary gate `g`.
              have hex_bin : ∃ u : Fin C.size, isBinaryOp (C.program.lines u).op = true := by
                by_contra hnobin
                push Not at hnobin
                have hsingle : ∀ w : Wire (m + 2) C.size,
                    ∃ (i : Fin (m + 2)) (fl : Bool),
                      ∀ x, C.program.trace Boolean.interpretation x w = xor fl (x i) := by
                  have hgate_single : ∀ k (hk : k < C.size),
                      ∃ (i : Fin (m + 2)) (fl : Bool),
                        ∀ x, C.program.eval Boolean.interpretation x ⟨k, hk⟩ = xor fl (x i) := by
                    intro k
                    induction k using Nat.strong_induction_on with
                    | ind k ihk =>
                        intro hk
                        let u : Fin C.size := ⟨k, hk⟩
                        have hnot_op : (C.program.lines u).op = .not := by
                          have hnb := hnobin u
                          rcases hop : (C.program.lines u).op with c | _ | _ | _
                          · exact absurd hop (hno_const_op u c)
                          · rfl
                          · simp [hop, isBinaryOp] at hnb
                          · simp [hop, isBinaryOp] at hnb
                        rcases hline : C.program.lines u with ⟨op, wires⟩
                        rw [hline] at hnot_op; dsimp only at hnot_op; subst hnot_op
                        have hwire_eval : ∀ x,
                            C.program.eval Boolean.interpretation x u =
                              !(C.program.trace Boolean.interpretation x (wires 0)) := by
                          intro x; rw [← Program.lines_eval, hline]; rfl
                        cases hw : wires 0 with
                        | input a =>
                            refine ⟨a, true, fun x => ?_⟩
                            rw [hwire_eval x, hw]; simp only [Program.trace_input]
                            cases x a <;> rfl
                        | gate v =>
                            have hvlt : v.val < k :=
                              program_lines_gate_lt_of_eq C.program u hline 0 v hw
                            obtain ⟨i, fl, hfl⟩ := ihk v.val hvlt v.isLt
                            refine ⟨i, !fl, fun x => ?_⟩
                            rw [hwire_eval x, hw, Program.trace_gateWire, Program.gateFunction_apply]
                            have hv_eq : (⟨v.val, v.isLt⟩ : Fin C.size) = v := Fin.ext rfl
                            rw [← hv_eq, hfl x]
                            cases fl <;> cases x i <;> rfl
                  intro w
                  cases w with
                  | input i => exact ⟨i, false, fun x => by simp⟩
                  | gate u => exact hgate_single u.val u.isLt
                obtain ⟨i, fl, hfl⟩ := hsingle (C.outputs 0)
                let j : Fin (m + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hji : j ≠ i := by
                  intro hEq; have hv := congrArg Fin.val hEq; dsimp only [j] at hv
                  split_ifs at hv with h0
                  · simp at hv; omega
                  · simp at hv; exact h0 hv.symm
                let x₀ : Fin (m + 2) → Bool := fun _ => false
                let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                  change C.program.trace Boolean.interpretation x₁ (C.outputs 0) =
                    C.program.trace Boolean.interpretation x₀ (C.outputs 0)
                  rw [hfl x₁, hfl x₀]
                  simp only [x₁, hji.symm, ↓reduceIte]
                rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
              let isBinNat : ℕ → Prop := fun k =>
                ∃ hk : k < C.size, isBinaryOp (C.program.lines ⟨k, hk⟩).op = true
              have hex_nat : ∃ k, isBinNat k := by
                rcases hex_bin with ⟨u, hu⟩; exact ⟨u.val, u.isLt, hu⟩
              classical
              let k₁ := Nat.find hex_nat
              rcases Nat.find_spec hex_nat with ⟨hk₁_lt, hg_bin⟩
              let g : Fin C.size := ⟨k₁, hk₁_lt⟩
              have hg_first : ∀ v : Fin C.size, v.val < g.val →
                  (C.program.lines v).op = .not := by
                intro v hvlt
                rcases hop : (C.program.lines v).op with c | _ | _ | _
                · exact absurd hop (hno_const_op v c)
                · rfl
                · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, by simp [hop, isBinaryOp]⟩
                · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, by simp [hop, isBinaryOp]⟩
              have hearlier_lit : ∀ w : Wire (m + 2) C.size, wireLt w g →
                  ∃ (a : Fin (m + 2)) (pol : Bool),
                    (∀ x, C.program.trace Boolean.interpretation x w = xor pol (x a)) ∧
                    ((pol = false ∧ w = .input a) ∨
                     (pol = true ∧ ∃ v : Fin C.size, w = .gate v ∧
                       (C.program.lines v).op = .not ∧
                       ∃ idx : Fin (Boolean.signature.Arity (C.program.lines v).op),
                         (C.program.lines v).wires idx = .input a)) := by
                intro w hwlt
                cases w with
                | input a => exact ⟨a, false, fun x => by simp, Or.inl ⟨rfl, rfl⟩⟩
                | gate v =>
                    have hvlt : v.val < g.val := hwlt
                    have hv_not : (C.program.lines v).op = .not := hg_first v hvlt
                    rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                    rw [hlv] at hv_not; dsimp only at hv_not; subst hv_not
                    cases hw0 : wiresv 0 with
                    | input a =>
                        refine ⟨a, true, fun x => ?_, Or.inr ⟨rfl, v, rfl, by rw [hlv], ?_⟩⟩
                        · change C.program.eval Boolean.interpretation x v = xor true (x a)
                          rw [← Program.lines_eval, hlv]
                          simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                            hw0, Wire.elim_input]
                          cases x a <;> rfl
                        · rw [hlv]; exact ⟨0, hw0⟩
                    | gate v' =>
                        exfalso
                        have hv'lt : v'.val < v.val :=
                          program_lines_gate_lt_of_eq C.program v hlv 0 v' hw0
                        exact hno_double_not v v' (by rw [hlv])
                          (by rw [hlv]; exact ⟨0, hw0⟩)
                          (hg_first v' (lt_trans hv'lt hvlt))
              rcases hlineg : C.program.lines g with ⟨opg, wiresg⟩
              rw [hlineg] at hg_bin; dsimp only at hg_bin
              have hopg_cases : ∃ isOr : Bool, opg = if isOr then .or else .and := by
                cases opg with
                | const _ => simp [isBinaryOp] at hg_bin
                | not => simp [isBinaryOp] at hg_bin
                | and => exact ⟨false, rfl⟩
                | or => exact ⟨true, rfl⟩
              rcases hopg_cases with ⟨isOr, rfl⟩
              let idx0 : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.or else .and)) :=
                ⟨0, by cases isOr <;> decide⟩
              let idx1 : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.or else .and)) :=
                ⟨1, by cases isOr <;> decide⟩
              let w₁ := wiresg idx0
              let w₂ := wiresg idx1
              have hw₁_lt : wireLt w₁ g := wireLt_of_lines_eq C.program g hlineg idx0
              have hw₂_lt : wireLt w₂ g := wireLt_of_lines_eq C.program g hlineg idx1
              have hg_eval : ∀ x, C.program.eval Boolean.interpretation x g =
                  if isOr then
                    (C.program.trace Boolean.interpretation x w₁ ||
                     C.program.trace Boolean.interpretation x w₂)
                  else
                    (C.program.trace Boolean.interpretation x w₁ &&
                     C.program.trace Boolean.interpretation x w₂) := by
                intro x; rw [← Program.lines_eval, hlineg]; cases isOr <;> rfl
              obtain ⟨i, p₁, hp₁_eval, hp₁_str⟩ := hearlier_lit w₁ hw₁_lt
              obtain ⟨j, p₂, hp₂_eval, hp₂_str⟩ := hearlier_lit w₂ hw₂_lt
              have hij : i ≠ j := by
                intro hEq; subst hEq
                by_cases hpol : p₁ = p₂
                · subst hpol
                  apply hno_equiv_earlier g w₁ hw₁_lt
                  intro x
                  change C.program.trace Boolean.interpretation x w₁ =
                    C.program.eval Boolean.interpretation x g
                  rw [hg_eval x, hp₁_eval x, hp₂_eval x]
                  cases isOr <;> cases xor p₁ (x i) <;> rfl
                · apply hno_const_gate g isOr
                  intro x
                  rw [hg_eval x, hp₁_eval x, hp₂_eval x]
                  cases isOr <;> cases p₁ <;> cases p₂ <;> cases x i <;> simp at hpol ⊢
              -- `g` is NOT `C.outputs 0`.
              have hg_not_out : C.outputs 0 ≠ .gate g := by
                intro hout
                let x₀ : Fin (m + 2) → Bool := fun t => if t = i then xor p₁ isOr else false
                let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                have hxi0 : x₀ i = xor p₁ isOr := by simp [x₀]
                have hxi1 : x₁ i = xor p₁ isOr := by simp [x₁, hij, hxi0]
                have hg0 : C.program.eval Boolean.interpretation x₀ g = isOr := by
                  rw [hg_eval x₀, hp₁_eval x₀, hxi0]; cases isOr <;> cases p₁ <;> simp
                have hg1 : C.program.eval Boolean.interpretation x₁ g = isOr := by
                  rw [hg_eval x₁, hp₁_eval x₁, hxi1]; cases isOr <;> cases p₁ <;> simp
                have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                  simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                    Wire.elim_gate, hg0, hg1]
                rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
              -- Symmetric helper: any variable `var` among `{i, j}` has a binary consumer `h ≠ g`!
              have hvar_has_other_bin : ∀ (var other : Fin (m + 2)) (p_oth : Bool),
                  var ≠ other →
                  (∀ x, x other = xor p_oth isOr → C.program.eval Boolean.interpretation x g = isOr) →
                  ∃ h : Fin C.size, h ≠ g ∧ litReads C.program (.input var) h := by
                intro var other p_oth hne hg_ann
                by_contra hno_h
                push Not at hno_h
                have hout_ne_var : C.outputs 0 ≠ .input var := by
                  intro hout
                  let x₀ : Fin (m + 2) → Bool := fun _ => false
                  let x₁ : Fin (m + 2) → Bool := fun t => if t = other then !(x₀ other) else x₀ t
                  have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                      Wire.elim_input, x₁, hne, ↓reduceIte]
                  rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ other] at hsame
                  cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                have hout_ne_notvar : ∀ u : Fin C.size,
                    (C.program.lines u).op = .not →
                    (∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                      (C.program.lines u).wires idx = .input var) →
                    C.outputs 0 ≠ .gate u := by
                  intro u hun ⟨idxu, hidxu⟩ hout
                  have hu_eval : ∀ x, C.program.eval Boolean.interpretation x u = !(x var) := by
                    intro x; rw [← Program.lines_eval]
                    rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                    rw [hlu] at hun; dsimp only at hun; subst hun
                    obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                    have : idx' = 0 := Subsingleton.elim idx' 0
                    subst this; dsimp only at h'
                    simp [Line.eval, Boolean.interpretation, h']
                  let x₀ : Fin (m + 2) → Bool := fun _ => false
                  let x₁ : Fin (m + 2) → Bool := fun t => if t = other then !(x₀ other) else x₀ t
                  have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                      Wire.elim_gate, hu_eval, x₁, hne, ↓reduceIte]
                  rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ other] at hsame
                  cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                let x₀ : Fin (m + 2) → Bool := fun t => if t = other then xor p_oth isOr else false
                let x₁ : Fin (m + 2) → Bool := fun t => if t = var then !(x₀ var) else x₀ t
                have hxo0 : x₀ other = xor p_oth isOr := by simp [x₀]
                have hxo1 : x₁ other = xor p_oth isOr := by simp [x₁, hne.symm, hxo0]
                let isNotV : Fin C.size → Prop := fun u =>
                  (C.program.lines u).op = .not ∧
                  ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
                    (C.program.lines u).wires idx = .input var
                have hall_same : ∀ t (ht : t < C.size), ¬ isNotV ⟨t, ht⟩ →
                    C.program.eval Boolean.interpretation x₁ ⟨t, ht⟩ =
                      C.program.eval Boolean.interpretation x₀ ⟨t, ht⟩ := by
                  intro t
                  induction t using Nat.strong_induction_on with
                  | ind t iht =>
                      intro ht hnotV
                      let u : Fin C.size := ⟨t, ht⟩
                      change C.program.eval Boolean.interpretation x₁ u =
                        C.program.eval Boolean.interpretation x₀ u
                      by_cases hug : u = g
                      · rw [hug, hg_ann x₁ hxo1, hg_ann x₀ hxo0]
                      · rw [← Program.lines_eval, ← Program.lines_eval]
                        unfold Line.eval; congr 1; funext idx; simp only [Function.comp_apply]
                        cases hwi : (C.program.lines u).wires idx with
                        | input a =>
                            have hav : a ≠ var := by
                              intro hEq; subst hEq
                              rcases hopu : (C.program.lines u).op with c | _ | _ | _
                              · exact hno_const_op u c hopu
                              · exact hnotV ⟨hopu, idx, hwi⟩
                              · exact hno_h u hug ⟨by simp [hopu, isBinaryOp], idx, Or.inl hwi⟩
                              · exact hno_h u hug ⟨by simp [hopu, isBinaryOp], idx, Or.inl hwi⟩
                            simp only [Wire.elim_input, x₁, hav, ↓reduceIte]
                        | gate v =>
                            have hvlt : v.val < t := program_lines_gate_lt C.program u idx v hwi
                            have hv_notV : ¬ isNotV v := by
                              rintro ⟨hv_not, idxv, hidxv⟩
                              rcases hopu : (C.program.lines u).op with c | _ | _ | _
                              · exact hno_const_op u c hopu
                              · exact hno_double_not u v hopu ⟨idx, hwi⟩ hv_not
                              · exact hno_h u hug ⟨by simp [hopu, isBinaryOp], idx,
                                  Or.inr ⟨v, hwi, hv_not, idxv, hidxv⟩⟩
                              · exact hno_h u hug ⟨by simp [hopu, isBinaryOp], idx,
                                  Or.inr ⟨v, hwi, hv_not, idxv, hidxv⟩⟩
                            simp only [Wire.elim_gate]
                            exact iht v.val hvlt v.isLt hv_notV
                have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                  simp only [evalBool, Circuit.eval, Function.comp_apply]
                  cases hout : C.outputs 0 with
                  | input a =>
                      have hav : a ≠ var := fun hEq => by subst hEq; exact hout_ne_var hout
                      simp only [Program.trace_input, x₁, hav, ↓reduceIte]
                  | gate u =>
                      have hu_notV : ¬ isNotV u := fun ⟨hun, hex⟩ => hout_ne_notvar u hun hex hout
                      simp only [Program.trace_gateWire, Program.gateFunction_apply]
                      exact hall_same u.val u.isLt hu_notV
                rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ var] at hsame
                cases b <;> cases parityFn (m + 2) x₀ <;> simp at hsame
              -- Helper for CASE 1: if EITHER input wire of `g` is `NOT(.input var)`, win!
              have hcase_not_input : ∀ (var other : Fin (m + 2)) (p_oth : Bool)
                  (v : Fin C.size) (w_oth : Wire (m + 2) C.size),
                  var ≠ other →
                  v.val < g.val →
                  wireLt w_oth g →
                  (C.program.lines v).op = .not →
                  (∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                    (C.program.lines v).wires idxv = .input var) →
                  (∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                    (C.program.lines g).wires idxg = .gate v) →
                  (∀ x, C.program.trace Boolean.interpretation x w_oth = xor p_oth (x other)) →
                  (∀ x, C.program.eval Boolean.interpretation x g =
                    if isOr then (!(x var) || C.program.trace Boolean.interpretation x w_oth)
                    else (!(x var) && C.program.trace Boolean.interpretation x w_oth)) →
                  4 * (m + 1) ≤ s := by
                intro var other p_oth v w_oth hne hv_lt hw_oth_lt hv_not ⟨idxv, hidxv⟩
                  ⟨idxg, hidxg⟩ hw_oth_ev hg_ev_v
                set S := simplifyProgram (restrictInMap var (!isOr)) C.program
                have hvar_c : S.env (.input var) = .inl (!isOr) := by
                  rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                have hv_res := simplifyProgram_not_const (restrictInMap var (!isOr)) C.program v
                  (!isOr) hv_not ⟨idxv, by rw [hidxv]; exact hvar_c⟩
                have hv_elim : v ∈ S.eliminated := hv_res.1
                have hv_c : S.env (.gate v) = .inl isOr := by simpa using hv_res.2
                have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                  cases isOr
                  · exact simplifyProgram_and_false (restrictInMap var true) C.program g
                      (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hv_c⟩
                  · exact simplifyProgram_or_true (restrictInMap var false) C.program g
                      (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hv_c⟩
                -- Split on consumers of `g`!
                by_cases hnot_g : ∃ u : Fin C.size, (C.program.lines u).op = .not ∧
                    ∃ idxu : Fin (Boolean.signature.Arity (C.program.lines u).op),
                      (C.program.lines u).wires idxu = .gate g
                · -- `g` has a `.not` consumer `u` → `u` has consumer `ku` → `{v, g, u, ku}`!
                  rcases hnot_g with ⟨u, hu_not, idxu, hidxu⟩
                  obtain ⟨ku, idxku, hidxku⟩ := hnot_has_consumer u hu_not
                  have hu_res := simplifyProgram_not_const (restrictInMap var (!isOr)) C.program u
                    isOr hu_not ⟨idxu, by rw [hidxu]; exact hg_res.2⟩
                  have hku_elim : ku ∈ S.eliminated :=
                    simplifyProgram_elim_of_const_arg (restrictInMap var (!isOr)) C.program ku
                      idxku (!isOr) (by rw [hidxku]; exact hu_res.2)
                  have hg_lt_u : g.val < u.val := program_lines_gate_lt C.program u idxu g hidxu
                  have hu_lt_ku : u.val < ku.val := program_lines_gate_lt C.program ku idxku u hidxku
                  apply hwin_of_elim4 var (!isOr)
                  have hsub : ({v, g, u, ku} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz | hz | hz | hz <;> rw [hz]
                    · exact hv_elim
                    · exact hg_res.1
                    · exact hu_res.1
                    · exact hku_elim
                  have hcard4 : ({v, g, u, ku} : Finset (Fin C.size)).card = 4 := by
                    have hne1 : v ≠ g := fun h => by rw [h] at hv_lt; exact Nat.lt_irrefl _ hv_lt
                    have hne2 : v ≠ u := fun h => by rw [h] at hv_lt; omega
                    have hne3 : v ≠ ku := fun h => by rw [h] at hv_lt; omega
                    have hne4 : g ≠ u := fun h => by rw [h] at hg_lt_u; exact Nat.lt_irrefl _ hg_lt_u
                    have hne5 : g ≠ ku := fun h => by rw [h] at hg_lt_u; omega
                    have hne6 : u ≠ ku := fun h => by rw [h] at hu_lt_ku; exact Nat.lt_irrefl _ hu_lt_ku
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_pair hne6] <;> simp [hne1, hne2, hne3, hne4, hne5]
                  rw [← hcard4]; exact Finset.card_le_card hsub
                · push Not at hnot_g
                  obtain ⟨k, idxk, hidxk, hk_elim⟩ := hconst_has_consumer var (!isOr) g isOr hg_res.2
                  have hg_lt_k : g.val < k.val := program_lines_gate_lt C.program k idxk g hidxk
                  -- Check if `g` has a second consumer `k₂ ≠ k`!
                  by_cases hk₂_ex : ∃ (k₂ : Fin C.size)
                      (idxk₂ : Fin (Boolean.signature.Arity (C.program.lines k₂).op)),
                      k₂ ≠ k ∧ (C.program.lines k₂).wires idxk₂ = .gate g
                  · rcases hk₂_ex with ⟨k₂, idxk₂, hk₂_ne, hidxk₂⟩
                    have hk₂_elim : k₂ ∈ S.eliminated :=
                      simplifyProgram_elim_of_const_arg (restrictInMap var (!isOr)) C.program k₂
                        idxk₂ isOr (by rw [hidxk₂]; exact hg_res.2)
                    have hg_lt_k₂ : g.val < k₂.val := program_lines_gate_lt C.program k₂ idxk₂ g hidxk₂
                    apply hwin_of_elim4 var (!isOr)
                    have hsub : ({v, g, k, k₂} : Finset (Fin C.size)) ⊆ S.eliminated := by
                      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with hz | hz | hz | hz <;> rw [hz]
                      · exact hv_elim
                      · exact hg_res.1
                      · exact hk_elim
                      · exact hk₂_elim
                    have hcard4 : ({v, g, k, k₂} : Finset (Fin C.size)).card = 4 := by
                      have hne1 : v ≠ g := fun h => by rw [h] at hv_lt; exact Nat.lt_irrefl _ hv_lt
                      have hne2 : v ≠ k := fun h => by rw [h] at hv_lt; omega
                      have hne3 : v ≠ k₂ := fun h => by rw [h] at hv_lt; omega
                      have hne4 : g ≠ k := fun h => by rw [h] at hg_lt_k; exact Nat.lt_irrefl _ hg_lt_k
                      have hne5 : g ≠ k₂ := fun h => by rw [h] at hg_lt_k₂; exact Nat.lt_irrefl _ hg_lt_k₂
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                        Finset.card_pair hk₂_ne.symm] <;> simp [hne1, hne2, hne3, hne4, hne5]
                    rw [← hcard4]; exact Finset.card_le_card hsub
                  · push Not at hk₂_ex
                    -- `k` is the UNIQUE consumer of `g` (and `k` is binary since `hnot_g`!).
                    have hg_ann_oth : ∀ x, x other = xor p_oth isOr →
                        C.program.eval Boolean.interpretation x g = isOr := by
                      intro x hx
                      rw [hg_ev_v x, hw_oth_ev x, hx]
                      cases isOr <;> cases p_oth <;> simp
                    obtain ⟨h, hh_ne_g, hh_read⟩ := hvar_has_other_bin var other p_oth hne hg_ann_oth
                    have hh_elim : h ∈ S.eliminated :=
                      (Finset.mem_inter.mp (simplifyProgram_elim_of_litReads (restrictInMap var (!isOr))
                        C.program (.input var) (!isOr) h hvar_c hh_read)).2
                    by_cases hhk : h ≠ k
                    · apply hwin_of_elim4 var (!isOr)
                      have hsub : ({v, g, k, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with hz | hz | hz | hz <;> rw [hz]
                        · exact hv_elim
                        · exact hg_res.1
                        · exact hk_elim
                        · exact hh_elim
                      have hcard4 : ({v, g, k, h} : Finset (Fin C.size)).card = 4 := by
                        have hne1 : v ≠ g := fun h => by rw [h] at hv_lt; exact Nat.lt_irrefl _ hv_lt
                        have hne2 : v ≠ k := fun h => by rw [h] at hv_lt; omega
                        have hne3 : v ≠ h := by
                          intro hEq; subst hEq; have := hh_read.1; rw [hv_not] at this
                          simp [isBinaryOp] at this
                        have hne4 : g ≠ k := fun h => by rw [h] at hg_lt_k; exact Nat.lt_irrefl _ hg_lt_k
                        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                          Finset.card_pair hhk.symm] <;> simp [hne1, hne2, hne3, hne4, hh_ne_g.symm]
                      rw [← hcard4]; exact Finset.card_le_card hsub
                    · -- `h = k`: `k` is binary, unique consumer of `g`, reads `.gate g` AND a literal of `var`!
                      exfalso
                      push Not at hhk
                      rcases hhk with rfl
                      rcases hlineK : C.program.lines h with ⟨opK, wiresK⟩
                      have hopK_bin : isBinaryOp opK = true := by
                        have := hh_read.1; rw [hlineK] at this; exact this
                      have hopK_cases : ∃ isOrK : Bool, opK = if isOrK then .or else .and := by
                        cases opK with
                        | const _ => simp [isBinaryOp] at hopK_bin
                        | not => simp [isBinaryOp] at hopK_bin
                        | and => exact ⟨false, rfl⟩
                        | or => exact ⟨true, rfl⟩
                      rcases hopK_cases with ⟨isOrK, rfl⟩
                      obtain ⟨a_g, ha_g⟩ := line_has_wire_transport hlineK ⟨idxk, hidxk⟩
                      dsimp only at ha_g
                      -- Extract the literal of `var` read by `h` at `a_v`:
                      have hav_ex : ∃ (a_v : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)))
                          (q₁ : Bool),
                          a_v ≠ a_g ∧
                          (∀ x, C.program.trace Boolean.interpretation x (wiresK a_v) = xor q₁ (x var)) := by
                        rcases hh_read.2 with ⟨idx_r, hdir | ⟨v', hv'_w, hv'_not, idxv', hidxv'⟩⟩
                        · obtain ⟨a_v, ha_v⟩ := line_has_wire_transport hlineK ⟨idx_r, hdir⟩
                          dsimp only at ha_v
                          refine ⟨a_v, false, ?_, fun x => by simp [ha_v]⟩
                          intro hEq; rw [hEq, ha_g] at ha_v; cases ha_v
                        · obtain ⟨a_v, ha_v⟩ := line_has_wire_transport hlineK ⟨idx_r, hv'_w⟩
                          dsimp only at ha_v
                          have hne_a : a_v ≠ a_g := by
                            intro hEq; rw [hEq, ha_g] at ha_v; cases ha_v
                            rw [hlineg] at hv'_not; cases isOr <;> simp at hv'_not
                          refine ⟨a_v, true, hne_a, fun x => ?_⟩
                          rw [ha_v, Program.trace_gateWire, Program.gateFunction_apply, ← Program.lines_eval]
                          rcases hlv' : C.program.lines v' with ⟨opv', wiresv'⟩
                          rw [hlv'] at hv'_not; dsimp only at hv'_not; subst hv'_not
                          obtain ⟨idx', h'⟩ := line_has_wire_transport hlv' ⟨idxv', hidxv'⟩
                          have : idx' = 0 := Subsingleton.elim idx' 0
                          subst this; dsimp only at h'
                          simp only [Line.eval, Boolean.interpretation, Function.comp_apply, h',
                            Wire.elim_input]
                          cases x var <;> rfl
                      rcases hav_ex with ⟨a_v, q₁, hne_a, hav_ev⟩
                      have hh_ev : ∀ x, C.program.eval Boolean.interpretation x h =
                          if isOrK then
                            (xor q₁ (x var) || C.program.eval Boolean.interpretation x g)
                          else
                            (xor q₁ (x var) && C.program.eval Boolean.interpretation x g) := by
                        intro x; rw [← Program.lines_eval, hlineK]
                        have har : Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and) = 2 := by
                          cases isOrK <;> rfl
                        have hpair : (a_v.val = 0 ∧ a_g.val = 1) ∨ (a_v.val = 1 ∧ a_g.val = 0) := by
                          have h1 : a_v.val < 2 := fin_arity_lt_two (by cases isOrK <;> rfl) a_v
                          have h2 : a_g.val < 2 := fin_arity_lt_two (by cases isOrK <;> rfl) a_g
                          have h3 : a_v.val ≠ a_g.val := fun he => hne_a (Fin.ext he)
                          omega
                        have hag_ev : C.program.trace Boolean.interpretation x (wiresK a_g) =
                            C.program.eval Boolean.interpretation x g := by
                          rw [ha_g]; rfl
                        cases isOrK
                        · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval, Boolean.interpretation]
                          rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                          · have e0 : (0 : Fin 2) = a_v := Fin.ext h0.symm
                            have e1 : (1 : Fin 2) = a_g := Fin.ext h1.symm
                            rw [e0, e1]; exact congrArg₂ (· && ·) (hav_ev x) hag_ev
                          · have e0 : (0 : Fin 2) = a_g := Fin.ext h0.symm
                            have e1 : (1 : Fin 2) = a_v := Fin.ext h1.symm
                            rw [e0, e1]; exact (congrArg₂ (· && ·) hag_ev (hav_ev x)).trans (Bool.and_comm _ _)
                        · simp only [↓reduceIte, Line.eval, Boolean.interpretation]
                          rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                          · have e0 : (0 : Fin 2) = a_v := Fin.ext h0.symm
                            have e1 : (1 : Fin 2) = a_g := Fin.ext h1.symm
                            rw [e0, e1]; exact congrArg₂ (· || ·) (hav_ev x) hag_ev
                          · have e0 : (0 : Fin 2) = a_g := Fin.ext h0.symm
                            have e1 : (1 : Fin 2) = a_v := Fin.ext h1.symm
                            rw [e0, e1]; exact (congrArg₂ (· || ·) hag_ev (hav_ev x)).trans (Bool.or_comm _ _)
                      cases q₁
                      · -- `q₁ = false`: `h = x_var ∘_k ((¬x_var) ∘₁ w_oth)`!
                        by_cases hopeq : isOrK = isOr
                        · -- `h ≡ const isOr`!
                          apply hno_const_gate h isOr
                          intro x
                          rw [hh_ev x, hg_ev_v x, hopeq]
                          cases isOr <;> cases x var <;>
                            cases C.program.trace Boolean.interpretation x w_oth <;> rfl
                        · -- `h ≡ x_var ∘_k w_oth`! Replace `h` in-place (0 extra gates) and delete dead `g`!
                          let newW : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)) →
                              Wire (m + 2) C.size :=
                            fun idx => if idx.val = 0 then .input var else w_oth
                          have hlt_new : ∀ idx, wireLt (newW idx) h := by
                            intro idx; dsimp only [newW]
                            by_cases h0 : idx.val = 0
                            · simp only [h0, ↓reduceIte]; trivial
                            · simp only [h0, ↓reduceIte]
                              cases hw : w_oth with
                              | input _ => trivial
                              | gate z =>
                                  rw [hw] at hw_oth_lt
                                  change z.val < g.val at hw_oth_lt
                                  change z.val < h.val; omega
                          have heq_new : ∀ x,
                              Line.eval ⟨if isOrK then Boolean.Op.or else Boolean.Op.and, newW⟩
                                Boolean.interpretation x (C.program.eval Boolean.interpretation x) =
                              C.program.eval Boolean.interpretation x h := by
                            intro x
                            rw [hh_ev x, hg_ev_v x]
                            have h0 : ((0 : Fin 2).val = 0) := rfl
                            have h1 : ¬ ((1 : Fin 2).val = 0) := by decide
                            cases isOrK <;> cases isOr <;> simp at hopeq ⊢
                            · simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                                newW, h0, h1, ↓reduceIte, Wire.elim_input]
                              change (x var && C.program.trace Boolean.interpretation x w_oth) = _
                              cases x var <;>
                                cases C.program.trace Boolean.interpretation x w_oth <;> rfl
                            · simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                                newW, h0, h1, ↓reduceIte, Wire.elim_input]
                              change (x var || C.program.trace Boolean.interpretation x w_oth) = _
                              cases x var <;>
                                cases C.program.trace Boolean.interpretation x w_oth <;> rfl
                          obtain ⟨q₁, hq₁_eval, hq₁_h, hq₁_ne⟩ :=
                            exists_replaceLine_of_equiv C.program h (if isOrK then .or else .and)
                              newW hlt_new heq_new
                          have hg_dead : ∀ (z : Fin C.size)
                              (idx : Fin (Boolean.signature.Arity (q₁.lines z).op)),
                              (q₁.lines z).wires idx ≠ .gate g := by
                            intro z idx hwire
                            by_cases hzh : z = h
                            · subst hzh
                              obtain ⟨idx', h'⟩ := line_has_wire_transport hq₁_h ⟨idx, hwire⟩
                              dsimp only [newW] at h'
                              by_cases h0 : idx'.val = 0
                              · simp only [h0, ↓reduceIte] at h'; cases h'
                              · simp only [h0, ↓reduceIte] at h'
                                rw [h'] at hw_oth_lt
                                exact Nat.lt_irrefl _ hw_oth_lt
                            · obtain ⟨idx', h'⟩ := line_has_wire_transport (hq₁_ne z hzh) ⟨idx, hwire⟩
                              exact hk₂_ex z idx' hzh h'
                          obtain ⟨k', hk', q₂, ρ₂, hρ₂⟩ :=
                            exists_deleteDeadGate Boolean.interpretation q₁ g (by omega) hg_dead
                          let C' : BoolCircuit (m + 2) 1 := ⟨q₂, ρ₂ ∘ C.outputs⟩
                          have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                            intro x
                            change q₂.trace Boolean.interpretation x (ρ₂ (C.outputs 0)) = _
                            rw [hρ₂ x (C.outputs 0) hg_not_out]
                            have htr : q₁.trace Boolean.interpretation x (C.outputs 0) =
                                C.program.trace Boolean.interpretation x (C.outputs 0) := by
                              unfold Program.trace; rw [hq₁_eval x]
                            rw [htr]; exact hcomp x
                          have hle := hno_smaller C' b hcomp'
                          change s ≤ k' at hle; omega
                      · -- `q₁ = true`: `h = (¬x_var) ∘_k ((¬x_var) ∘₁ w_oth)` is equiv to `g` or `wiresK a_v`!
                        by_cases hopeq : isOrK = isOr
                        · apply hno_equiv_earlier h (.gate g) hg_lt_k
                          intro x
                          change C.program.eval Boolean.interpretation x g =
                            C.program.eval Boolean.interpretation x h
                          rw [hh_ev x, hg_ev_v x, hopeq]
                          cases isOr <;> cases x var <;>
                            cases C.program.trace Boolean.interpretation x w_oth <;> rfl
                        · apply hno_equiv_earlier h (wiresK a_v)
                            (wireLt_of_lines_eq C.program h hlineK a_v)
                          intro x
                          change C.program.trace Boolean.interpretation x (wiresK a_v) =
                            C.program.eval Boolean.interpretation x h
                          rw [hav_ev x, hh_ev x, hg_ev_v x]
                          cases isOrK <;> cases isOr <;> cases x var <;>
                            cases C.program.trace Boolean.interpretation x w_oth <;>
                            simp at hopeq ⊢
              -- NOW DISPATCH CASE 1 vs CASE 2!
              rcases hp₁_str with ⟨rfl, hw₁_in⟩ | ⟨rfl, v₁, hw₁_g, hv₁_not, idxv₁, hidxv₁⟩
              · rcases hp₂_str with ⟨rfl, hw₂_in⟩ | ⟨rfl, v₂, hw₂_g, hv₂_not, idxv₂, hidxv₂⟩
                · -- ===================== CASE 2: `w₁ = .input i` and `w₂ = .input j` =====================
                  have hg_eval_ij : ∀ x, C.program.eval Boolean.interpretation x g =
                      if isOr then (x i || x j) else (x i && x j) := by
                    intro x; rw [hg_eval x, hw₁_in, hw₂_in]; rfl
                  have hg_reads_i : ∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                      (C.program.lines g).wires idxg = .input i := by
                    rw [hlineg]; exact ⟨idx0, hw₁_in⟩
                  have hg_reads_j : ∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                      (C.program.lines g).wires idxg = .input j := by
                    rw [hlineg]; exact ⟨idx1, hw₂_in⟩
                  have hg_ann_i : ∀ x, x i = isOr → C.program.eval Boolean.interpretation x g = isOr := by
                    intro x hx; rw [hg_eval_ij x, hx]; cases isOr <;> simp
                  have hg_ann_j : ∀ x, x j = isOr → C.program.eval Boolean.interpretation x g = isOr := by
                    intro x hx; rw [hg_eval_ij x, hx]; cases isOr <;> simp
                  -- SUBCASE 2.1: `g` has a `.not` consumer `u`!
                  by_cases hnot_g : ∃ u : Fin C.size, (C.program.lines u).op = .not ∧
                      ∃ idxu : Fin (Boolean.signature.Arity (C.program.lines u).op),
                        (C.program.lines u).wires idxu = .gate g
                  · rcases hnot_g with ⟨u, hu_not, idxu, hidxu⟩
                    obtain ⟨ku, idxku, hidxku⟩ := hnot_has_consumer u hu_not
                    set S := simplifyProgram (restrictInMap i isOr) C.program
                    have hi_c : S.env (.input i) = .inl isOr := by
                      rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                    have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                      rcases hg_reads_i with ⟨idxg, hidxg⟩
                      cases isOr
                      · exact simplifyProgram_and_false (restrictInMap i false) C.program g
                          (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                      · exact simplifyProgram_or_true (restrictInMap i true) C.program g
                          (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                    have hu_res := simplifyProgram_not_const (restrictInMap i isOr) C.program u
                      isOr hu_not ⟨idxu, by rw [hidxu]; exact hg_res.2⟩
                    have hku_elim : ku ∈ S.eliminated :=
                      simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program ku
                        idxku (!isOr) (by rw [hidxku]; exact hu_res.2)
                    have hg_lt_u : g.val < u.val := program_lines_gate_lt C.program u idxu g hidxu
                    have hu_lt_ku : u.val < ku.val := program_lines_gate_lt C.program ku idxku u hidxku
                    have hku_bin : isBinaryOp (C.program.lines ku).op = true := by
                      rcases hopk : (C.program.lines ku).op with c | _ | _ | _
                      · exact absurd hopk (hno_const_op ku c)
                      · exact absurd hu_not (hno_double_not ku u hopk ⟨idxku, hidxku⟩)
                      · rfl
                      · rfl
                    -- Check if `∃ v = NOT(.input i)`:
                    by_cases hnot_i : ∃ v : Fin C.size, (C.program.lines v).op = .not ∧
                        ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                          (C.program.lines v).wires idxv = .input i
                    · rcases hnot_i with ⟨v, hv_not, idxv, hidxv⟩
                      have hv_elim : v ∈ S.eliminated :=
                        (simplifyProgram_not_const (restrictInMap i isOr) C.program v isOr hv_not
                          ⟨idxv, by rw [hidxv]; exact hi_c⟩).1
                      have hv_ne_g : v ≠ g := by
                        intro hEq; subst hEq; rw [hlineg] at hv_not; cases isOr <;> simp at hv_not
                      have hv_ne_ku : v ≠ ku := by
                        intro hEq; subst hEq; rw [hv_not] at hku_bin; simp [isBinaryOp] at hku_bin
                      have hv_ne_u : v ≠ u := by
                        intro hEq; subst hEq
                        rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                        rw [hlv] at hv_not; dsimp only at hv_not; subst hv_not
                        obtain ⟨a1, ha1⟩ := line_has_wire_transport hlv ⟨idxv, hidxv⟩
                        obtain ⟨a2, ha2⟩ := line_has_wire_transport hlv ⟨idxu, hidxu⟩
                        have : a1 = a2 := Subsingleton.elim a1 a2
                        rw [this, ha2] at ha1; cases ha1
                      apply hwin_of_elim4 i isOr
                      have hsub : ({v, g, u, ku} : Finset (Fin C.size)) ⊆ S.eliminated := by
                        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with hz | hz | hz | hz <;> rw [hz]
                        · exact hv_elim
                        · exact hg_res.1
                        · exact hu_res.1
                        · exact hku_elim
                      have hcard4 : ({v, g, u, ku} : Finset (Fin C.size)).card = 4 := by
                        have hne4 : g ≠ u := fun h => by rw [h] at hg_lt_u; exact Nat.lt_irrefl _ hg_lt_u
                        have hne5 : g ≠ ku := fun h => by rw [h] at hg_lt_u; omega
                        have hne6 : u ≠ ku := fun h => by rw [h] at hu_lt_ku; exact Nat.lt_irrefl _ hu_lt_ku
                        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                          Finset.card_pair hne6] <;> simp [hv_ne_g, hv_ne_u, hv_ne_ku, hne4, hne5]
                      rw [← hcard4]; exact Finset.card_le_card hsub
                    · -- No `NOT(.input i)` exists, so `x_i` has a direct binary consumer `h ≠ g`!
                      push Not at hnot_i
                      obtain ⟨h, hh_ne_g, hh_read⟩ :=
                        hvar_has_other_bin i j false hij (by simpa using hg_ann_j)
                      have hh_dir : ∃ idxh : Fin (Boolean.signature.Arity (C.program.lines h).op),
                          (C.program.lines h).wires idxh = .input i := by
                        rcases hh_read.2 with ⟨idxh, hdir | ⟨v, _, hv_not, idxv, hidxv⟩⟩
                        · exact ⟨idxh, hdir⟩
                        · exact absurd hidxv (hnot_i v hv_not idxv)
                      rcases hh_dir with ⟨idxh, hidxh⟩
                      have hh_elim : h ∈ S.eliminated :=
                        simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program h
                          idxh isOr (by rw [hidxh]; exact hi_c)
                      by_cases hhku : h ≠ ku
                      · apply hwin_of_elim4 i isOr
                        have hsub : ({g, u, ku, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hg_res.1
                          · exact hu_res.1
                          · exact hku_elim
                          · exact hh_elim
                        have hcard4 : ({g, u, ku, h} : Finset (Fin C.size)).card = 4 := by
                          have hne1 : g ≠ u := fun h => by rw [h] at hg_lt_u; exact Nat.lt_irrefl _ hg_lt_u
                          have hne2 : g ≠ ku := fun h => by rw [h] at hg_lt_u; omega
                          have hne3 : u ≠ ku := fun h => by rw [h] at hu_lt_ku; exact Nat.lt_irrefl _ hu_lt_ku
                          have hne4 : u ≠ h := by
                            intro hEq; subst hEq; have := hh_read.1; rw [hu_not] at this
                            simp [isBinaryOp] at this
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hhku.symm] <;>
                            simp [hne1, hne2, hh_ne_g.symm, hne3, hne4]
                        rw [← hcard4]; exact Finset.card_le_card hsub
                      · -- `h = ku`! Check `op(ku)`: if `op(ku) ≠ op(g)` ⇒ constant `!isOr` (P1)!
                        -- If `op(ku) = op(g)` ⇒ `ku` annihilated to `.inl isOr` ⇒ consumer `m` dies!
                        push Not at hhku
                        rcases hhku with rfl
                        have hu_eval : ∀ x, C.program.eval Boolean.interpretation x u =
                            !(C.program.eval Boolean.interpretation x g) := by
                          intro x; rw [← Program.lines_eval]
                          rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
                          rw [hlu] at hu_not; dsimp only at hu_not; subst hu_not
                          obtain ⟨idx', h'⟩ := line_has_wire_transport hlu ⟨idxu, hidxu⟩
                          have : idx' = 0 := Subsingleton.elim idx' 0
                          subst this; dsimp only at h'
                          simp [Line.eval, Boolean.interpretation, h']
                        rcases hlineH : C.program.lines h with ⟨opH, wiresH⟩
                        have hopH_bin : isBinaryOp opH = true := by
                          rw [hlineH] at hku_bin; exact hku_bin
                        have hopH_cases : ∃ isOrH : Bool, opH = if isOrH then .or else .and := by
                          cases opH with
                          | const _ => simp [isBinaryOp] at hopH_bin
                          | not => simp [isBinaryOp] at hopH_bin
                          | and => exact ⟨false, rfl⟩
                          | or => exact ⟨true, rfl⟩
                        rcases hopH_cases with ⟨isOrH, rfl⟩
                        by_cases hopeq : isOrH = isOr
                        · -- `op(h) = op(g)` ⇒ `S.env (.gate h) = .inl isOr` ⇒ consumer `m` dies!
                          have hh_res : h ∈ S.eliminated ∧ S.env (.gate h) = .inl isOr := by
                            cases isOr
                            · exact simplifyProgram_and_false (restrictInMap i false) C.program h
                                (by rw [hlineH]; simp [hopeq]) ⟨idxh, by rw [hidxh]; exact hi_c⟩
                            · exact simplifyProgram_or_true (restrictInMap i true) C.program h
                                (by rw [hlineH]; simp [hopeq]) ⟨idxh, by rw [hidxh]; exact hi_c⟩
                          obtain ⟨m_g, idxm, hidxm, hm_elim⟩ :=
                            hconst_has_consumer i isOr h isOr hh_res.2
                          have hh_lt_m : h.val < m_g.val :=
                            program_lines_gate_lt C.program m_g idxm h hidxm
                          apply hwin_of_elim4 i isOr
                          have hsub : ({g, u, h, m_g} : Finset (Fin C.size)) ⊆ S.eliminated := by
                            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with hz | hz | hz | hz <;> rw [hz]
                            · exact hg_res.1
                            · exact hu_res.1
                            · exact hh_res.1
                            · exact hm_elim
                          have hcard4 : ({g, u, h, m_g} : Finset (Fin C.size)).card = 4 := by
                            have hne1 : g ≠ u := fun he => by rw [he] at hg_lt_u; exact Nat.lt_irrefl _ hg_lt_u
                            have hne2 : g ≠ h := fun he => by rw [he] at hg_lt_u; omega
                            have hne3 : g ≠ m_g := fun he => by rw [he] at hg_lt_u; omega
                            have hne4 : u ≠ h := fun he => by rw [he] at hu_lt_ku; exact Nat.lt_irrefl _ hu_lt_ku
                            have hne5 : u ≠ m_g := fun he => by rw [he] at hu_lt_ku; omega
                            have hne6 : h ≠ m_g := fun he => by rw [he] at hh_lt_m; exact Nat.lt_irrefl _ hh_lt_m
                            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_pair hne6] <;> simp [hne1, hne2, hne3, hne4, hne5]
                          rw [← hcard4]; exact Finset.card_le_card hsub
                        · -- `op(h) ≠ op(g)` ⇒ `h = x_i ∘_H ¬(x_i ∘₁ x_j) = !isOr` (constant!) → P1!
                          exfalso
                          obtain ⟨a1, ha1⟩ := line_has_wire_transport hlineH ⟨idxh, hidxh⟩
                          obtain ⟨a2, ha2⟩ := line_has_wire_transport hlineH ⟨idxku, hidxku⟩
                          dsimp only at ha1 ha2
                          have hne_a : a1 ≠ a2 := fun hEq => by rw [hEq, ha2] at ha1; cases ha1
                          have hpair : (a1.val = 0 ∧ a2.val = 1) ∨ (a1.val = 1 ∧ a2.val = 0) := by
                            have h1 : a1.val < 2 := fin_arity_lt_two (by cases isOrH <;> rfl) a1
                            have h2 : a2.val < 2 := fin_arity_lt_two (by cases isOrH <;> rfl) a2
                            have h3 : a1.val ≠ a2.val := fun he => hne_a (Fin.ext he)
                            omega
                          apply hno_const_gate h isOrH
                          intro x
                          rw [← Program.lines_eval, hlineH]
                          cases isOrH <;> cases isOr <;> simp at hopeq ⊢
                          · simp only [Line.eval, Boolean.interpretation]
                            rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                            · have e0 : (0 : Fin 2) = a1 := Fin.ext h0.symm
                              have e1 : (1 : Fin 2) = a2 := Fin.ext h1.symm
                              rw [e0, e1]; simp only [Function.comp_apply, ha1, ha2,
                                Wire.elim_input, Wire.elim_gate, hu_eval x, hg_eval_ij x]
                              cases x i <;> cases x j <;> rfl
                            · have e0 : (0 : Fin 2) = a2 := Fin.ext h0.symm
                              have e1 : (1 : Fin 2) = a1 := Fin.ext h1.symm
                              rw [e0, e1]; simp only [Function.comp_apply, ha1, ha2,
                                Wire.elim_input, Wire.elim_gate, hu_eval x, hg_eval_ij x]
                              cases x i <;> cases x j <;> rfl
                          · simp only [Line.eval, Boolean.interpretation]
                            rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                            · have e0 : (0 : Fin 2) = a1 := Fin.ext h0.symm
                              have e1 : (1 : Fin 2) = a2 := Fin.ext h1.symm
                              rw [e0, e1]; simp only [Function.comp_apply, ha1, ha2,
                                Wire.elim_input, Wire.elim_gate, hu_eval x, hg_eval_ij x]
                              cases x i <;> cases x j <;> rfl
                            · have e0 : (0 : Fin 2) = a2 := Fin.ext h0.symm
                              have e1 : (1 : Fin 2) = a1 := Fin.ext h1.symm
                              rw [e0, e1]; simp only [Function.comp_apply, ha1, ha2,
                                Wire.elim_input, Wire.elim_gate, hu_eval x, hg_eval_ij x]
                              cases x i <;> cases x j <;> rfl
                  · -- `g` has NO `.not` consumer! Every consumer of `g` is binary!
                    push Not at hnot_g
                    -- `g` has at least one consumer `k`!
                    have hk_ex : ∃ (k : Fin C.size)
                        (idxk : Fin (Boolean.signature.Arity (C.program.lines k).op)),
                        (C.program.lines k).wires idxk = .gate g := by
                      rcases hgate_used g with hout | hex
                      · exact absurd hout hg_not_out
                      · exact hex
                    rcases hk_ex with ⟨k, idxk, hidxk⟩
                    have hg_lt_k : g.val < k.val := program_lines_gate_lt C.program k idxk g hidxk
                    have hg_ne_k : g ≠ k := fun hEq => by rw [hEq] at hg_lt_k; exact Nat.lt_irrefl _ hg_lt_k
                    -- SUBCASE 2.2: `g` has a second distinct consumer `k₂ ≠ k`!
                    by_cases hk₂_ex : ∃ (k₂ : Fin C.size)
                        (idxk₂ : Fin (Boolean.signature.Arity (C.program.lines k₂).op)),
                        k₂ ≠ k ∧ (C.program.lines k₂).wires idxk₂ = .gate g
                    · rcases hk₂_ex with ⟨k₂, idxk₂, hk₂_ne, hidxk₂⟩
                      set S := simplifyProgram (restrictInMap i isOr) C.program
                      have hi_c : S.env (.input i) = .inl isOr := by
                        rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                      have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                        rcases hg_reads_i with ⟨idxg, hidxg⟩
                        cases isOr
                        · exact simplifyProgram_and_false (restrictInMap i false) C.program g
                            (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                        · exact simplifyProgram_or_true (restrictInMap i true) C.program g
                            (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                      have hk_elim : k ∈ S.eliminated :=
                        simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program k
                          idxk isOr (by rw [hidxk]; exact hg_res.2)
                      have hk₂_elim : k₂ ∈ S.eliminated :=
                        simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program k₂
                          idxk₂ isOr (by rw [hidxk₂]; exact hg_res.2)
                      have hg_lt_k₂ : g.val < k₂.val := program_lines_gate_lt C.program k₂ idxk₂ g hidxk₂
                      have hg_ne_k₂ : g ≠ k₂ := fun hEq => by rw [hEq] at hg_lt_k₂; exact Nat.lt_irrefl _ hg_lt_k₂
                      by_cases hnot_i : ∃ v : Fin C.size, (C.program.lines v).op = .not ∧
                          ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                            (C.program.lines v).wires idxv = .input i
                      · rcases hnot_i with ⟨v, hv_not, idxv, hidxv⟩
                        have hv_elim : v ∈ S.eliminated :=
                          (simplifyProgram_not_const (restrictInMap i isOr) C.program v isOr hv_not
                            ⟨idxv, by rw [hidxv]; exact hi_c⟩).1
                        have hv_ne_g : v ≠ g := by
                          intro hEq; subst hEq; rw [hlineg] at hv_not; cases isOr <;> simp at hv_not
                        have hv_ne_k : v ≠ k := by
                          intro hEq; subst hEq; exact hnot_g v hv_not idxk hidxk
                        have hv_ne_k₂ : v ≠ k₂ := by
                          intro hEq; subst hEq; exact hnot_g v hv_not idxk₂ hidxk₂
                        apply hwin_of_elim4 i isOr
                        have hsub : ({v, g, k, k₂} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hv_elim
                          · exact hg_res.1
                          · exact hk_elim
                          · exact hk₂_elim
                        have hcard4 : ({v, g, k, k₂} : Finset (Fin C.size)).card = 4 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hk₂_ne.symm] <;>
                            simp [hv_ne_g, hv_ne_k, hv_ne_k₂, hg_ne_k, hg_ne_k₂]
                        rw [← hcard4]; exact Finset.card_le_card hsub
                      · push Not at hnot_i
                        obtain ⟨h, hh_ne_g, hh_read⟩ :=
                          hvar_has_other_bin i j false hij (by simpa using hg_ann_j)
                        have hh_dir : ∃ idxh : Fin (Boolean.signature.Arity (C.program.lines h).op),
                            (C.program.lines h).wires idxh = .input i := by
                          rcases hh_read.2 with ⟨idxh, hdir | ⟨v, _, hv_not, idxv, hidxv⟩⟩
                          · exact ⟨idxh, hdir⟩
                          · exact absurd hidxv (hnot_i v hv_not idxv)
                        rcases hh_dir with ⟨idxh, hidxh⟩
                        have hh_elim : h ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program h
                            idxh isOr (by rw [hidxh]; exact hi_c)
                        have hh_ne_k : h ≠ k := by
                          intro hEq; subst hEq
                          exact hno_reads_input_and_implied i g h isOr hg_ann_i ⟨idxh, hidxh⟩ ⟨idxk, hidxk⟩
                        have hh_ne_k₂ : h ≠ k₂ := by
                          intro hEq; subst hEq
                          exact hno_reads_input_and_implied i g h isOr hg_ann_i ⟨idxh, hidxh⟩ ⟨idxk₂, hidxk₂⟩
                        apply hwin_of_elim4 i isOr
                        have hsub : ({h, g, k, k₂} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hh_elim
                          · exact hg_res.1
                          · exact hk_elim
                          · exact hk₂_elim
                        have hcard4 : ({h, g, k, k₂} : Finset (Fin C.size)).card = 4 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hk₂_ne.symm] <;>
                            simp [hh_ne_g, hh_ne_k, hh_ne_k₂, hg_ne_k, hg_ne_k₂]
                        rw [← hcard4]; exact Finset.card_le_card hsub
                    · -- `k` is the UNIQUE consumer of `g` (and binary!).
                      push Not at hk₂_ex
                      have hk_bin : isBinaryOp (C.program.lines k).op = true := by
                        rcases hopk : (C.program.lines k).op with c | _ | _ | _
                        · exact absurd hopk (hno_const_op k c)
                        · exact absurd hidxk (hnot_g k hopk idxk)
                        · rfl
                        · rfl
                      -- Helper for SUBCASE 2.3: if `var ∈ {i, j}` has a `.not` consumer `v`, win!
                      have hsub23 : ∀ (var other : Fin (m + 2)),
                          var ≠ other →
                          (∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                            (C.program.lines g).wires idxg = .input var) →
                          (∀ x, C.program.eval Boolean.interpretation x g =
                            if isOr then (x var || x other) else (x var && x other)) →
                          (∃ v : Fin C.size, (C.program.lines v).op = .not ∧
                            ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                              (C.program.lines v).wires idxv = .input var) →
                          4 * (m + 1) ≤ s := by
                        intro var other _ ⟨idxg, hidxg⟩ hg_ev_vo ⟨v, hv_not, idxv, hidxv⟩
                        obtain ⟨hv_c, idxhv, hidxhv⟩ := hnot_has_consumer v hv_not
                        set S := simplifyProgram (restrictInMap var isOr) C.program
                        have hvar_c : S.env (.input var) = .inl isOr := by
                          rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                        have hv_res := simplifyProgram_not_const (restrictInMap var isOr) C.program v
                          isOr hv_not ⟨idxv, by rw [hidxv]; exact hvar_c⟩
                        have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap var false) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                          · exact simplifyProgram_or_true (restrictInMap var true) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                        have hk_elim : k ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program k
                            idxk isOr (by rw [hidxk]; exact hg_res.2)
                        have hhv_elim : hv_c ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program hv_c
                            idxhv (!isOr) (by rw [hidxhv]; exact hv_res.2)
                        have hhv_ne_g : hv_c ≠ g := by
                          intro hEq; subst hEq
                          obtain ⟨a, ha⟩ := line_has_wire_transport hlineg ⟨idxhv, hidxhv⟩
                          dsimp only at ha
                          have har : Boolean.signature.Arity (if isOr then Boolean.Op.or else .and) = 2 := by
                            cases isOr <;> rfl
                          have ha01 : a = idx0 ∨ a = idx1 := by
                            have h1 : a.val < 2 := fin_arity_lt_two (by cases isOr <;> rfl) a
                            rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
                            · left; exact Fin.ext h0
                            · right; exact Fin.ext h1
                          rcases ha01 with rfl | rfl
                          · change w₁ = .gate v at ha; rw [hw₁_in] at ha; cases ha
                          · change w₂ = .gate v at ha; rw [hw₂_in] at ha; cases ha
                        by_cases hhvk : hv_c ≠ k
                        · apply hwin_of_elim4 var isOr
                          have hv_ne_g : v ≠ g := by
                            intro hEq; subst hEq; rw [hlineg] at hv_not; cases isOr <;> simp at hv_not
                          have hv_ne_k : v ≠ k := by
                            intro hEq; subst hEq; rw [hv_not] at hk_bin; simp [isBinaryOp] at hk_bin
                          have hv_lt_hv : v.val < hv_c.val :=
                            program_lines_gate_lt C.program hv_c idxhv v hidxhv
                          have hv_ne_hv : v ≠ hv_c := fun hEq => by
                            rw [hEq] at hv_lt_hv; exact Nat.lt_irrefl _ hv_lt_hv
                          have hsub : ({v, g, k, hv_c} : Finset (Fin C.size)) ⊆ S.eliminated := by
                            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with hz | hz | hz | hz <;> rw [hz]
                            · exact hv_res.1
                            · exact hg_res.1
                            · exact hk_elim
                            · exact hhv_elim
                          have hcard4 : ({v, g, k, hv_c} : Finset (Fin C.size)).card = 4 := by
                            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_pair hhvk.symm] <;>
                              simp [hv_ne_g, hv_ne_k, hv_ne_hv, hg_ne_k, hhv_ne_g.symm]
                          rw [← hcard4]; exact Finset.card_le_card hsub
                        · -- `hv_c = k`: `k` reads `.gate v` (`¬x_var`) AND `.gate g` (`x_var ∘₁ x_other`)!
                          exfalso
                          push Not at hhvk
                          rcases hhvk with rfl
                          have hv_eval : ∀ x, C.program.eval Boolean.interpretation x v = !(x var) := by
                            intro x; rw [← Program.lines_eval]
                            rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                            rw [hlv] at hv_not; dsimp only at hv_not; subst hv_not
                            obtain ⟨idx', h'⟩ := line_has_wire_transport hlv ⟨idxv, hidxv⟩
                            have : idx' = 0 := Subsingleton.elim idx' 0
                            subst this; dsimp only at h'
                            simp [Line.eval, Boolean.interpretation, h']
                          rcases hlineK : C.program.lines hv_c with ⟨opK, wiresK⟩
                          have hopK_bin : isBinaryOp opK = true := by
                            rw [hlineK] at hk_bin; exact hk_bin
                          have hopK_cases : ∃ isOrK : Bool, opK = if isOrK then .or else .and := by
                            cases opK with
                            | const _ => simp [isBinaryOp] at hopK_bin
                            | not => simp [isBinaryOp] at hopK_bin
                            | and => exact ⟨false, rfl⟩
                            | or => exact ⟨true, rfl⟩
                          rcases hopK_cases with ⟨isOrK, rfl⟩
                          obtain ⟨a_v, ha_v⟩ := line_has_wire_transport hlineK ⟨idxhv, hidxhv⟩
                          obtain ⟨a_g, ha_g⟩ := line_has_wire_transport hlineK ⟨idxk, hidxk⟩
                          dsimp only at ha_v ha_g
                          have hv_lt_k : v.val < hv_c.val :=
                            program_lines_gate_lt_of_eq C.program hv_c hlineK a_v v ha_v
                          have hne_a : a_v ≠ a_g := by
                            intro hEq; rw [hEq, ha_g] at ha_v; cases ha_v
                            rw [hlineg] at hv_not; cases isOr <;> simp at hv_not
                          have har : Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and) = 2 := by
                            cases isOrK <;> rfl
                          have hpair : (a_v.val = 0 ∧ a_g.val = 1) ∨ (a_v.val = 1 ∧ a_g.val = 0) := by
                            have h1 : a_v.val < 2 := fin_arity_lt_two (by cases isOrK <;> rfl) a_v
                            have h2 : a_g.val < 2 := fin_arity_lt_two (by cases isOrK <;> rfl) a_g
                            have h3 : a_v.val ≠ a_g.val := fun he => hne_a (Fin.ext he)
                            omega
                          have hk_ev : ∀ x, C.program.eval Boolean.interpretation x hv_c =
                              if isOrK then
                                (!(x var) || C.program.eval Boolean.interpretation x g)
                              else
                                (!(x var) && C.program.eval Boolean.interpretation x g) := by
                            intro x; rw [← Program.lines_eval, hlineK]
                            have htr_v : C.program.trace Boolean.interpretation x (wiresK a_v) = !(x var) := by
                              rw [ha_v]; exact hv_eval x
                            have htr_g : C.program.trace Boolean.interpretation x (wiresK a_g) =
                                C.program.eval Boolean.interpretation x g := by
                              rw [ha_g]; rfl
                            cases isOrK
                            · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval, Boolean.interpretation]
                              rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                              · have e0 : (0 : Fin 2) = a_v := Fin.ext h0.symm
                                have e1 : (1 : Fin 2) = a_g := Fin.ext h1.symm
                                rw [e0, e1]; exact congrArg₂ (· && ·) htr_v htr_g
                              · have e0 : (0 : Fin 2) = a_g := Fin.ext h0.symm
                                have e1 : (1 : Fin 2) = a_v := Fin.ext h1.symm
                                rw [e0, e1]; exact (congrArg₂ (· && ·) htr_g htr_v).trans (Bool.and_comm _ _)
                            · simp only [↓reduceIte, Line.eval, Boolean.interpretation]
                              rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
                              · have e0 : (0 : Fin 2) = a_v := Fin.ext h0.symm
                                have e1 : (1 : Fin 2) = a_g := Fin.ext h1.symm
                                rw [e0, e1]; exact congrArg₂ (· || ·) htr_v htr_g
                              · have e0 : (0 : Fin 2) = a_g := Fin.ext h0.symm
                                have e1 : (1 : Fin 2) = a_v := Fin.ext h1.symm
                                rw [e0, e1]; exact (congrArg₂ (· || ·) htr_g htr_v).trans (Bool.or_comm _ _)
                          by_cases hopeq : isOrK = isOr
                          · -- Constant `isOr`!
                            apply hno_const_gate hv_c isOr
                            intro x; rw [hk_ev x, hg_ev_vo x, hopeq]
                            cases isOr <;> cases x var <;> cases x other <;> rfl
                          · -- `hv_c = v ∘_k (.input other)`! Replace in-place & delete dead `g`!
                            let newW : Fin (Boolean.signature.Arity (if isOrK then Boolean.Op.or else .and)) →
                                Wire (m + 2) C.size :=
                              fun idx => if idx.val = 0 then .gate v else .input other
                            have hlt_new : ∀ idx, wireLt (newW idx) hv_c := by
                              intro idx; dsimp only [newW]
                              by_cases h0 : idx.val = 0
                              · simp only [h0, ↓reduceIte]; exact hv_lt_k
                              · simp only [h0, ↓reduceIte]; trivial
                            have heq_new : ∀ x,
                                Line.eval ⟨if isOrK then Boolean.Op.or else Boolean.Op.and, newW⟩
                                  Boolean.interpretation x (C.program.eval Boolean.interpretation x) =
                                C.program.eval Boolean.interpretation x hv_c := by
                              intro x; rw [hk_ev x, hg_ev_vo x]
                              have h0 : ((0 : Fin 2).val = 0) := rfl
                              have h1 : ¬ ((1 : Fin 2).val = 0) := by decide
                              cases isOrK <;> cases isOr <;> simp at hopeq ⊢
                              · simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                                  newW, h0, h1, ↓reduceIte, Wire.elim_gate, Wire.elim_input, hv_eval x]
                                cases x var <;> cases x other <;> rfl
                              · simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                                  newW, h0, h1, ↓reduceIte, Wire.elim_gate, Wire.elim_input, hv_eval x]
                                cases x var <;> cases x other <;> rfl
                            obtain ⟨q₁, hq₁_eval, hq₁_k, hq₁_ne⟩ :=
                              exists_replaceLine_of_equiv C.program hv_c (if isOrK then .or else .and)
                                newW hlt_new heq_new
                            have hg_dead : ∀ (z : Fin C.size)
                                (idx : Fin (Boolean.signature.Arity (q₁.lines z).op)),
                                (q₁.lines z).wires idx ≠ .gate g := by
                              intro z idx hwire
                              by_cases hzk : z = hv_c
                              · subst hzk
                                obtain ⟨idx', h'⟩ := line_has_wire_transport hq₁_k ⟨idx, hwire⟩
                                dsimp only [newW] at h'
                                by_cases h0 : idx'.val = 0
                                · simp only [h0, ↓reduceIte] at h'
                                  have hvg : v = g := Wire.gate.inj h'
                                  subst hvg; rw [hlineg] at hv_not; cases isOr <;> simp at hv_not
                                · simp only [h0, ↓reduceIte] at h'; cases h'
                              · obtain ⟨idx', h'⟩ := line_has_wire_transport (hq₁_ne z hzk) ⟨idx, hwire⟩
                                exact hk₂_ex z idx' hzk h'
                            obtain ⟨k', hk', q₂, ρ₂, hρ₂⟩ :=
                              exists_deleteDeadGate Boolean.interpretation q₁ g (by omega) hg_dead
                            let C' : BoolCircuit (m + 2) 1 := ⟨q₂, ρ₂ ∘ C.outputs⟩
                            have hcomp' : ∀ x, evalBool C' x 0 = xor b (parityFn (m + 2) x) := by
                              intro x
                              change q₂.trace Boolean.interpretation x (ρ₂ (C.outputs 0)) = _
                              rw [hρ₂ x (C.outputs 0) hg_not_out]
                              have htr : q₁.trace Boolean.interpretation x (C.outputs 0) =
                                  C.program.trace Boolean.interpretation x (C.outputs 0) := by
                                unfold Program.trace; rw [hq₁_eval x]
                              rw [htr]; exact hcomp x
                            have hle := hno_smaller C' b hcomp'
                            change s ≤ k' at hle; omega
                      -- Apply SUBCASE 2.3 to `i` and to `j`!
                      by_cases hnot_i : ∃ v : Fin C.size, (C.program.lines v).op = .not ∧
                          ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                            (C.program.lines v).wires idxv = .input i
                      · exact hsub23 i j hij hg_reads_i hg_eval_ij hnot_i
                      by_cases hnot_j : ∃ v : Fin C.size, (C.program.lines v).op = .not ∧
                          ∃ idxv : Fin (Boolean.signature.Arity (C.program.lines v).op),
                            (C.program.lines v).wires idxv = .input j
                      · exact hsub23 j i hij.symm hg_reads_j
                          (fun x => by rw [hg_eval_ij x]; cases isOr <;> simp [Bool.and_comm, Bool.or_comm])
                          hnot_j
                      push Not at hnot_i hnot_j
                      -- Now NEITHER `x_i` NOR `x_j` has a `.not` consumer!
                      -- Get direct binary consumers `hi ≠ g` (of `i`) and `hj ≠ g` (of `j`).
                      obtain ⟨hi, hhi_ne_g, hhi_read⟩ :=
                        hvar_has_other_bin i j false hij (by simpa using hg_ann_j)
                      obtain ⟨hj, hhj_ne_g, hhj_read⟩ :=
                        hvar_has_other_bin j i false hij.symm (by simpa using hg_ann_i)
                      have hhi_dir : ∃ idxhi : Fin (Boolean.signature.Arity (C.program.lines hi).op),
                          (C.program.lines hi).wires idxhi = .input i := by
                        rcases hhi_read.2 with ⟨idxh, hdir | ⟨v, _, hv_not, idxv, hidxv⟩⟩
                        · exact ⟨idxh, hdir⟩
                        · exact absurd hidxv (hnot_i v hv_not idxv)
                      have hhj_dir : ∃ idxhj : Fin (Boolean.signature.Arity (C.program.lines hj).op),
                          (C.program.lines hj).wires idxhj = .input j := by
                        rcases hhj_read.2 with ⟨idxh, hdir | ⟨v, _, hv_not, idxv, hidxv⟩⟩
                        · exact ⟨idxh, hdir⟩
                        · exact absurd hidxv (hnot_j v hv_not idxv)
                      rcases hhi_dir with ⟨idxhi, hidxhi⟩
                      rcases hhj_dir with ⟨idxhj, hidxhj⟩
                      have hhi_ne_k : hi ≠ k := fun hEq => by
                        subst hEq
                        exact hno_reads_input_and_implied i g hi isOr hg_ann_i ⟨idxhi, hidxhi⟩ ⟨idxk, hidxk⟩
                      have hhj_ne_k : hj ≠ k := fun hEq => by
                        subst hEq
                        exact hno_reads_input_and_implied j g hj isOr hg_ann_j ⟨idxhj, hidxhj⟩ ⟨idxk, hidxk⟩
                      -- SUBCASE 2.4: `x_i` or `x_j` has a 3rd consumer!
                      have hsub24 : ∀ (var : Fin (m + 2)) (hv : Fin C.size)
                          (idxhv : Fin (Boolean.signature.Arity (C.program.lines hv).op)),
                          hv ≠ g → hv ≠ k →
                          (C.program.lines hv).wires idxhv = .input var →
                          (∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                            (C.program.lines g).wires idxg = .input var) →
                          (∀ x, x var = isOr → C.program.eval Boolean.interpretation x g = isOr) →
                          (∃ (h₂ : Fin C.size) (idx₂ : Fin (Boolean.signature.Arity (C.program.lines h₂).op)),
                            h₂ ≠ g ∧ h₂ ≠ hv ∧ (C.program.lines h₂).wires idx₂ = .input var) →
                          4 * (m + 1) ≤ s := by
                        intro var hv idxhv hhv_g hhv_k hidxhv ⟨idxg, hidxg⟩ hg_ann ⟨h₂, idx₂, hh₂_g, hh₂_hv, hidx₂⟩
                        set S := simplifyProgram (restrictInMap var isOr) C.program
                        have hvar_c : S.env (.input var) = .inl isOr := by
                          rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                        have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap var false) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                          · exact simplifyProgram_or_true (restrictInMap var true) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                        have hk_elim : k ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program k
                            idxk isOr (by rw [hidxk]; exact hg_res.2)
                        have hhv_elim : hv ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program hv
                            idxhv isOr (by rw [hidxhv]; exact hvar_c)
                        have hh₂_elim : h₂ ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program h₂
                            idx₂ isOr (by rw [hidx₂]; exact hvar_c)
                        have hh₂_k : h₂ ≠ k := fun hEq => by
                          subst hEq
                          exact hno_reads_input_and_implied var g h₂ isOr hg_ann ⟨idx₂, hidx₂⟩ ⟨idxk, hidxk⟩
                        apply hwin_of_elim4 var isOr
                        have hsub : ({g, k, hv, h₂} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hg_res.1
                          · exact hk_elim
                          · exact hhv_elim
                          · exact hh₂_elim
                        have hcard4 : ({g, k, hv, h₂} : Finset (Fin C.size)).card = 4 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hh₂_hv.symm] <;>
                            simp [hg_ne_k, hhv_g.symm, hh₂_g.symm, hhv_k.symm, hh₂_k.symm]
                        rw [← hcard4]; exact Finset.card_le_card hsub
                      by_cases hi3 : ∃ (h₂ : Fin C.size)
                          (idx₂ : Fin (Boolean.signature.Arity (C.program.lines h₂).op)),
                          h₂ ≠ g ∧ h₂ ≠ hi ∧ (C.program.lines h₂).wires idx₂ = .input i
                      · exact hsub24 i hi idxhi hhi_ne_g hhi_ne_k hidxhi hg_reads_i hg_ann_i hi3
                      by_cases hj3 : ∃ (h₂ : Fin C.size)
                          (idx₂ : Fin (Boolean.signature.Arity (C.program.lines h₂).op)),
                          h₂ ≠ g ∧ h₂ ≠ hj ∧ (C.program.lines h₂).wires idx₂ = .input j
                      · exact hsub24 j hj idxhj hhj_ne_g hhj_ne_k hidxhj hg_reads_j hg_ann_j hj3
                      push Not at hi3 hj3
                      -- SUBCASE 2.5: `op(k) = op(g)`!
                      by_cases hopk_eq : (C.program.lines k).op = if isOr then .or else .and
                      · set S := simplifyProgram (restrictInMap i isOr) C.program
                        have hi_c : S.env (.input i) = .inl isOr := by
                          rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                        have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                          rcases hg_reads_i with ⟨idxg, hidxg⟩
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap i false) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                          · exact simplifyProgram_or_true (restrictInMap i true) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hi_c⟩
                        have hk_res : k ∈ S.eliminated ∧ S.env (.gate k) = .inl isOr := by
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap i false) C.program k
                              hopk_eq ⟨idxk, by rw [hidxk]; exact hg_res.2⟩
                          · exact simplifyProgram_or_true (restrictInMap i true) C.program k
                              hopk_eq ⟨idxk, by rw [hidxk]; exact hg_res.2⟩
                        have hhi_elim : hi ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program hi
                            idxhi isOr (by rw [hidxhi]; exact hi_c)
                        obtain ⟨k', idxk', hidxk', hk'_elim⟩ :=
                          hconst_has_consumer i isOr k isOr hk_res.2
                        have hk_lt_k' : k.val < k'.val :=
                          program_lines_gate_lt C.program k' idxk' k hidxk'
                        have hk_ann_i : ∀ x, x i = isOr →
                            C.program.eval Boolean.interpretation x k = isOr := by
                          intro x hx
                          rw [← Program.lines_eval]
                          rcases hlk : C.program.lines k with ⟨opk, wiresk⟩
                          rw [hlk] at hopk_eq; dsimp only at hopk_eq; subst hopk_eq
                          obtain ⟨a, ha⟩ := line_has_wire_transport hlk ⟨idxk, hidxk⟩
                          dsimp only at ha
                          have hga := hg_ann_i x hx
                          cases isOr
                          · simp only [Line.eval, Boolean.interpretation]
                            have ha01 : a = (0 : Fin 2) ∨ a = (1 : Fin 2) := by
                              rcases a with ⟨v, hv⟩; change v < 2 at hv
                              rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
                              · left; rfl
                              · right; rfl
                            rcases ha01 with rfl | rfl
                            · simp [ha, hga]
                            · simp [ha, hga]
                          · simp only [Line.eval, Boolean.interpretation]
                            have ha01 : a = (0 : Fin 2) ∨ a = (1 : Fin 2) := by
                              rcases a with ⟨v, hv⟩; change v < 2 at hv
                              rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
                              · left; rfl
                              · right; rfl
                            rcases ha01 with rfl | rfl
                            · simp [ha, hga]
                            · simp [ha, hga]
                        have hhi_ne_k' : hi ≠ k' := fun hEq => by
                          subst hEq
                          exact hno_reads_input_and_implied i k hi isOr hk_ann_i
                            ⟨idxhi, hidxhi⟩ ⟨idxk', hidxk'⟩
                        apply hwin_of_elim4 i isOr
                        have hsub : ({g, hi, k, k'} : Finset (Fin C.size)) ⊆ S.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hg_res.1
                          · exact hhi_elim
                          · exact hk_res.1
                          · exact hk'_elim
                        have hcard4 : ({g, hi, k, k'} : Finset (Fin C.size)).card = 4 := by
                          have hne1 : g ≠ k' := fun he => by rw [he] at hg_lt_k; omega
                          have hne2 : k ≠ k' := fun he => by rw [he] at hk_lt_k'; exact Nat.lt_irrefl _ hk_lt_k'
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hne2] <;>
                            simp [hhi_ne_g.symm, hg_ne_k, hne1, hhi_ne_k, hhi_ne_k']
                        rw [← hcard4]; exact Finset.card_le_card hsub
                      -- SUBCASE 2.6: `op(hi) = op(g)` OR `op(hj) = op(g)`!
                      have hsub26 : ∀ (var : Fin (m + 2)) (hv : Fin C.size)
                          (idxhv : Fin (Boolean.signature.Arity (C.program.lines hv).op)),
                          hv ≠ g → hv ≠ k →
                          (C.program.lines hv).wires idxhv = .input var →
                          (∃ idxg : Fin (Boolean.signature.Arity (C.program.lines g).op),
                            (C.program.lines g).wires idxg = .input var) →
                          (C.program.lines hv).op = (if isOr then .or else .and) →
                          4 * (m + 1) ≤ s := by
                        intro var hv idxhv hhv_g hhv_k hidxhv ⟨idxg, hidxg⟩ hophv
                        set S := simplifyProgram (restrictInMap var isOr) C.program
                        have hvar_c : S.env (.input var) = .inl isOr := by
                          rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                        have hg_res : g ∈ S.eliminated ∧ S.env (.gate g) = .inl isOr := by
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap var false) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                          · exact simplifyProgram_or_true (restrictInMap var true) C.program g
                              (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hvar_c⟩
                        have hhv_res : hv ∈ S.eliminated ∧ S.env (.gate hv) = .inl isOr := by
                          cases isOr
                          · exact simplifyProgram_and_false (restrictInMap var false) C.program hv
                              hophv ⟨idxhv, by rw [hidxhv]; exact hvar_c⟩
                          · exact simplifyProgram_or_true (restrictInMap var true) C.program hv
                              hophv ⟨idxhv, by rw [hidxhv]; exact hvar_c⟩
                        have hk_elim : k ∈ S.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap var isOr) C.program k
                            idxk isOr (by rw [hidxk]; exact hg_res.2)
                        obtain ⟨m_h, idxmh, hidxmh, hmh_elim⟩ :=
                          hconst_has_consumer var isOr hv isOr hhv_res.2
                        have hhv_lt_m : hv.val < m_h.val :=
                          program_lines_gate_lt C.program m_h idxmh hv hidxmh
                        have hm_ne_g : m_h ≠ g := by
                          intro hEq; subst hEq
                          obtain ⟨a, ha⟩ := line_has_wire_transport hlineg ⟨idxmh, hidxmh⟩
                          dsimp only at ha
                          have har : Boolean.signature.Arity (if isOr then Boolean.Op.or else .and) = 2 := by
                            cases isOr <;> rfl
                          have ha01 : a = idx0 ∨ a = idx1 := by
                            have h1 : a.val < 2 := fin_arity_lt_two (by cases isOr <;> rfl) a
                            rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
                            · left; exact Fin.ext h0
                            · right; exact Fin.ext h1
                          rcases ha01 with rfl | rfl
                          · change w₁ = .gate hv at ha; rw [hw₁_in] at ha; cases ha
                          · change w₂ = .gate hv at ha; rw [hw₂_in] at ha; cases ha
                        by_cases hmk : m_h ≠ k
                        · apply hwin_of_elim4 var isOr
                          have hsub : ({g, k, hv, m_h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with hz | hz | hz | hz <;> rw [hz]
                            · exact hg_res.1
                            · exact hk_elim
                            · exact hhv_res.1
                            · exact hmh_elim
                          have hcard4 : ({g, k, hv, m_h} : Finset (Fin C.size)).card = 4 := by
                            have hne1 : hv ≠ m_h := fun he => by rw [he] at hhv_lt_m; exact Nat.lt_irrefl _ hhv_lt_m
                            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_pair hne1] <;>
                              simp [hg_ne_k, hhv_g.symm, hm_ne_g.symm, hhv_k.symm, hmk.symm]
                          rw [← hcard4]; exact Finset.card_le_card hsub
                        · -- `m_h = k`! Both inputs of `k` are `.gate g` and `.gate hv` (both `.inl isOr`)!
                          push Not at hmk
                          rcases hmk with rfl
                          have hk_both : ∀ idx : Fin (Boolean.signature.Arity (C.program.lines m_h).op),
                              S.env ((C.program.lines m_h).wires idx) = .inl isOr := by
                            intro idx
                            have hne_idx : idxk ≠ idxmh := fun hEq => by
                              rw [hEq, hidxmh] at hidxk
                              exact hhv_g (Wire.gate.inj hidxk)
                            have har : Boolean.signature.Arity (C.program.lines m_h).op = 2 := by
                              rcases hopm : (C.program.lines m_h).op with c | _ | _ | _
                              · rw [hopm] at hk_bin; simp [isBinaryOp] at hk_bin
                              · rw [hopm] at hk_bin; simp [isBinaryOp] at hk_bin
                              · rfl
                              · rfl
                            have hidx_eq : idx = idxk ∨ idx = idxmh := by
                              have h1 : idx.val < 2 := fin_arity_lt_two hk_bin idx
                              have h2 : idxk.val < 2 := fin_arity_lt_two hk_bin idxk
                              have h3 : idxmh.val < 2 := fin_arity_lt_two hk_bin idxmh
                              have h4 : idxk.val ≠ idxmh.val := fun he => hne_idx (Fin.ext he)
                              rcases (by omega : idx.val = idxk.val ∨ idx.val = idxmh.val) with he | he
                              · left; exact Fin.ext he
                              · right; exact Fin.ext he
                            rcases hidx_eq with rfl | rfl
                            · rw [hidxk]; exact hg_res.2
                            · rw [hidxmh]; exact hhv_res.2
                          have hk_bin_or : (C.program.lines m_h).op = .and ∨ (C.program.lines m_h).op = .or := by
                            rcases hopm : (C.program.lines m_h).op with c | _ | _ | _
                            · rw [hopm] at hk_bin; simp [isBinaryOp] at hk_bin
                            · rw [hopm] at hk_bin; simp [isBinaryOp] at hk_bin
                            · exact Or.inl rfl
                            · exact Or.inr rfl
                          have hk_const := simplifyProgram_bin_both_const (restrictInMap var isOr)
                            C.program m_h isOr hk_bin_or hk_both
                          obtain ⟨k', idxk', hidxk', hk'_elim⟩ :=
                            hconst_has_consumer var isOr m_h isOr hk_const.2
                          have hk_lt_k' : m_h.val < k'.val :=
                            program_lines_gate_lt C.program k' idxk' m_h hidxk'
                          apply hwin_of_elim4 var isOr
                          have hsub : ({g, hv, m_h, k'} : Finset (Fin C.size)) ⊆ S.eliminated := by
                            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with hz | hz | hz | hz <;> rw [hz]
                            · exact hg_res.1
                            · exact hhv_res.1
                            · exact hk_const.1
                            · exact hk'_elim
                          have hcard4 : ({g, hv, m_h, k'} : Finset (Fin C.size)).card = 4 := by
                            have hne1 : g ≠ k' := fun he => by rw [he] at hg_lt_k; omega
                            have hne2 : hv ≠ k' := fun he => by rw [he] at hhv_lt_m; omega
                            have hne3 : m_h ≠ k' := fun he => by rw [he] at hk_lt_k'; exact Nat.lt_irrefl _ hk_lt_k'
                            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_pair hne3] <;>
                              simp [hhv_g.symm, hg_ne_k, hne1, hhv_k, hne2]
                          rw [← hcard4]; exact Finset.card_le_card hsub
                      by_cases hophi_eq : (C.program.lines hi).op = if isOr then .or else .and
                      · exact hsub26 i hi idxhi hhi_ne_g hhi_ne_k hidxhi hg_reads_i hophi_eq
                      by_cases hophj_eq : (C.program.lines hj).op = if isOr then .or else .and
                      · exact hsub26 j hj idxhj hhj_ne_g hhj_ne_k hidxhj hg_reads_j hophj_eq
                      -- ===================== SUBCASE 2.7 (EXACT OPPOSITE-OP NEIGHBORHOOD) =====================
                      -- `op(k) = op(hi) = op(hj) = !isOr`!
                      have hopk_opp : (C.program.lines k).op = if isOr then .and else .or := by
                        rcases hop : (C.program.lines k).op with c | _ | _ | _
                        · rw [hop] at hk_bin; simp [isBinaryOp] at hk_bin
                        · rw [hop] at hk_bin; simp [isBinaryOp] at hk_bin
                        · cases isOr
                          · exact absurd hop hopk_eq
                          · rfl
                        · cases isOr
                          · rfl
                          · exact absurd hop hopk_eq
                      have hophi_opp : (C.program.lines hi).op = if isOr then .and else .or := by
                        have hbin := hhi_read.1
                        rcases hop : (C.program.lines hi).op with c | _ | _ | _
                        · rw [hop] at hbin; simp [isBinaryOp] at hbin
                        · rw [hop] at hbin; simp [isBinaryOp] at hbin
                        · cases isOr
                          · exact absurd hop hophi_eq
                          · rfl
                        · cases isOr
                          · rfl
                          · exact absurd hop hophi_eq
                      have hophj_opp : (C.program.lines hj).op = if isOr then .and else .or := by
                        have hbin := hhj_read.1
                        rcases hop : (C.program.lines hj).op with c | _ | _ | _
                        · rw [hop] at hbin; simp [isBinaryOp] at hbin
                        · rw [hop] at hbin; simp [isBinaryOp] at hbin
                        · cases isOr
                          · exact absurd hop hophj_eq
                          · rfl
                        · cases isOr
                          · rfl
                          · exact absurd hop hophj_eq
                      -- Restrict `x_i := !isOr` (`S₁`): `g` dies, `hi` becomes `.inl (!isOr)`!
                      set S₁ := simplifyProgram (restrictInMap i (!isOr)) C.program
                      have hi_c1 : S₁.env (.input i) = .inl (!isOr) := by
                        rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                      have hg_elim1 : g ∈ S₁.eliminated := by
                        rcases hg_reads_i with ⟨idxg, hidxg⟩
                        exact simplifyProgram_elim_of_const_arg (restrictInMap i (!isOr)) C.program
                          g idxg (!isOr) (by rw [hidxg]; exact hi_c1)
                      have hhi_res1 : hi ∈ S₁.eliminated ∧ S₁.env (.gate hi) = .inl (!isOr) := by
                        cases isOr
                        · exact simplifyProgram_or_true (restrictInMap i true) C.program hi
                            hophi_opp ⟨idxhi, by rw [hidxhi]; exact hi_c1⟩
                        · exact simplifyProgram_and_false (restrictInMap i false) C.program hi
                            hophi_opp ⟨idxhi, by rw [hidxhi]; exact hi_c1⟩
                      -- Helper: NO gate reading `.gate _` can equal `g` (since `g` reads only inputs!).
                      have hne_g_of_reads_gate : ∀ (z w : Fin C.size)
                          (idx : Fin (Boolean.signature.Arity (C.program.lines z).op)),
                          (C.program.lines z).wires idx = .gate w → z ≠ g := by
                        intro z w idx hwire hEq; subst hEq
                        obtain ⟨a, ha⟩ := line_has_wire_transport hlineg ⟨idx, hwire⟩
                        dsimp only at ha
                        have har : Boolean.signature.Arity (if isOr then Boolean.Op.or else .and) = 2 := by
                          cases isOr <;> rfl
                        have ha01 : a = idx0 ∨ a = idx1 := by
                          have h1 : a.val < 2 := fin_arity_lt_two (by cases isOr <;> rfl) a
                          rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
                          · left; exact Fin.ext h0
                          · right; exact Fin.ext h1
                        rcases ha01 with rfl | rfl
                        · change w₁ = .gate w at ha; rw [hw₁_in] at ha; cases ha
                        · change w₂ = .gate w at ha; rw [hw₂_in] at ha; cases ha
                      -- SUBCASE 2.7a: `hi` has a `.not` consumer `uh`!
                      by_cases hnot_hi : ∃ uh : Fin C.size, (C.program.lines uh).op = .not ∧
                          ∃ idxuh : Fin (Boolean.signature.Arity (C.program.lines uh).op),
                            (C.program.lines uh).wires idxuh = .gate hi
                      · rcases hnot_hi with ⟨uh, huh_not, idxuh, hidxuh⟩
                        obtain ⟨mu, idxmu, hidxmu⟩ := hnot_has_consumer uh huh_not
                        have huh_res := simplifyProgram_not_const (restrictInMap i (!isOr)) C.program
                          uh (!isOr) huh_not ⟨idxuh, by rw [hidxuh]; exact hhi_res1.2⟩
                        have hmu_elim : mu ∈ S₁.eliminated :=
                          simplifyProgram_elim_of_const_arg (restrictInMap i (!isOr)) C.program mu
                            idxmu isOr (by rw [hidxmu]; simpa using huh_res.2)
                        have hhi_lt_uh : hi.val < uh.val :=
                          program_lines_gate_lt C.program uh idxuh hi hidxuh
                        have huh_lt_mu : uh.val < mu.val :=
                          program_lines_gate_lt C.program mu idxmu uh hidxmu
                        have huh_ne_g : uh ≠ g := hne_g_of_reads_gate uh hi idxuh hidxuh
                        have hmu_ne_g : mu ≠ g := hne_g_of_reads_gate mu uh idxmu hidxmu
                        apply hwin_of_elim4 i (!isOr)
                        have hsub : ({g, hi, uh, mu} : Finset (Fin C.size)) ⊆ S₁.eliminated := by
                          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with hz | hz | hz | hz <;> rw [hz]
                          · exact hg_elim1
                          · exact hhi_res1.1
                          · exact huh_res.1
                          · exact hmu_elim
                        have hcard4 : ({g, hi, uh, mu} : Finset (Fin C.size)).card = 4 := by
                          have hne1 : hi ≠ uh := fun he => by rw [he] at hhi_lt_uh; exact Nat.lt_irrefl _ hhi_lt_uh
                          have hne2 : hi ≠ mu := fun he => by rw [he] at hhi_lt_uh; omega
                          have hne3 : uh ≠ mu := fun he => by rw [he] at huh_lt_mu; exact Nat.lt_irrefl _ huh_lt_mu
                          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                            Finset.card_pair hne3] <;>
                            simp [hhi_ne_g.symm, huh_ne_g.symm, hmu_ne_g.symm, hne1, hne2]
                        rw [← hcard4]; exact Finset.card_le_card hsub
                      · push Not at hnot_hi
                        obtain ⟨mg, idxmg, hidxmg, hmg_elim1⟩ :=
                          hconst_has_consumer i (!isOr) hi (!isOr) hhi_res1.2
                        have hhi_lt_mg : hi.val < mg.val :=
                          program_lines_gate_lt C.program mg idxmg hi hidxmg
                        have hmg_ne_g : mg ≠ g := hne_g_of_reads_gate mg hi idxmg hidxmg
                        -- SUBCASE 2.7b: `hi` has a second consumer `m₂ ≠ mg`!
                        by_cases hm₂_ex : ∃ (m₂ : Fin C.size)
                            (idxm₂ : Fin (Boolean.signature.Arity (C.program.lines m₂).op)),
                            m₂ ≠ mg ∧ (C.program.lines m₂).wires idxm₂ = .gate hi
                        · rcases hm₂_ex with ⟨m₂, idxm₂, hm₂_ne, hidxm₂⟩
                          have hm₂_elim1 : m₂ ∈ S₁.eliminated :=
                            simplifyProgram_elim_of_const_arg (restrictInMap i (!isOr)) C.program m₂
                              idxm₂ (!isOr) (by rw [hidxm₂]; exact hhi_res1.2)
                          have hhi_lt_m₂ : hi.val < m₂.val :=
                            program_lines_gate_lt C.program m₂ idxm₂ hi hidxm₂
                          have hm₂_ne_g : m₂ ≠ g := hne_g_of_reads_gate m₂ hi idxm₂ hidxm₂
                          apply hwin_of_elim4 i (!isOr)
                          have hsub : ({g, hi, mg, m₂} : Finset (Fin C.size)) ⊆ S₁.eliminated := by
                            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with hz | hz | hz | hz <;> rw [hz]
                            · exact hg_elim1
                            · exact hhi_res1.1
                            · exact hmg_elim1
                            · exact hm₂_elim1
                          have hcard4 : ({g, hi, mg, m₂} : Finset (Fin C.size)).card = 4 := by
                            have hne1 : hi ≠ mg := fun he => by rw [he] at hhi_lt_mg; exact Nat.lt_irrefl _ hhi_lt_mg
                            have hne2 : hi ≠ m₂ := fun he => by rw [he] at hhi_lt_m₂; exact Nat.lt_irrefl _ hhi_lt_m₂
                            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                              Finset.card_pair hm₂_ne.symm] <;>
                              simp [hhi_ne_g.symm, hmg_ne_g.symm, hm₂_ne_g.symm, hne1, hne2]
                          rw [← hcard4]; exact Finset.card_le_card hsub
                        · push Not at hm₂_ex
                          -- `mg` is the UNIQUE consumer of `hi` (and binary since `hnot_hi`!).
                          -- SUBCASE 2.7c: `op(mg) = op(hi)` (`!isOr`)!
                          by_cases hopmg_opp : (C.program.lines mg).op = if isOr then .and else .or
                          · have hmg_res1 : mg ∈ S₁.eliminated ∧ S₁.env (.gate mg) = .inl (!isOr) := by
                              cases isOr
                              · exact simplifyProgram_or_true (restrictInMap i true) C.program mg
                                  hopmg_opp ⟨idxmg, by rw [hidxmg]; exact hhi_res1.2⟩
                              · exact simplifyProgram_and_false (restrictInMap i false) C.program mg
                                  hopmg_opp ⟨idxmg, by rw [hidxmg]; exact hhi_res1.2⟩
                            obtain ⟨m', idxm', hidxm', hm'_elim1⟩ :=
                              hconst_has_consumer i (!isOr) mg (!isOr) hmg_res1.2
                            have hmg_lt_m' : mg.val < m'.val :=
                              program_lines_gate_lt C.program m' idxm' mg hidxm'
                            have hm'_ne_g : m' ≠ g := hne_g_of_reads_gate m' mg idxm' hidxm'
                            apply hwin_of_elim4 i (!isOr)
                            have hsub : ({g, hi, mg, m'} : Finset (Fin C.size)) ⊆ S₁.eliminated := by
                              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                              rcases hz with hz | hz | hz | hz <;> rw [hz]
                              · exact hg_elim1
                              · exact hhi_res1.1
                              · exact hmg_res1.1
                              · exact hm'_elim1
                            have hcard4 : ({g, hi, mg, m'} : Finset (Fin C.size)).card = 4 := by
                              have hne1 : hi ≠ mg := fun he => by rw [he] at hhi_lt_mg; exact Nat.lt_irrefl _ hhi_lt_mg
                              have hne2 : hi ≠ m' := fun he => by rw [he] at hhi_lt_mg; omega
                              have hne3 : mg ≠ m' := fun he => by rw [he] at hmg_lt_m'; exact Nat.lt_irrefl _ hmg_lt_m'
                              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                                Finset.card_pair hne3] <;>
                                simp [hhi_ne_g.symm, hmg_ne_g.symm, hm'_ne_g.symm, hne1, hne2]
                            rw [← hcard4]; exact Finset.card_le_card hsub
                          · -- ===================== SUBCASE 2.7d (RED'KIN'S KILLER SEMANTIC STEP) =====================
                            have hopmg_eq : (C.program.lines mg).op = if isOr then .or else .and := by
                              rcases hop : (C.program.lines mg).op with c | _ | _ | _
                              · exact absurd hop (hno_const_op mg c)
                              · exact absurd hidxmg (hnot_hi mg hop idxmg)
                              · cases isOr
                                · rfl
                                · exact absurd hop hopmg_opp
                              · cases isOr
                                · exact absurd hop hopmg_opp
                                · rfl
                            have hmg_ne_k : mg ≠ k := by
                              intro hEq; rw [hEq, hopk_opp] at hopmg_eq; cases isOr <;> simp at hopmg_eq
                            have hmg_ne_hj : mg ≠ hj := by
                              intro hEq; rw [hEq, hophj_opp] at hopmg_eq; cases isOr <;> simp at hopmg_eq
                            -- Extract `hi = x_i ∘₂ w_a` and `mg = hi ∘₁ w_c`!
                            rcases hlineHi : C.program.lines hi with ⟨opHi, wiresHi⟩
                            rw [hlineHi] at hophi_opp; dsimp only at hophi_opp; subst hophi_opp
                            obtain ⟨a_i, ha_i⟩ := line_has_wire_transport hlineHi ⟨idxhi, hidxhi⟩
                            dsimp only at ha_i
                            let a_a : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.and else .or)) :=
                              ⟨if a_i.val = 0 then 1 else 0, by
                                by_cases h0 : a_i.val = 0 <;> cases isOr <;> simp [h0]⟩
                            let w_a := wiresHi a_a
                            have hw_a_lt : wireLt w_a hi := wireLt_of_lines_eq C.program hi hlineHi a_a
                            have hhi_eval_wa : ∀ x, C.program.eval Boolean.interpretation x hi =
                                if isOr then (x i && C.program.trace Boolean.interpretation x w_a)
                                else (x i || C.program.trace Boolean.interpretation x w_a) := by
                              intro x; rw [← Program.lines_eval, hlineHi]
                              have ha01 : a_i.val = 0 ∨ a_i.val = 1 := by
                                have hlt := fin_arity_lt_two (by cases isOr <;> rfl) a_i; omega
                              have htr_i : C.program.trace Boolean.interpretation x (wiresHi a_i) = x i := by
                                rw [ha_i]; rfl
                              cases isOr
                              · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval, Boolean.interpretation]
                                rcases ha01 with h0 | h1
                                · have e0 : (0 : Fin 2) = a_i := Fin.ext h0.symm
                                  have e1 : (1 : Fin 2) = a_a := Fin.ext (by simp [a_a, h0])
                                  rw [e0, e1]; exact congrArg₂ (· || ·) htr_i rfl
                                · have e0 : (0 : Fin 2) = a_a := Fin.ext (by simp [a_a, h1])
                                  have e1 : (1 : Fin 2) = a_i := Fin.ext h1.symm
                                  rw [e0, e1]; exact (congrArg₂ (· || ·) rfl htr_i).trans (Bool.or_comm _ _)
                              · simp only [↓reduceIte, Line.eval, Boolean.interpretation]
                                rcases ha01 with h0 | h1
                                · have e0 : (0 : Fin 2) = a_i := Fin.ext h0.symm
                                  have e1 : (1 : Fin 2) = a_a := Fin.ext (by simp [a_a, h0])
                                  rw [e0, e1]; exact congrArg₂ (· && ·) htr_i rfl
                                · have e0 : (0 : Fin 2) = a_a := Fin.ext (by simp [a_a, h1])
                                  have e1 : (1 : Fin 2) = a_i := Fin.ext h1.symm
                                  rw [e0, e1]; exact (congrArg₂ (· && ·) rfl htr_i).trans (Bool.and_comm _ _)
                            have hwa_ne_i : w_a ≠ .input i := by
                              intro hEq
                              apply hno_equiv_earlier hi (.input i) trivial
                              intro x
                              change x i = C.program.eval Boolean.interpretation x hi
                              rw [hhi_eval_wa x, hEq, Program.trace_input]
                              cases isOr <;> cases x i <;> rfl
                            rcases hlineMg : C.program.lines mg with ⟨opMg, wiresMg⟩
                            rw [hlineMg] at hopmg_eq; dsimp only at hopmg_eq; subst hopmg_eq
                            obtain ⟨a_h, ha_h⟩ := line_has_wire_transport hlineMg ⟨idxmg, hidxmg⟩
                            dsimp only at ha_h
                            let a_c : Fin (Boolean.signature.Arity (if isOr then Boolean.Op.or else .and)) :=
                              ⟨if a_h.val = 0 then 1 else 0, by
                                by_cases h0 : a_h.val = 0 <;> cases isOr <;> simp [h0]⟩
                            let w_c := wiresMg a_c
                            have hw_c_lt : wireLt w_c mg := wireLt_of_lines_eq C.program mg hlineMg a_c
                            have hmg_eval_wc : ∀ x, C.program.eval Boolean.interpretation x mg =
                                if isOr then
                                  (C.program.eval Boolean.interpretation x hi ||
                                   C.program.trace Boolean.interpretation x w_c)
                                else
                                  (C.program.eval Boolean.interpretation x hi &&
                                   C.program.trace Boolean.interpretation x w_c) := by
                              intro x; rw [← Program.lines_eval, hlineMg]
                              have ha01 : a_h.val = 0 ∨ a_h.val = 1 := by
                                have hlt := fin_arity_lt_two (by cases isOr <;> rfl) a_h; omega
                              have htr_h : C.program.trace Boolean.interpretation x (wiresMg a_h) =
                                  C.program.eval Boolean.interpretation x hi := by
                                rw [ha_h]; rfl
                              cases isOr
                              · simp only [Bool.false_eq_true, ↓reduceIte, Line.eval, Boolean.interpretation]
                                rcases ha01 with h0 | h1
                                · have e0 : (0 : Fin 2) = a_h := Fin.ext h0.symm
                                  have e1 : (1 : Fin 2) = a_c := Fin.ext (by simp [a_c, h0])
                                  rw [e0, e1]; exact congrArg₂ (· && ·) htr_h rfl
                                · have e0 : (0 : Fin 2) = a_c := Fin.ext (by simp [a_c, h1])
                                  have e1 : (1 : Fin 2) = a_h := Fin.ext h1.symm
                                  rw [e0, e1]; exact (congrArg₂ (· && ·) rfl htr_h).trans (Bool.and_comm _ _)
                              · simp only [↓reduceIte, Line.eval, Boolean.interpretation]
                                rcases ha01 with h0 | h1
                                · have e0 : (0 : Fin 2) = a_h := Fin.ext h0.symm
                                  have e1 : (1 : Fin 2) = a_c := Fin.ext (by simp [a_c, h0])
                                  rw [e0, e1]; exact congrArg₂ (· || ·) htr_h rfl
                                · have e0 : (0 : Fin 2) = a_c := Fin.ext (by simp [a_c, h1])
                                  have e1 : (1 : Fin 2) = a_h := Fin.ext h1.symm
                                  rw [e0, e1]; exact (congrArg₂ (· || ·) rfl htr_h).trans (Bool.or_comm _ _)
                            have hwc_ne_hi : w_c ≠ .gate hi := by
                              intro hEq
                              apply hno_equiv_earlier mg (.gate hi) hhi_lt_mg
                              intro x
                              change C.program.eval Boolean.interpretation x hi =
                                C.program.eval Boolean.interpretation x mg
                              rw [hmg_eval_wc x, hEq, Program.trace_gateWire, Program.gateFunction_apply]
                              cases isOr <;> cases C.program.eval Boolean.interpretation x hi <;> rfl
                            have hwc_ne_i : w_c ≠ .input i := by
                              intro hEq
                              have hmg_ne_hi : mg ≠ hi := fun he => by
                                rw [he] at hhi_lt_mg; exact Nat.lt_irrefl _ hhi_lt_mg
                              have hread_i : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines mg).op),
                                  (C.program.lines mg).wires idx = .input i := by
                                rw [hlineMg]; exact ⟨a_c, hEq⟩
                              rcases hread_i with ⟨idx, hidx⟩
                              exact hi3 mg idx hmg_ne_g hmg_ne_hi hidx
                            -- Core semantic theorem: under `x j = isOr`, `eval x mg = x i`!
                            have hmg_eq_xi_on_xj : ∀ x : Fin (m + 2) → Bool, x j = isOr →
                                C.program.eval Boolean.interpretation x mg = x i := by
                              intro x hxj
                              let x' : Fin (m + 2) → Bool := fun t => if t = i then !(x i) else x t
                              have hxj' : x' j = isOr := by simp [x', hij.symm, hxj]
                              -- Every gate `< mg` other than `hi` agrees on `x` and `x'`!
                              have hlt_mg_agree : ∀ t (ht : t < C.size), t < mg.val → ⟨t, ht⟩ ≠ hi →
                                  C.program.eval Boolean.interpretation x' ⟨t, ht⟩ =
                                    C.program.eval Boolean.interpretation x ⟨t, ht⟩ := by
                                intro t
                                induction t using Nat.strong_induction_on with
                                | ind t iht =>
                                    intro ht htmg hne_hi
                                    let u : Fin C.size := ⟨t, ht⟩
                                    change C.program.eval Boolean.interpretation x' u =
                                      C.program.eval Boolean.interpretation x u
                                    by_cases hug : u = g
                                    · rw [hug, hg_ann_j x' hxj', hg_ann_j x hxj]
                                    · rw [← Program.lines_eval, ← Program.lines_eval]
                                      unfold Line.eval; congr 1; funext idx
                                      simp only [Function.comp_apply]
                                      cases hwi : (C.program.lines u).wires idx with
                                      | input a =>
                                          have hai : a ≠ i := fun hEq => by
                                            subst hEq; exact hi3 u idx hug hne_hi hwi
                                          simp only [Wire.elim_input, x', hai, ↓reduceIte]
                                      | gate v =>
                                          have hvlt : v.val < t :=
                                            program_lines_gate_lt C.program u idx v hwi
                                          have hv_ne_hi : v ≠ hi := by
                                            intro hEq; subst hEq
                                            have hu_ne_mg : u ≠ mg := fun he => by
                                              have : t = mg.val := congrArg Fin.val he; omega
                                            exact hm₂_ex u idx hu_ne_mg hwi
                                          simp only [Wire.elim_gate]
                                          exact iht v.val hvlt v.isLt (lt_trans hvlt htmg) hv_ne_hi
                              have hwa_same : C.program.trace Boolean.interpretation x' w_a =
                                  C.program.trace Boolean.interpretation x w_a := by
                                cases hwa : w_a with
                                | input a =>
                                    have hai : a ≠ i := fun hEq => by subst hEq; exact hwa_ne_i hwa
                                    simp only [Program.trace_input, x', hai, ↓reduceIte]
                                | gate v =>
                                    rw [hwa] at hw_a_lt
                                    change v.val < hi.val at hw_a_lt
                                    have hv_ne_hi : v ≠ hi := fun he => by
                                      rw [he] at hw_a_lt; exact Nat.lt_irrefl _ hw_a_lt
                                    exact hlt_mg_agree v.val v.isLt (lt_trans hw_a_lt hhi_lt_mg) hv_ne_hi
                              have hwc_same : C.program.trace Boolean.interpretation x' w_c =
                                  C.program.trace Boolean.interpretation x w_c := by
                                cases hwc : w_c with
                                | input a =>
                                    have hai : a ≠ i := fun hEq => by subst hEq; exact hwc_ne_i hwc
                                    simp only [Program.trace_input, x', hai, ↓reduceIte]
                                | gate v =>
                                    rw [hwc] at hw_c_lt
                                    change v.val < mg.val at hw_c_lt
                                    have hv_ne_hi : v ≠ hi := fun he => by
                                      subst he; exact hwc_ne_hi hwc
                                    exact hlt_mg_agree v.val v.isLt hw_c_lt hv_ne_hi
                              -- Prove `eval x' mg ≠ eval x mg` (otherwise ALL gates `≠ hi` agree, contradicting parity!).
                              have hmg_flip : C.program.eval Boolean.interpretation x' mg ≠
                                  C.program.eval Boolean.interpretation x mg := by
                                intro hmg_same
                                have hall_agree : ∀ t (ht : t < C.size), ⟨t, ht⟩ ≠ hi →
                                    C.program.eval Boolean.interpretation x' ⟨t, ht⟩ =
                                      C.program.eval Boolean.interpretation x ⟨t, ht⟩ := by
                                  intro t
                                  induction t using Nat.strong_induction_on with
                                  | ind t iht =>
                                      intro ht hne_hi
                                      let u : Fin C.size := ⟨t, ht⟩
                                      change C.program.eval Boolean.interpretation x' u =
                                        C.program.eval Boolean.interpretation x u
                                      by_cases hug : u = g
                                      · rw [hug, hg_ann_j x' hxj', hg_ann_j x hxj]
                                      by_cases hum : u = mg
                                      · rw [hum, hmg_same]
                                      · rw [← Program.lines_eval, ← Program.lines_eval]
                                        unfold Line.eval; congr 1; funext idx
                                        simp only [Function.comp_apply]
                                        cases hwi : (C.program.lines u).wires idx with
                                        | input a =>
                                            have hai : a ≠ i := fun hEq => by
                                              subst hEq; exact hi3 u idx hug hne_hi hwi
                                            simp only [Wire.elim_input, x', hai, ↓reduceIte]
                                        | gate v =>
                                            have hvlt : v.val < t :=
                                              program_lines_gate_lt C.program u idx v hwi
                                            have hv_ne_hi : v ≠ hi := fun hEq => by
                                              subst hEq; exact hm₂_ex u idx hum hwi
                                            simp only [Wire.elim_gate]
                                            exact iht v.val hvlt v.isLt hv_ne_hi
                                have hout_ne_i : C.outputs 0 ≠ .input i := by
                                  intro hout
                                  let y₀ : Fin (m + 2) → Bool := fun _ => false
                                  let y₁ : Fin (m + 2) → Bool := fun t => if t = j then !(y₀ j) else y₀ t
                                  have hsame : evalBool C y₁ 0 = evalBool C y₀ 0 := by
                                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout,
                                      Program.trace, Wire.elim_input, y₁, hij, ↓reduceIte]
                                  rw [hcomp y₁, hcomp y₀, parityFn_flip_bit y₀ j] at hsame
                                  cases b <;> cases parityFn (m + 2) y₀ <;> simp at hsame
                                have hout_ne_hi : C.outputs 0 ≠ .gate hi := by
                                  intro hout
                                  let y₀ : Fin (m + 2) → Bool := fun t => if t = i then !isOr else false
                                  let y₁ : Fin (m + 2) → Bool := fun t => if t = j then !(y₀ j) else y₀ t
                                  have hyi0 : y₀ i = !isOr := by simp [y₀]
                                  have hyi1 : y₁ i = !isOr := by simp [y₁, hij, hyi0]
                                  have hsame : evalBool C y₁ 0 = evalBool C y₀ 0 := by
                                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout,
                                      Program.trace_gateWire, Program.gateFunction_apply,
                                      hhi_eval_wa, hyi0, hyi1]
                                    cases isOr <;> simp
                                  rw [hcomp y₁, hcomp y₀, parityFn_flip_bit y₀ j] at hsame
                                  cases b <;> cases parityFn (m + 2) y₀ <;> simp at hsame
                                have hsame : evalBool C x' 0 = evalBool C x 0 := by
                                  simp only [evalBool, Circuit.eval, Function.comp_apply]
                                  cases hout : C.outputs 0 with
                                  | input a =>
                                      have hai : a ≠ i := fun hEq => by subst hEq; exact hout_ne_i hout
                                      simp only [Program.trace_input, x', hai, ↓reduceIte]
                                  | gate u =>
                                      have hu_ne : u ≠ hi := fun hEq => by subst hEq; exact hout_ne_hi hout
                                      simp only [Program.trace_gateWire, Program.gateFunction_apply]
                                      exact hall_agree u.val u.isLt hu_ne
                                rw [hcomp x', hcomp x, parityFn_flip_bit x i] at hsame
                                cases b <;> cases parityFn (m + 2) x <;> simp at hsame
                              -- From `hmg_flip` and `hwa_same`, `hwc_same`, deduce `eval x mg = x i` directly!
                              rw [hmg_eval_wc x', hmg_eval_wc x, hhi_eval_wa x', hhi_eval_wa x,
                                hwa_same, hwc_same] at hmg_flip
                              rw [hmg_eval_wc x, hhi_eval_wa x]
                              have hxi' : x' i = !(x i) := by simp [x']
                              rw [hxi'] at hmg_flip
                              cases isOr <;> cases hxi : x i <;>
                                cases hta : C.program.trace Boolean.interpretation x w_a <;>
                                cases htc : C.program.trace Boolean.interpretation x w_c <;>
                                simp [hxi, hta, htc] at hmg_flip ⊢
                            -- Now restrict `x_j := isOr` (`S₂`)! Already `{g, k, hj} ⊆ S₂.eliminated`!
                            set S₂ := simplifyProgram (restrictInMap j isOr) C.program
                            have hj_c2 : S₂.env (.input j) = .inl isOr := by
                              rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                            have hg_res2 : g ∈ S₂.eliminated ∧ S₂.env (.gate g) = .inl isOr := by
                              rcases hg_reads_j with ⟨idxg, hidxg⟩
                              cases isOr
                              · exact simplifyProgram_and_false (restrictInMap j false) C.program g
                                  (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hj_c2⟩
                              · exact simplifyProgram_or_true (restrictInMap j true) C.program g
                                  (by rw [hlineg]; rfl) ⟨idxg, by rw [hidxg]; exact hj_c2⟩
                            have hk_elim2 : k ∈ S₂.eliminated :=
                              simplifyProgram_elim_of_const_arg (restrictInMap j isOr) C.program k
                                idxk isOr (by rw [hidxk]; exact hg_res2.2)
                            have hhj_elim2 : hj ∈ S₂.eliminated :=
                              simplifyProgram_elim_of_const_arg (restrictInMap j isOr) C.program hj
                                idxhj isOr (by rw [hidxhj]; exact hj_c2)
                            by_cases hmg_in : mg ∈ S₂.eliminated
                            · -- `mg` ALSO eliminated syntactically → 4 distinct gates `{g, k, hj, mg}`!
                              apply hwin_of_elim4 j isOr
                              have hsub : ({g, k, hj, mg} : Finset (Fin C.size)) ⊆ S₂.eliminated := by
                                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                                rcases hz with hz | hz | hz | hz <;> rw [hz]
                                · exact hg_res2.1
                                · exact hk_elim2
                                · exact hhj_elim2
                                · exact hmg_in
                              have hcard4 : ({g, k, hj, mg} : Finset (Fin C.size)).card = 4 := by
                                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                                  Finset.card_pair hmg_ne_hj.symm] <;>
                                  simp [hg_ne_k, hhj_ne_g.symm, hmg_ne_g.symm, hhj_ne_k.symm, hmg_ne_k.symm]
                              rw [← hcard4]; exact Finset.card_le_card hsub
                            · -- `mg` survived in `S₂` as gate `mg'`, which is semantically equiv to `.input i'`!
                              obtain ⟨mg', hmg'_env⟩ :=
                                simplifyProgram_env_gate_of_not_eliminated (restrictInMap j isOr)
                                  C.program mg hmg_in
                              have hcard3 : 3 ≤ S₂.eliminated.card := by
                                have hsub : ({g, k, hj} : Finset (Fin C.size)) ⊆ S₂.eliminated := by
                                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                                  rcases hz with hz | hz | hz <;> rw [hz]
                                  · exact hg_res2.1
                                  · exact hk_elim2
                                  · exact hhj_elim2
                                have hc3 : ({g, k, hj} : Finset (Fin C.size)).card = 3 := by
                                  rw [Finset.card_insert_of_notMem, Finset.card_pair hhj_ne_k.symm]
                                  simp [hg_ne_k, hhj_ne_g.symm]
                                rw [← hc3]; exact Finset.card_le_card hsub
                              -- `S₂.env (C.outputs 0)` must be `.inr w_out` (restricted parity is non-constant).
                              have hD_eval : ∀ y : Fin (m + 1) → Bool,
                                  evalBool (boolCircuit_restrict C j isOr) y 0 =
                                    xor (xor b isOr) (parityFn (m + 1) y) := by
                                intro y
                                rw [eval_boolCircuit_restrict, hcomp, parityFn_insertBit]
                                cases b <;> cases isOr <;> cases parityFn (m + 1) y <;> rfl
                              have hw_out_ex : ∃ w_out : Wire (m + 1) S₂.size,
                                  S₂.env (C.outputs 0) = .inr w_out := by
                                cases hout : S₂.env (C.outputs 0) with
                                | inr w_out => exact ⟨w_out, rfl⟩
                                | inl c =>
                                    exfalso
                                    obtain ⟨y₁, y₂, hne⟩ :=
                                      parity_xor_nonconst (n := m + 1) (by omega) (xor b isOr)
                                    have hev : ∀ y, evalBool (boolCircuit_restrict C j isOr) y 0 = c := by
                                      intro y
                                      rw [eval_boolCircuit_restrict]
                                      have hs := simplifyProgram_eval (restrictInMap j isOr) C.program y
                                        (C.outputs 0)
                                      rw [hout, evalInMap_restrictInMap] at hs
                                      exact hs.symm
                                    exact hne (by rw [← hD_eval y₁, ← hD_eval y₂, hev y₁, hev y₂])
                              rcases hw_out_ex with ⟨w_out, hw_out⟩
                              -- Find `i' : Fin (m + 1)` with `insertBit j isOr y i = y i'`.
                              obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
                              have hmg'_equiv : ∀ y : Fin (m + 1) → Bool,
                                  S₂.program.trace Boolean.interpretation y (.input i') =
                                    S₂.program.trace Boolean.interpretation y (.gate mg') := by
                                intro y
                                have hs := simplifyProgram_eval (restrictInMap j isOr) C.program y (.gate mg)
                                rw [hmg'_env, evalInMap_restrictInMap] at hs
                                simp only [evalSymWire] at hs
                                rw [hs, Program.trace_gateWire, Program.gateFunction_apply,
                                  hmg_eq_xi_on_xj (insertBit j isOr y) (insertBit_self j isOr y),
                                  ← hi', insertBit_succAbove]
                                rfl
                              obtain ⟨k_red, hk_red, q_red, ρ_red, hρ_red⟩ :=
                                exists_deleteGate_of_equiv Boolean.interpretation S₂.program mg'
                                  (.input i') trivial hmg'_equiv
                              let D' : BoolCircuit (m + 1) 1 := ⟨q_red, fun _ => ρ_red w_out⟩
                              have hD'_eval : ∀ y : Fin (m + 1) → Bool,
                                  evalBool D' y 0 = xor (xor b isOr) (parityFn (m + 1) y) := by
                                intro y
                                change q_red.trace Boolean.interpretation y (ρ_red w_out) = _
                                rw [hρ_red y w_out]
                                have hs := simplifyProgram_eval (restrictInMap j isOr) C.program y
                                  (C.outputs 0)
                                rw [hw_out, evalInMap_restrictInMap] at hs
                                simp only [evalSymWire] at hs
                                rw [hs]
                                have := hD_eval y
                                rwa [eval_boolCircuit_restrict] at this
                              have hD'_lb : 4 * m ≤ D'.size := by
                                simpa using ih (xor b isOr) D' hD'_eval
                              have hacc := simplifyProgram_size_add_eliminated (restrictInMap j isOr) C.program
                              change S₂.size + S₂.eliminated.card = C.size at hacc
                              change 4 * m ≤ k_red at hD'_lb
                              omega
                · -- CASE 1': `w₂ = .gate v₂` with `v₂ = NOT(.input j)`!
                  exact hcase_not_input j i false v₂ w₁ hij.symm
                    (by rw [hw₂_g] at hw₂_lt; exact hw₂_lt) hw₁_lt hv₂_not ⟨idxv₂, hidxv₂⟩
                    (by rw [hlineg]; exact ⟨idx1, hw₂_g⟩) hp₁_eval
                    (fun x => by
                      rw [hg_eval x, hp₂_eval x]
                      cases isOr <;> cases x j <;>
                        cases C.program.trace Boolean.interpretation x w₁ <;> rfl)
              · -- CASE 1: `w₁ = .gate v₁` with `v₁ = NOT(.input i)`!
                exact hcase_not_input i j p₂ v₁ w₂ hij
                  (by rw [hw₁_g] at hw₁_lt; exact hw₁_lt) hw₂_lt hv₁_not ⟨idxv₁, hidxv₁⟩
                  (by rw [hlineg]; exact ⟨idx0, hw₁_g⟩) hp₂_eval
                  (fun x => by
                    rw [hg_eval x, hp₁_eval x]
                    cases isOr <;> cases x i <;>
                      cases C.program.trace Boolean.interpretation x w₂ <;> rfl)

/-! ## 4. Part 3 — Sharp Pullback onto `m`-Point `secp256k1` Summation -/

private theorem eval_compressedBitSub_sharp {m : ℕ} (x : Fin m → Bool) :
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

/-- **Sharp Multi-Point `secp256k1` Binary-Gate Lower Bound (`3 * (m - 1) ≤ binaryGateCount C`):**
Every `BoolCircuit (m * 257) 1` taking `m` compressed 257-bit `secp256k1` points (`m < Secp256k1.n`)
and computing `dlog_G (P₁ + ... + P_m) % 2` contains at least **`3 * (m - 1)`** binary gates. -/
theorem secp256k1_iterAdd_binary_gates_ge {m : ℕ}
    (hm : m < Secp256k1.n) (C : BoolCircuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    3 * (m - 1) ≤ binaryGateCount C := by
  let C' : BoolCircuit m 1 := boolCircuit_substInput C (compressedBitSub m)
  have hcomp' : ∀ x : Fin m → Bool, evalBool C' x 0 = xor false (AC0Floor.parityFn m x) := by
    intro x
    change evalBool (boolCircuit_substInput C (compressedBitSub m)) x 0 = _
    rw [eval_boolCircuit_substInput, eval_compressedBitSub_sharp, hcomp, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]
    simp
  exact le_trans (schnorr_parity_binary_gates_ge m false C' hcomp')
    (binaryGateCount_boolCircuit_substInput_le C (compressedBitSub m))

/-- **Sharp Multi-Point `secp256k1` Total-Gate Lower Bound (`4 * (m - 1) ≤ C.size`):**
Every `BoolCircuit (m * 257) 1` taking `m` compressed 257-bit `secp256k1` points (`m < Secp256k1.n`)
and computing `dlog_G (P₁ + ... + P_m) % 2` has at least **`4 * (m - 1)`** total De Morgan gates,
matching `parityDeMorganCircuit` identically. -/
theorem secp256k1_iterAdd_size_ge_sharp {m : ℕ}
    (hm : m < Secp256k1.n) (C : BoolCircuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    4 * (m - 1) ≤ C.size := by
  by_cases hm2 : m ≤ 1
  · omega
  have hm1 : 1 ≤ m := by omega
  let C' : BoolCircuit m 1 := boolCircuit_substInput C (compressedBitSub m)
  have hcomp' : ∀ x : Fin m → Bool, evalBool C' x 0 = xor false (AC0Floor.parityFn m x) := by
    intro x
    change evalBool (boolCircuit_substInput C (compressedBitSub m)) x 0 = _
    rw [eval_boolCircuit_substInput, eval_compressedBitSub_sharp, hcomp, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]
    simp
  have hno_neg : ∀ j : Fin (m * 257), ∀ i : Fin m, compressedBitSub m j ≠ .neg i := by
    intro j i; unfold compressedBitSub; split_ifs <;> simp
  have hnc : ∃ x₁ x₂ : Fin m → Bool,
      evalBool C (fun j => (compressedBitSub m j).eval x₁) 0 ≠
      evalBool C (fun j => (compressedBitSub m j).eval x₂) 0 := by
    obtain ⟨x₁, x₂, hne⟩ := parity_xor_nonconst hm1 false
    refine ⟨x₁, x₂, ?_⟩
    rw [← eval_boolCircuit_substInput, ← eval_boolCircuit_substInput, hcomp' x₁, hcomp' x₂]
    exact hne
  exact le_trans (redkin_parity_size_ge m false C' hcomp')
    (size_boolCircuit_substInput_le_of_no_neg C (compressedBitSub m) hno_neg hnc)

/-! ## 5. Part 4 — Unconditional `3 ≤ C.depth` Breakthrough on Concrete `secp256k1` `BoolCircuit 513 256` -/

/-! ### 5a. General Depth-≤2 Wire Structure in `Cslib` `Program` -/

private theorem program_depths_pos_sharp {σ : Signature} {m g : ℕ} (P : Program σ m g) (i : Fin g) :
    0 < P.depths i := by
  induction P with
  | empty => exact Fin.elim0 i
  | gate P line ih =>
      cases i using Fin.lastCases with
      | last =>
          rw [Program.depths_gate_last]
          exact Line.depth_pos line P.wireDepths
      | cast j =>
          rw [Program.depths_gate_castSucc]
          exact ih j

private theorem wire_renaming_castSucc_eq {m g : ℕ} (w : Wire m g) :
    Wire.Renaming.castSucc w = w.castSucc := by
  cases w <;> rfl

private theorem program_wireDepths_le_of_lines {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (u : Fin s) (idx : Fin (σ.Arity (P.lines u).op)) :
    P.wireDepths ((P.lines u).wires idx) + 1 ≤ P.depths u := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.depths_gate_last]
          have hcur : ∃ idx' : Fin (σ.Arity line.op),
              ((P.gate line).lines (Fin.last g)).wires idx = (line.wires idx').castSucc := by
            obtain ⟨idx', h'⟩ := line_has_wire_transport (Program.lines_gate_last P line) ⟨idx, rfl⟩
            exact ⟨idx', h'.symm.trans (wire_renaming_castSucc_eq (line.wires idx'))⟩
          rcases hcur with ⟨idx', h'⟩
          rw [h', Program.wireDepths_gate_castSucc]
          have hpos : 0 < line.depth P.wireDepths := Line.depth_pos line P.wireDepths
          have hall := (Line.depth_le_add_one_iff line P.wireDepths
            (d := line.depth P.wireDepths - 1)).mp (by omega)
          have hle := hall idx'
          omega
      | cast u' =>
          rw [Program.depths_gate_castSucc]
          have hcur : ∃ idx' : Fin (σ.Arity (P.lines u').op),
              ((P.gate line).lines u'.castSucc).wires idx = ((P.lines u').wires idx').castSucc := by
            obtain ⟨idx', h'⟩ :=
              line_has_wire_transport (Program.lines_gate_castSucc P line u') ⟨idx, rfl⟩
            exact ⟨idx', h'.symm.trans (wire_renaming_castSucc_eq ((P.lines u').wires idx'))⟩
          rcases hcur with ⟨idx', h'⟩
          rw [h', Program.wireDepths_gate_castSucc]
          exact ih u' idx'

private theorem wire_eq_input_of_wireDepths_zero {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (w : Wire m s) (hw : P.wireDepths w = 0) :
    ∃ a : Fin m, w = Wire.input a := by
  cases w with
  | input a => exact ⟨a, rfl⟩
  | gate v =>
      rw [Program.wireDepths_gateWire] at hw
      have hpos := program_depths_pos_sharp P v
      omega

/-- Exact 6-way classification of any depth-`≤ 1` wire on `Fin 513 → Bool` inputs whose
affine-flag bit `0` is `true`. -/
private inductive Depth1AffineClass {s : ℕ} (P : Program Boolean.signature 513 s) (w : Wire 513 s) : Prop where
  | constFalse (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
      P.trace Boolean.interpretation inp w = false)
  | constTrue (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
      P.trace Boolean.interpretation inp w = true)
  | posCoord (a : Fin 513) (ha : 1 ≤ a.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = inp a)
  | negCoord (a : Fin 513) (ha : 1 ≤ a.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = !(inp a))
  | andCoords (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = (inp a && inp b))
  | orCoords (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = (inp a || inp b))

private theorem depth_le_one_wire_classify {s : ℕ}
    (P : Program Boolean.signature 513 s) (w : Wire 513 s) (hd : P.wireDepths w ≤ 1) :
    Depth1AffineClass P w := by
  cases w with
  | input a =>
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by decide⟩ := Fin.ext ha0
        exact .constTrue (fun inp h0 => by change inp a = true; rw [ha, h0])
      · exact .posCoord a (by omega) (fun inp _ => rfl)
  | gate v =>
      rw [Program.wireDepths_gateWire] at hd
      have harg_in : ∀ idx : Fin (Boolean.signature.Arity (P.lines v).op),
          ∃ a : Fin 513, (P.lines v).wires idx = Wire.input a := by
        intro idx
        have hle := program_wireDepths_le_of_lines P v idx
        exact wire_eq_input_of_wireDepths_zero P _ (by omega)
      rcases hlv : P.lines v with ⟨opv, wiresv⟩
      have harg_in' : ∀ idx : Fin (Boolean.signature.Arity opv),
          ∃ a : Fin 513, wiresv idx = Wire.input a := by
        intro idx
        obtain ⟨idx', h'⟩ := line_has_wire_transport hlv.symm ⟨idx, rfl⟩
        obtain ⟨a, ha⟩ := harg_in idx'
        dsimp only at h'
        exact ⟨a, h'.symm.trans ha⟩
      have hev_v : ∀ inp : Fin 513 → Bool,
          P.trace Boolean.interpretation inp (.gate v) =
            Line.eval ⟨opv, wiresv⟩ Boolean.interpretation inp (P.eval Boolean.interpretation inp) := by
        intro inp
        rw [Program.trace_gateWire, Program.gateFunction_apply, ← Program.lines_eval, hlv]
      cases opv with
      | const c =>
          cases c
          · exact .constFalse (fun inp _ => by rw [hev_v inp]; rfl)
          · exact .constTrue (fun inp _ => by rw [hev_v inp]; rfl)
      | not =>
          obtain ⟨a, ha⟩ := harg_in' 0
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            exact .constFalse (fun inp h0 => by
              rw [hev_v inp]
              simp only [Line.eval, Boolean.interpretation, Function.comp_apply, ha, Wire.elim_input]
              rw [haeq, h0]; rfl)
          · exact .negCoord a (by omega) (fun inp _ => by
              rw [hev_v inp]
              simp [Line.eval, Boolean.interpretation, ha])
      | and =>
          obtain ⟨a, ha⟩ := harg_in' 0
          obtain ⟨b, hb⟩ := harg_in' 1
          have hev_and : ∀ inp, P.trace Boolean.interpretation inp (.gate v) = (inp a && inp b) := by
            intro inp; rw [hev_v inp]
            simp [Line.eval, Boolean.interpretation, ha, hb]
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .constTrue (fun inp h0 => by rw [hev_and inp, haeq, hbeq, h0]; rfl)
            · exact .posCoord b (by omega) (fun inp h0 => by rw [hev_and inp, haeq, h0]; rfl)
          · by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .posCoord a (by omega) (fun inp h0 => by
                rw [hev_and inp, hbeq, h0, Bool.and_true])
            · exact .andCoords a b (by omega) (by omega) (fun inp _ => hev_and inp)
      | or =>
          obtain ⟨a, ha⟩ := harg_in' 0
          obtain ⟨b, hb⟩ := harg_in' 1
          have hev_or : ∀ inp, P.trace Boolean.interpretation inp (.gate v) = (inp a || inp b) := by
            intro inp; rw [hev_v inp]
            simp [Line.eval, Boolean.interpretation, ha, hb]
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            exact .constTrue (fun inp h0 => by rw [hev_or inp, haeq, h0]; rfl)
          · by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .constTrue (fun inp h0 => by rw [hev_or inp, hbeq, h0, Bool.or_true])
            · exact .orCoords a b (by omega) (by omega) (fun inp _ => hev_or inp)

/-! ### 5b. 79-Point Kernel-Verified `secp256k1` Affine Witness Chain & Pair-Coverage Certificates -/

private def depth3Start : ℕ := 2 ^ 255 + 111

private def depth3Chain : List (ℕ × ℕ) :=
  [
    (0xFD3D9530B124F98D5D6F20EB96BBF79EBAA075F600D759F316C3F0D58D9D8A24,
     0x21C3BDB743FA0E50AB8981B3451194D22CCD33608878F876C49E400E1E97844A),
    (0x5DA2E321466E34374518FCDE5160D32E97C2A9AF04332C107D1DB87F4BD33DA6,
     0x0836EF1FA2DF8A484F5E082A937F461FDCDE075FF34F07ADD4E4869204C1F480),
    (0x556BE1D27D5276E053102E83BE2C4B7EDBA7A9741946617DA1D79A49E2269EE5,
     0x14FFC248CCF8A0BE370E599F056A3244417A2092EFDAC28F4ECF83FBBBB22620),
    (0xCAD0F79793354D92455A468E95F2F3EC3ED7C9D9ABACE7408128DC731F6C04F2,
     0x79D4E452F7C678199AD48E80DC1B8E9FC30A4B079C4C3278DC7B1F059B3211E7),
    (0x582285D4BE2026DD60E6DCB36DCD4EF5823A7055AE6FC1E51E8A0D025204B215,
     0x49BD1BEC9881C3F961C37B02A28628B7097C136B376885487FE3866389DECEB3),
    (0xDC33C396DFBD068D24B15F3346B387960267F8596801444E83C09662F04EA83E,
     0x146DCEBE5E48F87726D2C821D488829E11B352D1EEA1176A333D2842D04AADDB),
    (0x77E647AA0A8E60FEB5A4BD6D664C9970B3FC2AEEB0F143AA025295C67AA89329,
     0xBF0FF99A068AFAB7D61D6E88975A7C7D09681C84ABD737291A0D438DCBE7B977),
    (0xA87E03F3540C99A86842017213C03C9991670CD3CC479758F1420927DCDCF22A,
     0x40EC6B23422573431B8D880C83234325D3245295A1A0198F045306B46EB4ACA5),
    (0x7B644606E9D630A10BDAE5A80A91DEC03E1C703937419B4E9E6D644BBF8E1662,
     0x86FEBB9597DD3A0C55C85275C13434664047934DEF90D673EC2F15D5E0B1899C),
    (0x1407D5870FA055039ABB4365134808779C14D9D15D63B33D3F7653FCD11199BF,
     0x2B1143A6FA9F8EB0BC4A05593B990F5F22D59835D79681524337594949D9505D),
    (0xE8B54E299446BA294734B184DF0F249855114DA53795034A365C0835AAAA41DB,
     0x324A73CBDACD7E947B37569D2457B4FB610036D1E2E39D88C5434D74C415C113),
    (0x77B955F21DAA17AC191BC3EC5FDC35C13F26E59217D53518C206330DEAD74F51,
     0xE4902B3513321367CAE50B8C1DAF15E3EAF85DBD6B022B1112C63A1E0325920C),
    (0x9E0A1066FD20BF7A6A3A413BED7CBADECE3D581B750A24AFB76718CE046A06FD,
     0x4EA110AD733171F8F9DC0640848EC4A11189A41B9708AEDB712562ED761552B8),
    (0x368D89D2C4A27F16222DDA201A1E2169F56D73B5AB24923D92D710F799A6A703,
     0x6A23833DE79AEC38AC1B1A35DD9AE388C8007423B99F339C9E14AAC951E5CE71),
    (0xEE5DFAAB91D42E5C1EACE120BBF4AB1C73A9727D5E7453C2237CE1C1915D22E0,
     0x957A65757132C373D26B125A365E0CE3D2FB2BB0D39CA72B870360BA57D7D0AB),
    (0x93805922012368BE7BD44149939C901B9F769B2BE2E729CB7813390320FD11F4,
     0x13C788E323E609B697B2E4315EE3376BBF8B2C9889D3F3C8D3E78553199C6F67),
    (0xB267A7E19D5199C1480DBE5E8631FF3DE6AFB8CF19639F747F70BB50FE3CA9C1,
     0x9EAC4B8755C6DD1B66E9676D91E014E3C7D264E546F5E30C56EF425B0B5F53B2),
    (0x616730EDF76B899AFC360C798B2B8068BEADA251AF326C7CE3A4DC79FA041C5E,
     0x30BF55BB8C99D225A795270A599F3BE3EEABA60E9228A8F3327FC8016D47BCE3),
    (0x9FCC3155DAA0E945A7FC206AAF08965858AD90F3B5D19ED6018F5918B856A733,
     0x4E53CFD978D44A9EE09E413FE9F6FC04541D27C25269944C7E4BFBF1CFB5EBE5),
    (0x74D0D8A618FEFE1161DA7A28609312259FCD33761F74CAC87FEADCE6E86640F5,
     0x409AC413B0B8EE06CC7DF1A2EAD50E38C8EB9E91346C0067A4D8CDF6DF4BB657),
    (0x311AF60337E888C786DFF6DA44E895922FFD00423154BF863D64B171BB2172DA,
     0x40A366F323A1D45DDF6D511E3F2209944F86262515D3F31A84A647A522803F78),
    (0x7E22221E088E159CDA8E48EF93A24AA4B90EF9E82507E3C840F747BE8A51F63C,
     0x92D3324BB7A8F17DD0E6CC9E535BFA96F02C88AE5403DF62ED5AF77796E32B1E),
    (0x54D9FCD9FBB5897226535BDB3A69CCB0EB39025E9538A00D701F78516E409C5A,
     0x864AD860D93453E70751110E53F6905E5D42A78F8693E97C302305A5825B9BDC),
    (0xB6B2B178A54FB4BC7B1762E2BF02051E98293050AF47B5675005590595B52E9C,
     0x5945F64FB230E3A5F349C78006A5C9DC0A109913F91DFD69F2784196C2E56B26),
    (0x3C7F54100C1947330FEC3EBEDB1A7388C9D1366647FC66929A72C65C9A75E710,
     0xE85C74E7451BC247BA683159B65C7A952348C882A160AFA5927455117AABD31A),
    (0xF2F38A435CC7660533BDD2832375DE6A6FC0597E51A1C6FF84E0A0729915999A,
     0xF866FCE92FB25B53294B09E578326F33729608A17AB1B6990205E3A15DA6BFDC),
    (0x857EB7DD7733E391409BBF236602FC0C9C545B07261E6C87DE2B021137F9174D,
     0xB56DB826DA7474B9665A7E2E543D293DE65A8C513D7D648DF404DD9660DBB8CC),
    (0x4F4EA318140C5A4F6580479CF37792FFCB53D3D0BF2B1B550B21533223FB1E75,
     0x05AC7139E17CE43B3427B04251A1737A17919367AD1B4410A4F63D431091B157),
    (0xDA6A50E58168837D00D6F9FC4AD8E6ACCC5CD7EB806DD591129A1810C75C6592,
     0xF0D980B46222CF4A96D2B11EFEA59145880A93AFF4B678662CA6844533CADB27),
    (0xED32DB7525E8526BF449CEB673442C93CA679D96C31DD1A3E7A5ACAE43973938,
     0xABD1D808CC1839441BEE838F375C0DBDC3CC33D36B0D429819B8D92BB6ACB601),
    (0x47100221C183A0B47BFD174EE638691F24B47AB1F21A1071840D8BE14DA40757,
     0xF306ED7F413B848E62F9C798B28379E7048000C32541C7472785B74C6CDC67F6),
    (0x87C14C140755B08012F923A387888D4E21060FE6E497064FBDC9D75E7DAE4399,
     0x29342F6B142A175DD3F5BA206AB183506435C038919BBA0F786F3670159B324A),
    (0xE646D775C37F7905144A00E10F6B0279A136A6B9393255666B6F5C3326FA2A42,
     0xEC5DD9585571D61CBE0D484158C716FECA6F1AB9EBA0E4C176A99C906D3ADB40),
    (0x2482CBD3F801AFCED951B6831ED3558DE71AD7BF47AB1A10563301D553C0B9C7,
     0x5726C18DA83B3911D095C6C4EC51510CCDCD9E07FEFEE4E775498BD84C793F77),
    (0xB21AD6FE226B00E6EC8BDD223457218D5240E143E885F42A82587D71308A1F8D,
     0x712B9EA2AF58A31F9DC40462FB4DF43448EF50C6FC155F4BE1BF49FEB62F670D),
    (0xBED8C2B685307FED8FA501805122BCA77FB59F61B02AC4FE97DD8584FC767919,
     0x4C89C5B7FE6B52676DC758FF30173E6A3FEB8496AD60755572E566BFFF5DC8B3),
    (0x38998FFC25B8C339E58631F4A07D4F379F858CD1BB847EE0D249DB54D235D2C1,
     0xFB055CB700EAC552B034BAB841ACA7B5458939996A5FCDBE3B88FE4EB4482021),
    (0xBF5F5363855E06B33572C7ED24120A365ECF3E48C40640E5ED3AD45AD6DC1D9B,
     0xA7A45F754059CD8A05C1BF2830A3837E646D1923DDAAB1FAEB9D0046A5CF6145),
    (0x4C6BCD267C85F2E45F19B31511568C3C30D25A2C9758508C3DF11D072554FE4B,
     0x86A509ADDD31A8964FCF4722561F3B474E6660A9AA221832E2BA78CA52E21099),
    (0x0342C6151394002F077FD54DCE92C3915AA1E19027D4DB4FB2D3055D796CF940,
     0xEECB650B58A2F2493B3951408D68520D9E43A90B743929170B66D8A5C5386A3F),
    (0xF2D4CE218FC43868F794CFDDD5E91AF9AD6F00C98133AF5C817219BD18E9663B,
     0x593A6B1C0A8192A15AD730D28B8570B27B76DA136DD140F68CB8EBACB267417B),
    (0xC144315D31FC1876500DA12584E751743D67572BA5B02A71CD428B2E8BEC3CBF,
     0x0A1EC7AB9C26394AA9BEF4AE62F6F74D22BE1E81F91114B9949B68E1A058917A),
    (0x32084563BD7ADD75517E839475C908D8DF73C8A9D8508DA1AE75A487DA01A175,
     0x725678158A88DBFCC0100CC913F7EB0DC7E1D147E43A8ACBBC5F6B76551882BB),
    (0xCF5D9A9C5A17C6D31976B850446503A335DC7478E13AC9DFFB5D95CB2A033891,
     0xFA0ABBB188D1B257DAA801A42E551C4A7A4A1189096E741A87E8AA4BDEE43F94),
    (0x558021429088356FE01AF8DE904D24C4DB966FB6152506CC0953DDA288B60F50,
     0xC085F6F9DAC015097A513E0F2733BCD066E0B4C589936FCB509B064209FB6F21),
    (0x8C0A4D60C1156002F1C316BC432E3802D60A8E99D1A2EA757FDA10F2D6FED3AB,
     0x8C8F9DFCD6844AA366D8658499243885D8448A04DC395F33107FDF31C72AC3F7),
    (0x18D5D92C9E1A8E100F7654A897602407FFC68B9CC10DA2AB80A1D5340A6DD4DF,
     0xDE25A807C75391FAB56D20FB10AAF5B87563A7A0837EFF8CE18BB3C4AD9A14CC),
    (0x13A8202D0ADC08EDB4BA656D1F2765DB3962A63187E8B87F02980113BC8A8FFD,
     0x30FF41AA848C37817EF4B76A00A88F68BC279AC974CA01780B08D9EC11AFC8FB),
    (0x99D10C5A66BDE353C3E9B27B3773C8D35277E6E5C74AF1300B1E40098436F92A,
     0x4FE78D216EC419302C10EC90959DC60D79751D889E256F07A6B3CF1FEE0578A4),
    (0xDADC96B9249E644CADDBEE7742CBBEE0F408A161D02E7B0D971EFAC1EAB9B455,
     0x98097F8926943506176B56A71C9F4714379DDA87A3F9215CD6CD9AF81245F5A1),
    (0xBEB5D1AE020E4407B259B51F92264AD678509C2D97B66FE0CC6C180501640295,
     0xC1B739EF7722280FCC5305353F12D3B38787F0E33445897F88F5641DEE911324),
    (0xC9563ED9F74436ABFDD3EA15D31306A48A31DB06B1B6A99009753926ED52CB0D,
     0x72B0604939429E2C7ADCADBCEB25C2189BC97DC66EE6CD93201672F3192DD350),
    (0xEFCBE763400874C89E56EEE964D436D170D91BEDAD3E2472E3C39CDA2B606A0D,
     0x1EE138DDD55C8D9658746887EE8D261FC44B5D86AD47D91E3C927C0F8E0D33F2),
    (0x4360D433C17E3CFA304ADE537D3AC1AB7C28816980E199487DD69BD7D334049D,
     0x9442586C170883C6CE711E919D05608A46DA7FAF5058AD244A330B81E60286FF),
    (0x7A4130A82022488E33D0D597718BB006D13D4101FAAB87B1EE62A5CD6EDF67EF,
     0xCA3A2695F2AFEA19146F4D2CC88FF7D7BCF74B2B20FC68B890CC37CFB0367521),
    (0xAA346E8D31F16D9A6FC7609A9054167957DB94A7E524F1EA7FEF36CD332B7985,
     0xB895A0C538842874B5BC81D10AEAF093CACE2C460E02C8618D0255870AA295B3),
    (0x2483DF7482C6E0D02692D24E8555AA33E55CC150CDC6FBC24EBDB01941994725,
     0xDD5F50CF5FCF2095CB373DEE6D50D6CFF3A27C7B078E61FFBADD3D227170A2ED),
    (0xCA1FD60C8C068BBF0589E53CAE76F8CAD75C6FDFB970726534E22641E94AD35F,
     0x0F34619EEA018216DCC154E6619FC2ACDA778A8E10641F6955604C54A42CC084),
    (0x07DC2F017DF7D672A916EAFB1A2CA3572A1C08DC3AC31609A3E6DD6686BE3CAD,
     0xFCDA6FB20F0E1DEA7C42997AEEAF59A55C493671723C193852381C497459A26C),
    (0x864429210E5B6E2153C98A80F537C2269C3B52BA2DBA2CA8B576906A83A68454,
     0x164E41A62D8C151D5835F9032D73AEA9E6EF95B84644713EE70625034B1719C3),
    (0x54A32EAB2A52CE0E06920A3334702B77652FB11BEEE03F7C7954F29592B3B1FA,
     0x34909DFCFD3B486AC6C1AE654A55B04DCDE55FEDB325A6A32E0DAC0A30679E77),
    (0x82BD59BE9D7EFCEC52E2BDE8D99521ECCC555E10074FCB0B983510CA3A162E8A,
     0x2D1EB61CD0BBEC95C10F73DE10BF2DAB91AEC26180EE28B87D1587D50DC3F22E),
    (0xAA8AE0E4BA00EB450ACB26F53A7B5BC83EF12E48D6ABE3B809B719AFB35CAC3D,
     0xF5E27FCFCE8DE9B54E56A8A332AA5409E90F37418025F3FE98BCE18CA39C1DF7),
    (0xDCF17A6A53DD2E68D6D373E7D2153B83275F74DA530F935B99F023F02346BDC5,
     0x8A34FA0E577B3CE19E03A0E1AB11C0CDC46AB2CD6769F91678CB562E41B79338),
    (0x758DAD8CC65C3B2A420B421BEA348640513814F9650AEB63F9F278BB1047873C,
     0x16B30C63B3C08DE56D7D42BD3CBDAED5C4A1121D08E11C5BAC06AF8C55315DB5),
    (0xCB320EC9395FEB52FC04D21BDF624F5CF83CC081027D5DF223FD3E0D315BE82B,
     0x00DD484B0F3644F6F35825BABEE3929C83A236268BEE63108AC2732AD35359CF),
    (0x4B390638366CAA486E760F5721C6DC182190A345CCC9044CDFAD47ADA8D0AC17,
     0x683D4A3683BD593F93ECBCBEC198D3824E420525397A79DE89BB8AEA47DE8AA6),
    (0x15BAB092F19D64BE9C65B6BF773AEE4D2E5F52135133538DADC294FF7570EB21,
     0x20F22068B2F83634B7BFB59FD284BC56B960423D103E58D0895342CA941FE691),
    (0x86551295794361ED46C62E5CE7E9FD74934C30D7EF4514E934389766323EF5C8,
     0xE4B1079026D4B75767A2704F6BD32BA8609D48D5276B2C0E86C1256571347416),
    (0x6D3594023B8E22806E53AD6F17A95F522C3661ED25441BA939A1B5297EDA33C1,
     0x2FEADA8FA14C188737BA9B37EC4534C61ABB64BBC27122FBC8A3B3471E239FFD),
    (0x88FC933F95259986E980B230DBCFADF1BCE269A65D5376E0B25F95F4EB7738D9,
     0x025D56E64375E4D1BAC6E1D28AE7FED87F6596920458F68C7A1507BC8C4388CB),
    (0xE70B41F8B0E4D927341AA52D580FFAC1BFC34A23C6E28EF75035A788AF7C3D70,
     0x18B48F39C0EDF02780E7AFFA5E0AEB59FD801558F91A57DC3EF68234FA10758F),
    (0x9C68B048D8734B6930E9831A6ADB5DA8D497D6D04FD678A957767260359687BE,
     0x0CCBF03278BD10E0AE17A3A94779114A55FF8D29621F4671B46A3BE826D7FE93),
    (0x30C1FF7B72169B972AF4FE8B2585D16D3D1149C59664CD3850380223D6482747,
     0xCAEB18B35C5AC229276F2814967B7420BE7F34BAF017293CA7E24EE35E155AAB),
    (0xEF773B45F73BBA31CD394161BFAAE3988C3DE9DDE137FC48BC71D4F591EDE204,
     0x480A547BD0FDDE6B2A23AF21343E97FD46756EE1376B26B6D9DB98334CF61A14),
    (0xD4AD95F1719893573D80032E4A465F4E689A02345FBA4AD2B32D7EA6AB0ADB79,
     0xF767B4A3A9412C51F7360171C129511AB1B4CC6FC6D3F360C9C6D29F7EB89990),
    (0x6BA508C672B33E2254BC2236C7551A2740272DC56E956B9314A890F11B9F5F52,
     0xB2ECBAAB50B998FA4912B8E1DC40EEBC27026C96F4B2D84A18F9304FB2E4E21B),
    (0x5266E4804FA9417953851968CE845BAA62C456BE5BF6FB0EDAD1A0C9DFFBA790,
     0x97A5C586598A9546BF8903BE835BDA2C918932DB2AB364A63A3D7BBA7F1D051B),
    (0xA7F03A26B4775FEB6609A02BB117A463939C14B76E407A0D00C6961108644214,
     0xB14478C4E82FE7F85B0B70F9EC5E76A2BF090EC2D93B3413D8096A1050B0A96E)
  ]

private def checkDepth3Start : Bool :=
  match depth3Chain with
  | [] => false
  | (ax, ay) :: _ =>
      let J := jacSMul 256 depth3Start (Gx, Gy, 1)
      decide (ax < p) && decide (ay < p) &&
      decide (J.2.2 % p ≠ 0) &&
      decide (J.1 % p = (ax * J.2.2 ^ 2) % p) &&
      decide (J.2.1 % p = (ay * J.2.2 ^ 3) % p)

private def checkAffineStep (P₁ P₂ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let dx := msub x₁ Gx
  let dy := msub y₁ Gy
  decide (x₂ < p) && decide (y₂ < p) && decide (x₁ ≠ Gx) &&
  decide ((dy * dy) % p = ((dx * dx) % p * ((x₂ + x₁ + Gx) % p)) % p) &&
  decide ((dx * ((y₂ + y₁) % p)) % p = (dy * msub x₁ x₂) % p)

private def checkAffineChain : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | P₁ :: P₂ :: rest => checkAffineStep P₁ P₂ && checkAffineChain (P₂ :: rest)

private theorem depth3Start_valid : checkDepth3Start = true := by decide
private theorem depth3Chain_valid : checkAffineChain depth3Chain = true := by decide

private theorem msub_cast_sharp (a b : ℕ) :
    ((msub a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold msub
  have hbp : b % p ≤ p := le_of_lt (Nat.mod_lt b p_prime.pos)
  have hle : b % p ≤ a % p + p := le_trans hbp (Nat.le_add_left p (a % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod_eq_of_mod_eq_sharp {a b : ℕ} (h : a % p = b % p) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, h]

private theorem affineStep_add_G {P₁ P₂ : ℕ × ℕ}
    (hx₁ : P₁.1 < p) (hns₁ : affCurve.Nonsingular (P₁.1 : ZMod p) (P₁.2 : ZMod p))
    (hstep : checkAffineStep P₁ P₂ = true) :
    P₂.1 < p ∧ P₂.2 < p ∧
    ∃ hns₂ : affCurve.Nonsingular (P₂.1 : ZMod p) (P₂.2 : ZMod p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p) (P₁.2 : ZMod p) hns₁) + G =
        WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod p) (P₂.2 : ZMod p) hns₂ := by
  rcases P₁ with ⟨x₁, y₁⟩
  rcases P₂ with ⟨x₂, y₂⟩
  dsimp only at hx₁ hns₁ ⊢
  unfold checkAffineStep at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₂, hy₂⟩, hne_nat⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₂, hy₂, ?_⟩
  have hGx_lt : Gx < p := by decide
  have hx_ne : (x₁ : ZMod p) ≠ (Gx : ZMod p) := by
    intro hEq
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hGx_lt] at hval
    exact hne_nat hval
  have hdx_ne : (x₁ : ZMod p) - (Gx : ZMod p) ≠ 0 := sub_ne_zero.mpr hx_ne
  have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
    (h₁ := hns₁) (h₂ := G_nonsingular)
  have hsl : affCurve.slope (x₁ : ZMod p) (Gx : ZMod p) (y₁ : ZMod p) (Gy : ZMod p) =
      ((y₁ : ZMod p) - (Gy : ZMod p)) / ((x₁ : ZMod p) - (Gx : ZMod p)) :=
    WeierstrassCurve.Affine.slope_of_X_ne hx_ne
  have hX_z : ((y₁ : ZMod p) - (Gy : ZMod p)) * ((y₁ : ZMod p) - (Gy : ZMod p)) =
      ((x₁ : ZMod p) - (Gx : ZMod p)) * ((x₁ : ZMod p) - (Gx : ZMod p)) *
        ((x₂ : ZMod p) + (x₁ : ZMod p) + (Gx : ZMod p)) := by
    have hz := zmod_eq_of_mod_eq_sharp hX_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msub_cast_sharp] using hz
  have hY_z : ((x₁ : ZMod p) - (Gx : ZMod p)) * ((y₂ : ZMod p) + (y₁ : ZMod p)) =
      ((y₁ : ZMod p) - (Gy : ZMod p)) * ((x₁ : ZMod p) - (x₂ : ZMod p)) := by
    have hz := zmod_eq_of_mod_eq_sharp hY_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msub_cast_sharp] using hz
  have haddX_eq : affCurve.addX (x₁ : ZMod p) (Gx : ZMod p)
      (affCurve.slope (x₁ : ZMod p) (Gx : ZMod p) (y₁ : ZMod p) (Gy : ZMod p)) = (x₂ : ZMod p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha2 : affCurve.a₂ = 0 := rfl
    rw [ha1, ha2]
    field_simp [hdx_ne]
    linear_combination hX_z
  have haddY_eq : affCurve.addY (x₁ : ZMod p) (Gx : ZMod p) (y₁ : ZMod p)
      (affCurve.slope (x₁ : ZMod p) (Gx : ZMod p) (y₁ : ZMod p) (Gy : ZMod p)) = (y₂ : ZMod p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, haddX_eq, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]
    field_simp [hdx_ne]
    linear_combination -hY_z
  rcases hpt : (WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) hns₁) +
      (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) G_nonsingular) with
    _ | ⟨rx, ry, hns_r⟩
  · rw [hpt] at hadd; cases hadd
  · rw [hpt] at hadd
    cases hadd
    have hns' : affCurve.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p) := by
      rw [← haddX_eq, ← haddY_eq]
      exact hns_r
    refine ⟨hns', ?_⟩
    change (WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) hns₁) +
      (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) G_nonsingular) = _
    rw [hpt]
    have hsome_eq : ∀ {a₁ b₁ a₂ b₂ : ZMod p}
        {h₁ : affCurve.Nonsingular a₁ b₁} {h₂ : affCurve.Nonsingular a₂ b₂},
        a₁ = a₂ → b₁ = b₂ →
        WeierstrassCurve.Affine.Point.some a₁ b₁ h₁ = WeierstrassCurve.Affine.Point.some a₂ b₂ h₂ := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    exact hsome_eq haddX_eq haddY_eq

private theorem checkAffineChain_step :
    ∀ (l : List (ℕ × ℕ)) (r : ℕ) (hr : r + 1 < l.length),
      checkAffineChain l = true →
      checkAffineStep (l[r]'(by omega)) (l[r + 1]'hr) = true
  | [], _, hr, _ => by simp at hr
  | [_], _, hr, _ => by simp at hr
  | P₁ :: P₂ :: rest, 0, _, h => by
      simp only [checkAffineChain, Bool.and_eq_true] at h
      exact h.1
  | _ :: P₂ :: rest, r + 1, hr, h => by
      simp only [checkAffineChain, Bool.and_eq_true] at h
      exact checkAffineChain_step (P₂ :: rest) r (by simpa using hr) h.2

private theorem depth3Chain_represents :
    ∀ (r : ℕ) (hr : r < depth3Chain.length),
      (depth3Chain[r]'hr).1 < p ∧ (depth3Chain[r]'hr).2 < p ∧
      ∃ hns : affCurve.Nonsingular ((depth3Chain[r]'hr).1 : ZMod p) ((depth3Chain[r]'hr).2 : ZMod p),
        (((depth3Start + r : ℕ) : ZMod n) • gen).1 =
          WeierstrassCurve.Affine.Point.some ((depth3Chain[r]'hr).1 : ZMod p)
            ((depth3Chain[r]'hr).2 : ZMod p) hns := by
  intro r
  induction r with
  | zero =>
      intro hr
      have hchk := depth3Start_valid
      unfold checkDepth3Start at hchk
      change (let J := jacSMul 256 depth3Start (Gx, Gy, 1)
        decide ((depth3Chain[0]'hr).1 < p) && decide ((depth3Chain[0]'hr).2 < p) &&
        decide (J.2.2 % p ≠ 0) &&
        decide (J.1 % p = ((depth3Chain[0]'hr).1 * J.2.2 ^ 2) % p) &&
        decide (J.2.1 % p = ((depth3Chain[0]'hr).2 * J.2.2 ^ 3) % p)) = true at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨haxp, hayp⟩, hZne_m⟩, hX_m⟩, hY_m⟩
      refine ⟨haxp, hayp, ?_⟩
      have hhi : depth3Start < n := by decide
      have hrep := jacRep_smul_G 256 depth3Start (lt_trans hhi n_bit_bounds.2)
      set J := jacSMul 256 depth3Start (Gx, Gy, 1)
      have hZne : (J.2.2 : ZMod p) ≠ 0 := by
        intro h0
        exact hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
      rcases hrep with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
      · exact absurd hZ0 hZne
      · have hXc : (J.1 : ZMod p) = ((depth3Chain[0]'hr).1 : ZMod p) * (J.2.2 : ZMod p) ^ 2 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_sharp hX_m
        have hYc : (J.2.1 : ZMod p) = ((depth3Chain[0]'hr).2 : ZMod p) * (J.2.2 : ZMod p) ^ 3 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_sharp hY_m
        have hpx : px = ((depth3Chain[0]'hr).1 : ZMod p) :=
          mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
        have hpy : py = ((depth3Chain[0]'hr).2 : ZMod p) :=
          mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
        subst hpx; subst hpy
        refine ⟨hns, ?_⟩
        rw [add_zero, zmod_smul_gen_val, ZMod.val_natCast_of_lt hhi, hpt]
  | succ r ih =>
      intro hr
      obtain ⟨hx₁, _, hns₁, hpt₁⟩ := ih (by omega)
      have hstep := checkAffineChain_step depth3Chain r hr depth3Chain_valid
      obtain ⟨hx₂, hy₂, hns₂, hadd⟩ := affineStep_add_G hx₁ hns₁ hstep
      refine ⟨hx₂, hy₂, hns₂, ?_⟩
      have hlen : depth3Chain.length = 79 := by decide
      have hlt : depth3Start + (r + 1) < n := by
        have : depth3Start + 79 < n := by decide
        omega
      have hlt1 : depth3Start + r < n := by omega
      have hsmul_succ : (((depth3Start + (r + 1) : ℕ) : ZMod n) • gen).1 =
          (((depth3Start + r : ℕ) : ZMod n) • gen).1 + G := by
        rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast_of_lt hlt,
          ZMod.val_natCast_of_lt hlt1, ← add_assoc, add_nsmul, one_nsmul]
      rw [hsmul_succ, hpt₁, hadd]

private def packPtBits3 (ax ay : ℕ) : ℕ :=
  1 + 2 * ax + 2 ^ 257 * ay

private def fullMask513' : ℕ := 2 ^ 513 - 1
private def coordMask' : ℕ := 2 ^ 513 - 2

private theorem testBit_packPtBits3 {ax ay : ℕ} (hax : ax < 2 ^ 256) (k : Fin 513) :
    (packPtBits3 ax ay).testBit k.val =
      (if k.val = 0 then true
       else if k.val ≤ 256 then ax.testBit (k.val - 1)
       else ay.testBit (k.val - 1 - 256)) := by
  unfold packPtBits3
  by_cases h0 : k.val = 0
  · simp [h0, Nat.testBit_zero]; omega
  · simp only [h0, ↓reduceIte]
    have hdiv1 : (1 + 2 * ax + 2 ^ 257 * ay) / 2 = ax + 2 ^ 256 * ay := by omega
    have htb1 : (1 + 2 * ax + 2 ^ 257 * ay).testBit k.val =
        (ax + 2 ^ 256 * ay).testBit (k.val - 1) := by
      have hk1 : k.val = (k.val - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.testBit_succ, hdiv1]
    rw [htb1]
    by_cases hle : k.val ≤ 256
    · simp only [hle, ↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_gt : 2 * 2 ^ (k.val - 1) ∣ 2 ^ 256 := by
        rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
      rcases hpow_gt with ⟨c, hc⟩
      have h1 : (ax + 2 ^ 256 * ay) / 2 ^ (k.val - 1) = ax / 2 ^ (k.val - 1) + 2 * (c * ay) := by
        have hrew : ax + 2 ^ 256 * ay = ax + 2 ^ (k.val - 1) * (2 * (c * ay)) := by rw [hc]; ring
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [h1]; simp [Nat.add_mul_mod_self_left]
    · simp only [hle, ↓reduceIte]
      have hsplit : k.val - 1 = 256 + (k.val - 1 - 256) := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      conv_lhs => rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv256 : (ax + 2 ^ 256 * ay) / 2 ^ 256 = ay := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hax, zero_add]
      rw [hdiv256]

private theorem testBit_fullMask513' (k : Fin 513) : fullMask513'.testBit k.val = true := by
  unfold fullMask513'
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true k.isLt

private theorem testBit_coordMask' (a : Fin 513) (ha : 1 ≤ a.val) :
    coordMask'.testBit a.val = true := by
  have hcoord : coordMask' = 2 * (2 ^ 512 - 1) := by decide
  have ha1 : a.val = (a.val - 1) + 1 := by omega
  rw [hcoord, ha1, Nat.testBit_succ]
  have hdiv : 2 * (2 ^ 512 - 1) / 2 = 2 ^ 512 - 1 := by decide
  rw [hdiv, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by have := a.isLt; omega)

private theorem depth3Chain_encode_and_eval {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (r : ℕ) (hr : r < depth3Chain.length) :
    encodeSecpPoint (((depth3Start + r : ℕ) : ZMod n) • gen) ⟨0, by decide⟩ = true ∧
    evalBool C (encodeSecpPoint (((depth3Start + r : ℕ) : ZMod n) • gen)) ⟨0, by decide⟩ =
      decide (r % 2 = 0) ∧
    ∀ k : Fin 513,
      encodeSecpPoint (((depth3Start + r : ℕ) : ZMod n) • gen) k =
        (packPtBits3 (depth3Chain[r]'hr).1 (depth3Chain[r]'hr).2).testBit k.val := by
  obtain ⟨haxp, hayp, hns, hpt⟩ := depth3Chain_represents r hr
  have hbits : ∀ k : Fin 513,
      encodeSecpPoint (((depth3Start + r : ℕ) : ZMod n) • gen) k =
        (packPtBits3 (depth3Chain[r]'hr).1 (depth3Chain[r]'hr).2).testBit k.val := by
    intro k
    rw [testBit_packPtBits3 (lt_trans haxp p_bit_bounds.2) k]
    unfold encodeSecpPoint encodeAffinePoint
    rw [hpt]
    dsimp only
    rw [ZMod.val_natCast_of_lt haxp, ZMod.val_natCast_of_lt hayp]
  have hlen : depth3Chain.length = 79 := by decide
  have hlo : 2 ^ 256 - n ≤ depth3Start + r := by
    have : 2 ^ 256 - n ≤ depth3Start := by decide
    omega
  have hhi : depth3Start + r < n := by
    have : depth3Start + 79 < n := by decide
    omega
  have heval := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) ⟨0, by decide⟩
  have hodd : (depth3Start + r).testBit 0 = decide (r % 2 = 0) := by
    have hs : depth3Start % 2 = 1 := by decide
    by_cases hr2 : r % 2 = 0 <;> simp [Nat.testBit_zero, hr2] <;> omega
  refine ⟨?_, ?_, hbits⟩
  · rw [hbits ⟨0, by decide⟩]
    unfold packPtBits3
    simp [Nat.testBit_zero]; omega
  · simpa [encodeNat, hodd] using heval

private def evenIdxElems {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: evenIdxElems rest

private def oddIdxElems {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: oddIdxElems rest

private theorem mem_evenIdxElems {α : Type*} :
    ∀ (l : List α) (x : α), x ∈ evenIdxElems l →
      ∃ (r : ℕ) (hr : r < l.length), r % 2 = 0 ∧ l[r]'hr = x
  | [], _, h => by simp [evenIdxElems] at h
  | [a], x, h => by
      simp only [evenIdxElems, List.mem_singleton] at h
      exact ⟨0, by simp, rfl, h.symm⟩
  | a :: b :: rest, x, h => by
      simp only [evenIdxElems, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨r, hr, hmod, heq⟩ := mem_evenIdxElems rest x hrest
        exact ⟨r + 2, by simp; omega, by omega, heq⟩

private theorem mem_oddIdxElems {α : Type*} :
    ∀ (l : List α) (x : α), x ∈ oddIdxElems l →
      ∃ (r : ℕ) (hr : r < l.length), r % 2 = 1 ∧ l[r]'hr = x
  | [], _, h => by simp [oddIdxElems] at h
  | [_], _, h => by simp [oddIdxElems] at h
  | a :: b :: rest, x, h => by
      simp only [oddIdxElems, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨1, by simp, rfl, rfl⟩
      · obtain ⟨r, hr, hmod, heq⟩ := mem_oddIdxElems rest x hrest
        exact ⟨r + 2, by simp; omega, by omega, heq⟩

private def oddScalarMasks : List ℕ :=
  (evenIdxElems depth3Chain).map fun (ax, ay) => packPtBits3 ax ay

private def oddScalarInvMasks : List ℕ :=
  oddScalarMasks.map fun P => fullMask513' ^^^ P

private def evenScalarMasks : List ℕ :=
  (oddIdxElems depth3Chain).map fun (ax, ay) => packPtBits3 ax ay

private def evenScalarInvMasks : List ℕ :=
  evenScalarMasks.map fun P => fullMask513' ^^^ P

private def pairCoverMask (a : ℕ) (ms : List ℕ) : ℕ :=
  ms.foldl (fun acc M => if M.testBit a then acc ||| M else acc) 0

private def singleCoverMask (ms : List ℕ) : ℕ :=
  ms.foldl (fun acc M => acc ||| M) 0

private theorem oddScalar_pairFF_ok :
    (List.range 512).all (fun t =>
      decide (pairCoverMask (t + 1) oddScalarInvMasks &&& coordMask' = coordMask')) = true := by
  decide

private theorem evenScalar_pairTT_ok :
    (List.range 512).all (fun t =>
      decide (pairCoverMask (t + 1) evenScalarMasks &&& coordMask' = coordMask')) = true := by
  decide

private theorem oddScalar_singleT_ok :
    decide (singleCoverMask oddScalarMasks &&& coordMask' = coordMask') = true := by
  decide

private theorem evenScalar_singleF_ok :
    decide (singleCoverMask evenScalarInvMasks &&& coordMask' = coordMask') = true := by
  decide

private theorem pairCoverMask_foldl_false (a b : ℕ) (ms : List ℕ) (init : ℕ)
    (hinit : init.testBit b = false)
    (hno : ∀ M ∈ ms, ¬(M.testBit a = true ∧ M.testBit b = true)) :
    (ms.foldl (fun acc M => if M.testBit a then acc ||| M else acc) init).testBit b = false := by
  induction ms generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · split_ifs with ha
        · rw [Nat.testBit_or, hinit, Bool.false_or]
          cases hb : hd.testBit b
          · rfl
          · exact absurd ⟨ha, hb⟩ (hno hd (by simp))
        · exact hinit
      · intro M hM; exact hno M (by simp [hM])

private theorem singleCoverMask_foldl_false (b : ℕ) (ms : List ℕ) (init : ℕ)
    (hinit : init.testBit b = false)
    (hno : ∀ M ∈ ms, M.testBit b ≠ true) :
    (ms.foldl (fun acc M => acc ||| M) init).testBit b = false := by
  induction ms generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · rw [Nat.testBit_or, hinit, Bool.false_or]
        cases hb : hd.testBit b
        · rfl
        · exact absurd hb (hno hd (by simp))
      · intro M hM; exact hno M (by simp [hM])

private theorem exists_exact_bit0_true_pair_false {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ = true ∧
      encodeSecpPoint (x • gen) a = false ∧
      encodeSecpPoint (x • gen) b = false := by
  have hexM : ∃ M ∈ oddScalarInvMasks, M.testBit a.val = true ∧ M.testBit b.val = true := by
    by_contra hnone
    push Not at hnone
    have hno : ∀ M ∈ oddScalarInvMasks, ¬(M.testBit a.val = true ∧ M.testBit b.val = true) :=
      fun M hM ⟨h1, h2⟩ => hnone M hM h1 h2
    have hfalse : (pairCoverMask a.val oddScalarInvMasks).testBit b.val = false :=
      pairCoverMask_foldl_false a.val b.val oddScalarInvMasks 0 (Nat.zero_testBit b.val) hno
    have ha_range : a.val - 1 ∈ List.range 512 :=
      List.mem_range.mpr (by have := a.isLt; omega)
    have hchk := List.all_eq_true.mp oddScalar_pairFF_ok (a.val - 1) ha_range
    rw [decide_eq_true_eq] at hchk
    have ha_eq : a.val - 1 + 1 = a.val := by omega
    rw [ha_eq] at hchk
    have htb := congrArg (fun m => m.testBit b.val) hchk
    rw [Nat.testBit_and, hfalse, Bool.false_and, testBit_coordMask' b hb] at htb
    exact Bool.noConfusion htb
  rcases hexM with ⟨M, hM, haM, hbM⟩
  unfold oddScalarInvMasks oddScalarMasks at hM
  rcases List.mem_map.mp hM with ⟨P, hP, rfl⟩
  rcases List.mem_map.mp hP with ⟨⟨ax, ay⟩, hpair, rfl⟩
  obtain ⟨r, hr, hmod, hget⟩ := mem_evenIdxElems depth3Chain (ax, ay) hpair
  obtain ⟨haff, hev, hbits⟩ := depth3Chain_encode_and_eval hC r hr
  refine ⟨((depth3Start + r : ℕ) : ZMod n), haff, by simpa [hmod] using hev, ?_, ?_⟩
  · rw [hbits a, hget]
    rw [Nat.testBit_xor, testBit_fullMask513' a] at haM
    cases hp : (packPtBits3 ax ay).testBit a.val
    · rfl
    · simp [hp] at haM
  · rw [hbits b, hget]
    rw [Nat.testBit_xor, testBit_fullMask513' b] at hbM
    cases hp : (packPtBits3 ax ay).testBit b.val
    · rfl
    · simp [hp] at hbM

private theorem exists_exact_bit0_false_pair_true {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ = false ∧
      encodeSecpPoint (x • gen) a = true ∧
      encodeSecpPoint (x • gen) b = true := by
  have hexM : ∃ M ∈ evenScalarMasks, M.testBit a.val = true ∧ M.testBit b.val = true := by
    by_contra hnone
    push Not at hnone
    have hno : ∀ M ∈ evenScalarMasks, ¬(M.testBit a.val = true ∧ M.testBit b.val = true) :=
      fun M hM ⟨h1, h2⟩ => hnone M hM h1 h2
    have hfalse : (pairCoverMask a.val evenScalarMasks).testBit b.val = false :=
      pairCoverMask_foldl_false a.val b.val evenScalarMasks 0 (Nat.zero_testBit b.val) hno
    have ha_range : a.val - 1 ∈ List.range 512 :=
      List.mem_range.mpr (by have := a.isLt; omega)
    have hchk := List.all_eq_true.mp evenScalar_pairTT_ok (a.val - 1) ha_range
    rw [decide_eq_true_eq] at hchk
    have ha_eq : a.val - 1 + 1 = a.val := by omega
    rw [ha_eq] at hchk
    have htb := congrArg (fun m => m.testBit b.val) hchk
    rw [Nat.testBit_and, hfalse, Bool.false_and, testBit_coordMask' b hb] at htb
    exact Bool.noConfusion htb
  rcases hexM with ⟨M, hM, haM, hbM⟩
  unfold evenScalarMasks at hM
  rcases List.mem_map.mp hM with ⟨⟨ax, ay⟩, hpair, rfl⟩
  obtain ⟨r, hr, hmod, hget⟩ := mem_oddIdxElems depth3Chain (ax, ay) hpair
  obtain ⟨haff, hev, hbits⟩ := depth3Chain_encode_and_eval hC r hr
  refine ⟨((depth3Start + r : ℕ) : ZMod n), haff, by simpa [hmod] using hev, ?_, ?_⟩
  · rw [hbits a, hget]; exact haM
  · rw [hbits b, hget]; exact hbM

private theorem exists_exact_bit0_true_single_true {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ = true ∧
      encodeSecpPoint (x • gen) a = true := by
  have hexM : ∃ M ∈ oddScalarMasks, M.testBit a.val = true := by
    by_contra hnone; push Not at hnone
    have hfalse : (singleCoverMask oddScalarMasks).testBit a.val = false :=
      singleCoverMask_foldl_false a.val oddScalarMasks 0 (Nat.zero_testBit a.val) hnone
    have hchk := decide_eq_true_eq.mp oddScalar_singleT_ok
    have htb := congrArg (fun m => m.testBit a.val) hchk
    rw [Nat.testBit_and, hfalse, Bool.false_and, testBit_coordMask' a ha] at htb
    exact Bool.noConfusion htb
  rcases hexM with ⟨M, hM, haM⟩
  unfold oddScalarMasks at hM
  rcases List.mem_map.mp hM with ⟨⟨ax, ay⟩, hpair, rfl⟩
  obtain ⟨r, hr, hmod, hget⟩ := mem_evenIdxElems depth3Chain (ax, ay) hpair
  obtain ⟨haff, hev, hbits⟩ := depth3Chain_encode_and_eval hC r hr
  exact ⟨((depth3Start + r : ℕ) : ZMod n), haff, by simpa [hmod] using hev, by rw [hbits a, hget]; exact haM⟩

private theorem exists_exact_bit0_false_single_false {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ = false ∧
      encodeSecpPoint (x • gen) a = false := by
  have hexM : ∃ M ∈ evenScalarInvMasks, M.testBit a.val = true := by
    by_contra hnone; push Not at hnone
    have hfalse : (singleCoverMask evenScalarInvMasks).testBit a.val = false :=
      singleCoverMask_foldl_false a.val evenScalarInvMasks 0 (Nat.zero_testBit a.val) hnone
    have hchk := decide_eq_true_eq.mp evenScalar_singleF_ok
    have htb := congrArg (fun m => m.testBit a.val) hchk
    rw [Nat.testBit_and, hfalse, Bool.false_and, testBit_coordMask' a ha] at htb
    exact Bool.noConfusion htb
  rcases hexM with ⟨M, hM, haM⟩
  unfold evenScalarInvMasks evenScalarMasks at hM
  rcases List.mem_map.mp hM with ⟨P, hP, rfl⟩
  rcases List.mem_map.mp hP with ⟨⟨ax, ay⟩, hpair, rfl⟩
  obtain ⟨r, hr, hmod, hget⟩ := mem_oddIdxElems depth3Chain (ax, ay) hpair
  obtain ⟨haff, hev, hbits⟩ := depth3Chain_encode_and_eval hC r hr
  refine ⟨((depth3Start + r : ℕ) : ZMod n), haff, by simpa [hmod] using hev, ?_⟩
  rw [hbits a, hget]
  rw [Nat.testBit_xor, testBit_fullMask513' a] at haM
  cases hp : (packPtBits3 ax ay).testBit a.val
  · rfl
  · simp [hp] at haM

/-! ### 5c. Headline Unconditional Depth `≥ 3` Theorems on Concrete `secp256k1` `BoolCircuit 513 256` -/

/-- **Unconditional Concrete `secp256k1` Output-Bit-0 Depth `≥ 3` Lower Bound:**
Every De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 513 256` solving Bitcoin's `secp256k1`
ECDLP exactly (`SolvesSecpExact C`) must compute output bit `0` at depth at least **`3`**. -/
theorem secp256k1_exact_output0_depth_ge_three (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    3 ≤ C.outputDepths ⟨0, by decide⟩ := by
  cases hw : C.outputs ⟨0, by decide⟩ with
  | input k => exact absurd hw (exact_output_ne_input hC ⟨0, by decide⟩ k)
  | gate u =>
      simp only [Circuit.outputDepths, Function.comp_apply, hw, Program.wireDepths_gateWire]
      by_contra hlt3
      have hle2 : C.program.depths u ≤ 2 := by omega
      have harg_le1 : ∀ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
          C.program.wireDepths ((C.program.lines u).wires idx) ≤ 1 := by
        intro idx
        have := program_wireDepths_le_of_lines C.program u idx
        omega
      have hu_eval : ∀ x : ZMod n,
          (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
          evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ := by
        intro x
        rw [Program.lines_eval]
        unfold evalBool Circuit.eval
        rw [Function.comp_apply, hw, Program.trace_gateWire, Program.gateFunction_apply]
      -- Helper: NO depth-`≤ 1` wire can compute output bit `0` on all affine points!
      have hno_d1 : ∀ w : Wire 513 C.size, C.program.wireDepths w ≤ 1 →
          ¬ (∀ x : ZMod n, encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true →
            C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) w =
              evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩) := by
        intro w hwd hcomp_w
        cases depth_le_one_wire_classify C.program w hwd with
        | constFalse hf =>
            obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_true_single_true hC ⟨1, by decide⟩ (by decide)
            have h1 := hcomp_w x haff; rw [hf _ haff, hout] at h1; exact Bool.noConfusion h1
        | constTrue ht =>
            obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_false_single_false hC ⟨1, by decide⟩ (by decide)
            have h1 := hcomp_w x haff; rw [ht _ haff, hout] at h1; exact Bool.noConfusion h1
        | posCoord a ha hp =>
            obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_true_pair_false hC a a ha ha
            have h1 := hcomp_w x haff; rw [hp _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
        | negCoord a ha hn =>
            obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_true_single_true hC a ha
            have h1 := hcomp_w x haff; rw [hn _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
        | andCoords a b ha _ hand =>
            obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_true_pair_false hC a a ha ha
            have h1 := hcomp_w x haff; rw [hand _ haff, hxa, Bool.false_and, hout] at h1
            exact Bool.noConfusion h1
        | orCoords a b ha _ hor =>
            obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_false_pair_true hC a a ha ha
            have h1 := hcomp_w x haff; rw [hor _ haff, hxa, Bool.true_or, hout] at h1
            exact Bool.noConfusion h1
      -- Case-split on the top gate `u`!
      rcases hlu : C.program.lines u with ⟨opu, wiresu⟩
      have harg_le1' : ∀ idx : Fin (Boolean.signature.Arity opu),
          C.program.wireDepths (wiresu idx) ≤ 1 := by
        intro idx
        obtain ⟨idx', h'⟩ := line_has_wire_transport hlu.symm ⟨idx, rfl⟩
        dsimp only at h'
        rw [← h']
        exact harg_le1 idx'
      have hu_eval' : ∀ x : ZMod n,
          Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
          evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ := by
        intro x; rw [← hlu]; exact hu_eval x
      cases opu with
      | const c =>
          cases c
          · obtain ⟨x, _, hout, _⟩ := exists_exact_bit0_true_single_true hC ⟨1, by decide⟩ (by decide)
            have h1 := hu_eval' x; rw [hout] at h1; exact Bool.noConfusion h1
          · obtain ⟨x, _, hout, _⟩ := exists_exact_bit0_false_single_false hC ⟨1, by decide⟩ (by decide)
            have h1 := hu_eval' x; rw [hout] at h1; exact Bool.noConfusion h1
      | not =>
          have hnot_ev : ∀ x : ZMod n,
              (!(C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0))) =
                evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ := fun x => hu_eval' x
          cases depth_le_one_wire_classify C.program (wiresu 0) (harg_le1' 0) with
          | constFalse hf =>
              obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_false_single_false hC ⟨1, by decide⟩ (by decide)
              have h1 := hnot_ev x; rw [hf _ haff, hout] at h1; exact Bool.noConfusion h1
          | constTrue ht =>
              obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_true_single_true hC ⟨1, by decide⟩ (by decide)
              have h1 := hnot_ev x; rw [ht _ haff, hout] at h1; exact Bool.noConfusion h1
          | posCoord a ha hp =>
              obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_true_single_true hC a ha
              have h1 := hnot_ev x; rw [hp _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
          | negCoord a ha hn =>
              obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_true_pair_false hC a a ha ha
              have h1 := hnot_ev x; rw [hn _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
          | andCoords a b ha _ hand =>
              obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_false_single_false hC a ha
              have h1 := hnot_ev x; rw [hand _ haff, hxa, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
          | orCoords a b ha _ hor =>
              obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_true_single_true hC a ha
              have h1 := hnot_ev x; rw [hor _ haff, hxa, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1
      | and =>
          have hand_ev : ∀ x : ZMod n,
              (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
               C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ := fun x => hu_eval' x
          cases depth_le_one_wire_classify C.program (wiresu 0) (harg_le1' 0) with
          | constFalse hf =>
              obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_true_single_true hC ⟨1, by decide⟩ (by decide)
              have h1 := hand_ev x; rw [hf _ haff, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
          | constTrue ht =>
              apply hno_d1 (wiresu 1) (harg_le1' 1)
              intro x haff
              have h1 := hand_ev x; rw [ht _ haff, Bool.true_and] at h1; exact h1
          | posCoord a ha hp =>
              obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_true_pair_false hC a a ha ha
              have h1 := hand_ev x; rw [hp _ haff, hxa, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
          | negCoord a ha hn =>
              obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_true_single_true hC a ha
              have h1 := hand_ev x; rw [hn _ haff, hxa, Bool.not_true, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
          | andCoords a b ha _ hand =>
              obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_true_pair_false hC a a ha ha
              have h1 := hand_ev x; rw [hand _ haff, hxa, Bool.false_and, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
          | orCoords a b ha hb hor =>
              obtain ⟨x, haff, hout, hxa, hxb⟩ := exists_exact_bit0_true_pair_false hC a b ha hb
              have h1 := hand_ev x
              rw [hor _ haff, hxa, hxb, Bool.false_or, Bool.false_and, hout] at h1
              exact Bool.noConfusion h1
      | or =>
          have hor_ev : ∀ x : ZMod n,
              (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
               C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                evalBool C (encodeSecpPoint (x • gen)) ⟨0, by decide⟩ := fun x => hu_eval' x
          cases depth_le_one_wire_classify C.program (wiresu 0) (harg_le1' 0) with
          | constFalse hf =>
              apply hno_d1 (wiresu 1) (harg_le1' 1)
              intro x haff
              have h1 := hor_ev x; rw [hf _ haff, Bool.false_or] at h1; exact h1
          | constTrue ht =>
              obtain ⟨x, haff, hout, _⟩ := exists_exact_bit0_false_single_false hC ⟨1, by decide⟩ (by decide)
              have h1 := hor_ev x; rw [ht _ haff, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1
          | posCoord a ha hp =>
              obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_false_pair_true hC a a ha ha
              have h1 := hor_ev x; rw [hp _ haff, hxa, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1
          | negCoord a ha hn =>
              obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit0_false_single_false hC a ha
              have h1 := hor_ev x; rw [hn _ haff, hxa, Bool.not_false, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1
          | andCoords a b ha hb hand =>
              obtain ⟨x, haff, hout, hxa, hxb⟩ := exists_exact_bit0_false_pair_true hC a b ha hb
              have h1 := hor_ev x
              rw [hand _ haff, hxa, hxb, Bool.true_and, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1
          | orCoords a b ha _ hor =>
              obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit0_false_pair_true hC a a ha ha
              have h1 := hor_ev x; rw [hor _ haff, hxa, Bool.true_or, Bool.true_or, hout] at h1
              exact Bool.noConfusion h1

/-- **Unconditional Concrete `secp256k1` Depth `≥ 3` Lower Bound:**
Every De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 513 256` solving Bitcoin's `secp256k1`
ECDLP exactly (`SolvesSecpExact C`) has depth at least **`3`** (`3 ≤ C.depth`). -/
theorem secp256k1_exact_depth_ge_three (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    3 ≤ C.depth :=
  le_trans (secp256k1_exact_output0_depth_ge_three C hC)
    (Circuit.outputDepths_le_depth C ⟨0, by decide⟩)

end RhoFloor.GateElimSharp
