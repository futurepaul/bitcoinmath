module

public import RhoFloor.CircuitFloor2
public import RhoFloor.AC0ECBridge

/-!
# De Morgan Gate-Elimination Engine on `Cslib` `BoolCircuit` & Tightened `secp256k1` Circuit Floors

This module builds a reusable **De Morgan constant-propagation & gate-elimination engine** directly
on `Cslib.Circuits.Circuit Boolean.signature` (`BoolCircuit`), proves the classical unconditional
**`3(n - 1)` De Morgan gate-count lower bound for `Parity n`**, pulls it back onto multi-point
`secp256k1` subgroup addition, and tightens our unconditional non-generic concrete `secp256k1`
`BoolCircuit 513 256` lower bounds:

1. **Reusable `Cslib` `BoolCircuit` Gate-Elimination & Input-Substitution Engine:**
   * `simplifyProgram` / `boolCircuit_substPosConst` / `boolCircuit_restrict` / `boolCircuit_substInput`:
     constructive forward De Morgan constant-propagation & idempotence/annihilation elimination
     pass with exact gate-accounting (`S.size + S.eliminated.card = C.size`), semantic soundness,
     and elimination lemmas (`simplifyProgram_elim_of_const_arg`, `simplifyProgram_not_const`,
     `simplifyProgram_and_false`, `simplifyProgram_or_true`, `boolCircuit_restrict_elim_ge_two`).
   * `exists_deleteGate_of_equiv`, `exists_deleteDeadGate`, `replaceLineWithConst`:
     minimal-circuit normalization primitives on `Cslib` `Program`.
2. **Headline Unconditional De Morgan `Parity` Lower Bound (`parity_demorgan_size_ge`):**
   * Proves unconditionally for every `n : ℕ` and every `C : BoolCircuit n 1` computing `Parity n`:
     **`3 * (n - 1) ≤ C.size`** (arbitrary depth!).
3. **Unconditional Multi-Point `secp256k1` De Morgan Gate Floor (`secp256k1_iterAdd_demorgan_size_ge`):**
   * Pulls back `parity_demorgan_size_ge` via zero-overhead `boolCircuit_substInput` along
     `AC0ECBridge.compressedBitSub` to prove that every `BoolCircuit (m * 257) 1` taking `m`
     compressed 257-bit `secp256k1` points (`m < Secp256k1.n`) and computing
     `dlog_G (P₁ + ... + P_m) % 2` satisfies **`3 * (m - 1) ≤ C.size`**.
4. **Tightened Unconditional Concrete `secp256k1` `BoolCircuit 513 256` Bounds:**
   * `boolCircuit_wireSupport_card_le_pow_depth`, `secp256k1_exact_cone_depth_bound`,
     `secp256k1_half_cone_depth_bound`: fan-in-2 cone bound
     `(C.program.wireSupport (C.outputs j)).card ≤ 2 ^ (C.outputDepths j)` and summed cone bounds
     `256 ≤ ∑ j, 2 ^ (C.outputDepths j)` (exact) and `255 ≤ ∑ j, 2 ^ (C.outputDepths j)` (`50%`).
   * `secp256k1_exact_outputs_independent_set`: proves that the 256 distinct output gates of any
     exact `secp256k1` circuit form an independent set in the circuit DAG (no output gate feeds
     directly into any other output gate).
   * `secp256k1_exact_no_not_coord_child` & `secp256k1_exact_size_ge_384_add_unary`:
     no output gate can take a `NOT(coord_bit)` gate as an argument either, and every internal
     unary (`NOT`/`const`) gate tightens `CircuitFloor2`'s `384` bound via
     `767 + (internalUnaryGates C).card ≤ 2 * C.size`.
   * `secp256k1_half_distinct_outputs_ge_255`, `secp256k1_half_size_add_rawOutputs_ge_255`,
     `secp256k1_half_size_ge_255_of_gate_outputs`: unconditional structural lower bounds for
     `50%`-accurate (`SolvesSecpWithProb C 1 2`) circuits.
-/

@[expose] public section

namespace RhoFloor.GateElimFloor

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge
open RhoFloor.CircuitFloor2
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge

/-! ## 1. `Cslib` `Program` Topological Ordering & Minimal-Circuit Primitives -/

/-- Every gate wire read by line `u` of a `Cslib` `Program` has strictly smaller index (`v.val < u.val`). -/
theorem program_lines_gate_lt {σ : Signature} {m g : ℕ} (P : Program σ m g)
    (u : Fin g) (idx : Fin (σ.Arity (P.lines u).op)) (v : Fin g)
    (hw : (P.lines u).wires idx = Wire.gate v) :
    v.val < u.val := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
      cases u using Fin.lastCases with
      | last =>
          have hcur : ∃ (idx' : Fin (σ.Arity ((P.gate line).lines (Fin.last g)).op)),
              ((P.gate line).lines (Fin.last g)).wires idx' = Wire.gate v := ⟨idx, hw⟩
          rw [Program.lines_gate_last] at hcur
          rcases hcur with ⟨idx', h'⟩
          change Wire.Renaming.castSucc (line.wires idx') = Wire.gate v at h'
          cases hwire : line.wires idx' with
          | input _ => rw [hwire] at h'; cases h'
          | gate w =>
              rw [hwire] at h'
              simp only [Wire.Renaming.castSucc_apply, Wire.castSucc_gate, Wire.gate.injEq] at h'
              rw [← h']
              exact w.isLt
      | cast u' =>
          have hcur : ∃ (idx' : Fin (σ.Arity ((P.gate line).lines u'.castSucc).op)),
              ((P.gate line).lines u'.castSucc).wires idx' = Wire.gate v := ⟨idx, hw⟩
          rw [Program.lines_gate_castSucc] at hcur
          rcases hcur with ⟨idx', h'⟩
          change Wire.Renaming.castSucc ((P.lines u').wires idx') = Wire.gate v at h'
          cases hwire : (P.lines u').wires idx' with
          | input _ => rw [hwire] at h'; cases h'
          | gate w =>
              rw [hwire] at h'
              simp only [Wire.Renaming.castSucc_apply, Wire.castSucc_gate, Wire.gate.injEq] at h'
              rw [← h']
              exact ih u' idx' w hwire

/-- Wire `w` is available strictly before gate `u` (either an input wire or an earlier gate `v < u`). -/
def wireLt {m g : ℕ} (w : Wire m g) (u : Fin g) : Prop :=
  match w with
  | .input _ => True
  | .gate v => v.val < u.val

theorem wireLt_of_lines_wire {σ : Signature} {m g : ℕ} (P : Program σ m g)
    (u : Fin g) (idx : Fin (σ.Arity (P.lines u).op)) :
    wireLt ((P.lines u).wires idx) u := by
  cases hw : (P.lines u).wires idx with
  | input _ => trivial
  | gate v => exact program_lines_gate_lt P u idx v hw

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

/-- If gate `u` computes the same function as a strictly earlier wire `w_rep`, gate `u` can be
deleted while preserving the evaluation of every wire. -/
theorem exists_deleteGate_of_equiv {σ : Signature} {U : Type*} {m g : ℕ}
    (i : Interpretation σ U) (p : Program σ m g)
    (u : Fin g) (w_rep : Wire m g) (hlt : wireLt w_rep u)
    (heq : ∀ x, p.trace i x w_rep = p.trace i x (.gate u)) :
    ∃ (k : ℕ) (_ : k + 1 = g) (q : Program σ m k) (ρ : Wire.Renaming m g k),
      ∀ x w, q.trace i x (ρ w) = p.trace i x w := by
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
          refine ⟨g, rfl, p, Wire.Renaming.id.skipLast w₀, fun x w => ?_⟩
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]
            have h1 := heq x
            rw [Program.trace_gate_castSucc] at h1
            exact h1
          · simp only [Wire.Renaming.skipLast_castSucc, Wire.Renaming.id_apply,
              Program.trace_gate_castSucc]
      | cast u' =>
          have hw_cast : ∃ w₀ : Wire m g, w_rep = w₀.castSucc ∧ wireLt w₀ u' := by
            cases w_rep with
            | input a => exact ⟨.input a, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < u'.val := hlt
                have hvg : v.val < g := lt_trans hvlt u'.isLt
                exact ⟨.gate ⟨v.val, hvg⟩, rfl, hvlt⟩
          rcases hw_cast with ⟨w₀, rfl, hlt₀⟩
          have heq₀ : ∀ x, p.trace i x w₀ = p.trace i x (.gate u') := by
            intro x
            have h1 := heq x
            change (p.gate line).trace i x w₀.castSucc =
              (p.gate line).trace i x (Wire.gate u').castSucc at h1
            rwa [Program.trace_gate_castSucc, Program.trace_gate_castSucc] at h1
          obtain ⟨k, hk, q, ρ, hρ⟩ := ih u' w₀ hlt₀ heq₀
          refine ⟨k + 1, by omega, q.gate (line.mapWires ρ), ρ.appendLast, fun x w => ?_⟩
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · simp only [Wire.Renaming.apply_gate, Wire.Renaming.appendLast_gates_last,
              Program.trace_gateWire, Program.gateFunction_gate_last]
            exact line.eval_mapWires ρ i x x (p.eval i x) (q.eval i x) (hρ x)
          · simp only [Wire.Renaming.appendLast_castSucc, Program.trace_gate_castSucc]
            exact hρ x w'

/-- If gate `u` is never read as an argument by any line in `p`, gate `u` can be deleted while
preserving the evaluation of every wire other than `.gate u`. -/
theorem exists_deleteDeadGate {σ : Signature} {U : Type*} {m g : ℕ}
    (i : Interpretation σ U) (p : Program σ m g)
    (u : Fin g) (hm : 0 < m)
    (hdead : ∀ (v : Fin g) (idx : Fin (σ.Arity (p.lines v).op)),
      (p.lines v).wires idx ≠ .gate u) :
    ∃ (k : ℕ) (_ : k + 1 = g) (q : Program σ m k) (ρ : Wire.Renaming m g k),
      ∀ x w, w ≠ .gate u → q.trace i x (ρ w) = p.trace i x w := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          refine ⟨g, rfl, p, Wire.Renaming.id.skipLast (.input ⟨0, hm⟩), fun x w => ?_⟩
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · intro hw; exact absurd rfl hw
          · intro _
            simp only [Wire.Renaming.skipLast_castSucc, Wire.Renaming.id_apply,
              Program.trace_gate_castSucc]
      | cast u' =>
          have hdead_line : ∀ idx : Fin (σ.Arity line.op), line.wires idx ≠ .gate u' := by
            intro idx hEq
            have h1 := hdead (Fin.last g)
            have hcur : ∃ (idx' : Fin (σ.Arity ((p.gate line).lines (Fin.last g)).op)),
                ((p.gate line).lines (Fin.last g)).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_last]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          have hdead_prev : ∀ (v : Fin g) (idx : Fin (σ.Arity (p.lines v).op)),
              (p.lines v).wires idx ≠ .gate u' := by
            intro v idx hEq
            have h1 := hdead v.castSucc
            have hcur : ∃ (idx' : Fin (σ.Arity ((p.gate line).lines v.castSucc).op)),
                ((p.gate line).lines v.castSucc).wires idx' = .gate u'.castSucc := by
              rw [Program.lines_gate_castSucc]
              exact ⟨idx, by simp [hEq, Wire.Renaming.castSucc]⟩
            rcases hcur with ⟨idx', h'⟩
            exact h1 idx' h'
          obtain ⟨k, hk, q, ρ, hρ⟩ := ih u' hdead_prev
          refine ⟨k + 1, by omega, q.gate (line.mapWires ρ), ρ.appendLast, fun x w => ?_⟩
          refine Wire.lastCases ?_ (fun w' => ?_) w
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
              intro hEq
              apply hw
              rw [hEq]
              rfl
            exact hρ x w' hw'

/-- Replace gate `u` in a Boolean program by a `.const b` line, leaving all other lines unchanged. -/
def replaceLineWithConst {m : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature m g → Fin g → Bool → Program Boolean.signature m g
  | 0, .empty, u, _ => Fin.elim0 u
  | _ + 1, .gate p line, u, b =>
      Fin.lastCases
        (p.gate ⟨.const b, Fin.elim0⟩)
        (fun u' => (replaceLineWithConst p u' b).gate line)
        u

theorem replaceLineWithConst_lines_op {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool),
      ((replaceLineWithConst p u b).lines u).op = .const b
  | 0, .empty, u, _ => Fin.elim0 u
  | g + 1, .gate p line, u, b => by
      cases u using Fin.lastCases with
      | last =>
          simp [replaceLineWithConst]
      | cast u' =>
          simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.lines_gate_castSucc,
            Line.mapWires_op]
          exact replaceLineWithConst_lines_op p u' b

theorem replaceLineWithConst_eval {m : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature m g) (u : Fin g) (b : Bool)
      (_ : ∀ x, p.eval Boolean.interpretation x u = b) (x : Fin m → Bool),
      (replaceLineWithConst p u b).eval Boolean.interpretation x =
        p.eval Boolean.interpretation x
  | 0, .empty, u, _, _, _ => Fin.elim0 u
  | g + 1, .gate p line, u, b, hconst, x => by
      cases u using Fin.lastCases with
      | last =>
          funext v
          cases v using Fin.lastCases with
          | last =>
              have h1 := hconst x
              rw [Program.eval_gate_last] at h1
              simp only [replaceLineWithConst, Fin.lastCases_last, Program.eval_gate_last]
              exact h1.symm
          | cast v' =>
              simp [replaceLineWithConst]
      | cast u' =>
          have hconst' : ∀ y, p.eval Boolean.interpretation y u' = b := by
            intro y
            have h1 := hconst y
            simpa only [Program.eval_gate_castSucc] using h1
          have ih := replaceLineWithConst_eval p u' b hconst' x
          funext v
          cases v using Fin.lastCases with
          | last =>
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_last, ih]
          | cast v' =>
              simp only [replaceLineWithConst, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact congrFun ih v'

/-! ## 2. Reusable `Cslib` `BoolCircuit` De Morgan Constant-Propagation & Gate-Elimination Engine -/

/-- Symbolic wire value during De Morgan constant propagation: either a known Boolean constant
`.inl b` or a live wire `.inr w` in the target program. -/
abbrev SymWire (m k : ℕ) : Type := Bool ⊕ Wire m k

/-- Evaluate a `SymWire` against a target program `q` and input valuation `y`. -/
def evalSymWire {m k : ℕ} (q : Program Boolean.signature m k) (y : Fin m → Bool) :
    SymWire m k → Bool
  | .inl b => b
  | .inr w => q.trace Boolean.interpretation y w

/-- Evaluate an input substitution `inMap : Fin m → Bool ⊕ Fin m'` on `y : Fin m' → Bool`. -/
def evalInMap {m m' : ℕ} (inMap : Fin m → Bool ⊕ Fin m') (y : Fin m' → Bool) (i : Fin m) : Bool :=
  match inMap i with
  | .inl b => b
  | .inr j => y j

/-- Result of simplifying one De Morgan gate line under a symbolic wire environment. -/
inductive SimplifyLineResult (m' k : ℕ) : Type where
  | elim (val : SymWire m' k) : SimplifyLineResult m' k
  | keep (line : Line Boolean.signature m' k) : SimplifyLineResult m' k

/-- Simplify a single De Morgan gate (`const`, `not`, `and`, `or`) under symbolic environment `env`,
eliminating constants, annihilators, neutral elements, and idempotent binary gates. -/
def simplifyLine {m g m' k : ℕ} (env : Wire m g → SymWire m' k)
    (line : Line Boolean.signature m g) : SimplifyLineResult m' k :=
  match line with
  | ⟨.const b, _⟩ => .elim (.inl b)
  | ⟨.not, wires⟩ =>
      match env (wires 0) with
      | .inl b => .elim (.inl (!b))
      | .inr w' => .keep ⟨.not, fun _ => w'⟩
  | ⟨.and, wires⟩ =>
      match env (wires 0), env (wires 1) with
      | .inl false, _ => .elim (.inl false)
      | _, .inl false => .elim (.inl false)
      | .inl true, v => .elim v
      | v, .inl true => .elim v
      | .inr w₀, .inr w₁ =>
          if w₀ = w₁ then .elim (.inr w₀)
          else .keep ⟨.and, fun idx => if idx.val = 0 then w₀ else w₁⟩
  | ⟨.or, wires⟩ =>
      match env (wires 0), env (wires 1) with
      | .inl true, _ => .elim (.inl true)
      | _, .inl true => .elim (.inl true)
      | .inl false, v => .elim v
      | v, .inl false => .elim v
      | .inr w₀, .inr w₁ =>
          if w₀ = w₁ then .elim (.inr w₀)
          else .keep ⟨.or, fun idx => if idx.val = 0 then w₀ else w₁⟩

/-- Output of the forward constant-propagation & gate-elimination pass on a `Program`. -/
structure SimplifiedProgram (m m' g : ℕ) : Type where
  size : ℕ
  program : Program Boolean.signature m' size
  env : Wire m g → SymWire m' size
  eliminated : Finset (Fin g)

/-- Forward De Morgan constant-propagation & gate-elimination pass starting from an initial
program `base` and input-wire map `inSym : Fin m → SymWire m' k₀`. -/
def simplifyProgramFrom {m m' k₀ : ℕ} (base : Program Boolean.signature m' k₀)
    (inSym : Fin m → SymWire m' k₀) :
    ∀ {g : ℕ}, Program Boolean.signature m g → SimplifiedProgram m m' g
  | 0, .empty =>
      { size := k₀
        program := base
        env := Wire.elim inSym Fin.elim0
        eliminated := ∅ }
  | g + 1, .gate p line =>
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
            eliminated := prev.eliminated.map Fin.castSuccEmb }

/-- Standard zero-prefix De Morgan constant-propagation & gate-elimination pass for any input map
`inMap : Fin m → Bool ⊕ Fin m'`. -/
def simplifyProgram {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) : SimplifiedProgram m m' g :=
  simplifyProgramFrom Program.empty (fun i => Sum.map id Wire.input (inMap i)) p

private theorem evalSymWire_gate_castSucc {m' k : ℕ}
    (q : Program Boolean.signature m' k) (line' : Line Boolean.signature m' k)
    (y : Fin m' → Bool) (s : SymWire m' k) :
    evalSymWire (q.gate line') y (Sum.map id Wire.castSucc s) = evalSymWire q y s := by
  cases s with
  | inl b => rfl
  | inr w => exact Program.trace_gate_castSucc q line' Boolean.interpretation y w

private theorem simplifyLine_sound {m g m' k : ℕ}
    (q : Program Boolean.signature m' k) (y : Fin m' → Bool)
    (x : Fin m → Bool) (oldGates : Fin g → Bool)
    (env : Wire m g → SymWire m' k)
    (henv : ∀ w, evalSymWire q y (env w) = Wire.elim x oldGates w)
    (line : Line Boolean.signature m g) :
    match simplifyLine env line with
    | .elim val => evalSymWire q y val = line.eval Boolean.interpretation x oldGates
    | .keep line' =>
        line'.eval Boolean.interpretation y (q.eval Boolean.interpretation y) =
          line.eval Boolean.interpretation x oldGates := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
      rfl
  | not =>
      simp only [simplifyLine, Line.eval, Boolean.interpretation, Function.comp_apply]
      have h0 := henv (wires 0)
      cases h : env (wires 0) with
      | inl b =>
          rw [h] at h0
          simp only [evalSymWire] at h0 ⊢
          rw [h0]
      | inr w' =>
          rw [h] at h0
          simp only [evalSymWire, Program.trace] at h0
          simp only [Function.comp_apply]
          exact congrArg (!·) h0
  | and =>
      simp only [simplifyLine, Line.eval, Boolean.interpretation, Function.comp_apply]
      have h0 := henv (wires 0)
      have h1 := henv (wires 1)
      cases e0 : env (wires 0) with
      | inl b0 =>
          rw [e0] at h0
          simp only [evalSymWire] at h0
          cases b0
          · simp [evalSymWire, ← h0]
          · cases e1 : env (wires 1) with
            | inl b1 =>
                rw [e1] at h1
                simp only [evalSymWire] at h1
                cases b1 <;> simp [evalSymWire, ← h0, ← h1]
            | inr w1 =>
                rw [e1] at h1
                simp only [evalSymWire] at h1
                simp [evalSymWire, ← h0, h1]
      | inr w0 =>
          rw [e0] at h0
          simp only [evalSymWire, Program.trace] at h0
          cases e1 : env (wires 1) with
          | inl b1 =>
              rw [e1] at h1
              simp only [evalSymWire] at h1
              cases b1 <;> simp [evalSymWire, Program.trace, h0, ← h1]
          | inr w1 =>
              rw [e1] at h1
              simp only [evalSymWire, Program.trace] at h1
              by_cases hw : w0 = w1
              · subst hw
                simp only [↓reduceIte, evalSymWire, Program.trace]
                rw [h0, ← h1, h0, Bool.and_self]
              · simp only [hw, ↓reduceIte, Function.comp_apply]
                simp [h0, h1]
  | or =>
      simp only [simplifyLine, Line.eval, Boolean.interpretation, Function.comp_apply]
      have h0 := henv (wires 0)
      have h1 := henv (wires 1)
      cases e0 : env (wires 0) with
      | inl b0 =>
          rw [e0] at h0
          simp only [evalSymWire] at h0
          cases b0
          · cases e1 : env (wires 1) with
            | inl b1 =>
                rw [e1] at h1
                simp only [evalSymWire] at h1
                cases b1 <;> simp [evalSymWire, ← h0, ← h1]
            | inr w1 =>
                rw [e1] at h1
                simp only [evalSymWire] at h1
                simp [evalSymWire, ← h0, h1]
          · simp [evalSymWire, ← h0]
      | inr w0 =>
          rw [e0] at h0
          simp only [evalSymWire, Program.trace] at h0
          cases e1 : env (wires 1) with
          | inl b1 =>
              rw [e1] at h1
              simp only [evalSymWire] at h1
              cases b1 <;> simp [evalSymWire, Program.trace, h0, ← h1]
          | inr w1 =>
              rw [e1] at h1
              simp only [evalSymWire, Program.trace] at h1
              by_cases hw : w0 = w1
              · subst hw
                simp only [↓reduceIte, evalSymWire, Program.trace]
                rw [h0, ← h1, h0, Bool.or_self]
              · simp only [hw, ↓reduceIte, Function.comp_apply]
                simp [h0, h1]

/-- Exact gate-count accounting for `simplifyProgramFrom`:
`S.size + S.eliminated.card = k₀ + g`. -/
theorem simplifyProgramFrom_size_add_eliminated {m m' k₀ g : ℕ}
    (base : Program Boolean.signature m' k₀) (inSym : Fin m → SymWire m' k₀)
    (p : Program Boolean.signature m g) :
    (simplifyProgramFrom base inSym p).size + (simplifyProgramFrom base inSym p).eliminated.card =
      k₀ + g := by
  induction p with
  | empty =>
      unfold simplifyProgramFrom
      simp
  | @gate g p line ih =>
      simp only [simplifyProgramFrom]
      cases h : simplifyLine (simplifyProgramFrom base inSym p).env line with
      | elim val =>
          dsimp only
          have hnot : Fin.last g ∉
              (simplifyProgramFrom base inSym p).eliminated.map Fin.castSuccEmb := by
            intro hmem
            rcases Finset.mem_map.mp hmem with ⟨u, _, hu⟩
            exact Fin.castSucc_ne_last u hu
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
          omega
      | keep line' =>
          dsimp only
          rw [Finset.card_map]
          omega

/-- Exact gate-count accounting for `simplifyProgram`:
`S.size + S.eliminated.card = g`. -/
theorem simplifyProgram_size_add_eliminated {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g) :
    (simplifyProgram inMap p).size + (simplifyProgram inMap p).eliminated.card = g := by
  simpa [simplifyProgram] using
    simplifyProgramFrom_size_add_eliminated Program.empty
      (fun i => Sum.map id Wire.input (inMap i)) p

private theorem simplifyProgramFrom_gate {m m' k₀ g : ℕ}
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

private theorem wire_lastCases_castSucc {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α)
    (w : Wire m g) : Wire.lastCases last f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

private theorem wire_lastCases_gate_last {m g : ℕ} {α : Type*} (last : α) (f : Wire m g → α) :
    Wire.lastCases last f (.gate (Fin.last g)) = last := by
  simp [Wire.lastCases]

/-- Semantic soundness of `simplifyProgramFrom`. -/
theorem simplifyProgramFrom_eval {m m' k₀ g : ℕ}
    (base : Program Boolean.signature m' k₀) (inSym : Fin m → SymWire m' k₀)
    (p : Program Boolean.signature m g) (y : Fin m' → Bool) (w : Wire m g) :
    evalSymWire (simplifyProgramFrom base inSym p).program y
        ((simplifyProgramFrom base inSym p).env w) =
      p.trace Boolean.interpretation (fun i => evalSymWire base y (inSym i)) w := by
  induction p with
  | empty =>
      cases w with
      | input i => rfl
      | gate u => exact Fin.elim0 u
  | @gate g p line ih =>
      rw [simplifyProgramFrom_gate]
      dsimp only
      have hsound := simplifyLine_sound (simplifyProgramFrom base inSym p).program y
        (fun i => evalSymWire base y (inSym i))
        (p.eval Boolean.interpretation (fun i => evalSymWire base y (inSym i)))
        (simplifyProgramFrom base inSym p).env ih line
      cases h : simplifyLine (simplifyProgramFrom base inSym p).env line with
      | elim val =>
          rw [h] at hsound
          dsimp only at hsound ⊢
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [wire_lastCases_gate_last, Program.trace_gateWire, Program.gateFunction_gate_last]
            exact hsound
          · rw [wire_lastCases_castSucc, Program.trace_gate_castSucc]
            exact ih w'
      | keep line' =>
          rw [h] at hsound
          dsimp only at hsound ⊢
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [wire_lastCases_gate_last]
            simp only [evalSymWire, Program.trace_gateWire, Program.gateFunction_gate_last]
            exact hsound
          · rw [wire_lastCases_castSucc, evalSymWire_gate_castSucc, Program.trace_gate_castSucc]
            exact ih w'

/-- Semantic soundness of `simplifyProgram`. -/
theorem simplifyProgram_eval {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (y : Fin m' → Bool) (w : Wire m g) :
    evalSymWire (simplifyProgram inMap p).program y ((simplifyProgram inMap p).env w) =
      p.trace Boolean.interpretation (evalInMap inMap y) w := by
  have h := simplifyProgramFrom_eval Program.empty (fun i => Sum.map id Wire.input (inMap i)) p y w
  have hin : (fun i => evalSymWire Program.empty y (Sum.map id Wire.input (inMap i))) =
      evalInMap inMap y := by
    funext i
    unfold evalInMap
    cases inMap i <;> rfl
  rwa [hin] at h

/-- On input wires, `simplifyProgram` preserves `inMap` identically. -/
theorem simplifyProgram_env_input {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (i : Fin m) :
    (simplifyProgram inMap p).env (.input i) = Sum.map id Wire.input (inMap i) := by
  unfold simplifyProgram
  induction p with
  | empty => rfl
  | @gate g p line ih =>
      rw [simplifyProgramFrom_gate]
      dsimp only
      cases simplifyLine (simplifyProgramFrom Program.empty
          (fun i => Sum.map id Wire.input (inMap i)) p).env line with
      | elim val =>
          exact ih
      | keep line' =>
          change Sum.map id Wire.castSucc
            ((simplifyProgramFrom Program.empty (fun i => Sum.map id Wire.input (inMap i)) p).env
              (.input i)) = _
          rw [ih]
          cases inMap i <;> rfl

private theorem sum_map_castSucc_eq_inl_iff {m' k : ℕ} (s : SymWire m' k) (b : Bool) :
    Sum.map id Wire.castSucc s = .inl b ↔ s = .inl b := by
  cases s <;> simp

private theorem simplifyProgram_env_castSucc_eq_inl_iff {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (w : Wire m g) (b : Bool) :
    (simplifyProgram inMap (p.gate line)).env w.castSucc = .inl b ↔
      (simplifyProgram inMap p).env w = .inl b := by
  unfold simplifyProgram
  rw [simplifyProgramFrom_gate]
  dsimp only
  cases simplifyLine (simplifyProgramFrom Program.empty
      (fun i => Sum.map id Wire.input (inMap i)) p).env line with
  | elim val =>
      dsimp only
      rw [wire_lastCases_castSucc]
  | keep line' =>
      dsimp only
      rw [wire_lastCases_castSucc, sum_map_castSucc_eq_inl_iff]

private theorem simplifyProgram_mem_eliminated_castSucc {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (u : Fin g)
    (hu : u ∈ (simplifyProgram inMap p).eliminated) :
    u.castSucc ∈ (simplifyProgram inMap (p.gate line)).eliminated := by
  unfold simplifyProgram at hu ⊢
  rw [simplifyProgramFrom_gate]
  dsimp only
  cases simplifyLine (simplifyProgramFrom Program.empty
      (fun i => Sum.map id Wire.input (inMap i)) p).env line with
  | elim val =>
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  | keep line' =>
      exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

private theorem simplifyProgram_gate_elim_spec {m m' g : ℕ}
    (inMap : Fin m → Bool ⊕ Fin m') (p : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (val : SymWire m' (simplifyProgram inMap p).size)
    (h : simplifyLine (simplifyProgram inMap p).env line = .elim val) :
    Fin.last g ∈ (simplifyProgram inMap (p.gate line)).eliminated ∧
      (∀ b : Bool, val = .inl b → (simplifyProgram inMap (p.gate line)).env (.gate (Fin.last g)) = .inl b) := by
  unfold simplifyProgram at h ⊢
  rw [simplifyProgramFrom_gate]
  dsimp only
  rw [h]
  dsimp only
  refine ⟨Finset.mem_insert_self _ _, fun b hb => ?_⟩
  subst hb
  exact wire_lastCases_gate_last _ _

/-- Any `.const b` gate is eliminated and mapped to `.inl b` by `simplifyProgram`. -/
theorem simplifyProgram_elim_of_const_op {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g) (b : Bool)
    (hop : (p.lines u).op = .const b) :
    u ∈ (simplifyProgram inMap p).eliminated ∧
      (simplifyProgram inMap p).env (.gate u) = .inl b := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.lines_gate_last, Line.mapWires_op] at hop
          rcases line with ⟨op, wires⟩
          dsimp only at hop
          subst hop
          have hspec := simplifyProgram_gate_elim_spec inMap p ⟨.const b, wires⟩ (.inl b) rfl
          exact ⟨hspec.1, hspec.2 b rfl⟩
      | cast u' =>
          rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
          obtain ⟨helim, hconst⟩ := ih u' hop
          refine ⟨simplifyProgram_mem_eliminated_castSucc inMap p line u' helim, ?_⟩
          exact (simplifyProgram_env_castSucc_eq_inl_iff inMap p line (.gate u') b).mpr hconst

/-- **Core Elimination Lemma:** any gate reading at least one constant argument wire is
unconditionally eliminated by `simplifyProgram`. -/
theorem simplifyProgram_elim_of_const_arg {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g)
    (idx : Fin (Boolean.signature.Arity (p.lines u).op)) (b : Bool)
    (harg : (simplifyProgram inMap p).env ((p.lines u).wires idx) = .inl b) :
    u ∈ (simplifyProgram inMap p).eliminated := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity line.op)),
              (simplifyProgram inMap (p.gate line)).env (line.wires idx').castSucc = .inl b := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines (Fin.last g)).wires idx') = .inl b := ⟨idx, harg⟩
            rw [Program.lines_gate_last] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          rcases line with ⟨op, wires⟩
          dsimp only at h'
          have hex_elim : ∃ val, simplifyLine (simplifyProgram inMap p).env ⟨op, wires⟩ = .elim val := by
            cases op with
            | const _ => exact Fin.elim0 idx'
            | not =>
                have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
                subst hidx0
                exact ⟨.inl (!b), by simp [simplifyLine, h']⟩
            | and =>
                have hidx : idx' = 0 ∨ idx' = 1 := by
                  rcases idx' with ⟨v, hv⟩
                  change v < 2 at hv
                  have : v = 0 ∨ v = 1 := by omega
                  rcases this with rfl | rfl
                  · left; rfl
                  · right; rfl
                rcases hidx with rfl | rfl
                · cases b
                  · exact ⟨.inl false, by simp [simplifyLine, h']⟩
                  · cases he1 : (simplifyProgram inMap p).env (wires 1) with
                    | inl b1 =>
                        cases b1
                        · exact ⟨.inl false, by simp [simplifyLine, h', he1]⟩
                        · exact ⟨.inl true, by simp [simplifyLine, h', he1]⟩
                    | inr w1 => exact ⟨.inr w1, by simp [simplifyLine, h', he1]⟩
                · cases b
                  · cases he0 : (simplifyProgram inMap p).env (wires 0) with
                    | inl b0 =>
                        cases b0 <;> exact ⟨.inl false, by simp [simplifyLine, h', he0]⟩
                    | inr w0 => exact ⟨.inl false, by simp [simplifyLine, h', he0]⟩
                  · cases he0 : (simplifyProgram inMap p).env (wires 0) with
                    | inl b0 =>
                        cases b0
                        · exact ⟨.inl false, by simp [simplifyLine, h', he0]⟩
                        · exact ⟨.inl true, by simp [simplifyLine, h', he0]⟩
                    | inr w0 => exact ⟨.inr w0, by simp [simplifyLine, h', he0]⟩
            | or =>
                have hidx : idx' = 0 ∨ idx' = 1 := by
                  rcases idx' with ⟨v, hv⟩
                  change v < 2 at hv
                  have : v = 0 ∨ v = 1 := by omega
                  rcases this with rfl | rfl
                  · left; rfl
                  · right; rfl
                rcases hidx with rfl | rfl
                · cases b
                  · cases he1 : (simplifyProgram inMap p).env (wires 1) with
                    | inl b1 =>
                        cases b1
                        · exact ⟨.inl false, by simp [simplifyLine, h', he1]⟩
                        · exact ⟨.inl true, by simp [simplifyLine, h', he1]⟩
                    | inr w1 => exact ⟨.inr w1, by simp [simplifyLine, h', he1]⟩
                  · exact ⟨.inl true, by simp [simplifyLine, h']⟩
                · cases b
                  · cases he0 : (simplifyProgram inMap p).env (wires 0) with
                    | inl b0 =>
                        cases b0
                        · exact ⟨.inl false, by simp [simplifyLine, h', he0]⟩
                        · exact ⟨.inl true, by simp [simplifyLine, h', he0]⟩
                    | inr w0 => exact ⟨.inr w0, by simp [simplifyLine, h', he0]⟩
                  · cases he0 : (simplifyProgram inMap p).env (wires 0) with
                    | inl b0 =>
                        cases b0 <;> exact ⟨.inl true, by simp [simplifyLine, h', he0]⟩
                    | inr w0 => exact ⟨.inl true, by simp [simplifyLine, h', he0]⟩
          rcases hex_elim with ⟨val, hval⟩
          exact (simplifyProgram_gate_elim_spec inMap p ⟨op, wires⟩ val hval).1
      | cast u' =>
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity (p.lines u').op)),
              (simplifyProgram inMap (p.gate line)).env ((p.lines u').wires idx').castSucc = .inl b := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines u'.castSucc).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines u'.castSucc).wires idx') = .inl b := ⟨idx, harg⟩
            rw [Program.lines_gate_castSucc] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          exact simplifyProgram_mem_eliminated_castSucc inMap p line u' (ih u' idx' h')

/-- Constant propagation through a `NOT` gate. -/
theorem simplifyProgram_not_const {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g) (b : Bool)
    (hop : (p.lines u).op = .not)
    (harg : ∃ idx : Fin (Boolean.signature.Arity (p.lines u).op),
      (simplifyProgram inMap p).env ((p.lines u).wires idx) = .inl b) :
    u ∈ (simplifyProgram inMap p).eliminated ∧
      (simplifyProgram inMap p).env (.gate u) = .inl (!b) := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.lines_gate_last, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity line.op)),
              (simplifyProgram inMap (p.gate line)).env (line.wires idx').castSucc = .inl b := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines (Fin.last g)).wires idx') = .inl b := ⟨idx, harg⟩
            rw [Program.lines_gate_last] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          rcases line with ⟨op, wires⟩
          dsimp only at hop h'
          subst hop
          have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
          subst hidx0
          have hline_res : simplifyLine (simplifyProgram inMap p).env ⟨.not, wires⟩ = .elim (.inl (!b)) := by
            simp [simplifyLine, h']
          have hspec := simplifyProgram_gate_elim_spec inMap p ⟨.not, wires⟩ (.inl (!b)) hline_res
          exact ⟨hspec.1, hspec.2 (!b) rfl⟩
      | cast u' =>
          rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity (p.lines u').op)),
              (simplifyProgram inMap (p.gate line)).env ((p.lines u').wires idx').castSucc = .inl b := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines u'.castSucc).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines u'.castSucc).wires idx') = .inl b := ⟨idx, harg⟩
            rw [Program.lines_gate_castSucc] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          obtain ⟨helim, hconst⟩ := ih u' hop ⟨idx', h'⟩
          refine ⟨simplifyProgram_mem_eliminated_castSucc inMap p line u' helim, ?_⟩
          exact (simplifyProgram_env_castSucc_eq_inl_iff inMap p line (.gate u') (!b)).mpr hconst

/-- Annihilator propagation through an `AND` gate (`false` kills the gate to `.inl false`). -/
theorem simplifyProgram_and_false {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g)
    (hop : (p.lines u).op = .and)
    (harg : ∃ idx : Fin (Boolean.signature.Arity (p.lines u).op),
      (simplifyProgram inMap p).env ((p.lines u).wires idx) = .inl false) :
    u ∈ (simplifyProgram inMap p).eliminated ∧
      (simplifyProgram inMap p).env (.gate u) = .inl false := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.lines_gate_last, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity line.op)),
              (simplifyProgram inMap (p.gate line)).env (line.wires idx').castSucc = .inl false := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines (Fin.last g)).wires idx') = .inl false := ⟨idx, harg⟩
            rw [Program.lines_gate_last] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          rcases line with ⟨op, wires⟩
          dsimp only at hop h'
          subst hop
          have hidx : idx' = 0 ∨ idx' = 1 := by
            rcases idx' with ⟨v, hv⟩
            change v < 2 at hv
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · left; rfl
            · right; rfl
          have hline_res : simplifyLine (simplifyProgram inMap p).env ⟨.and, wires⟩ = .elim (.inl false) := by
            rcases hidx with rfl | rfl
            · simp [simplifyLine, h']
            · cases he0 : (simplifyProgram inMap p).env (wires 0) with
              | inl b0 => cases b0 <;> simp [simplifyLine, h', he0]
              | inr w0 => simp [simplifyLine, h', he0]
          have hspec := simplifyProgram_gate_elim_spec inMap p ⟨.and, wires⟩ (.inl false) hline_res
          exact ⟨hspec.1, hspec.2 false rfl⟩
      | cast u' =>
          rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity (p.lines u').op)),
              (simplifyProgram inMap (p.gate line)).env ((p.lines u').wires idx').castSucc = .inl false := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines u'.castSucc).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines u'.castSucc).wires idx') = .inl false := ⟨idx, harg⟩
            rw [Program.lines_gate_castSucc] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          obtain ⟨helim, hconst⟩ := ih u' hop ⟨idx', h'⟩
          refine ⟨simplifyProgram_mem_eliminated_castSucc inMap p line u' helim, ?_⟩
          exact (simplifyProgram_env_castSucc_eq_inl_iff inMap p line (.gate u') false).mpr hconst

/-- Annihilator propagation through an `OR` gate (`true` kills the gate to `.inl true`). -/
theorem simplifyProgram_or_true {m m' g : ℕ} (inMap : Fin m → Bool ⊕ Fin m')
    (p : Program Boolean.signature m g) (u : Fin g)
    (hop : (p.lines u).op = .or)
    (harg : ∃ idx : Fin (Boolean.signature.Arity (p.lines u).op),
      (simplifyProgram inMap p).env ((p.lines u).wires idx) = .inl true) :
    u ∈ (simplifyProgram inMap p).eliminated ∧
      (simplifyProgram inMap p).env (.gate u) = .inl true := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g p line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.lines_gate_last, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity line.op)),
              (simplifyProgram inMap (p.gate line)).env (line.wires idx').castSucc = .inl true := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines (Fin.last g)).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines (Fin.last g)).wires idx') = .inl true := ⟨idx, harg⟩
            rw [Program.lines_gate_last] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          rcases line with ⟨op, wires⟩
          dsimp only at hop h'
          subst hop
          have hidx : idx' = 0 ∨ idx' = 1 := by
            rcases idx' with ⟨v, hv⟩
            change v < 2 at hv
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · left; rfl
            · right; rfl
          have hline_res : simplifyLine (simplifyProgram inMap p).env ⟨.or, wires⟩ = .elim (.inl true) := by
            rcases hidx with rfl | rfl
            · simp [simplifyLine, h']
            · cases he0 : (simplifyProgram inMap p).env (wires 0) with
              | inl b0 => cases b0 <;> simp [simplifyLine, h', he0]
              | inr w0 => simp [simplifyLine, h', he0]
          have hspec := simplifyProgram_gate_elim_spec inMap p ⟨.or, wires⟩ (.inl true) hline_res
          exact ⟨hspec.1, hspec.2 true rfl⟩
      | cast u' =>
          rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
          rcases harg with ⟨idx, harg⟩
          have hcur : ∃ (idx' : Fin (Boolean.signature.Arity (p.lines u').op)),
              (simplifyProgram inMap (p.gate line)).env ((p.lines u').wires idx').castSucc = .inl true := by
            have h0 : ∃ (idx' : Fin (Boolean.signature.Arity ((p.gate line).lines u'.castSucc).op)),
                (simplifyProgram inMap (p.gate line)).env
                  (((p.gate line).lines u'.castSucc).wires idx') = .inl true := ⟨idx, harg⟩
            rw [Program.lines_gate_castSucc] at h0
            rcases h0 with ⟨idx', h'⟩
            exact ⟨idx', h'⟩
          rcases hcur with ⟨idx', h'⟩
          rw [simplifyProgram_env_castSucc_eq_inl_iff] at h'
          obtain ⟨helim, hconst⟩ := ih u' hop ⟨idx', h'⟩
          refine ⟨simplifyProgram_mem_eliminated_castSucc inMap p line u' helim, ?_⟩
          exact (simplifyProgram_env_castSucc_eq_inl_iff inMap p line (.gate u') true).mpr hconst

/-! ### Circuit-Level Substitution & Input Restriction Wrappers -/

/-- Substitute positive inputs and constants `inMap : Fin N → Bool ⊕ Fin m` into a single-output
`BoolCircuit N 1` with full De Morgan constant propagation & gate elimination. -/
def boolCircuit_substPosConst {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) : BoolCircuit m 1 :=
  let S := simplifyProgram inMap C.program
  match S.env (C.outputs 0) with
  | .inr w => ⟨S.program, fun _ => w⟩
  | .inl b => ⟨S.program.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate (Fin.last S.size)⟩

theorem eval_boolCircuit_substPosConst {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) (y : Fin m → Bool) :
    evalBool (boolCircuit_substPosConst C inMap) y 0 =
      evalBool C (evalInMap inMap y) 0 := by
  unfold boolCircuit_substPosConst
  dsimp only
  have h := simplifyProgram_eval inMap C.program y (C.outputs 0)
  cases he : (simplifyProgram inMap C.program).env (C.outputs 0) with
  | inr w =>
      rw [he] at h
      simpa [evalBool, Circuit.eval, evalSymWire] using h
  | inl b =>
      rw [he] at h
      simp only [evalSymWire] at h
      simp only [evalBool, Circuit.eval, Function.comp_apply, Program.trace_gateWire,
        Program.gateFunction_gate_last, Line.eval, Boolean.interpretation]
      exact h

/-- When the substituted function is non-constant, `boolCircuit_substPosConst` adds zero extra
gates and satisfies exact elimination accounting `C'.size + S.eliminated.card = C.size`. -/
theorem size_boolCircuit_substPosConst_of_nonconst {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m)
    (hnc : ∃ y₁ y₂ : Fin m → Bool,
      evalBool C (evalInMap inMap y₁) 0 ≠ evalBool C (evalInMap inMap y₂) 0) :
    (boolCircuit_substPosConst C inMap).size +
        (simplifyProgram inMap C.program).eliminated.card = C.size := by
  unfold boolCircuit_substPosConst
  dsimp only
  cases he : (simplifyProgram inMap C.program).env (C.outputs 0) with
  | inr w =>
      exact simplifyProgram_size_add_eliminated inMap C.program
  | inl b =>
      exfalso
      rcases hnc with ⟨y₁, y₂, hne⟩
      have h1 := simplifyProgram_eval inMap C.program y₁ (C.outputs 0)
      have h2 := simplifyProgram_eval inMap C.program y₂ (C.outputs 0)
      rw [he] at h1 h2
      simp only [evalSymWire] at h1 h2
      exact hne (by change C.program.trace Boolean.interpretation (evalInMap inMap y₁) (C.outputs 0) =
        C.program.trace Boolean.interpretation (evalInMap inMap y₂) (C.outputs 0); rw [← h1, ← h2])

/-- Insert Boolean value `b` at coordinate `i : Fin (n + 1)` into vector `y : Fin n → Bool`. -/
def insertBit {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h : k = i then b
    else if hlt : k.val < i.val then y ⟨k.val, by omega⟩
    else y ⟨k.val - 1, by
      have hk : k.val ≠ i.val := fun heq => h (Fin.ext heq)
      have hlt2 : k.val < n + 1 := k.isLt
      omega⟩

/-- Input map clamping coordinate `i : Fin (n + 1)` to constant `b : Bool`. -/
def restrictInMap {n : ℕ} (i : Fin (n + 1)) (b : Bool) : Fin (n + 1) → Bool ⊕ Fin n :=
  fun k =>
    if h : k = i then .inl b
    else if hlt : k.val < i.val then .inr ⟨k.val, by omega⟩
    else .inr ⟨k.val - 1, by
      have hk : k.val ≠ i.val := fun heq => h (Fin.ext heq)
      have hlt2 : k.val < n + 1 := k.isLt
      omega⟩

theorem evalInMap_restrictInMap {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    evalInMap (restrictInMap i b) y = insertBit i b y := by
  funext k
  unfold evalInMap restrictInMap insertBit
  split_ifs <;> rfl

theorem restrictInMap_self {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    restrictInMap i b i = .inl b := by
  simp [restrictInMap]

/-- Restrict coordinate `i : Fin (n + 1)` of `C : BoolCircuit (n + 1) 1` to constant `b : Bool`
with full De Morgan constant propagation & gate elimination. -/
def boolCircuit_restrict {n : ℕ} (C : BoolCircuit (n + 1) 1)
    (i : Fin (n + 1)) (b : Bool) : BoolCircuit n 1 :=
  boolCircuit_substPosConst C (restrictInMap i b)

theorem eval_boolCircuit_restrict {n : ℕ} (C : BoolCircuit (n + 1) 1)
    (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    evalBool (boolCircuit_restrict C i b) y 0 = evalBool C (insertBit i b y) 0 := by
  rw [boolCircuit_restrict, eval_boolCircuit_substPosConst, evalInMap_restrictInMap]

theorem size_boolCircuit_restrict_of_nonconst {n : ℕ} (C : BoolCircuit (n + 1) 1)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ y₁ y₂ : Fin n → Bool,
      evalBool C (insertBit i b y₁) 0 ≠ evalBool C (insertBit i b y₂) 0) :
    (boolCircuit_restrict C i b).size +
        (simplifyProgram (restrictInMap i b) C.program).eliminated.card = C.size := by
  apply size_boolCircuit_substPosConst_of_nonconst
  simpa only [evalInMap_restrictInMap] using hnc

/-- **Reusable 2-Gate Elimination Lemma:** if binary gate `g₁` reads input `x_i` directly and
feeds a later gate `g₃`, clamping `x_i` to the annihilating value of `g₁` eliminates at least 2
gates (`g₁` and `g₃`), provided the restricted function is non-constant. -/
theorem boolCircuit_restrict_elim_ge_two {n : ℕ} (C : BoolCircuit (n + 1) 1)
    (i : Fin (n + 1)) (g₁ g₃ : Fin C.size)
    (hop : (C.program.lines g₁).op = .and ∨ (C.program.lines g₁).op = .or)
    (hread₁ : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₁).op),
      (C.program.lines g₁).wires idx = Wire.input i)
    (hread₃ : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₃).op),
      (C.program.lines g₃).wires idx = Wire.gate g₁)
    (b : Bool) (hb : ((C.program.lines g₁).op = .and ∧ b = false) ∨
      ((C.program.lines g₁).op = .or ∧ b = true))
    (hnc : ∃ y₁ y₂ : Fin n → Bool,
      evalBool C (insertBit i b y₁) 0 ≠ evalBool C (insertBit i b y₂) 0) :
    (boolCircuit_restrict C i b).size + 2 ≤ C.size := by
  have hacc := size_boolCircuit_restrict_of_nonconst C i b hnc
  set S := simplifyProgram (restrictInMap i b) C.program
  have hi_const : S.env (.input i) = .inl b := by
    rw [simplifyProgram_env_input, restrictInMap_self]; rfl
  have hg₁ : g₁ ∈ S.eliminated ∧ ∃ c, S.env (.gate g₁) = .inl c := by
    rcases hb with ⟨hand, rfl⟩ | ⟨hor, rfl⟩
    · rcases hread₁ with ⟨idx, hidx⟩
      have h1 := simplifyProgram_and_false (restrictInMap i false) C.program g₁ hand
        ⟨idx, by rw [hidx]; exact hi_const⟩
      exact ⟨h1.1, false, h1.2⟩
    · rcases hread₁ with ⟨idx, hidx⟩
      have h1 := simplifyProgram_or_true (restrictInMap i true) C.program g₁ hor
        ⟨idx, by rw [hidx]; exact hi_const⟩
      exact ⟨h1.1, true, h1.2⟩
  rcases hg₁ with ⟨hg₁_elim, c, hg₁_const⟩
  rcases hread₃ with ⟨idx₃, hidx₃⟩
  have hg₃_elim : g₃ ∈ S.eliminated :=
    simplifyProgram_elim_of_const_arg (restrictInMap i b) C.program g₃ idx₃ c
      (by rw [hidx₃]; exact hg₁_const)
  have hne : g₁ ≠ g₃ := by
    have hlt := program_lines_gate_lt C.program g₃ idx₃ g₁ hidx₃
    intro hEq
    rw [hEq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hsub : ({g₁, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hg₁_elim
    · exact hg₃_elim
  have hcard : 2 ≤ S.eliminated.card := by
    have h2 : ({g₁, g₃} : Finset (Fin C.size)).card = 2 := Finset.card_pair hne
    rw [← h2]
    exact Finset.card_le_card hsub
  omega

/-- Prefix program of `m` `NOT` gates computing `!(x 0), ..., !(x (m - 1))`. -/
def negPrefixAux (m : ℕ) : ∀ k ≤ m, Program Boolean.signature m k
  | 0, _ => .empty
  | k + 1, hk =>
      (negPrefixAux m k (by omega)).gate ⟨.not, fun _ => .input ⟨k, hk⟩⟩

private theorem negPrefixAux_eval (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : Fin m → Bool) (j : Fin k),
      (negPrefixAux m k hk).eval Boolean.interpretation x j = !(x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _, _, j => Fin.elim0 j
  | k + 1, hk, x, j => by
      cases j using Fin.lastCases with
      | last =>
          simp [negPrefixAux, Line.eval, Boolean.interpretation]
      | cast j' =>
          simp only [negPrefixAux, Program.eval_gate_castSucc]
          exact negPrefixAux_eval m k (by omega) x j'

/-- General depth-0 `InputLit` substitution pullback on `Cslib` `BoolCircuit N 1` (supporting
`.const b`, `.pos i`, and `.neg i`). When `σ` contains no `.neg` literals, it uses the
zero-overhead `boolCircuit_substPosConst` pass directly. -/
def boolCircuit_substInput {N m : ℕ} (C : BoolCircuit N 1)
    (σ : Fin N → AC0ECBridge.InputLit m) : BoolCircuit m 1 :=
  if _ : ∀ j : Fin N, ∀ i : Fin m, σ j ≠ .neg i then
    let inMap : Fin N → Bool ⊕ Fin m := fun j =>
      match σ j with
      | .const b => .inl b
      | .pos i => .inr i
      | .neg _ => .inl false
    boolCircuit_substPosConst C inMap
  else
    let base := negPrefixAux m m (le_refl m)
    let inSym : Fin N → SymWire m m := fun j =>
      match σ j with
      | .const b => .inl b
      | .pos i => .inr (.input i)
      | .neg i => .inr (.gate i)
    let S := simplifyProgramFrom base inSym C.program
    match S.env (C.outputs 0) with
    | .inr w => ⟨S.program, fun _ => w⟩
    | .inl b => ⟨S.program.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate (Fin.last S.size)⟩

theorem eval_boolCircuit_substInput {N m : ℕ} (C : BoolCircuit N 1)
    (σ : Fin N → AC0ECBridge.InputLit m) (x : Fin m → Bool) :
    evalBool (boolCircuit_substInput C σ) x 0 =
      evalBool C (fun j => (σ j).eval x) 0 := by
  unfold boolCircuit_substInput
  split_ifs with hno
  · dsimp only
    rw [eval_boolCircuit_substPosConst]
    have hin : evalInMap (fun j => match σ j with
        | .const b => .inl b | .pos i => .inr i | .neg _ => .inl false) x =
        fun j => (σ j).eval x := by
      funext j
      unfold evalInMap
      cases hσ : σ j with
      | const b => simp [hσ, InputLit.eval]
      | pos i => simp [hσ, InputLit.eval]
      | neg i => exact absurd hσ (hno j i)
    rw [hin]
  · dsimp only
    set base := negPrefixAux m m (le_refl m)
    set inSym : Fin N → SymWire m m := fun j =>
      match σ j with
      | .const b => .inl b
      | .pos i => .inr (.input i)
      | .neg i => .inr (.gate i)
    have h := simplifyProgramFrom_eval base inSym C.program x (C.outputs 0)
    have hin : (fun j => evalSymWire base x (inSym j)) = fun j => (σ j).eval x := by
      funext j
      cases hσ : σ j with
      | const b => simp [inSym, hσ, evalSymWire, InputLit.eval]
      | pos i => simp [inSym, hσ, evalSymWire, InputLit.eval]
      | neg i =>
          simp only [inSym, hσ, evalSymWire, Program.trace_gateWire, Program.gateFunction_apply,
            InputLit.eval]
          exact negPrefixAux_eval m m (le_refl m) x i
    rw [hin] at h
    cases he : (simplifyProgramFrom base inSym C.program).env (C.outputs 0) with
    | inr w =>
        rw [he] at h
        simpa [evalBool, Circuit.eval, evalSymWire] using h
    | inl b =>
        rw [he] at h
        simp only [evalSymWire] at h
        simp only [evalBool, Circuit.eval, Function.comp_apply, Program.trace_gateWire,
          Program.gateFunction_gate_last, Line.eval, Boolean.interpretation]
        exact h

/-- When `σ` has no `.neg` literals and the substituted function is non-constant,
`boolCircuit_substInput` adds **zero** gates (`(boolCircuit_substInput C σ).size ≤ C.size`). -/
theorem size_boolCircuit_substInput_le_of_no_neg {N m : ℕ} (C : BoolCircuit N 1)
    (σ : Fin N → AC0ECBridge.InputLit m)
    (hno : ∀ j : Fin N, ∀ i : Fin m, σ j ≠ .neg i)
    (hnc : ∃ x₁ x₂ : Fin m → Bool,
      evalBool C (fun j => (σ j).eval x₁) 0 ≠ evalBool C (fun j => (σ j).eval x₂) 0) :
    (boolCircuit_substInput C σ).size ≤ C.size := by
  unfold boolCircuit_substInput
  split_ifs
  let inMap : Fin N → Bool ⊕ Fin m := fun j =>
    match σ j with
    | .const b => .inl b
    | .pos i => .inr i
    | .neg _ => .inl false
  have hnc' : ∃ y₁ y₂ : Fin m → Bool,
      evalBool C (evalInMap inMap y₁) 0 ≠ evalBool C (evalInMap inMap y₂) 0 := by
    rcases hnc with ⟨x₁, x₂, hne⟩
    have hin : ∀ x, evalInMap inMap x = fun j => (σ j).eval x := by
      intro x; funext j
      unfold evalInMap inMap
      cases hσ : σ j with
      | const b => simp [InputLit.eval]
      | pos i => simp [InputLit.eval]
      | neg i => exact absurd hσ (hno j i)
    exact ⟨x₁, x₂, by simpa [hin] using hne⟩
  have hacc := size_boolCircuit_substPosConst_of_nonconst C inMap hnc'
  change (boolCircuit_substPosConst C inMap).size ≤ C.size
  omega

/-- General size bound for `boolCircuit_substInput`: at most `C.size + m + 1` gates. -/
theorem size_boolCircuit_substInput_le {N m : ℕ} (C : BoolCircuit N 1)
    (σ : Fin N → AC0ECBridge.InputLit m) :
    (boolCircuit_substInput C σ).size ≤ C.size + m + 1 := by
  unfold boolCircuit_substInput
  split_ifs with hno
  · dsimp only [boolCircuit_substPosConst]
    have hacc := simplifyProgram_size_add_eliminated
      (fun j => match σ j with | .const b => .inl b | .pos i => .inr i | .neg _ => .inl false)
      C.program
    cases (simplifyProgram _ C.program).env (C.outputs 0) <;> dsimp <;> omega
  · dsimp only
    have hacc := simplifyProgramFrom_size_add_eliminated (negPrefixAux m m (le_refl m))
      (fun j => match σ j with | .const b => .inl b | .pos i => .inr (.input i) | .neg i => .inr (.gate i))
      C.program
    cases (simplifyProgramFrom _ _ C.program).env (C.outputs 0) <;> dsimp <;> omega

/-! ## 3. Headline Unconditional De Morgan `Parity` Lower Bound (`3 * (n - 1) ≤ C.size`) -/

private theorem parityFn_eq_countP_mod_two {m : ℕ} (x : Fin m → Bool) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil =>
        intro acc
        cases acc <;> simp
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
  congr 1
  ext i
  simp

private theorem parityFn_flip_bit {n : ℕ} (x : Fin n → Bool) (v : Fin n) :
    parityFn n (fun i => if i = v then !(x v) else x i) = !(parityFn n x) := by
  rw [parityFn_eq_countP_mod_two, parityFn_eq_countP_mod_two,
    countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  set S := Finset.univ.filter (fun i : Fin n => x i = true)
  set S' := Finset.univ.filter (fun i : Fin n => (if i = v then !(x v) else x i) = true)
  cases hv : x v
  · have hnot : v ∉ S := by simp [S, hv]
    have hS' : S' = insert v S := by
      ext i
      by_cases h : i = v
      · subst h; simp [S, S', hv]
      · simp [S, S', h]
    rw [hS', Finset.card_insert_of_notMem hnot]
    have hmod := Nat.mod_two_eq_zero_or_one S.card
    rcases hmod with hm | hm <;> simp [hm, Nat.add_mod]
  · have hmem : v ∈ S := by simp [S, hv]
    have hS' : S' = S.erase v := by
      ext i
      by_cases h : i = v
      · subst h; simp [S, S', hv]
      · simp [S, S', h]
    rw [hS']
    have hcard : S'.card + 1 = S.card := by
      rw [hS']
      exact Finset.card_erase_add_one hmem
    have hmod := Nat.mod_two_eq_zero_or_one S'.card
    rcases hmod with hm | hm
    · rw [← hS', ← hcard]; simp [hm, Nat.add_mod]
    · rw [← hS', ← hcard]; simp [hm, Nat.add_mod]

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
      rw [hval]
      have : i.val ≤ j.val := hle
      omega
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
      rw [insertBit_succAbove]
      exact hj
  have hcard_erase : (U.erase i).card = T.card := by
    rw [hTimg, Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
  cases b
  · have hnot : i ∉ U := by simp [U, insertBit_self]
    rw [Finset.erase_eq_of_notMem hnot] at hcard_erase
    simp [hcard_erase]
  · have hmem : i ∈ U := by simp [U, insertBit_self]
    have hcard : U.card = T.card + 1 := by
      have := Finset.card_erase_add_one hmem
      omega
    rw [hcard]
    have hmod := Nat.mod_two_eq_zero_or_one T.card
    rcases hmod with hm | hm <;> simp [hm, Nat.add_mod]

/-- Helper: any non-constant gate wire in a minimal circuit cannot be a `const` gate or constant
function, nor equal an earlier wire, nor be dead. -/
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

/-- **Inductive De Morgan Gate-Elimination Bound for Parity and Negated Parity:**
For every `n : ℕ`, every `C : BoolCircuit n 1`, and every `neg : Bool`, if `C` computes
`x ↦ xor neg (parityFn n x)`, then **`3 * (n - 1) ≤ C.size`**. -/
theorem parity_xor_demorgan_size_ge :
    ∀ (n : ℕ) (C : BoolCircuit n 1) (neg : Bool),
      (∀ x : Fin n → Bool, evalBool C x 0 = xor neg (parityFn n x)) →
      3 * (n - 1) ≤ C.size := by
  intro n
  induction n with
  | zero => intro _ _ _; omega
  | succ n ih =>
      cases n with
      | zero => intro _ _ _; omega
      | succ m =>
          -- Goal: for `N = m + 2`, every circuit computing `xor neg (parityFn (m + 2))` has
          -- size `≥ 3 * (m + 1)`.
          intro C neg hcomp
          -- Strong induction on `s = C.size`.
          suffices hstrong : ∀ (s : ℕ) (C : BoolCircuit (m + 2) 1) (neg : Bool),
              C.size = s →
              (∀ x : Fin (m + 2) → Bool, evalBool C x 0 = xor neg (parityFn (m + 2) x)) →
              3 * (m + 1) ≤ s from
            hstrong C.size C neg rfl hcomp
          intro s
          induction s using Nat.strong_induction_on with
          | ind s ihs =>
              intro C neg hsize hcomp
              -- If ANY strictly smaller circuit computes `xor neg' (parityFn (m + 2))`, we win!
              by_cases hmin : ∃ (C' : BoolCircuit (m + 2) 1) (neg' : Bool),
                  C'.size < C.size ∧
                  ∀ x, evalBool C' x 0 = xor neg' (parityFn (m + 2) x)
              · rcases hmin with ⟨C', neg', hlt, hcomp'⟩
                have hle := ihs C'.size (by omega) C' neg' rfl hcomp'
                omega
              -- Otherwise `C` is strictly minimal! Establish structural properties of `C`.
              have hno_smaller : ∀ (C' : BoolCircuit (m + 2) 1) (neg' : Bool),
                  (∀ x, evalBool C' x 0 = xor neg' (parityFn (m + 2) x)) →
                  C.size ≤ C'.size := by
                intro C' neg' hcomp'
                by_contra hlt
                exact hmin ⟨C', neg', by omega, hcomp'⟩
              -- Property 1: No gate in `C` is constant-valued (hence no `.const` gate exists).
              have hno_const_gate : ∀ (u : Fin C.size) (b : Bool),
                  ¬ (∀ x, C.program.eval Boolean.interpretation x u = b) := by
                intro u b hconst
                let p' := replaceLineWithConst C.program u b
                let C1 : BoolCircuit (m + 2) 1 := ⟨p', C.outputs⟩
                have hC1_eval : ∀ x, evalBool C1 x 0 = evalBool C x 0 := by
                  intro x
                  simp only [C1, evalBool, Circuit.eval, Function.comp_apply, Program.trace]
                  rw [replaceLineWithConst_eval C.program u b hconst x]
                let C2 := boolCircuit_substPosConst C1 Sum.inr
                have hC2_eval : ∀ x, evalBool C2 x 0 = xor neg (parityFn (m + 2) x) := by
                  intro x
                  rw [eval_boolCircuit_substPosConst]
                  have hin : evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) x = x := rfl
                  rw [hin, hC1_eval, hcomp]
                have hnc : ∃ y₁ y₂ : Fin (m + 2) → Bool,
                    evalBool C1 (evalInMap Sum.inr y₁) 0 ≠ evalBool C1 (evalInMap Sum.inr y₂) 0 := by
                  obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 2) (by omega) neg
                  refine ⟨y₁, y₂, ?_⟩
                  have hin : ∀ y, evalInMap (Sum.inr : Fin (m + 2) → Bool ⊕ Fin (m + 2)) y = y :=
                    fun _ => rfl
                  rw [hin, hin, hC1_eval, hC1_eval, hcomp, hcomp]
                  exact hne
                have hacc := size_boolCircuit_substPosConst_of_nonconst C1 Sum.inr hnc
                have hop : (p'.lines u).op = .const b := replaceLineWithConst_lines_op C.program u b
                have helim := (simplifyProgram_elim_of_const_op Sum.inr p' u b hop).1
                have hcard : 1 ≤ (simplifyProgram Sum.inr p').eliminated.card :=
                  Finset.card_pos.mpr ⟨u, helim⟩
                have hle := hno_smaller C2 neg hC2_eval
                change C.size ≤ C2.size at hle
                change C2.size + (simplifyProgram Sum.inr p').eliminated.card = C.size at hacc
                omega
              have hno_const_op : ∀ (u : Fin C.size) (b : Bool),
                  (C.program.lines u).op ≠ .const b := by
                intro u b hop
                apply hno_const_gate u b
                intro x
                rw [← Program.lines_eval]
                rcases hline : C.program.lines u with ⟨op, wires⟩
                rw [hline] at hop
                dsimp only at hop
                subst hop
                rfl
              -- Property 2: No gate `u` computes the same function as a strictly earlier wire.
              have hno_equiv_earlier : ∀ (u : Fin C.size) (w_rep : Wire (m + 2) C.size),
                  wireLt w_rep u →
                  ¬ (∀ x, C.program.trace Boolean.interpretation x w_rep =
                      C.program.trace Boolean.interpretation x (.gate u)) := by
                intro u w_rep hlt heq
                obtain ⟨k, hk, q, ρ, hρ⟩ :=
                  exists_deleteGate_of_equiv Boolean.interpretation C.program u w_rep hlt heq
                let C' : BoolCircuit (m + 2) 1 := ⟨q, ρ ∘ C.outputs⟩
                have hcomp' : ∀ x, evalBool C' x 0 = xor neg (parityFn (m + 2) x) := by
                  intro x
                  change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                  rw [hρ x (C.outputs 0)]
                  exact hcomp x
                have hle := hno_smaller C' neg hcomp'
                change C.size ≤ k at hle
                omega
              -- Property 3: Every gate `u` is used (either as `C.outputs 0` or by a later gate).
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
                have hcomp' : ∀ x, evalBool C' x 0 = xor neg (parityFn (m + 2) x) := by
                  intro x
                  change q.trace Boolean.interpretation x (ρ (C.outputs 0)) = _
                  rw [hρ x (C.outputs 0) hout_ne]
                  exact hcomp x
                have hle := hno_smaller C' neg hcomp'
                change C.size ≤ k at hle
                omega
              -- Property 4: `C` contains at least one binary (`and`/`or`) gate.
              have hex_bin : ∃ u : Fin C.size,
                  (C.program.lines u).op = .and ∨ (C.program.lines u).op = .or := by
                by_contra hnobin
                push Not at hnobin
                -- Without any binary or constant gates, every wire depends on a single variable!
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
                          rcases hop : (C.program.lines u).op with b | _ | _ | _
                          · exact absurd hop (hno_const_op u b)
                          · rfl
                          · exact absurd hop (hnobin u).1
                          · exact absurd hop (hnobin u).2
                        rcases hline : C.program.lines u with ⟨op, wires⟩
                        rw [hline] at hnot_op
                        dsimp only at hnot_op
                        subst hnot_op
                        have hwire_eval : ∀ x,
                            C.program.eval Boolean.interpretation x u =
                              !(C.program.trace Boolean.interpretation x (wires 0)) := by
                          intro x
                          rw [← Program.lines_eval, hline]
                          rfl
                        cases hw : wires 0 with
                        | input a =>
                            refine ⟨a, true, fun x => ?_⟩
                            rw [hwire_eval x, hw]
                            simp only [Program.trace_input]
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
                  | gate u =>
                      obtain ⟨i, fl, hfl⟩ := hgate_single u.val u.isLt
                      exact ⟨i, fl, hfl⟩
                obtain ⟨i, fl, hfl⟩ := hsingle (C.outputs 0)
                let j : Fin (m + 2) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hji : j ≠ i := by
                  intro hEq
                  have hv := congrArg Fin.val hEq
                  dsimp only [j] at hv
                  split_ifs at hv with h0
                  · simp at hv; omega
                  · simp at hv; exact h0 hv.symm
                let x₀ : Fin (m + 2) → Bool := fun _ => false
                let x₁ : Fin (m + 2) → Bool := fun t => if t = j then !(x₀ j) else x₀ t
                have heq0 := hfl x₀
                have heq1 := hfl x₁
                change evalBool C x₀ 0 = xor fl (x₀ i) at heq0
                change evalBool C x₁ 0 = xor fl (x₁ i) at heq1
                have hxi : x₁ i = x₀ i := by
                  simp only [x₁, hji.symm, ↓reduceIte]
                have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by rw [heq1, heq0, hxi]
                rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                cases neg <;> cases parityFn (m + 2) x₀ <;> simp at hsame
              -- Pick the TOPOLOGICALLY FIRST binary gate `g₁`!
              let isBin : ℕ → Prop := fun k =>
                ∃ hk : k < C.size,
                  (C.program.lines ⟨k, hk⟩).op = .and ∨ (C.program.lines ⟨k, hk⟩).op = .or
              have hex_nat : ∃ k, isBin k := by
                rcases hex_bin with ⟨u, hu⟩
                exact ⟨u.val, u.isLt, hu⟩
              classical
              let k₁ := Nat.find hex_nat
              have hk₁_spec : isBin k₁ := Nat.find_spec hex_nat
              rcases hk₁_spec with ⟨hk₁_lt, hg₁_bin⟩
              let g₁ : Fin C.size := ⟨k₁, hk₁_lt⟩
              have hg₁_first : ∀ v : Fin C.size, v.val < g₁.val →
                  (C.program.lines v).op = .not := by
                intro v hvlt
                rcases hop : (C.program.lines v).op with b | _ | _ | _
                · exact absurd hop (hno_const_op v b)
                · rfl
                · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, Or.inl hop⟩
                · exfalso; exact Nat.find_min hex_nat hvlt ⟨v.isLt, Or.inr hop⟩
              -- Every wire strictly earlier than `g₁` is either `.input a` or a `NOT(.input a)` gate!
              have hearlier_lit : ∀ w : Wire (m + 2) C.size, wireLt w g₁ →
                  (∃ a : Fin (m + 2), w = .input a) ∨
                  (∃ (v : Fin C.size) (a : Fin (m + 2)),
                    w = .gate v ∧ (C.program.lines v).op = .not ∧
                    ∃ idx : Fin (Boolean.signature.Arity (C.program.lines v).op),
                      (C.program.lines v).wires idx = .input a) := by
                intro w hwlt
                cases w with
                | input a => exact Or.inl ⟨a, rfl⟩
                | gate v =>
                    have hvlt : v.val < g₁.val := hwlt
                    have hv_not : (C.program.lines v).op = .not := hg₁_first v hvlt
                    rcases hline : C.program.lines v with ⟨op, wires⟩
                    rw [hline] at hv_not
                    dsimp only at hv_not
                    subst hv_not
                    cases hw0 : wires 0 with
                    | input a =>
                        refine Or.inr ⟨v, a, rfl, by rw [hline], ?_⟩
                        rw [hline]
                        exact ⟨0, hw0⟩
                    | gate v' =>
                        exfalso
                        have hv'lt : v'.val < v.val :=
                          program_lines_gate_lt_of_eq C.program v hline 0 v' hw0
                        have hv'_not : (C.program.lines v').op = .not :=
                          hg₁_first v' (lt_trans hv'lt hvlt)
                        rcases hline' : C.program.lines v' with ⟨op', wires'⟩
                        rw [hline'] at hv'_not
                        dsimp only at hv'_not
                        subst hv'_not
                        have hlt_w'' : wireLt (wires' 0) v := by
                          cases hw'' : wires' 0 with
                          | input _ => trivial
                          | gate v'' =>
                              have hv''lt : v''.val < v'.val :=
                                program_lines_gate_lt_of_eq C.program v' hline' 0 v'' hw''
                              exact lt_trans hv''lt hv'lt
                        apply hno_equiv_earlier v (wires' 0) hlt_w''
                        intro x
                        change C.program.trace Boolean.interpretation x (wires' 0) =
                          C.program.eval Boolean.interpretation x v
                        rw [← Program.lines_eval, hline]
                        simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hw0,
                          Wire.elim_gate]
                        rw [← Program.lines_eval, hline']
                        simp only [Line.eval, Boolean.interpretation, Function.comp_apply,
                          Bool.not_not]
                        rfl
              -- Inspect the two argument wires `w₁, w₂` of `g₁`.
              rcases hline₁ : C.program.lines g₁ with ⟨op₁, wires₁⟩
              rw [hline₁] at hg₁_bin
              dsimp only at hg₁_bin
              -- Helper: apply `boolCircuit_restrict` to `i, b` once we have 3 eliminated gates!
              have hwin_of_elim3 : ∀ (i : Fin (m + 2)) (b : Bool),
                  3 ≤ (simplifyProgram (restrictInMap i b) C.program).eliminated.card →
                  3 * (m + 1) ≤ s := by
                intro i b helim3
                let D := boolCircuit_restrict C i b
                have hD_eval : ∀ y : Fin (m + 1) → Bool,
                    evalBool D y 0 = xor (xor neg b) (parityFn (m + 1) y) := by
                  intro y
                  rw [eval_boolCircuit_restrict, hcomp, parityFn_insertBit]
                  cases neg <;> cases b <;> cases parityFn (m + 1) y <;> rfl
                have hnc : ∃ y₁ y₂ : Fin (m + 1) → Bool,
                    evalBool C (insertBit i b y₁) 0 ≠ evalBool C (insertBit i b y₂) 0 := by
                  obtain ⟨y₁, y₂, hne⟩ := parity_xor_nonconst (n := m + 1) (by omega) (xor neg b)
                  refine ⟨y₁, y₂, ?_⟩
                  rw [← eval_boolCircuit_restrict, ← eval_boolCircuit_restrict,
                    hD_eval y₁, hD_eval y₂]
                  exact hne
                have hacc := size_boolCircuit_restrict_of_nonconst C i b hnc
                have hD_lb : 3 * m ≤ D.size := by
                  simpa using ih D (xor neg b) hD_eval
                change D.size + (simplifyProgram (restrictInMap i b) C.program).eliminated.card = C.size at hacc
                omega
              -- Notice `g₁` cannot be the output wire `C.outputs 0` (since both `w₁, w₂` are
              -- literals of two distinct variables, so annihilating `w₁` makes `g₁` constant!).
              -- Let's unpack `w₁ = wires₁ 0` and `w₂ = wires₁ 1` uniformly for `op₁ = .and` / `.or`!
              have hbin_step : ∀ (isOr : Bool),
                  op₁ = (if isOr then .or else .and) → 3 * (m + 1) ≤ s := by
                intro isOr hop₁
                subst hop₁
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
                  intro x
                  rw [← Program.lines_eval, hline₁]
                  cases isOr <;> rfl
                -- Extract variable `i` and polarity `p₁` for `w₁`, and `j`, `p₂` for `w₂`.
                have hlit_eval : ∀ (w : Wire (m + 2) C.size), wireLt w g₁ →
                    ∃ (v_var : Fin (m + 2)) (pol : Bool),
                      (∀ x, C.program.trace Boolean.interpretation x w = xor pol (x v_var)) ∧
                      ((pol = false ∧ w = .input v_var) ∨
                       (pol = true ∧ ∃ v : Fin C.size,
                         w = .gate v ∧ (C.program.lines v).op = .not ∧
                         ∃ idx : Fin (Boolean.signature.Arity (C.program.lines v).op),
                           (C.program.lines v).wires idx = .input v_var)) := by
                  intro w hwlt
                  rcases hearlier_lit w hwlt with ⟨a, rfl⟩ | ⟨v, a, rfl, hv_not, idx, hidx⟩
                  · exact ⟨a, false, fun x => by simp, Or.inl ⟨rfl, rfl⟩⟩
                  · refine ⟨a, true, fun x => ?_, Or.inr ⟨rfl, v, rfl, hv_not, idx, hidx⟩⟩
                    change C.program.eval Boolean.interpretation x v = xor true (x a)
                    rw [← Program.lines_eval]
                    rcases hlv : C.program.lines v with ⟨opv, wiresv⟩
                    rw [hlv] at hv_not
                    dsimp only at hv_not
                    subst hv_not
                    have h0 : wiresv 0 = .input a := by
                      obtain ⟨idx', h'⟩ := line_has_wire_transport hlv ⟨idx, hidx⟩
                      have : idx' = 0 := Subsingleton.elim idx' 0
                      rwa [← this]
                    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, h0,
                      Wire.elim_input]
                    cases x a <;> rfl
                obtain ⟨i, p₁, hp₁_eval, hp₁_str⟩ := hlit_eval w₁ hw₁_lt
                obtain ⟨j, p₂, hp₂_eval, hp₂_str⟩ := hlit_eval w₂ hw₂_lt
                -- Prove `i ≠ j`!
                have hij : i ≠ j := by
                  intro hEq
                  subst hEq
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
                -- Prove `C.outputs 0 ≠ .gate g₁` (so some gate `g₃ > g₁` reads `g₁`!).
                have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := by
                  intro hout
                  let x₀ : Fin (m + 2) → Bool := fun k => if k = i then xor p₁ isOr else false
                  let x₁ : Fin (m + 2) → Bool := fun k => if k = j then !(x₀ j) else x₀ k
                  have hxi0 : x₀ i = xor p₁ isOr := by simp [x₀]
                  have hxi1 : x₁ i = xor p₁ isOr := by simp [x₁, hij, hxi0]
                  have hg₁_x0 : C.program.eval Boolean.interpretation x₀ g₁ = isOr := by
                    rw [hg₁_eval x₀, hp₁_eval x₀, hxi0]
                    cases isOr <;> cases p₁ <;> simp
                  have hg₁_x1 : C.program.eval Boolean.interpretation x₁ g₁ = isOr := by
                    rw [hg₁_eval x₁, hp₁_eval x₁, hxi1]
                    cases isOr <;> cases p₁ <;> simp
                  have he0 : evalBool C x₀ 0 = isOr := by
                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                      Wire.elim_gate, hg₁_x0]
                  have he1 : evalBool C x₁ 0 = isOr := by
                    simp only [evalBool, Circuit.eval, Function.comp_apply, hout, Program.trace,
                      Wire.elim_gate, hg₁_x1]
                  have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by rw [he1, he0]
                  rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                  cases neg <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                -- By Property 3, some gate `g₃` directly reads `.gate g₁`!
                have hg₃_ex : ∃ (g₃ : Fin C.size)
                    (idx₃ : Fin (Boolean.signature.Arity (C.program.lines g₃).op)),
                    (C.program.lines g₃).wires idx₃ = .gate g₁ := by
                  rcases hgate_used g₁ with hout | hex
                  · exact absurd hout hg₁_not_out
                  · exact hex
                rcases hg₃_ex with ⟨g₃, idx₃, hidx₃⟩
                have hg₁_lt_g₃ : g₁.val < g₃.val :=
                  program_lines_gate_lt C.program g₃ idx₃ g₁ hidx₃
                -- Helper: once we know `S.env w = .inl isOr` for `w ∈ {w₁, w₂}`, `g₁` and `g₃` die!
                have hkill_g₁_g₃ : ∀ (var : Fin (m + 2)) (b : Bool)
                    (idx_arg : Fin (Boolean.signature.Arity (C.program.lines g₁).op)),
                    (simplifyProgram (restrictInMap var b) C.program).env
                      ((C.program.lines g₁).wires idx_arg) = .inl isOr →
                    g₁ ∈ (simplifyProgram (restrictInMap var b) C.program).eliminated ∧
                    g₃ ∈ (simplifyProgram (restrictInMap var b) C.program).eliminated := by
                  intro var b idx_arg harg_const
                  cases isOr
                  · have h1 := simplifyProgram_and_false (restrictInMap var b) C.program g₁
                      (by rw [hline₁]; rfl) ⟨idx_arg, harg_const⟩
                    have h3 := simplifyProgram_elim_of_const_arg (restrictInMap var b) C.program
                      g₃ idx₃ false (by rw [hidx₃]; exact h1.2)
                    exact ⟨h1.1, h3⟩
                  · have h1 := simplifyProgram_or_true (restrictInMap var b) C.program g₁
                      (by rw [hline₁]; rfl) ⟨idx_arg, harg_const⟩
                    have h3 := simplifyProgram_elim_of_const_arg (restrictInMap var b) C.program
                      g₃ idx₃ true (by rw [hidx₃]; exact h1.2)
                    exact ⟨h1.1, h3⟩
                -- NOW SPLIT ON THE 3 CASES!
                rcases hp₁_str with ⟨rfl, hw₁_in⟩ | ⟨rfl, v₁, hw₁_g, hv₁_not, idxv₁, hidxv₁⟩
                · -- `w₁ = .input i`. Check `w₂`!
                  rcases hp₂_str with ⟨rfl, hw₂_in⟩ | ⟨rfl, v₂, hw₂_g, hv₂_not, idxv₂, hidxv₂⟩
                  · -- CASE 3: `w₁ = .input i` and `w₂ = .input j` (`i ≠ j`)!
                    -- First prove `∃ g₂ ≠ g₁` reading `.input i`!
                    have hg₂_ex : ∃ (g₂ : Fin C.size)
                        (idx₂ : Fin (Boolean.signature.Arity (C.program.lines g₂).op)),
                        g₂ ≠ g₁ ∧ (C.program.lines g₂).wires idx₂ = .input i := by
                      by_contra hno_g₂
                      push Not at hno_g₂
                      have hout_ne_i : C.outputs 0 ≠ .input i := by
                        intro hout
                        let x₀ : Fin (m + 2) → Bool := fun _ => false
                        let x₁ : Fin (m + 2) → Bool := fun k => if k = j then !(x₀ j) else x₀ k
                        have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                          simp only [evalBool, Circuit.eval, Function.comp_apply, hout,
                            Program.trace, Wire.elim_input, x₁, hij, ↓reduceIte]
                        rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ j] at hsame
                        cases neg <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                      -- Fix `x j = isOr` (annihilates `g₁`!), and flip `x i`!
                      let x₀ : Fin (m + 2) → Bool := fun k => if k = j then isOr else false
                      let x₁ : Fin (m + 2) → Bool := fun k => if k = i then !(x₀ i) else x₀ k
                      have hxj0 : x₀ j = isOr := by simp [x₀]
                      have hxj1 : x₁ j = isOr := by simp [x₁, hij.symm, hxj0]
                      have hall_same : ∀ k (hk : k < C.size),
                          C.program.eval Boolean.interpretation x₁ ⟨k, hk⟩ =
                            C.program.eval Boolean.interpretation x₀ ⟨k, hk⟩ := by
                        intro k
                        induction k using Nat.strong_induction_on with
                        | ind k ihk =>
                            intro hk
                            let u : Fin C.size := ⟨k, hk⟩
                            change C.program.eval Boolean.interpretation x₁ u =
                              C.program.eval Boolean.interpretation x₀ u
                            by_cases hug₁ : u = g₁
                            · rw [hug₁, hg₁_eval x₁, hg₁_eval x₀, hw₂_in]
                              simp only [Program.trace_input, hxj1, hxj0]
                              cases isOr <;> simp
                            · rw [← Program.lines_eval, ← Program.lines_eval]
                              unfold Line.eval
                              congr 1
                              funext idx
                              simp only [Function.comp_apply]
                              cases hwi : (C.program.lines u).wires idx with
                              | input a =>
                                  have hai : a ≠ i := by
                                    intro hEq; subst hEq
                                    exact hno_g₂ u idx hug₁ hwi
                                  simp only [Wire.elim_input, x₁, hai, ↓reduceIte]
                              | gate v =>
                                  have hvlt : v.val < k :=
                                    program_lines_gate_lt C.program u idx v hwi
                                  simp only [Wire.elim_gate]
                                  exact ihk v.val hvlt v.isLt
                      have hsame : evalBool C x₁ 0 = evalBool C x₀ 0 := by
                        simp only [evalBool, Circuit.eval, Function.comp_apply]
                        cases hout : C.outputs 0 with
                        | input a =>
                            have hai : a ≠ i := by
                              intro hEq; subst hEq; exact hout_ne_i hout
                            simp only [Program.trace_input, x₁, hai, ↓reduceIte]
                        | gate u =>
                            simp only [Program.trace_gateWire, Program.gateFunction_apply]
                            exact hall_same u.val u.isLt
                      rw [hcomp x₁, hcomp x₀, parityFn_flip_bit x₀ i] at hsame
                      cases neg <;> cases parityFn (m + 2) x₀ <;> simp at hsame
                    rcases hg₂_ex with ⟨g₂, idx₂, hg₂_ne_g₁, hidx₂⟩
                    -- Prove `g₂ ≠ g₃` by Boolean absorption / idempotence + minimality!
                    have hg₂_ne_g₃ : g₂ ≠ g₃ := by
                      intro hEq
                      subst hEq
                      -- Now `g₂` reads BOTH `.input i` (at `idx₂`) AND `.gate g₁` (at `idx₃`)!
                      rcases hline₂ : C.program.lines g₂ with ⟨op₂, wires₂⟩
                      obtain ⟨a₂, ha₂⟩ := line_has_wire_transport hline₂ ⟨idx₂, hidx₂⟩
                      obtain ⟨a₃, ha₃⟩ := line_has_wire_transport hline₂ ⟨idx₃, hidx₃⟩
                      cases op₂ with
                      | const _ => exact Fin.elim0 a₂
                      | not =>
                          have h1 : a₂ = a₃ := Subsingleton.elim a₂ a₃
                          rw [h1, ha₃] at ha₂
                          cases ha₂
                      | and =>
                          have hne_idx : a₂ ≠ a₃ := by
                            intro h1; rw [h1, ha₃] at ha₂; cases ha₂
                          have hpair : (wires₂ 0 = .input i ∧ wires₂ 1 = .gate g₁) ∨
                              (wires₂ 0 = .gate g₁ ∧ wires₂ 1 = .input i) := by
                            rcases a₂ with ⟨v2, hv2⟩
                            rcases a₃ with ⟨v3, hv3⟩
                            change v2 < 2 at hv2; change v3 < 2 at hv3
                            have hne' : v2 ≠ v3 := fun h => hne_idx (Fin.ext h)
                            have hcases : (v2 = 0 ∧ v3 = 1) ∨ (v2 = 1 ∧ v3 = 0) := by omega
                            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                            · exact Or.inl ⟨ha₂, ha₃⟩
                            · exact Or.inr ⟨ha₃, ha₂⟩
                          have hg₂_eval : ∀ x, C.program.eval Boolean.interpretation x g₂ =
                              (x i && C.program.eval Boolean.interpretation x g₁) := by
                            intro x
                            rw [← Program.lines_eval, hline₂]
                            simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
                            rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
                            · rw [h0, h1]; rfl
                            · rw [h0, h1]; simp [Bool.and_comm]
                          cases isOr
                          · -- `g₁ = x_i && x_j`, `g₂ = x_i && (x_i && x_j) = g₁`!
                            apply hno_equiv_earlier g₂ (.gate g₁) hg₁_lt_g₃
                            intro x
                            change C.program.eval Boolean.interpretation x g₁ =
                              C.program.eval Boolean.interpretation x g₂
                            rw [hg₂_eval x, hg₁_eval x, hw₁_in, hw₂_in]
                            simp only [Program.trace_input]
                            cases x i <;> cases x j <;> rfl
                          · -- `g₁ = x_i || x_j`, `g₂ = x_i && (x_i || x_j) = x_i`!
                            apply hno_equiv_earlier g₂ (.input i) trivial
                            intro x
                            change x i = C.program.eval Boolean.interpretation x g₂
                            rw [hg₂_eval x, hg₁_eval x, hw₁_in, hw₂_in]
                            simp only [Program.trace_input]
                            cases x i <;> cases x j <;> rfl
                      | or =>
                          have hne_idx : a₂ ≠ a₃ := by
                            intro h1; rw [h1, ha₃] at ha₂; cases ha₂
                          have hpair : (wires₂ 0 = .input i ∧ wires₂ 1 = .gate g₁) ∨
                              (wires₂ 0 = .gate g₁ ∧ wires₂ 1 = .input i) := by
                            rcases a₂ with ⟨v2, hv2⟩
                            rcases a₃ with ⟨v3, hv3⟩
                            change v2 < 2 at hv2; change v3 < 2 at hv3
                            have hne' : v2 ≠ v3 := fun h => hne_idx (Fin.ext h)
                            have hcases : (v2 = 0 ∧ v3 = 1) ∨ (v2 = 1 ∧ v3 = 0) := by omega
                            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                            · exact Or.inl ⟨ha₂, ha₃⟩
                            · exact Or.inr ⟨ha₃, ha₂⟩
                          have hg₂_eval : ∀ x, C.program.eval Boolean.interpretation x g₂ =
                              (x i || C.program.eval Boolean.interpretation x g₁) := by
                            intro x
                            rw [← Program.lines_eval, hline₂]
                            simp only [Line.eval, Boolean.interpretation, Function.comp_apply]
                            rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
                            · rw [h0, h1]; rfl
                            · rw [h0, h1]; simp [Bool.or_comm]
                          cases isOr
                          · -- `g₁ = x_i && x_j`, `g₂ = x_i || (x_i && x_j) = x_i`!
                            apply hno_equiv_earlier g₂ (.input i) trivial
                            intro x
                            change x i = C.program.eval Boolean.interpretation x g₂
                            rw [hg₂_eval x, hg₁_eval x, hw₁_in, hw₂_in]
                            simp only [Program.trace_input]
                            cases x i <;> cases x j <;> rfl
                          · -- `g₁ = x_i || x_j`, `g₂ = x_i || (x_i || x_j) = g₁`!
                            apply hno_equiv_earlier g₂ (.gate g₁) hg₁_lt_g₃
                            intro x
                            change C.program.eval Boolean.interpretation x g₁ =
                              C.program.eval Boolean.interpretation x g₂
                            rw [hg₂_eval x, hg₁_eval x, hw₁_in, hw₂_in]
                            simp only [Program.trace_input]
                            cases x i <;> cases x j <;> rfl
                    -- Restrict `x_i := isOr`! Eliminates `{g₁, g₂, g₃}` (3 distinct gates)!
                    apply hwin_of_elim3 i isOr
                    set S := simplifyProgram (restrictInMap i isOr) C.program
                    have hi_const : S.env (.input i) = .inl isOr := by
                      rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                    have harg₁ : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₁).op),
                        S.env ((C.program.lines g₁).wires idx) = .inl isOr := by
                      rw [hline₁]
                      exact ⟨idx0, by change S.env w₁ = .inl isOr; rw [hw₁_in]; exact hi_const⟩
                    rcases harg₁ with ⟨idx_a, hidx_a⟩
                    obtain ⟨hg₁_elim, hg₃_elim⟩ := hkill_g₁_g₃ i isOr idx_a hidx_a
                    have hg₂_elim : g₂ ∈ S.eliminated :=
                      simplifyProgram_elim_of_const_arg (restrictInMap i isOr) C.program g₂ idx₂
                        isOr (by rw [hidx₂]; exact hi_const)
                    have hsub : ({g₁, g₂, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact hg₁_elim
                      · exact hg₂_elim
                      · exact hg₃_elim
                    have hg₁_ne_g₃ : g₁ ≠ g₃ := fun hEq => by
                      rw [hEq] at hg₁_lt_g₃; exact Nat.lt_irrefl _ hg₁_lt_g₃
                    have hcard3 : ({g₁, g₂, g₃} : Finset (Fin C.size)).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair hg₂_ne_g₃]
                      simp [hg₂_ne_g₁.symm, hg₁_ne_g₃]
                    rw [← hcard3]
                    exact Finset.card_le_card hsub
                  · -- CASE 2: `w₂ = .gate v₂` with `v₂ = NOT(.input j)`!
                    -- Restrict `x_j := !isOr`! Eliminates `{v₂, g₁, g₃}` (with `v₂ < g₁ < g₃`)!
                    apply hwin_of_elim3 j (!isOr)
                    set S := simplifyProgram (restrictInMap j (!isOr)) C.program
                    have hj_const : S.env (.input j) = .inl (!isOr) := by
                      rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                    have hv₂_res := simplifyProgram_not_const (restrictInMap j (!isOr)) C.program
                      v₂ (!isOr) hv₂_not ⟨idxv₂, by rw [hidxv₂]; exact hj_const⟩
                    have hv₂_elim : v₂ ∈ S.eliminated := hv₂_res.1
                    have hv₂_const : S.env (.gate v₂) = .inl isOr := by
                      simpa using hv₂_res.2
                    have harg₂ : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₁).op),
                        S.env ((C.program.lines g₁).wires idx) = .inl isOr := by
                      rw [hline₁]
                      exact ⟨idx1, by change S.env w₂ = .inl isOr; rw [hw₂_g]; exact hv₂_const⟩
                    rcases harg₂ with ⟨idx_a, hidx_a⟩
                    obtain ⟨hg₁_elim, hg₃_elim⟩ := hkill_g₁_g₃ j (!isOr) idx_a hidx_a
                    have hv₂_lt_g₁ : v₂.val < g₁.val := by
                      rw [hw₂_g] at hw₂_lt; exact hw₂_lt
                    have hv₂_ne_g₁ : v₂ ≠ g₁ := fun h => by
                      rw [h] at hv₂_lt_g₁; exact Nat.lt_irrefl _ hv₂_lt_g₁
                    have hv₂_ne_g₃ : v₂ ≠ g₃ := fun h => by
                      rw [h] at hv₂_lt_g₁; omega
                    have hg₁_ne_g₃ : g₁ ≠ g₃ := fun h => by
                      rw [h] at hg₁_lt_g₃; exact Nat.lt_irrefl _ hg₁_lt_g₃
                    have hsub : ({v₂, g₁, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact hv₂_elim
                      · exact hg₁_elim
                      · exact hg₃_elim
                    have hcard3 : ({v₂, g₁, g₃} : Finset (Fin C.size)).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair hg₁_ne_g₃]
                      simp [hv₂_ne_g₁, hv₂_ne_g₃]
                    rw [← hcard3]
                    exact Finset.card_le_card hsub
                · -- CASE 1: `w₁ = .gate v₁` with `v₁ = NOT(.input i)`!
                  -- Restrict `x_i := !isOr`! Eliminates `{v₁, g₁, g₃}` (with `v₁ < g₁ < g₃`)!
                  apply hwin_of_elim3 i (!isOr)
                  set S := simplifyProgram (restrictInMap i (!isOr)) C.program
                  have hi_const : S.env (.input i) = .inl (!isOr) := by
                    rw [simplifyProgram_env_input, restrictInMap_self]; rfl
                  have hv₁_res := simplifyProgram_not_const (restrictInMap i (!isOr)) C.program
                    v₁ (!isOr) hv₁_not ⟨idxv₁, by rw [hidxv₁]; exact hi_const⟩
                  have hv₁_elim : v₁ ∈ S.eliminated := hv₁_res.1
                  have hv₁_const : S.env (.gate v₁) = .inl isOr := by
                    simpa using hv₁_res.2
                  have harg₁ : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines g₁).op),
                      S.env ((C.program.lines g₁).wires idx) = .inl isOr := by
                    rw [hline₁]
                    exact ⟨idx0, by change S.env w₁ = .inl isOr; rw [hw₁_g]; exact hv₁_const⟩
                  rcases harg₁ with ⟨idx_a, hidx_a⟩
                  obtain ⟨hg₁_elim, hg₃_elim⟩ := hkill_g₁_g₃ i (!isOr) idx_a hidx_a
                  have hv₁_lt_g₁ : v₁.val < g₁.val := by
                    rw [hw₁_g] at hw₁_lt; exact hw₁_lt
                  have hv₁_ne_g₁ : v₁ ≠ g₁ := fun h => by
                    rw [h] at hv₁_lt_g₁; exact Nat.lt_irrefl _ hv₁_lt_g₁
                  have hv₁_ne_g₃ : v₁ ≠ g₃ := fun h => by
                    rw [h] at hv₁_lt_g₁; omega
                  have hg₁_ne_g₃ : g₁ ≠ g₃ := fun h => by
                    rw [h] at hg₁_lt_g₃; exact Nat.lt_irrefl _ hg₁_lt_g₃
                  have hsub : ({v₁, g₁, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro u hu
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl
                    · exact hv₁_elim
                    · exact hg₁_elim
                    · exact hg₃_elim
                  have hcard3 : ({v₁, g₁, g₃} : Finset (Fin C.size)).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair hg₁_ne_g₃]
                    simp [hv₁_ne_g₁, hv₁_ne_g₃]
                  rw [← hcard3]
                  exact Finset.card_le_card hsub
              rcases hg₁_bin with hand | hor
              · exact hbin_step false hand
              · exact hbin_step true hor

/-- **Headline Unconditional De Morgan Gate-Elimination Lower Bound for `Parity n`:**
Every `Cslib` De Morgan fan-in-2 Boolean circuit `C : BoolCircuit n 1` computing `Parity n`
(arbitrary depth!) has at least **`3 * (n - 1)`** gates. -/
theorem parity_demorgan_size_ge {n : ℕ} (C : BoolCircuit n 1)
    (hcomp : ∀ x : Fin n → Bool, evalBool C x 0 = AC0Floor.parityFn n x) :
    3 * (n - 1) ≤ C.size :=
  parity_xor_demorgan_size_ge n C false (by simpa using hcomp)

/-! ## 4. Unconditional Multi-Point `secp256k1` De Morgan Gate Lower Bound -/

/-- Unconditional De Morgan gate lower bound (`3 * (m - 1) ≤ C.size`) for `m`-point
`{0, G}` iterated addition + discrete-log parity readout on Bitcoin's `secp256k1`. -/
theorem secp256k1_iterAdd_bitToSecp_demorgan_size_ge {m : ℕ}
    (hm : m < Secp256k1.n) (C : BoolCircuit m 1)
    (hcomp : ∀ x : Fin m → Bool,
      evalBool C x 0 = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    3 * (m - 1) ≤ C.size := by
  refine parity_demorgan_size_ge C ?_
  intro x
  rw [hcomp x, secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]

private theorem eval_compressedBitSub_local {m : ℕ} (x : Fin m → Bool) :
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

/-- **Unconditional Multi-Point Compressed `secp256k1` De Morgan Gate Lower Bound**
*(multi-point summation + parity-readout bound, arbitrary depth; NOT single-point ECDLP)*:
Every `Cslib` De Morgan `BoolCircuit (m * 257) 1` taking `m` compressed 257-bit `secp256k1` points
(`m < Secp256k1.n`) and computing `dlog_G (P₁ + ... + P_m) % 2` has **`3 * (m - 1) ≤ C.size`**. -/
theorem secp256k1_iterAdd_demorgan_size_ge {m : ℕ}
    (hm : m < Secp256k1.n) (C : BoolCircuit (m * 257) 1)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalBool C (encodeCompressedSecpTuple Ps) 0 =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    3 * (m - 1) ≤ C.size := by
  by_cases hm2 : m ≤ 1
  · omega
  have hm1 : 1 ≤ m := by omega
  let C' : BoolCircuit m 1 := boolCircuit_substInput C (compressedBitSub m)
  have hcomp' : ∀ x : Fin m → Bool,
      evalBool C' x 0 =
        decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
    intro x
    change evalBool (boolCircuit_substInput C (compressedBitSub m)) x 0 = _
    rw [eval_boolCircuit_substInput, eval_compressedBitSub_local, hcomp]
  have hno_neg : ∀ j : Fin (m * 257), ∀ i : Fin m, compressedBitSub m j ≠ .neg i := by
    intro j i
    unfold compressedBitSub
    split_ifs <;> simp
  have hnc : ∃ x₁ x₂ : Fin m → Bool,
      evalBool C (fun j => (compressedBitSub m j).eval x₁) 0 ≠
      evalBool C (fun j => (compressedBitSub m j).eval x₂) 0 := by
    obtain ⟨x₁, x₂, hne⟩ := parity_xor_nonconst hm1 false
    refine ⟨x₁, x₂, ?_⟩
    have hpar : ∀ x : Fin m → Bool,
        evalBool C (fun j => (compressedBitSub m j).eval x) 0 = parityFn m x := by
      intro x
      rw [eval_compressedBitSub_local, hcomp, secpIterAdd_bitToSecp]
      have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
        lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
      rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two]
    rw [hpar x₁, hpar x₂]
    simpa using hne
  have hle : C'.size ≤ C.size := size_boolCircuit_substInput_le_of_no_neg C (compressedBitSub m) hno_neg hnc
  exact le_trans (secp256k1_iterAdd_bitToSecp_demorgan_size_ge hm C' hcomp') hle

/-! ## 5. Tightened Unconditional Concrete `secp256k1` `BoolCircuit 513 256` Bounds -/

/-! ### 5a. Fan-in-2 Cone Support–Depth Bound -/

/-- In any De Morgan (`Boolean.signature`) `Program`, every wire `w` of depth `d` depends on at
most `2^d` input bits. -/
theorem program_wireSupport_card_le_pow_depth {m s : ℕ} (P : Program Boolean.signature m s)
    (w : Wire m s) :
    (P.wireSupport w).card ≤ 2 ^ (P.wireDepths w) := by
  induction P with
  | empty =>
      cases w with
      | input a => simp
      | gate u => exact Fin.elim0 u
  | @gate g P line ih =>
      cases w with
      | input a => simp
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              rw [Program.wireSupport_gate_last, Program.wireDepths_gateWire,
                Program.depths_gate_last]
              have hpos : 0 < line.depth P.wireDepths := Line.depth_pos line P.wireDepths
              set d := line.depth P.wireDepths - 1 with hd_def
              have hdeq : line.depth P.wireDepths = d + 1 := by omega
              have hargs_le : ∀ idx : Fin (Boolean.signature.Arity line.op),
                  P.wireDepths (line.wires idx) ≤ d :=
                (Line.depth_le_add_one_iff line P.wireDepths (d := d)).mp (by omega)
              have hcard_bi : (line.inputSupport P.wireSupport).card ≤
                  ∑ idx : Fin (Boolean.signature.Arity line.op),
                    (P.wireSupport (line.wires idx)).card := by
                unfold Line.inputSupport
                exact Finset.card_biUnion_le
              have hsum_le :
                  (∑ idx : Fin (Boolean.signature.Arity line.op),
                    (P.wireSupport (line.wires idx)).card) ≤
                  ∑ _idx : Fin (Boolean.signature.Arity line.op), 2 ^ d := by
                refine Finset.sum_le_sum fun idx _ => ?_
                exact le_trans (ih (line.wires idx))
                  (Nat.pow_le_pow_right (by decide) (hargs_le idx))
              have hconst : (∑ _idx : Fin (Boolean.signature.Arity line.op), 2 ^ d) =
                  Boolean.signature.Arity line.op * 2 ^ d := by
                simp
              have har : Boolean.signature.Arity line.op ≤ 2 := by
                cases line.op <;> simp
              calc (line.inputSupport P.wireSupport).card
                  ≤ Boolean.signature.Arity line.op * 2 ^ d := by
                    calc _ ≤ _ := hcard_bi
                      _ ≤ _ := hsum_le
                      _ = _ := hconst
                _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_right _ har
                _ = 2 ^ (d + 1) := by rw [pow_succ']
                _ = 2 ^ (line.depth P.wireDepths) := by rw [← hdeq]
          | cast u' =>
              change ((P.gate line).wireSupport (Wire.gate u').castSucc).card ≤
                2 ^ ((P.gate line).wireDepths (Wire.gate u').castSucc)
              rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
              exact ih (Wire.gate u')

/-- Fan-in-2 cone bound for every `Cslib` `BoolCircuit m k` and every output wire `j : Fin k`:
`(C.program.wireSupport (C.outputs j)).card ≤ 2 ^ (C.outputDepths j)`. -/
theorem boolCircuit_wireSupport_card_le_pow_depth {m k : ℕ} (C : BoolCircuit m k) (j : Fin k) :
    (C.program.wireSupport (C.outputs j)).card ≤ 2 ^ (C.outputDepths j) :=
  program_wireSupport_card_le_pow_depth C.program (C.outputs j)

/-- Unconditional summed fan-in-2 cone bound for any `BoolCircuit m k`:
`C.inputSupport.card ≤ ∑ j : Fin k, 2 ^ (C.outputDepths j)`. -/
theorem boolCircuit_inputSupport_card_le_sum_pow_outputDepths {m k : ℕ} (C : BoolCircuit m k) :
    C.inputSupport.card ≤ ∑ j : Fin k, 2 ^ (C.outputDepths j) := by
  calc C.inputSupport.card
      ≤ ∑ j : Fin k, (C.program.wireSupport (C.outputs j)).card := by
        unfold Circuit.inputSupport
        exact Finset.card_biUnion_le
    _ ≤ ∑ j : Fin k, 2 ^ (C.outputDepths j) :=
        Finset.sum_le_sum fun j _ => boolCircuit_wireSupport_card_le_pow_depth C j

/-- Unconditional cone-depth bound on exact `secp256k1` `BoolCircuit 513 256` solvers:
every output bit's cone satisfies `card ≤ 2 ^ (outputDepths j)`, and the summed cones satisfy
`256 ≤ ∑ j : Fin 256, 2 ^ (C.outputDepths j)`. -/
theorem secp256k1_exact_cone_depth_bound (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    (∀ j : Fin 256, (C.program.wireSupport (C.outputs j)).card ≤ 2 ^ (C.outputDepths j)) ∧
    256 ≤ ∑ j : Fin 256, 2 ^ (C.outputDepths j) :=
  ⟨fun j => boolCircuit_wireSupport_card_le_pow_depth C j,
    le_trans (secp256k1_exact_inputSupport_ge_256 C hC)
      (boolCircuit_inputSupport_card_le_sum_pow_outputDepths C)⟩

/-- Unconditional cone-depth bound on `50%`-accurate `secp256k1` `BoolCircuit 513 256` solvers:
`255 ≤ ∑ j : Fin 256, 2 ^ (C.outputDepths j)`. -/
theorem secp256k1_half_cone_depth_bound (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2) :
    255 ≤ ∑ j : Fin 256, 2 ^ (C.outputDepths j) :=
  le_trans (secp256k1_inputSupport_ge_255 C hC)
    (boolCircuit_inputSupport_card_le_sum_pow_outputDepths C)

/-! ### 5b. Exact `secp256k1` Output Gates Form an Independent Set & Never Take `NOT(coord)` Children -/

private theorem testBit_add_two_pow_of_false (d : ℕ) :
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
      have hx' : (x / 2).testBit d' = false := by
        rwa [Nat.testBit_succ] at hx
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

private theorem testBit_pow_sum_three {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b₁ b₂ : Bool) :
    let k := (if b₁ then 2 ^ a else 0) + (if b₂ then 2 ^ b else 0) + 2 ^ c
    k.testBit a = b₁ ∧ k.testBit b = b₂ := by
  intro k
  have ht1 : ∀ j, (if b₁ then 2 ^ a else 0).testBit j = (b₁ && decide (j = a)) := by
    intro j
    cases b₁
    · simp
    · simp only [↓reduceIte, Bool.true_and, Nat.testBit_two_pow]
      by_cases h : j = a
      · subst h; simp
      · have h' : a ≠ j := Ne.symm h
        simp [h, h']
  have ht12 : ∀ j, ((if b₁ then 2 ^ a else 0) + (if b₂ then 2 ^ b else 0)).testBit j =
      if j = b then b₂ else (if b₁ then 2 ^ a else 0).testBit j := by
    intro j
    cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases hjb : j = b
      · rw [hjb]
        simp only [↓reduceIte, ht1 b]
        have hba : b ≠ a := Ne.symm hab
        simp [hba]
      · simp [hjb]
    · simp only [↓reduceIte]
      have hbf : (if b₁ then 2 ^ a else 0).testBit b = false := by
        rw [ht1 b]
        have hba : b ≠ a := Ne.symm hab
        simp [hba]
      rw [testBit_add_two_pow_of_false b _ j hbf]
  have hcf : ((if b₁ then 2 ^ a else 0) + (if b₂ then 2 ^ b else 0)).testBit c = false := by
    rw [ht12 c]
    have hcb : c ≠ b := Ne.symm hbc
    have hca : c ≠ a := Ne.symm hac
    simp [hcb, ht1 c, hca]
  constructor
  · dsimp only [k]
    rw [testBit_add_two_pow_of_false c _ a hcf]
    simp [hac, ht12 a, hab, ht1 a]
  · dsimp only [k]
    rw [testBit_add_two_pow_of_false c _ b hcf]
    simp [hbc, ht12 b]

/-- For any two distinct output bit positions `j₁ ≠ j₂ : Fin 256` and any target Boolean pair
`(b₁, b₂)`, there exists a scalar `k` in `[2^256 - n, n)` with `k.testBit j₁ = b₁` and
`k.testBit j₂ = b₂`. -/
private theorem exists_scalar_pair_bits (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ k : ℕ, 2 ^ 256 - n ≤ k ∧ k < n ∧ k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ := by
  have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  -- Pick a sentinel bit `c ∈ {129, 130, 131}` disjoint from `{j₁.val, j₂.val}` so `2^129 ≤ k < n`.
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
      · have h2 : j₂.val ≤ 254 := by omega
        have hp2 : 2 ^ j₂.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) h2
        rw [h1]; omega
      · by_cases h2 : j₂.val = 255
        · have h1' : j₁.val ≤ 254 := by omega
          have hp1 : 2 ^ j₁.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) h1'
          rw [h2]; omega
        · have hp1 : 2 ^ j₁.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
          have hp2 : 2 ^ j₂.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
          have h254 : 2 ^ 254 ≤ 2 ^ 255 := by decide
          omega
    have h1_le : (if b₁ then 2 ^ j₁.val else 0) ≤ 2 ^ j₁.val := by cases b₁ <;> simp
    have h2_le : (if b₂ then 2 ^ j₂.val else 0) ≤ 2 ^ j₂.val := by cases b₂ <;> simp
    have hc_le : 2 ^ c ≤ 2 ^ 131 := Nat.pow_le_pow_right (by decide) hc_hi
    have hn_gt : 2 ^ 255 + 2 ^ 254 + 2 ^ 131 < n := by decide
    dsimp only [k]
    omega
  · exact testBit_pow_sum_three hne_val hj1c hj2c b₁ b₂

/-- **Output-Gate Independence on `secp256k1`:**
In every exact De Morgan `BoolCircuit 513 256` solving `secp256k1` ECDLP, the 256 output gates form
an **independent set** in the circuit DAG: no output gate `u₁` (`C.outputs j₁ = .gate u₁`) can feed
directly as an argument wire into any other output gate `u₂` (`C.outputs j₂ = .gate u₂`). -/
theorem secp256k1_exact_outputs_independent_set (C : BoolCircuit 513 256) (hC : SolvesSecpExact C)
    (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂)
    (u₁ u₂ : Fin C.size) (hu₁ : C.outputs j₁ = Wire.gate u₁) (hu₂ : C.outputs j₂ = Wire.gate u₂)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u₂).op)) :
    (C.program.lines u₂).wires idx ≠ Wire.gate u₁ := by
  have heval_gate : ∀ (j : Fin 256) (u : Fin C.size), C.outputs j = Wire.gate u →
      ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
        C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) u =
          k.testBit j.val := by
    intro j u hu k hlo hhi
    have h := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
    simpa [evalBool, Circuit.eval, hu, Program.trace, Wire.elim_gate, encodeNat] using h
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines u₂ →
      ∀ (idx : Fin (Boolean.signature.Arity line.op)),
        line.wires idx ≠ Wire.gate u₁ from h (C.program.lines u₂) rfl idx
  rintro ⟨op, wires⟩ hline idx hwire
  dsimp only at hwire
  cases op with
  | const _ => exact Fin.elim0 idx
  | not =>
      have hidx0 : idx = 0 := Subsingleton.elim idx 0
      subst hidx0
      obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits j₁ j₂ hne true true
      have hv1 := heval_gate j₁ u₁ hu₁ k hlo hhi
      have hv2 := heval_gate j₂ u₂ hu₂ k hlo hhi
      rw [← Program.lines_eval, ← hline] at hv2
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwire, Wire.elim_gate,
        hv1, hb1, Bool.not_true, hb2] at hv2
      exact Bool.noConfusion hv2
  | and =>
      obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits j₁ j₂ hne false true
      have hv1 := heval_gate j₁ u₁ hu₁ k hlo hhi
      have hv2 := heval_gate j₂ u₂ hu₂ k hlo hhi
      rw [← Program.lines_eval, ← hline] at hv2
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hb2] at hv2
      have hidx : idx = 0 ∨ idx = 1 := by
        rcases idx with ⟨v, hv⟩; change v < 2 at hv
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hidx with rfl | rfl
      · rw [hwire, Wire.elim_gate, hv1, hb1, Bool.false_and] at hv2
        exact Bool.noConfusion hv2
      · rw [hwire, Wire.elim_gate, hv1, hb1, Bool.and_false] at hv2
        exact Bool.noConfusion hv2
  | or =>
      obtain ⟨k, hlo, hhi, hb1, hb2⟩ := exists_scalar_pair_bits j₁ j₂ hne true false
      have hv1 := heval_gate j₁ u₁ hu₁ k hlo hhi
      have hv2 := heval_gate j₂ u₂ hu₂ k hlo hhi
      rw [← Program.lines_eval, ← hline] at hv2
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hb2] at hv2
      have hidx : idx = 0 ∨ idx = 1 := by
        rcases idx with ⟨v, hv⟩; change v < 2 at hv
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hidx with rfl | rfl
      · rw [hwire, Wire.elim_gate, hv1, hb1, Bool.true_or] at hv2
        exact Bool.noConfusion hv2
      · rw [hwire, Wire.elim_gate, hv1, hb1, Bool.or_true] at hv2
        exact Bool.noConfusion hv2

/-- **No `NOT(coord_bit)` Direct Child of Any Output Gate on `secp256k1`:**
In any exact `secp256k1` circuit `C`, no output gate `u` (`C.outputs j = .gate u`) can read a
gate `v` computing `NOT(Wire.input a)` for any coordinate bit `a : Fin 513` (`1 ≤ a.val`). -/
theorem secp256k1_exact_no_not_coord_child (C : BoolCircuit 513 256) (hC : SolvesSecpExact C)
    (j : Fin 256) (u v : Fin C.size) (hu : C.outputs j = Wire.gate u)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u).op))
    (huv : (C.program.lines u).wires idx = Wire.gate v)
    (a : Fin 513) (ha : 1 ≤ a.val) :
    C.program.lines v ≠ ⟨Boolean.Op.not, fun _ => Wire.input a⟩ := by
  intro hv_not
  have hv_eval : ∀ x : ZMod n,
      C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen)) v =
        !(encodeSecpPoint (x • gen) a) := by
    intro x
    rw [← Program.lines_eval, hv_not]
    simp [Line.eval, Boolean.interpretation]
  have hu_eval : ∀ x : ZMod n,
      (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x
    rw [Program.lines_eval]
    simp [evalBool, Circuit.eval, hu, Program.trace, Wire.elim_gate]
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines u →
      ∀ (idx : Fin (Boolean.signature.Arity line.op)),
        line.wires idx ≠ Wire.gate v from h (C.program.lines u) rfl idx huv
  rintro ⟨op, wires⟩ hline idx' hwire
  dsimp only at hwire
  cases op with
  | const _ => exact Fin.elim0 idx'
  | not =>
      have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
      subst hidx0
      obtain ⟨x, hout, hin⟩ := exact_output_coord_all_four_patterns hC j a ha true false
      have hev := hu_eval x
      rw [← hline] at hev
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwire, Wire.elim_gate,
        hv_eval x, hin, Bool.not_false, Bool.not_true, hout] at hev
      exact Bool.noConfusion hev
  | and =>
      obtain ⟨x, hout, hin⟩ := exact_output_coord_all_four_patterns hC j a ha true true
      have hev := hu_eval x
      rw [← hline] at hev
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at hev
      have hidx : idx' = 0 ∨ idx' = 1 := by
        rcases idx' with ⟨v', hv'⟩; change v' < 2 at hv'
        have : v' = 0 ∨ v' = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hidx with rfl | rfl
      · rw [hwire, Wire.elim_gate, hv_eval x, hin, Bool.not_true, Bool.false_and] at hev
        exact Bool.noConfusion hev
      · rw [hwire, Wire.elim_gate, hv_eval x, hin, Bool.not_true, Bool.and_false] at hev
        exact Bool.noConfusion hev
  | or =>
      obtain ⟨x, hout, hin⟩ := exact_output_coord_all_four_patterns hC j a ha false false
      have hev := hu_eval x
      rw [← hline] at hev
      simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at hev
      have hidx : idx' = 0 ∨ idx' = 1 := by
        rcases idx' with ⟨v', hv'⟩; change v' < 2 at hv'
        have : v' = 0 ∨ v' = 1 := by omega
        rcases this with rfl | rfl <;> [left; right] <;> rfl
      rcases hidx with rfl | rfl
      · rw [hwire, Wire.elim_gate, hv_eval x, hin, Bool.not_false, Bool.true_or] at hev
        exact Bool.noConfusion hev
      · rw [hwire, Wire.elim_gate, hv_eval x, hin, Bool.not_false, Bool.or_true] at hev
        exact Bool.noConfusion hev

/-! ### 5c. Refined Exact Gate Floor Accounting for Internal Unary (`NOT`/`const`) Gates -/

private def directInputFinset {m s : ℕ} (line : Line Boolean.signature m s) : Finset (Fin m) :=
  Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
    match line.wires idx with
    | Wire.input a => {a}
    | Wire.gate _ => ∅

private theorem card_directInputFinset_le_arity {m s : ℕ} (line : Line Boolean.signature m s) :
    (directInputFinset line).card ≤ Boolean.signature.Arity line.op := by
  unfold directInputFinset
  calc (Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
        match line.wires idx with
        | Wire.input a => ({a} : Finset (Fin m))
        | Wire.gate _ => ∅).card
      ≤ ∑ idx : Fin (Boolean.signature.Arity line.op),
          (match line.wires idx with
           | Wire.input a => ({a} : Finset (Fin m))
           | Wire.gate _ => ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx : Fin (Boolean.signature.Arity line.op), 1 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        cases line.wires idx <;> simp
    _ = Boolean.signature.Arity line.op := by simp

private theorem mem_wireSupport_gate_exists_direct_input {m s : ℕ}
    (P : Program Boolean.signature m s) (u : Fin s) (a : Fin m)
    (ha : a ∈ P.wireSupport (Wire.gate u)) :
    ∃ (v : Fin s) (idx : Fin (Boolean.signature.Arity (P.lines v).op)),
      (P.lines v).wires idx = Wire.input a := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at ha
          rcases ha with ⟨idx, hidx⟩
          cases hw : line.wires idx with
          | input b =>
              rw [hw, Program.wireSupport_input, Finset.mem_singleton] at hidx
              subst hidx
              refine ⟨Fin.last g, ?_⟩
              rw [Program.lines_gate_last]
              exact ⟨idx, by simp [hw]⟩
          | gate w =>
              rw [hw] at hidx
              obtain ⟨v, idx', hv⟩ := ih w hidx
              refine ⟨v.castSucc, ?_⟩
              rw [Program.lines_gate_castSucc]
              exact ⟨idx', by simp [hv]⟩
      | cast u' =>
          change a ∈ (P.gate line).wireSupport (Wire.gate u').castSucc at ha
          rw [Program.wireSupport_gate_castSucc] at ha
          obtain ⟨v, idx', hv⟩ := ih u' ha
          refine ⟨v.castSucc, ?_⟩
          rw [Program.lines_gate_castSucc]
          exact ⟨idx', by simp [hv]⟩

/-- Internal (non-output) gates of a `BoolCircuit 513 256` whose arity is `≤ 1` (`NOT` or `const`). -/
def internalUnaryGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  Finset.univ.filter fun u =>
    (∀ j : Fin 256, C.outputs j ≠ Wire.gate u) ∧
    Boolean.signature.Arity (C.program.lines u).op ≤ 1

/-- **Refined Exact `secp256k1` Gate-Count Lower Bound with Unary Accounting:**
Every exact `secp256k1` `BoolCircuit 513 256` satisfies
**`767 + (internalUnaryGates C).card ≤ 2 * C.size`**.
In particular, `384 ≤ C.size` unconditionally (matching `CircuitFloor2`), and every internal
unary `NOT`/`const` gate pushes the required total gate count strictly higher (e.g., `512 ≤ C.size`
whenever at least `256` internal unary gates appear). -/
theorem secp256k1_exact_size_ge_384_add_unary (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    767 + (internalUnaryGates C).card ≤ 2 * C.size := by
  have hgate : ∀ j : Fin 256, ∃ u : Fin C.size, C.outputs j = Wire.gate u := by
    intro j
    cases hw : C.outputs j with
    | input k => exact absurd hw (exact_output_ne_input hC j k)
    | gate u => exact ⟨u, rfl⟩
  choose g hg using hgate
  have hginj : Function.Injective g := by
    intro i j hij
    apply exact_outputs_injective hC
    rw [hg i, hg j, hij]
  let O : Finset (Fin C.size) := Finset.univ.image g
  let I : Finset (Fin C.size) := Finset.univ.filter (fun u => u ∉ O)
  have hO_card : O.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hOI_disj : Disjoint O I := by
    rw [Finset.disjoint_left]
    intro u hu hI
    exact (Finset.mem_filter.mp hI).2 hu
  have hOI_union : O ∪ I = Finset.univ := by
    ext u
    simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : u ∈ O <;> simp [h]
  have hsum_card : O.card + I.card = C.size := by
    rw [← Finset.card_union_of_disjoint hOI_disj, hOI_union, Finset.card_univ, Fintype.card_fin]
  have hU_sub : internalUnaryGates C ⊆ I := by
    intro u hu
    rw [internalUnaryGates, Finset.mem_filter] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    intro huO
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    exact hu.2.1 j (hg j)
  let coordSup : Finset (Fin 513) := C.inputSupport.erase ⟨0, by decide⟩
  have hcoord_card : 255 ≤ coordSup.card := by
    have hsup : 256 ≤ C.inputSupport.card := secp256k1_exact_inputSupport_ge_256 C hC
    have herase : C.inputSupport.card - 1 ≤ coordSup.card := Finset.pred_card_le_card_erase
    omega
  have hsub : coordSup ⊆ I.biUnion (fun v => directInputFinset (C.program.lines v)) := by
    intro a ha
    have ha_ne0 : a ≠ ⟨0, by decide⟩ := (Finset.mem_erase.mp ha).1
    have ha_pos : 1 ≤ a.val := by
      have hne : a.val ≠ 0 := fun h0 => ha_ne0 (Fin.ext h0)
      omega
    have ha_sup : a ∈ C.inputSupport := (Finset.mem_erase.mp ha).2
    obtain ⟨j, hj⟩ := Circuit.mem_inputSupport.mp ha_sup
    rw [hg j] at hj
    obtain ⟨v, idx, hv⟩ := mem_wireSupport_gate_exists_direct_input C.program (g j) a hj
    have hv_not_O : v ∉ O := by
      intro hvO
      rcases Finset.mem_image.mp hvO with ⟨j', _, rfl⟩
      exact exact_output_gate_no_coord_input hC j' (g j') (hg j') idx a ha_pos hv
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not_O⟩, ?_⟩
    unfold directInputFinset
    rw [Finset.mem_biUnion]
    exact ⟨idx, Finset.mem_univ idx, by simp [hv]⟩
  have hbound : coordSup.card ≤
      ∑ v ∈ I, (directInputFinset (C.program.lines v)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsplit :
      (∑ v ∈ I, (directInputFinset (C.program.lines v)).card) =
        (∑ v ∈ internalUnaryGates C, (directInputFinset (C.program.lines v)).card) +
        (∑ v ∈ I \ internalUnaryGates C, (directInputFinset (C.program.lines v)).card) := by
    rw [← Finset.sum_sdiff hU_sub, add_comm]
  have hU_sum :
      (∑ v ∈ internalUnaryGates C, (directInputFinset (C.program.lines v)).card) ≤
        (internalUnaryGates C).card := by
    calc _ ≤ ∑ _v ∈ internalUnaryGates C, 1 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have har := (Finset.mem_filter.mp hv).2.2
          exact le_trans (card_directInputFinset_le_arity (C.program.lines v)) har
      _ = (internalUnaryGates C).card := by simp
  have hB_sum :
      (∑ v ∈ I \ internalUnaryGates C, (directInputFinset (C.program.lines v)).card) ≤
        2 * (I \ internalUnaryGates C).card := by
    calc _ ≤ ∑ _v ∈ I \ internalUnaryGates C, 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have har : Boolean.signature.Arity (C.program.lines v).op ≤ 2 := by
            cases (C.program.lines v).op <;> simp
          exact le_trans (card_directInputFinset_le_arity (C.program.lines v)) har
      _ = 2 * (I \ internalUnaryGates C).card := by simp [mul_comm]
  have hsdiff_card : (I \ internalUnaryGates C).card = I.card - (internalUnaryGates C).card :=
    Finset.card_sdiff_of_subset hU_sub
  have hU_le_I : (internalUnaryGates C).card ≤ I.card := Finset.card_le_card hU_sub
  omega

/-! ### 5d. Structural Lower Bounds for `50%`-Accurate `secp256k1` Circuits -/

/-- Set of input bit indices appearing directly as raw (0-gate) output wires of `C`. -/
def rawOutInputs (C : BoolCircuit 513 256) : Finset (Fin 513) :=
  Finset.univ.filter fun a => Wire.input a ∈ Finset.univ.image C.outputs

/-- **Distinct Output Wires for `50%`-Accurate `secp256k1` Circuits:**
Every `BoolCircuit 513 256` solving `secp256k1` ECDLP on at least `n / 2` scalars MUST use at
least **`255`** distinct output wires (`255 ≤ (Finset.univ.image C.outputs).card`). -/
theorem secp256k1_half_distinct_outputs_ge_255 (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2) :
    255 ≤ (Finset.univ.image C.outputs).card := by
  let W : Finset (Wire 513 C.size) := Finset.univ.image C.outputs
  let f : {x : ZMod n // x ∈ secpSuccessSet C} → (W → Bool) :=
    fun x w => C.program.trace Boolean.interpretation (encodeSecpPoint (x.1 • gen)) w.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have heval : evalBool C (encodeSecpPoint (x.1 • gen)) =
        evalBool C (encodeSecpPoint (y.1 • gen)) := by
      funext j
      have hmem : C.outputs j ∈ W := Finset.mem_image_of_mem C.outputs (Finset.mem_univ j)
      exact congrFun hxy ⟨C.outputs j, hmem⟩
    have hx : solvesSecpAt C x.1 := by
      have hmem := x.2; unfold secpSuccessSet at hmem; classical
      exact (Finset.mem_filter.mp hmem).2
    have hy : solvesSecpAt C y.1 := by
      have hmem := y.2; unfold secpSuccessSet at hmem; classical
      exact (Finset.mem_filter.mp hmem).2
    apply Subtype.ext
    rw [← hx, ← hy, heval]
  have hcard_le : secpSuccessCount C ≤ 2 ^ W.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hn_le : n ≤ 2 * 2 ^ W.card := by
    have hp : n ≤ 2 * secpSuccessCount C := by simpa [SolvesSecpWithProb] using hC
    omega
  have hn_gt : 2 ^ 255 < n := by decide
  have hpow : 2 ^ 255 < 2 ^ (W.card + 1) := by rw [pow_succ']; omega
  have hlt : 255 < W.card + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  change 255 ≤ W.card
  omega

/-- Every `50%`-accurate `secp256k1` circuit satisfies `255 ≤ C.size + (rawOutInputs C).card`. -/
theorem secp256k1_half_size_add_rawOutputs_ge_255 (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2) :
    255 ≤ C.size + (rawOutInputs C).card := by
  let W : Finset (Wire 513 C.size) := Finset.univ.image C.outputs
  have hW : 255 ≤ W.card := secp256k1_half_distinct_outputs_ge_255 C hC
  let G : Finset (Wire 513 C.size) := Finset.univ.image Wire.gate
  let R : Finset (Wire 513 C.size) := (rawOutInputs C).image Wire.input
  have hsub : W ⊆ G ∪ R := by
    intro w hw
    cases w with
    | gate u =>
        exact Finset.mem_union_left R (Finset.mem_image_of_mem Wire.gate (Finset.mem_univ u))
    | input a =>
        refine Finset.mem_union_right G (Finset.mem_image_of_mem Wire.input ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hw⟩
  have hG_card : G.card ≤ C.size := by
    calc G.card ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_image_le
      _ = C.size := by simp
  have hR_card : R.card ≤ (rawOutInputs C).card := Finset.card_image_le
  have hW_le : W.card ≤ G.card + R.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le G R)
  omega

/-- Every `50%`-accurate `secp256k1` circuit whose outputs are all gate wires (no raw pass-through
input wires) has at least **`255`** gates (`255 ≤ C.size`). -/
theorem secp256k1_half_size_ge_255_of_gate_outputs (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2)
    (hgates : ∀ j : Fin 256, ∃ u : Fin C.size, C.outputs j = Wire.gate u) :
    255 ≤ C.size := by
  have hraw0 : (rawOutInputs C).card = 0 := by
    rw [Finset.card_eq_zero]
    ext a
    simp only [rawOutInputs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rcases hgates j with ⟨u, hu⟩
    rw [hu] at hj
    cases hj
  have h := secp256k1_half_size_add_rawOutputs_ge_255 C hC
  omega

end RhoFloor.GateElimFloor
